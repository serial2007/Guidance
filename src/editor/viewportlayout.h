#pragma once
#include "editor/viewportflow.h"
#include "editor/codesyntax.h"
#include "document/logicalanchors.h"
#include <QAbstractTextDocumentLayout>
#include <QScopedValueRollback>

namespace Rendering {
// Snapshot only scalar geometry. A QTextLine cannot outlive the current
// projection. Both edges belong to this line, including at a soft wrap.
struct LineBox {
  QRectF bounds;
  qreal ascent = 0;
  int number = -1;
  // QRegion and the Qt caret need integer edges. Adjacent spans must
  // share the same edge, irrespective of the fractional block origin.
  static constexpr QRect pixels(QRectF box) {
    const auto a = box.topLeft().toPoint();
    const auto z = box.bottomRight().toPoint();
    return {a, QSize(z.x() - a.x(), z.y() - a.y())};
  }
  static LineBox at(const QTextLayout *layout, QPointF origin, int pos, int length = 0) {
    if (!layout || !layout->lineCount()) return {};
    pos=MonoMetrics::Preedit::of(layout).visible(pos,length!=0);
    const auto line = pos==0 ? layout->lineAt(0) : layout->lineForTextPosition(pos);
    if (!line.isValid()) return {};
    const auto x = line.cursorToX(pos);
    const auto end = length ? line.cursorToX(qMin(pos+length, line.textStart()+line.textLength())) : x;
    return {{origin.x()+qMin(x,end), origin.y()+line.y(), qAbs(end-x), line.height()},
            line.ascent(), line.lineNumber()};
  }
};

static_assert(LineBox::pixels({0.375, -1.25, 7.25, 11.875}).width() == 8 &&
              LineBox::pixels({0.375, -1.25, 7.25, 11.875}).bottom()+1 ==
              LineBox::pixels({0.375, 10.625, 7.25, 12.5}).top());
// Qt's own text control, keyboard navigation, input method and accessibility
// must see the very same lines as the painter. No viewport-relative position
// is ever written back to a QTextCursor or the logical document.
class ViewportLayout final : public QAbstractTextDocumentLayout {
  ViewportFlow flow;
  Render::Images *screen = nullptr;
  std::unique_ptr<QTextDocument> imageMetrics;
  BlockRange installed{};
  // Keep only geometry, eligibility and generations. Never retain a QTextLine,
  // QTextLayout or fragment reference across a document change.
  struct PaintedRow {
    quint64 id = 0;
    QRectF box;
    bool prose = false;
  };
  QVector<PaintedRow> installedRows;
  bool localEdit = false;
  int installedCount = 0;
  quint64 generation = 0;
  QSize viewport;
  int offset = 0;
  double height = 0, width = 0;
  bool ready = false;
  bool publishing = false;
  // 【禁止跨帧保存 Qt 光标】documentChanged runs inside Qt's edit
  // notification. Registering or destroying a live QTextCursor there can
  // re-enter cursor bookkeeping. Keep the logical offset and rebase once
  // with the same edit as the flow, before asking Qt for any new lines.
  Logical::Anchor anchor{-1};
  // A frame owns the exact line origin. Only an external Qt caret rectangle
  // is pixel-aligned. Rounding the two ends of a projection independently
  // loses a pixel on every refresh when the top line straddles zero at .5.
  qreal anchorY = 0;
  int anchorUnits = 0;
  int anchorRow = -1, anchorColumn = 0, anchorLength = 0, anchorRevision = -1;
  void rebaseAnchor(int pos, int added) {
    const int units = document()->characterCount()-1;
    const int delta = units-anchorUnits;
    if (!delta) return; // format, composition or equal-length replacement
    const int oldEnd = qBound(0, pos+added-delta, anchorUnits);
    const int nextEnd = qBound(0, pos+added, units);
    // contentsChange can include stale highlighting damage from several
    // unrelated rows. It is not the edit extent. A surviving screen anchor
    // keeps its own column, even when damage extends to the last character.
    // Only inspect the two possible ranks (before or after a row splice).
    bool retained = false;
    if (pos <= anchor.offset && anchor.offset < oldEnd && anchorRow >= 0) {
      const int rows = document()->blockCount()-installedCount;
      for (const bool shifted : {false, true}) {
        const int rank = anchorRow + (shifted ? rows : 0);
        if (rank < 0 || rank >= document()->blockCount()) continue;
        const auto b = document()->findBlockByNumber(rank);
        if (b.revision() != anchorRevision || b.length() != anchorLength ||
            b.position()+anchorColumn != anchor.offset+(shifted ? delta : 0)) continue;
        anchor.offset = b.position()+anchorColumn;
        retained = true;
        break;
      }
      // If the anchor row itself was edited and Qt folded neighbouring
      // damage into the change, stay on that row rather than seeking to
      // the end of the damage. This is display policy only, never a grant.
      if (!retained && !rows && oldEnd-pos > anchorLength) {
        const auto b = document()->findBlockByNumber(anchorRow);
        if (b.isValid()) {
          anchor.offset = b.position()+qMin(anchorColumn, b.length()-1);
          retained = true;
        }
      }
    }
    if (!retained && anchor.offset >= 0 && !anchor.apply({{pos, oldEnd}, nextEnd-pos}, anchorUnits))
      anchor.offset = -1;
    anchorUnits = units;
  }
  int pendingRevision = -1, pendingPos = 0, pendingAdded = 0;
  bool pendingGeometry = false;
  // A size or repaint notification can synchronously edit the document
  // while a projection is being installed. The two untouched edges stay
  // in their own coordinates, even across consecutive insertions/deletions.
  // Only Render consumes this span. It grants no right to write the source.
  struct Unchanged {
    int front, back;
    static constexpr Unchanged observed(int units, int pos, int added) {
      const int first = int(EditKernel::noticeUnits(units, pos));
      const int remaining = units - first;
      return {first, remaining - int(EditKernel::noticeUnits(remaining, added))};
    }
    constexpr Unchanged common(Unchanged other) const {
      return {int(EditKernel::lowerEdge(front, other.front)), int(EditKernel::lowerEdge(back, other.back))};
    }
    constexpr int affected(int units) const { return units - front - back; }
  };
  std::optional<Unchanged> deferred;
  // Only a completed document edit can advance this fence. Flow::bind may
  // observe a revision in the middle of a native edit block, so its own
  // revision is NOT authority to clear Qt's pending document changes.
  int settledRevision = -1, settledUnits = 0;
  QTextOption options;

  // Changing the document's wrap mode, alignment or tabs does not
  // increment its revision. Inspect these only on a layout notification,
  // never while looking up each visible row.
  bool refreshOptions() {
    const auto next = document()->defaultTextOption();
    if (options.alignment() == next.alignment() && options.wrapMode() == next.wrapMode() &&
        options.textDirection() == next.textDirection() && options.flags() == next.flags() &&
        options.useDesignMetrics() == next.useDesignMetrics() &&
        options.tabStopDistance() == next.tabStopDistance() && options.tabs() == next.tabs())
      return false;
    options = next;
    flow.invalidateMetrics();
    return true;
  }

  void discardChangedLines(int pos, int added) {
    // contentsChange precedes documentChanged. Even creating a QTextCursor
    // can query x on a line whose glyphs were just removed. Invalidate
    // BEFORE callbacks can make cursors, bounded by the installed window.
    if (installed.first >= installed.end) return;
    const int changed = document()->findBlock(pos).blockNumber();
    const int delta = document()->blockCount() - installedCount;
    if (delta && changed < installed.end) {
      // Qt has already renumbered surviving blocks. Evict the two halves
      // at their new indices, without walking a possibly huge pasted gap.
      const auto previous = installed;
      installed.end = qMin(previous.end, changed + 1);
      release();
      installed = {qMax(changed, previous.first + delta), previous.end + delta};
      if (delta > 0) installed.first = qMax(installed.first, changed + delta);
      release();
      return;
    }
    const int first = qMax(installed.first, changed);
    for (auto b = document()->findBlockByNumber(first);
         b.isValid() && b.blockNumber() < installed.end && b.position() <= pos+added; b = b.next()) {
      auto *layout = b.layout();
      layout->clearLayout();
      // clearLayout only drops shaped lines. A retained format range still
      // points at the *old* characters until a new projection is installed.
      // Expire just the old lexer ink, never IME or font/clip formats.
      if (layout->preeditAreaText().isEmpty()) {
        auto formats = layout->formats();
        if (formats.removeIf([](const auto &r) { return r.format.boolProperty(CodeSyntax::SyntaxInk); }))
          layout->setFormats(formats);
      }
    }
  }
  void release(BlockRange except = {}) {
    for (auto b = document()->findBlockByNumber(installed.first);
         b.isValid() && b.blockNumber() < installed.end; b = b.next()) {
      if (except.contains(b.blockNumber()))
        continue;
      // Qt owns the active composition. Its block can scroll off screen
      // before cancellation or commit. Drop glyphs, keep the preedit state.
      if (b.layout()->preeditAreaText().isEmpty())
        b.clearLayout();
      else
        b.layout()->clearLayout();
    }
    installed = {};
    installedRows.clear();
  }
  bool install(int requestedScroll = -1) {
    const auto next = flow.blocks();
    if (next.first == next.end)
      return false;
    const double margin = flow.margin();
    const double nextHeight = margin + flow.estimatedHeight();
    // The scrollbar is an integer track, separate from the corrected
    // document prefix. Preserve an explicit scroll request exactly.
    const int scroll = qBound(0, requestedScroll >= 0 ? requestedScroll : qRound(flow.scrollOrigin()+margin),
                              flow.trackLimit(nextHeight, viewport.height()));
    const auto old = installed;
    const auto oldRows = std::move(installedRows);
    // Compare only rows in the same coordinate system. A move is a write
    // at both ends even when Qt reuses the same glyphs. See Damage.v.
    bool partial = RenderKernel::comparable(localEdit,old.first==next.first && old.end==next.end,
                                            offset==scroll,installedCount==document()->blockCount(),
                                            oldRows.size()==next.end-next.first);
    QRectF damage;
    const auto include = [&](const QRectF &box) {
      // Include leading and fallback ink, then round outwards at emission.
      damage |= box.adjusted(0,-box.height()/2,0,box.height()/2);
    };
    release(next);
    installed = next;
    installedCount = document()->blockCount();
    installedRows.resize(next.end-next.first);
    // Unwrapped code and natural-width tables can extend beyond the view.
    // Use the same measured leaves as the painter, never a document walk.
    double nextWidth = viewport.width();
    int decoration = -1;
    for (auto b = document()->findBlockByNumber(next.first);
         b.isValid() && b.blockNumber() < next.end; b = b.next()) {
      const auto row = flow.row(b.blockNumber());
      const auto *exact = row.lines;
      if (row.owner && row.owner->blocks().first == b.blockNumber())
        nextWidth = qMax(nextWidth, row.owner->width());
      if (!exact)
        return false;
      if (!imageMetrics && b.text().contains(QChar::ObjectReplacementCharacter)) {
        imageMetrics = std::make_unique<QTextDocument>();
        auto *handler = imageMetrics->documentLayout()->handlerForObject(QTextFormat::ImageObject);
        registerHandler(QTextFormat::ImageObject, dynamic_cast<QObject *>(handler));
        new DocumentImages(this);
      }
      auto *native = b.layout();
      const int number = b.blockNumber();
      const auto id = row.owner->generation();
      const auto previous = oldRows.value(number-old.first);
      installedRows[number-next.first] = {id, row.box, row.prose};
      if (partial) {
        // QRectF equality is fuzzy. Even a subpixel phase change can
        // affect the raster, so compare each measured coordinate exactly.
        const bool sameBox = previous.box.x()==row.box.x() && previous.box.y()==row.box.y() &&
                             previous.box.width()==row.box.width() && previous.box.height()==row.box.height();
        if (!RenderKernel::samePaint(previous.id==id,sameBox)) {
          partial = RenderKernel::boundedChange(previous.prose && previous.box.isValid(),
                                                row.prose && row.box.isValid());
          if (partial) {
            include(previous.box);
            include(row.box);
          }
        }
      }
      const QPointF origin = row.box.topLeft() + QPointF(0, scroll);
      if (old.contains(number) && previous.id == id &&
          native->preeditAreaText().isEmpty() && native->lineCount() > 0 &&
          native->lineCount() == exact->lineCount()) {
        native->setPosition(origin);
        continue;
      }
      native->setCacheEnabled(true);
      native->setTextOption(exact->textOption());
      const bool scaled = flow.scaled();
      const auto formats = !scaled && row.prose ? exact->formats() : row.owner->displayFormats(b, scaled);
      if (formats != native->formats()) {
        if (decoration < 0) decoration = b.position();
        native->setFormats(formats);
      }
      native->setPosition(origin);
      native->beginLayout();
      bool matches = true;
      for (int i = 0; i < exact->lineCount(); ++i) {
        const auto measured = exact->lineAt(i);
        auto line = native->createLine();
        if (!line.isValid()) {
          matches = false;
          break;
        }
        line.setLeadingIncluded(true);
        line.setLineWidth(measured.width());
        // The measured leaf owns the baseline. Qt may use another ascent
        // for the native caret line (fallback fonts, code, inline objects
        // or an empty separator). Preserve the exact same baseline even
        // when those two ascents differ by a fraction of a physical pixel.
        // Breaks and baselines must still agree exactly before publication.
        line.setPosition({measured.x(), measured.y()+measured.ascent()-line.ascent()});
        if (line.textStart() != measured.textStart() || line.textLength() != measured.textLength() ||
            line.y()+line.ascent() != measured.y()+measured.ascent()) {
          matches = false;
          break;
        }
      }
      native->endLayout();
      if (!matches)
        return false;
    }
    // setFormats queues Qt damage even for display-only glyph changes.
    // Consume it at the end of a settled frame, before a jump to a distant
    // window can turn two decorations into a document-wide edit. Never do
    // this inside a pending edit: markContentsDirty could swallow its signal.
    if (decoration >= 0 && pendingRevision < 0 && !localEdit && flow.current() &&
        settledRevision == document()->revision() && settledUnits == document()->characterCount())
      document()->markContentsDirty(decoration, 1);
    if (deferred) return false;
    offset = scroll;
    const auto previous = documentSize();
    width = nextWidth;
    height = nextHeight;
    const int pos = flow.hit({0, 0});
    anchorUnits = document()->characterCount()-1;
    anchor.offset = -1;
    if (pos >= 0) {
      const auto block = document()->findBlock(pos);
      if (!block.isValid()) return false;
      const auto row = flow.row(block.blockNumber());
      if (!row.lines)
        return false;
      const auto line = row.lines->lineForTextPosition(pos-block.position());
      if (!line.isValid())
        return false;
      anchor.offset = pos;
      anchorRow = block.blockNumber();
      anchorColumn = pos-block.position();
      anchorLength = block.length();
      anchorRevision = block.revision();
      anchorY = row.box.top()+line.y();
    }
    Q_ASSERT(installedRows.size() == installed.end-installed.first && flow.publishedFrame());
    ready = true;
    if (documentSize() != previous)
      emit documentSizeChanged(documentSize());
    if (deferred) return false;
    if (RenderKernel::localDamage(partial,damage.isValid(),previous.width()==width))
      emit update(QRectF(0, offset+damage.top()-4, width, damage.height()+8).toAlignedRect());
    else
      emit update();
    return true;
  }
  // A local projection changes the estimated document prefix even for
  // a marker-only edit. Qt still owns the old scrollbar value. Recompute
  // the window about its logical anchor at the SAME track coordinate or
  // the next paint will interpret that difference as a user scroll.
  bool restoreWindow(QSize size) {
    if (offset && anchor.offset >= 0)
      return present(size, [&](Band band) { return flow.cover(anchor.offset, anchorY, band); }, offset);
    return seek(size, offset);
  }
  template<class Prepare> bool present(QSize size, Prepare prepare, int requestedScroll = -1) {
    if (publishing || size.isEmpty())
      return false;
    QScopedValueRollback<bool> guard(publishing, true);
    bool ok = project(size, prepare, requestedScroll);
    // Never replay a navigation request or recurse into an active layout.
    // Finish each pending splice before binding the next viewport. The
    // interrupted publication may have already partially changed the screen.
    while (deferred) {
      const auto edges = *std::exchange(deferred, std::nullopt);
      const int added = edges.affected(document()->characterCount()-1);
      ready = false;
      discardChangedLines(edges.front, added);
      rebaseAnchor(edges.front, added);
      release();
      if (!flow.changed(edges.front, added)) return false;
      ok = project(size, [&](Band band) {
        if (offset && anchor.offset >= 0) return flow.cover(anchor.offset, anchorY, band);
        return flow.seek(offset-flow.margin(), band);
      }, offset);
    }
    return ok;
  }
  template<class Prepare> bool project(QSize size, Prepare prepare, int requestedScroll) {
    ++generation;
    const auto previous = size == viewport && current() ? flow.publishedFrame() : 0;
    ready = false;
    viewport = size;
    flow.bind(document(), size.width());
    const auto columns = flow.columnEpoch();
    const Band band{0, double(size.height())};
    // A later slice can supply a larger measured maximum. Reconcile the
    // same viewport before publication, without ever scanning hidden rows.
    if (!prepare(band) || (columns != flow.columnEpoch() && !prepare(band))) {
      // An unavailable target does not invalidate the displayed band.
      // Never revive a frame across an edit, resize or column change.
      ready = previous && previous == flow.publishedFrame() && columns == flow.columnEpoch();
      if (!ready) release();
      return false;
    }
    if (!install(requestedScroll)) {
      release();
      return false;
    }
    return true;
  }
protected:
  void resizeInlineObject(QTextInlineObject item, int pos, const QTextFormat &format) override {
    if (format.isImageFormat()) {
      // Qt supplies a layout column, including the preedit. Locate the
      // block before removing that gap: pos itself can be in a different
      // paragraph or beyond the last document character during composition.
      const int column=item.textPosition();
      if (column>=0 && column<=pos) {
        const int start=pos-column;
        const auto block=document()->findBlock(start);
        if (block.isValid() && block.position()==start) {
          const int at=MonoMetrics::Preedit::of(block.layout()).logical(column);
          if (at>=0 && at<block.length()-1) {
            const auto display=displayFormat(start+at);
            if (display.isImageFormat()) {
              QAbstractTextDocumentLayout::resizeInlineObject(item,start+at,display);
              return;
            }
          }
        }
      }
    }
    QAbstractTextDocumentLayout::resizeInlineObject(item, pos, format);
  }
  void documentChanged(int position, int, int added) override {
    if (publishing) {
      // setFormats/markContentsDirty also arrive here. Only an outstanding
      // change or a different document revision can invalidate the index.
      if (flow.bound() && (!flow.current() || pendingRevision == document()->revision())) {
        if (pendingRevision == document()->revision()) {
          position = pendingPos;
          added = pendingAdded;
        }
        pendingRevision = -1;
        const auto change = Unchanged::observed(document()->characterCount()-1, position, added);
        deferred = deferred ? deferred->common(change) : change;
        ready = false;
      }
      return;
    }
    // Preedit and changes to layout defaults can both leave the text
    // untouched. Keep Qt's composition until inputMethodEvent finishes.
    if (ready && flow.current() && pendingRevision != document()->revision()) {
      ++generation;
      if (refreshOptions() || !flow.metricsCurrent()) ready = false;
      emit update();
      return;
    }
    ready = false;
    if (flow.bound() && (!flow.current() || pendingRevision == document()->revision())) {
      // Qt has already moved the cursor with the edit. Rebind the local
      // structure synchronously, before the text control requests a caret.
      if (pendingRevision == document()->revision()) {
        position = pendingPos;
        added = pendingAdded;
      } else {
        discardChangedLines(position, added);
      }
      rebaseAnchor(position, added);
      const bool geometry = pendingRevision == document()->revision() && pendingGeometry;
      QScopedValueRollback<bool> editing(localEdit, !geometry && pendingRevision == document()->revision());
      pendingRevision = -1;
      if (geometry ? flow.geometryChanged(position, added) : flow.changed(position, added)) {
        if (restoreWindow(viewport))
          return;
      }
      // A transient mismatch (e.g. an edit block ending during IME)
      // cannot permanently disable subsequent local repaints.
    }
    release();
    emit update();
  }
public:
  explicit ViewportLayout(QTextDocument *doc)
      : QAbstractTextDocumentLayout(doc), settledRevision(doc->revision()),
        settledUnits(doc->characterCount()), options(doc->defaultTextOption()) {
    connect(doc, &QTextDocument::contentsChanged, this, [this, doc] {
      settledRevision = doc->revision();
      settledUnits = doc->characterCount();
    });
  }
  // contentsChange precedes documentChanged. Qt may include unrelated
  // layout format damage in the latter, even for a single character.
  void noteChange(int pos, int added, bool geometry = false) {
    // Installing a layout announces the entire existing document before
    // the very first bind. It has no previous index or glyphs to invalidate.
    if (!flow.bound()) return;
    if (!publishing) discardChangedLines(pos, added);
    pendingGeometry = geometry;
    pendingRevision = document()->revision();
    pendingPos = pos;
    pendingAdded = added;
  }
  bool current() const { return ready && flow.current() && flow.metricsCurrent(); }
  quint64 frameGeneration() const { return generation; }
  bool updating() const { return publishing; }
  // A cursor can be updated before the outermost edit block notifies Qt.
  // No geometry from that revision has been released to the text control.
  bool pendingEdit() const {
    return !publishing && flow.bound() && (pendingRevision >= 0 || !flow.current());
  }
  void setStyle(FlowStyle style) {
    // All surfaces sharing this layout lose the old geometry immediately.
    // bind() still decides which measured leaves can be reused.
    if (flow.setStyle(std::move(style))) ready = false;
  }
  bool reproject(QSize size) {
    if (publishing || size.isEmpty()) return false;
    flow.invalidateMetrics();
    return restoreWindow(size);
  }
  bool refreshComposition(int block) {
    if (!ready || publishing || !flow.refreshRow(block))
      return false;
    return restoreWindow(viewport);
  }
  QFont readingFont(const QTextCursor &c) const {
    const auto row = flow.row(c.blockNumber());
    return row.owner ? row.owner->readingFont(c.selectionStart()) : QFont();
  }
  QList<Ruby::Row> readingRows(int n) const {
    const auto row = flow.row(n);
    return row.owner ? row.owner->readingRows(n) : QList<Ruby::Row>{};
  }
  QRectF readingBounds(const QTextCursor &c, QPointF nearPoint) const {
    if (!current() || !c.hasSelection() || c.document() != document()) return {};
    const int n = c.blockNumber();
    const auto row = flow.row(n);
    if (!row.owner) return {};
    const QPointF at(0, offset+row.box.top()-row.owner->bounds(n).top());
    return row.owner->readingBounds(c, nearPoint-at).translated(at);
  }
  QTextCursor readingAt(QPointF point) const {
    if (!current()) return {};
    const int pos = hitTest(point, Qt::FuzzyHit);
    if (pos < 0) return {};
    const int n = document()->findBlock(pos).blockNumber();
    const auto row = flow.row(n);
    if (!row.owner) return {};
    const QPointF at(0, offset+row.box.top()-row.owner->bounds(n).top());
    const auto range = row.owner->readingAt(point-at);
    if (range.first >= range.second) return {};
    QTextCursor result(document());
    result.setPosition(range.first);
    result.setPosition(range.second, QTextCursor::KeepAnchor);
    return result;
  }
  QTextBlockFormat blockFormat(int n) const {
    const auto row = flow.row(n);
    return row.owner ? row.owner->blockFormat(n) : QTextBlockFormat();
  }
  ListGutter listGutter(int n) const {
    const auto row = flow.row(n);
    return row.owner ? row.owner->listGutter(n, row.box.topLeft()+QPointF(0, offset)) : ListGutter{};
  }
  int step(int n) const {
    const auto row = flow.row(n);
    return row.owner ? row.owner->step(n) : 0;
  }
  // The editing mirror may have a different ascent from the shaped
  // leaf. Geometry consumers must use the published painter's lines.
  const QTextLayout *paintLines(int number) const {
    if (!current() || !installed.contains(number)) return nullptr;
    return flow.row(number).lines;
  }
  // A borrowed pointer is valid for the current frame only. Native
  // lines support editing. A windowed view paints the shaped leaf,
  // even while Qt has temporarily dropped the native lines.
  static const QTextLayout *visualLines(const QTextBlock &b) {
    if (!b.isValid()) return nullptr;
    const auto *window=dynamic_cast<const ViewportLayout *>(b.document()->documentLayout());
    return window ? window->paintLines(b.blockNumber()) : b.layout();
  }
  LineBox lineBox(int number, int pos, int length) const {
    if (!current() || !installed.contains(number)) return {};
    const auto row = flow.row(number);
    return LineBox::at(row.lines, row.box.topLeft(), pos, length);
  }
  int scroll() const { return offset; }
  QFont displayFont() const {
    const auto row = flow.row(installed.first);
    return row.owner ? row.owner->displayFont() : document()->defaultFont();
  }
  double displayZoom() const { return flow.factor(); }
  QTextCharFormat displayFormat(int position) const {
    const auto row = flow.row(document()->findBlock(position).blockNumber());
    return row.owner ? row.owner->formatAt(position) : QTextCharFormat();
  }
  Band estimate(int block) const { return current() ? flow.estimate(block) : Band{}; }
  int measuredCount() const { return flow.measuredCount(); }
  BlockRange blocks() const { return current() ? installed : BlockRange{}; }
  bool pin(QSize size, int position, qreal y, int track = -1, qreal previousHeight = 0) {
    return present(size, [&](Band band) {
      return flow.cover(position, y, band, ViewportFlow::Placement::Preserve, previousHeight);
    }, track);
  }
  bool alreadyPlaced(QSize size, const QTextCursor &cursor, qreal y) const {
    return !publishing && current() && size == viewport && flow.alreadyPlaced(cursor, y);
  }
  bool scrollLineTo(QSize size, int position, qreal y) {
    return present(size, [&](Band band) { return flow.cover(position, y, band, ViewportFlow::Placement::Scroll); });
  }
  // Qt moves vertically using native line objects. Expose just the
  // geometry it can reach with this command. The selection anchor can be
  // arbitrarily far away and plays no part in the requested band.
  bool prepareMotion(QSize size, int position, int direction, bool page) {
    if ((!current() || size != viewport) && !pin(size, position, size.height()/2))
      return false;
    const auto block = document()->findBlock(position);
    const auto row = flow.row(block.blockNumber());
    if (!row.lines) {
      // A neighbouring caret needs exactly the exposed line, not a
      // recentered page. Keep distant moves and keyboard paging unchanged.
      if (!direction && !page && block.isValid() && installed.first < installed.end) {
        if (block.blockNumber() == installed.end)
          return present(size, [&](Band band) {
            return flow.cover(position, band.bottom, band, ViewportFlow::Placement::Bottom);
          });
        if (block.blockNumber()+1 == installed.first)
          return pin(size, position, 0);
      }
      if (!pin(size, position, size.height()/2))
        return false;
      if (!direction)
        return true;
    }
    if (!direction)
      return true;
    const auto start = flow.row(block.blockNumber());
    if (!start.lines)
      return false;
    const auto line = start.lines->lineForTextPosition(position-block.position());
    if (!line.isValid())
      return false;
    const qreal y = start.box.top()+line.y();
    return present(size, [&](Band band) {
      if (direction < 0)
        band.top = qMin(band.top, page ? y-size.height()-line.height() : start.box.top()-1);
      else
        band.bottom = qMax(band.bottom, page ? y+size.height()+line.height() : start.box.bottom()+1);
      return flow.cover(position, y, band);
    }, offset);
  }
  int trackLimit() const { return flow.trackLimit(height, viewport.height()); }
  bool currentFor(QSize size) const { return current() && viewport == size; }
  bool resume(QSize size) {
    if (publishing || pendingEdit()) return false;
    return currentFor(size) || restoreWindow(size);
  }
  bool shift(QSize size,int distance) {
    if (!resume(size)) return false;
    const auto request=flow.translation(distance);
    // Keep the same translation across column measurement retries. A
    // retry must not apply the wheel distance to an already moved frame.
    return request && present(size,[&](Band band){return flow.translate(*request,band);});
  }
  bool seek(QSize size, int y, bool atEnd = false) {
    const int previousMax = trackLimit();
    const bool sameView = current() && size == viewport;
    const bool jump = sameView && y > 0 && y < previousMax && qAbs(y-offset) > viewport.height();
    const bool relative = sameView && !jump && !atEnd && y > 0 && anchor.offset >= 0;
    return present(size, [&](Band band) {
      if (atEnd)
        return flow.end(band);
      if (relative)
        return flow.cover(anchor.offset, anchorY + (offset-y), band);
      if (!flow.seek(y-flow.margin(), band))
        return false;
      if (!jump)
        return true;
      // A long thumb jump requests a fraction of the track. Measuring
      // that destination changes the range itself. Resolve the same
      // fraction against the corrected range before exposing any pixels.
      // Small pixel scrolls and character anchors keep their own units.
      int range = previousMax;
      for (int pass = 0; pass < 3; ++pass) {
        const int next = flow.trackLimit(flow.margin()+flow.estimatedHeight(), size.height());
        if (next == range)
          break;
        range = next;
        const double target = double(y)*range/previousMax;
        if (!flow.seek(target-flow.margin(), band))
          return false;
      }
      return true;
    }, atEnd ? -1 : y);
  }
  QSizeF documentSize() const override { return {width, height}; }
  int pageCount() const override { return 1; }
  QRectF frameBoundingRect(QTextFrame *frame) const override {
    if (frame == document()->rootFrame())
      return QRectF(QPointF(), documentSize());
    return tableBounds(frame, nullptr);
  }
  QRectF tableBounds(QTextFrame *frame, TableGeometry *grid) const {
    if (!current() || !frame || frame->document() != document() ||
        frame->parentFrame() != document()->rootFrame())
      return {};
    const int first = document()->findBlock(frame->firstPosition()).blockNumber();
    const int last = document()->findBlock(frame->lastPosition()).blockNumber();
    return flow.tableBounds(first, last, grid).translated(0, offset);
  }
  void drawReadings(QPainter &painter, const QRectF &clip) const {
    if (!current()) return;
    painter.save();
    painter.translate(0, offset);
    flow.drawReadings(painter, clip.translated(0, -offset));
    painter.restore();
  }
  QRectF blockBoundingRect(const QTextBlock &b) const override {
    if (!current() || !b.isValid() || b.document() != document())
      return {};
    const int n = b.blockNumber();
    if (!installed.contains(n))
      return {};
    // install() captured the exact box before publishing these native
    // lines. Caret and overlay queries share that geometry for this frame.
    return installedRows.at(n - installed.first).box.translated(0, offset);
  }
  int hitTest(const QPointF &point, Qt::HitTestAccuracy accuracy) const override {
    if (!current())
      return -1;
    const auto pos = flow.hit(point - QPointF(0, offset), accuracy);
    if (pos >= 0 || accuracy == Qt::ExactHit)
      return pos;
    if (!installed.first && point.y() <= blockBoundingRect(document()->begin()).top())
      return 0;
    if (installed.end == document()->blockCount())
      return document()->characterCount()-1;
    return -1;
  }
  template<class Paint> void paintWith(Render::Images &images, Paint paint) {
    QScopedValueRollback<Render::Images *> scope(screen, &images);
    paint();
  }
  void draw(QPainter *p, const PaintContext &context) override {
    if (!current())
      return;
    p->save();
    p->translate(0, offset);
    const auto clip = context.clip.isValid() ? context.clip.translated(0, -offset)
                                             : QRectF(QPointF(), QSizeF(viewport));
    flow.draw(p, context.palette, clip, context.selections, context.cursorPosition, screen);
    p->restore();
  }
};
} // namespace Rendering
