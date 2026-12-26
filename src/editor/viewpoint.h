#pragma once
#include "document/logicalselection.h"
#include "document/render.h"
#include <memory>
#include <optional>
#include "editor/viewportlayout.h"
#include "storage/imagefiles.h"
#include <QPlainTextEdit>
#include <QScrollBar>
#include <QTextEdit>

namespace Rendering {
// One per Qt surface. The editable document and its block tree stay in Qt.
// Only visible geometry is resident here. Offscreen we retain scalar heights,
// never cursors, fragments, glyph runs, pictures or a second edit buffer.
class Viewpoint final {
public:
  using Estimator = ViewpointEstimator;
  enum class Precision { Estimate, Geometry, Visible };
  class Frame final {
  public:
    struct Row { int number; QRectF bounds; };
    struct Link {
      QLineF line;
      qreal weight;
      QColor ink;
    };
  private:
    friend class Viewpoint;
    struct Data {
      quint64 geometry = 0;
      QPoint offset;
      QRect viewport;
      BlockRange blocks{};
      Logical::Endpoints selection{};
      QVector<Row> rows;
      QVector<Link> links;
    };
    // Only prepare() can issue a snapshot. Copies keep both the immutable
    // boxes and their identity alive, even after another frame is published.
    const std::shared_ptr<const Data> data;
    explicit Frame(std::shared_ptr<const Data> snapshot) : data(std::move(snapshot)) {}
  public:
    const QPoint &offset = data->offset;
    const QRect &viewport = data->viewport;
    const BlockRange &blocks = data->blocks;
    const Logical::Endpoints &selection = data->selection;
    const QVector<Row> &rows = data->rows;
    const QVector<Link> &links = data->links;
    QRectF clip() const { return viewport.translated(offset); }
    const Row *row(int n) const {
      const auto it = std::lower_bound(rows.cbegin(), rows.cend(), n,
          [](const Row &r, int number) { return r.number < number; });
      return it != rows.cend() && it->number == n ? &*it : nullptr;
    }
  };

private:
  QPointer<const QTextEdit> body;
  QPointer<const QPlainTextEdit> source;
  QPointer<const QTextDocument> bound;
  QPointer<const QAbstractTextDocumentLayout> boundLayout;
  QPointer<const QWidget> boundViewport;
  LayoutMetrics metrics;
  QMetaObject::Connection layoutUpdate;
  QSizeF pageSize;
  // Qt already owns positions on the native path. Remember only rows
  // actually measured here. The windowed layout owns its own prefix tree.
  QHash<int, qreal> measured;
  std::optional<Frame> resident;
  mutable DocumentImages::Pixels pixels{16 * 1024}; // KiB per surface
  QSet<int> decorated;
  QPointer<const QTextDocument> decoratedDoc;
  int decoratedCount = -1;
  quint64 serial = 0;
  int revision = -1, count = -1;
  QSize size;
  qreal dpr = 0, zoom = 0;
  bool topology = true;
  QObject observer;

  void revoke() {
    ++serial;
    resident.reset();
  }
  template<class View> void observe(const View &view) {
    // A scroll or a selection may return to the very same coordinates.
    // Once invalidated, an issued frame cannot become current again.
    auto changed = [this] { revoke(); };
    QObject::connect(&view, &View::cursorPositionChanged, &observer, changed);
    QObject::connect(&view, &View::selectionChanged, &observer, changed);
    for (auto *bar : {view.verticalScrollBar(), view.horizontalScrollBar()})
      QObject::connect(bar, &QScrollBar::valueChanged, &observer, changed);
  }

  const QTextDocument *document() const {
    return body ? body->document() : source->document();
  }
  const QAbstractScrollArea &area() const {
    return body ? static_cast<const QAbstractScrollArea &>(*body) : *source;
  }
  ViewportLayout *readLayout() const {
    return body ? dynamic_cast<ViewportLayout *>(document()->documentLayout()) : nullptr;
  }
  template<class Place> bool moveWindow(Place place) {
    auto *layout = readLayout();
    revoke();
    if (!layout || !place(*layout, area().viewport()->size()))
      return false;
    auto *bar = area().verticalScrollBar();
    bar->setRange(0, qMax(0, qRound(layout->documentSize().height()) - area().viewport()->height()));
    bar->setValue(layout->scroll());
    return true;
  }
  static QTextTable *outerTable(const QTextBlock &block) {
    auto *table = QTextCursor(block).currentTable();
    if (table)
      while (auto *outer = qobject_cast<QTextTable *>(table->parentFrame()))
        table = outer;
    return table;
  }
  bool matches() const {
    return (body || source) && bound && bound == document() && revision == bound->revision() &&
           boundLayout && boundLayout == bound->documentLayout() && bound->isLayoutEnabled() &&
           boundViewport == area().viewport() && metrics == LayoutMetrics::of(bound) &&
           pageSize == bound->pageSize() && size == boundViewport->size() &&
           dpr == boundViewport->devicePixelRatioF() &&
           zoom == ZoomMeta::factor(bound);
  }
  void synchronize() {
    const auto *doc = document();
    if (matches() && !topology)
      return;
    pixels.clear();
    bound = doc;
    if (boundLayout != doc->documentLayout()) {
      QObject::disconnect(layoutUpdate);
      boundLayout = doc->documentLayout();
      // Native relayout (e.g. a changed wrap mode) need not edit the
      // document or move its scrollbar. Projected layouts have generations.
      if (!readLayout())
        layoutUpdate = QObject::connect(boundLayout.data(), &QAbstractTextDocumentLayout::update,
                                        &observer, [this] { revoke(); measured.clear(); });
    }
    boundViewport = area().viewport();
    metrics = LayoutMetrics::of(doc);
    pageSize = doc->pageSize();
    revision = doc->revision();
    count = doc->blockCount();
    size = area().viewport()->size();
    dpr = area().viewport()->devicePixelRatioF();
    zoom = ZoomMeta::factor(doc);
    topology = false;
    measured.clear();
  }

public:
  explicit Viewpoint(const QTextEdit &view) : body(&view) { observe(view); }
  explicit Viewpoint(const QPlainTextEdit &view) : source(&view) { observe(view); }
  Q_DISABLE_COPY_MOVE(Viewpoint)

  void invalidate(bool structural = false) {
    if (structural) {
      decoratedDoc.clear();
      decorated.clear();
    }
    pixels.clear();
    topology |= structural;
    revision = -1;
    revoke();
  }
  bool windowed() const { return readLayout() != nullptr; }
  void noteChange(int pos, int added, bool geometry = false) {
    revoke();
    if (auto *layout = readLayout())
      layout->noteChange(pos, added, geometry);
  }
  bool reproject() {
    return moveWindow([](ViewportLayout &layout, QSize size) { return layout.reproject(size); });
  }
  bool refreshComposition(int block) {
    return moveWindow([&](ViewportLayout &layout, QSize) { return layout.refreshComposition(block); });
  }
  QFont readingFont(const QTextCursor &c) const {
    if (c.isNull() || c.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->readingFont(c);
    return Ruby::readingFont(c.charFormat(), document());
  }
  QList<Ruby::Row> readingRows(const QTextBlock &b) const {
    if (!b.isValid() || b.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->readingRows(b.blockNumber());
    return Ruby::rows(b.blockFormat());
  }
  QRectF readingBounds(const QTextCursor &c, QPointF nearPoint = {}) const {
    if (c.isNull() || c.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->readingBounds(c, nearPoint);
    return Ruby::bounds(c, nearPoint);
  }
  QTextCursor readingAt(QPointF point) const {
    if (auto *layout = readLayout()) return layout->readingAt(point);
    return body ? Ruby::hitTest(body->document(), point) : QTextCursor();
  }
  QTextBlockFormat displayBlockFormat(const QTextBlock &b) const {
    if (!b.isValid() || b.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->blockFormat(b.blockNumber());
    return b.blockFormat();
  }
  int rowStep(const QTextBlock &b) const {
    if (!b.isValid() || b.document() != document()) return 0;
    if (auto *layout = readLayout())
      return layout->step(b.blockNumber());
    return LayoutMeta::bodyStep(b);
  }
  bool publishing() const { return readLayout() && readLayout()->updating(); }
  void styleWindow(FlowStyle style) {
    if (auto *layout = readLayout())
      layout->setStyle(std::move(style));
  }
  bool prepareMotion(int position, int direction, bool page) {
    return moveWindow([&](ViewportLayout &layout, QSize size) {
      return layout.prepareMotion(size, position, direction, page);
    });
  }
  // Display metrics are distinct from the authored font. A passive query
  // never materializes a missing row to answer a formatting question.
  QFont displayFont() const {
    if (auto *layout = readLayout()) return layout->displayFont();
    return document()->defaultFont();
  }
  double displayZoom() const {
    if (auto *layout = readLayout()) return layout->displayZoom();
    return ZoomMeta::factor(document());
  }
  QTextCharFormat displayFormat(const QTextCursor &c) const {
    if (c.isNull() || c.document() != document()) return {};
    if (auto *layout = readLayout())
      return layout->displayFormat(c.hasSelection() ? c.selectionEnd()-1 : c.position());
    return c.charFormat();
  }
  bool pin(int position, qreal screenY, int track = -1) {
    return moveWindow([&](ViewportLayout &layout, QSize size) {
      return layout.pin(size, position, screenY, track);
    });
  }
  bool seek(int y) {
    const bool atEnd = y > 0 && y == area().verticalScrollBar()->maximum();
    return moveWindow([&](ViewportLayout &layout, QSize size) { return layout.seek(size, y, atEnd); });
  }
  qsizetype pixelBytes() const { return pixels.totalCost() * 1024; }

  void drawReadings(QPainter &painter, const Frame &frame) const {
    if (!current(frame)) return;
    if (auto *layout = readLayout())
      layout->drawReadings(painter, frame.clip());
    else if (body)
      Ruby::draw(painter, body->document(), frame.clip(), frame.blocks.first, frame.blocks.end);
  }
  // Remember the only blocks that can carry our additional layout formats.
  // On structural changes indices can shift, so rebuild once by walking Qt.
  void trackSpacing(int block) { decorated.insert(block); }
  template<class Clear> bool clearSpacing(Clear clear) {
    const auto *doc = document();
    bool changed = false;
    if (doc != decoratedDoc || decoratedCount != doc->blockCount()) {
      for (auto b = doc->begin(); b.isValid(); b = b.next())
        changed |= clear(b);
    } else {
      for (int n : std::as_const(decorated))
        changed |= clear(doc->findBlockByNumber(n));
    }
    decoratedDoc = doc;
    decoratedCount = doc->blockCount();
    decorated.clear();
    return changed;
  }
  void blocksChanged() { decoratedCount = -1; }
  QPoint offset() const {
    const auto *x = area().horizontalScrollBar();
    return {area().isRightToLeft() ? x->maximum()-x->value() : x->value(),
            area().verticalScrollBar()->value()};
  }
  // Qt's native control and IME continue to share its exact layout. No
  // estimated coordinate is ever passed through to native hit testing.
  QTextCursor hit(QPoint point) const {
    return body ? body->cursorForPosition(point) : source->cursorForPosition(point);
  }
  QRect caret(const QTextCursor &c) const {
    if (c.isNull() || c.document() != document())
      return {};
    if (auto *layout = readLayout(); layout && !layout->blocks().contains(c.blockNumber()))
      return {};
    return body ? body->cursorRect(c) : source->cursorRect(c);
  }
  QTextCursor cursor() const { return body ? body->textCursor() : source->textCursor(); }
  Logical::Selection selection() const { return Logical::Selection(cursor()); }
  BlockRange visibleBlocks() const {
    if (auto *layout = readLayout())
      return layout->blocks();
    const auto viewport = area().viewport()->rect();
    // A fuzzy hit above the first line can report the last block in Qt's
    // partially wrapped chunk. The document origin is unambiguous.
    auto first = area().verticalScrollBar()->value() == 0 ? document()->begin()
                                                          : hit(viewport.topLeft()).block();
    auto last = hit(viewport.bottomRight()).block();
    if (!first.isValid() || !last.isValid())
      return {};
    // Table cells are not vertically ordered. Include all columns of
    // intersected frames, then reject offscreen cells by their exact boxes.
    if (body) {
      if (auto *table = outerTable(first))
        first = table->firstCursorPosition().block();
      if (auto *table = outerTable(last))
        last = table->lastCursorPosition().block();
    }
    if (first.blockNumber() > last.blockNumber()) {
      // A pending rewrap may still have a stale hit at one edge. Walk back
      // from the lower hit only until the viewport is covered.
      first = last;
      while (first.previous().isValid() && caret(QTextCursor(first)).top() > 0)
        first = first.previous();
    }
    return {first.blockNumber(), last.blockNumber()+1};
  }
  QList<QTextTable *> visibleTables() const {
    const auto span = visibleBlocks();
    QList<QTextTable *> tables;
    for (auto b = document()->findBlockByNumber(span.first);
         b.isValid() && b.blockNumber() < span.end;) {
      if (auto *table = outerTable(b)) {
        tables.append(table);
        b = table->lastCursorPosition().block().next();
      } else {
        b = b.next();
      }
    }
    return tables;
  }
private:
  bool matches(const Frame &frame) const {
    if (!matches() || frame.offset != offset()) return false;
    const auto c = cursor();
    const auto *layout = readLayout();
    return frame.selection.anchor == c.anchor() && frame.selection.focus == c.position() &&
           (!layout || (layout->current() && !layout->updating() && layout->scroll() == frame.offset.y() &&
                        frame.data->geometry == layout->frameGeneration()));
  }
public:
  bool current(const Frame &frame) const {
    return resident && frame.data == resident->data && matches(frame);
  }
  // The returned value has no QTextBlock, cursor, document or neighbour API.
  std::optional<Render> read(const Frame &frame, int number) const {
    if (!current(frame) || !frame.row(number))
      return std::nullopt;
    const auto b = document()->findBlockByNumber(number);
    if (!b.isValid()) return std::nullopt;
    const auto text = b.text();
    QList<Render::Object> objects;
    if (text.contains(QChar::ObjectReplacementCharacter)) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto fragment = it.fragment();
        auto format = fragment.charFormat();
        if (!format.isImageFormat()) continue;
        if (const auto *layout = readLayout())
          format = layout->displayFormat(fragment.position());
        if (format.isImageFormat())
          objects.append({fragment.position(), fragment.length(), imageSnapshot(format)});
      }
    }
    return Render(text, std::move(objects));
  }
  // A passive query returns the document-space extent of the enclosing
  // structural leaf. Even a table row span never grants text or glyphs.
  std::optional<Band> estimate(int block) const {
    const auto *layout = readLayout();
    if (!layout || !layout->current() || layout->updating()) return {};
    const auto extent = layout->estimate(block);
    if (extent.bottom <= extent.top) return {};
    return extent;
  }
  Precision precision(int block) const {
    if (block < 0 || block >= count || !matches())
      return Precision::Estimate;
    if (resident && current(*resident) && resident->row(block))
      return Precision::Visible;
    return measured.contains(block) ? Precision::Geometry : Precision::Estimate;
  }
private:
  // QTextFormat can carry arbitrary QVariant payloads, including a live
  // QObject or cursor. Decode just the values used by the image overlay.
  static QTextImageFormat imageSnapshot(const QTextCharFormat &format) {
    const auto image = format.toImageFormat();
    QTextImageFormat result;
    result.setName(image.name());
    result.setWidth(image.width());
    result.setHeight(image.height());
    if (FormulaMeta::isFormula(format)) {
      if (format.foreground().style() != Qt::NoBrush)
        result.setForeground(format.foreground().color());
      result.setProperty(FormulaMeta::Source, format.stringProperty(FormulaMeta::Source));
      result.setProperty(FormulaMeta::Display, format.boolProperty(FormulaMeta::Display));
      for (const int key : {FormulaMeta::FontSize, FormulaMeta::HeightAt10, FormulaMeta::DescentFraction,
                            FormulaMeta::InlinePadTop, FormulaMeta::InlinePadBottom})
        if (format.hasProperty(key))
          result.setProperty(key, format.doubleProperty(key));
    }
    return result;
  }
  void collectLinks(Frame::Data &frame, const QTextBlock &block, const QRectF &box) const {
    const auto *layout = block.layout();
    for (const auto &range : layout->formats()) {
      if (!range.format.hasProperty(LinkUnderline::Ink)) continue;
      int from = range.start;
      const int end = from+range.length;
      const auto initial = layout->lineForTextPosition(from);
      if (!initial.isValid()) continue;
      auto color = range.format.property(LinkUnderline::Ink).value<QColor>();
      if (!color.isValid()) color = area().palette().text().color();
      for (int i = initial.lineNumber(); i < layout->lineCount() && from < end; ++i) {
        const auto line = layout->lineAt(i);
        const int to = qMin(end, line.textStart()+line.textLength());
        if (to <= from) continue;
        // Glyph positions include fallback fonts, visual bidi order and
        // justified advances. Keep fractions until the rasterizer runs.
        const auto runs = line.glyphRuns(from, to-from);
        for (const auto &run : runs) {
          const auto raw = run.rawFont();
          const auto rect = run.boundingRect().translated(box.topLeft());
          if (!raw.isValid() || rect.width() <= 0) continue;
          const qreal weight = qMax(1./dpr, raw.lineThickness());
          const qreal y = box.top()+line.y()+line.ascent()+qMax(weight,raw.underlinePosition());
          frame.links.append({QLineF(rect.left(),y,rect.right(),y), weight, color});
        }
        from = to;
      }
    }
  }
  void collectBodyRows(Frame::Data &frame) {
    const QRectF clip = frame.viewport.translated(frame.offset);
    const auto *doc = document();
    for (auto b = doc->findBlockByNumber(frame.blocks.first);
         b.isValid() && b.blockNumber() < frame.blocks.end; b = b.next()) {
      const int n = b.blockNumber();
      if (!b.isVisible())
        continue;
      const auto rect = doc->documentLayout()->blockBoundingRect(b);
      if (!Band{rect.top(), rect.bottom()}.intersects({clip.top(), clip.bottom()}))
        continue;
      frame.rows.append({n, rect});
      collectLinks(frame, b, rect);
      if (!readLayout() && !b.textList() && !QTextCursor(b).currentTable())
        measured.insert(n, rect.height());
    }
  }
  void collectSourceRows(Frame::Data &frame) const {
    const auto *doc = source->document();
    const auto *layout = doc->documentLayout();
    auto b = doc->findBlockByNumber(frame.blocks.first);
    // A native cursorRect walks from the top block for every request.
    // Anchor once, then use Qt's laid-out block heights in that same order.
    // The scrollbar counts lines, not pixels, and can start inside a wrap.
    bool walk = source->viewport()->isVisible() && !source->overwriteMode() &&
                b.isValid() && b.isVisible() && b == doc->findBlockByLineNumber(frame.offset.y());
    const int width = source->cursorWidth();
    QPoint origin;
    qreal y = 0;
    for (; b.isValid() && b.blockNumber() < frame.blocks.end; b = b.next()) {
      if (!b.isVisible()) continue;
      const int n = b.blockNumber();
      if (walk) {
        const auto box = layout->blockBoundingRect(b);
        const auto *text = b.layout();
        if (text->lineCount() && text->preeditAreaPosition() < 0) {
          const auto line = text->lineAt(0);
          // Qt rounds the complete caret rectangle before translating it
          // to viewport coordinates. Rounding each height would drift.
          const auto rect = QRectF(box.x()+line.cursorToX(0), y+box.y()+line.y(),
                                   width, line.height()).toRect();
          if (frame.rows.isEmpty())
            origin = source->cursorRect(QTextCursor(b)).topLeft() - rect.topLeft();
          frame.rows.append({n, rect.translated(origin + frame.offset)});
          y += box.height();
          continue;
        }
        // An IME may offset the caret within its preedit string.
        walk = false;
      }
      frame.rows.append({n, source->cursorRect(QTextCursor(b)).translated(frame.offset)});
    }
  }
public:
  // Build privately. Never publish a partial frame or overwrite a newer
  // one if a Qt callback changed the viewport during measurement.
  Frame prepare() {
    revoke();
    const auto ticket = serial;
    synchronize();
    Frame::Data next;
    next.selection = selection().endpoints();
    if (auto *layout = readLayout()) next.geometry = layout->frameGeneration();
    next.offset = offset();
    next.viewport = area().viewport()->rect();
    next.blocks = visibleBlocks();
    if (source)
      collectSourceRows(next);
    else
      collectBodyRows(next);
    const Frame frame(std::make_shared<const Frame::Data>(std::move(next)));
    if (ticket == serial && matches(frame)) {
      for (const auto &key : pixels.keys())
        if (!frame.row(key.first))
          pixels.remove(key);
      resident.emplace(frame);
    }
    return frame;
  }
  template<class Body, class Overlays>
  void present(const Frame &frame, Body paintBody, Overlays paintOverlays) const {
    if (!current(frame)) {
      if (body || source) area().viewport()->update();
      return;
    }
    if (body)
      DocumentImages::paintWith(document(), pixels, paintBody);
    else
      paintBody();
    if (current(frame))
      paintOverlays();
    else if (body || source)
      area().viewport()->update();
  }
};
static_assert(!std::is_default_constructible_v<Viewpoint::Frame> &&
              std::is_copy_constructible_v<Viewpoint::Frame> &&
              !std::is_copy_assignable_v<Viewpoint::Frame> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().rows[0].number)), int> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().blocks.end)), int> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().links[0].ink)), QColor> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().offset)), QPoint>,
              "Only Viewpoint can publish a frame and its immutable geometry");
using viewpoint = Viewpoint;
} // namespace Rendering
