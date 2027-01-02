#pragma once
#include "editor/monometrics.h"
#include "document/renderpolicy.h"
#include "editor/justify.h"
#include "editor/textdecoration.h"
#include "editor/layouttrace.h"
#include "editor/viewportpartition.h"
#include "storage/imagefiles.h"
#include <QAbstractTextDocumentLayout>
#include <QPainter>
#include <QTextList>
#include <cmath>
#include <memory>
#include <numeric>
#include <functional>

namespace Rendering {
// Qt subtracts each font's leading from fixed-height baselines. The same
// grid must be applied to native paragraphs and isolated view fragments.
inline void alignGrid(const QTextBlock &block) {
  const int step = LayoutMeta::bodyStep(block);
  if (step <= 0)
    return;
  const auto percent = block.blockFormat().doubleProperty(LayoutMeta::BodyLeading);
  Q_ASSERT(Markdown::validLineHeight(percent));
  const auto grid = Ruby::rows(block.blockFormat());
  const int natural = percent > 100 ? qFloor(step * 100.0 / percent) : step;
  const int ascent = block.blockFormat().intProperty(LayoutMeta::CodeAscent);
  const int baseline = ascent > 0 ? ascent : qRound(natural * 0.8);
  const auto *layout = block.layout();
  for (int i = 0; i < layout->lineCount(); ++i) {
    auto line = layout->lineAt(i);
    const int y = grid.size() == layout->lineCount() ? grid.at(i).baseline : i * step + baseline;
    line.setPosition({line.x(), y - line.ascent()});
    Q_ASSERT(std::isfinite(line.x()) && std::isfinite(line.y()) && std::isfinite(line.ascent()));
  }
}

// Hit geometry only. The document layout paints all list styles in
// its own coordinate system. No marker carries a paint translation.
struct ListGutter {
  QRect native;
  static constexpr int shift = 0;
  QRect aligned() const { return native; }

  static ListGutter measure(const QTextBlock &block, QPointF origin) {
    auto *list = block.textList();
    if (!list || !block.layout()->lineCount()) return {};
    const auto line = block.layout()->lineAt(0);
    const auto text = line.naturalTextRect();
    const auto top = origin.toPoint() + text.topLeft().toPoint();
    const QFontMetrics font(block.charFormat().font(), block.document()->documentLayout()->paintDevice());
    const int dy = qRound(line.ascent()) - font.ascent();
    const bool rtl = block.textDirection() == Qt::RightToLeft;
    const int gap = font.horizontalAdvance(u' ');
    const bool task = block.blockFormat().marker() != QTextBlockFormat::MarkerType::NoMarker;
    const bool label = !task && list->format().style() <= QTextListFormat::ListDecimal;
    const int width = label ? font.horizontalAdvance(list->itemText(block)) : font.lineSpacing() / 3;
    const int x = rtl ? qRound(top.x()+text.width())+gap : top.x()-gap-width;
    QRect area(x, top.y(), width, font.height());
    if (task) area.adjust(-2 * (font.lineSpacing()/6), 0, 0, 0);
    area.adjust(-1, -1, 1, 1);
    // The first line and the marker font have independent ascents.
    // This is the native baseline displacement, already applied to ink.
    return {area.translated(0,dy)};
  }
};

// Geometry is a snapshot of the published table, including its fitted margins.
// Never combine source margins with projected rows when resolving a drag.
struct TableGeometry {
  // The two collapsed outer borders occupy space outside the tracks.
  // The page column is shared by native layout, projected leaves, hit
  // testing and the empty paragraph supplied by the closing frame.
  static constexpr int rim = 4;
  static constexpr int trackBudget(int viewport, int side, int count) {
    return qMax(count, viewport - side - side - rim);
  }
  // Partition one integer budget. In particular a newly created table
  // must not start life with each percentage relative to the canvas
  // (which includes both page margins and possible horizontal overflow).
  static void distribute(QList<int> &weights,qint64 total,int target,int minimum) {
    const int cols=weights.size();
    target=qMax(minimum*cols,target);
    for (int i=0; i<cols; ++i) {
      const int weight=weights[i];
      const int share=qRound(double(target)*weight/total);
      weights[i]=qBound(minimum,share,target-minimum*(cols-i-1));
      total-=weight;
      target-=weights[i];
    }
  }
  static int tailHeight(const QTextDocument *doc) {
    return QFontMetrics(doc->defaultFont()).height()+3;
  }
  QRectF gridRect() const {
    if (frame.isEmpty()) return {};
    const qreal left=firstCell.hasProperty(QTextFormat::TableCellLeftPadding)
        ? firstCell.leftPadding() : format.cellPadding();
    const qreal top=firstCell.hasProperty(QTextFormat::TableCellTopPadding)
        ? firstCell.topPadding() : format.cellPadding();
    return {frame.x()-left-1.5,frame.y()-top-1.5,
            qreal(std::accumulate(columns.cbegin(),columns.cend(),0)),
            frame.height()-rim-format.topMargin()-format.bottomMargin()};
  }
  static qreal cellWidth(const QTextTableCell &cell, const QList<int> &widths, qreal padding, qreal fallback) {
    int width = 0;
    for (int i = 0; i < cell.columnSpan(); ++i)
      width += widths.value(cell.column() + i);
    return width > 0 ? qMax(1., width - 2 * padding - 2) : fallback;
  }
  static qreal cellWidth(QTextTable *table, int position, qreal fallback) {
    return cellWidth(table->cellAt(position), Markdown::widths(table), table->format().cellPadding(), fallback);
  }

  QRectF frame;
  QList<int> columns;
  QTextTableFormat format;
  QTextTableCellFormat firstCell;
  void read(QTextTable *table) {
    columns = Markdown::widths(table);
    format = table->format();
    firstCell = table->cellAt(0, 0).format().toTableCellFormat();
  }
};

// A fragment has synthetic empty edges at each cut. Its owner is the only
// authority for isolation. Cache the decision, never a writable table.
struct TablePlacement {
  int owner;
  bool standalone;
  static bool read(const QTextTable *table) {
    const auto *doc=table->document();
    const auto before=doc->findBlock(table->firstPosition()-1);
    const auto after=doc->findBlock(table->lastPosition()+1);
    return RenderPolicy::standaloneTable(table->property("guidanceParagraphBefore").toBool(),
                                         Markdown::bodyLine(before),before.text().trimmed().isEmpty(),
                                         Markdown::bodyLine(after),after.text().trimmed().isEmpty());
  }
  static TablePlacement project(const QTextTable *table,QTextTable *slice) {
    const bool value=read(table);
    slice->setProperty("guidanceStandaloneFrame",value);
    return {table->objectIndex(),value};
  }
  static bool resolve(const QTextTable *table) {
    const auto value=table->property("guidanceStandaloneFrame");
    return value.isValid() ? value.toBool() : read(table);
  }
  bool current(const QTextDocument *source) const {
    const auto *table=qobject_cast<const QTextTable *>(source->object(owner));
    return RenderPolicy::reuseTable(table!=nullptr,standalone,table && read(table));
  }
};

// Applied exclusively to a private, unlaid-out leaf. Zoom and gutters are
// view state. The logical document keeps its original fonts and revision.
struct FlowStyle {
  double factor = 0;
  int side = 0;
  int top = 0;
  int bottom = 0;
  qreal deviceRatio = 1;
  int logicalDpi = 0;
  bool resolveSizes = false;
  std::function<void(QTextDocument &, BlockRange, bool, bool)> prepare;
  std::function<void(QTextDocument &)> alignTabs;
  std::function<void(const QTextBlock &)> align;
  std::function<void(QTextDocument &)> alignFormulas;
  std::function<void(BlockRange)> retainRows;
  using Replay = std::function<bool()>;
  std::function<Replay(BlockRange)> recall;
  int scrollLine = 0;
  double basePoints = 0;
  std::function<quint64()> columnEpoch;
  bool fitImages = true, fitTables = true, fullHeightInline = false;
  bool centerObjects = true, pureMarkdown = false;
};

// Qt can change font and paint-device metrics without a text revision.
// Native frames and projected leaves must agree on when to remeasure.
struct LayoutMetrics {
  QFont font;
  const QPaintDevice *device = nullptr;
  int dpi = 0;
  qreal ratio = 1;
  static LayoutMetrics of(const QTextDocument *doc) {
    if (!doc) return {};
    const auto *device = doc->documentLayout()->paintDevice();
    return {doc->defaultFont(), device, device ? device->logicalDpiY() : 0,
            device ? device->devicePixelRatioF() : 1};
  }
  bool operator==(const LayoutMetrics &other) const {
    return font == other.font && device == other.device && dpi == other.dpi && ratio == other.ratio;
  }
};

// A projected leaf has no editing, history, serialization or source API.
// Qt shapes only this complete structural unit. The final empty block, when
// needed, contributes the following margin, never the following text.
class FlowLeaf final {
  FlowStyle::Replay replay;
  int shapedRevision = -1;
  struct DisplayKey {
    double factor, points;
    int side, top, bottom;
    qreal dpr;
    int dpi;
    bool resolve;
    static DisplayKey of(const FlowStyle &s) {
      return {s.factor, s.basePoints, s.side, s.top, s.bottom, s.deviceRatio, s.logicalDpi, s.resolveSizes};
    }
    bool operator==(const DisplayKey &other) const {
      return factor == other.factor && points == other.points && side == other.side &&
             top == other.top && bottom == other.bottom && dpr == other.dpr &&
             dpi == other.dpi && resolve == other.resolve;
    }
  } settings{};
  QTextDocument paint;
  quint64 buildId = 0, columnsAtBuild = 0;
  BlockRange range{};
  int start = 0, limit = 0, prefix = 0;
  bool cutTop = false, cutBottom = false;
  qreal origin = 0, advance = 0;
  bool composing = false, readings = false, hasFormula = false, objects = false;
  bool frames = false, canRewrap = false, tabs = false, hasCode = false;
  QVector<TablePlacement> placements;
  bool matchesTables(const QTextDocument *source) const {
    for (const auto &placement : placements)
      if (!placement.current(source)) return false;
    return true;
  }
  QTextBlock localBlock(int n) const {
    return paint.findBlockByNumber(n-range.first+prefix);
  }
  // Project one grid, never an arbitrary run of surrounding paragraphs.
  // Qt pastes an extra empty paragraph for a leading list and cannot
  // preserve the block mapping of a selection crossing two partial grids.
  // Outside a grid, the ordinary paragraph builder owns every separator,
  // list identity and ordinal. A table contributes both of its delimiters.
  bool appendGrid(QTextCursor &out, const QTextTable *table, const QTextBlock &firstBlock,
                  const QTextBlock &last, BlockRange &sample, int &past) {
    const int first = table->cellAt(firstBlock.position()).row();
    const int stop = rowBlock(table, table->rows());
    const int end = range.end >= stop ? table->rows() : table->cellAt(last.next().position()).row();
    if (first < 0 || end <= first || firstBlock.blockNumber() != rowBlock(table, first)) return false;
    past = rowBlock(table, end);
    if (past != qMin(stop, range.end)) return false;
    // A neighbouring row group gives each side the same interior border,
    // padding and baseline. This overlap is never published or edited.
    const int from = tableBoundary(table, qMax(0, first-1), -1);
    const int to = tableBoundary(table, qMin(table->rows(), end+1), 1);
    if (firstBlock.blockNumber() == range.first) {
      cutTop = true;
      sample.first = rowBlock(table, from)-1;
      prefix = range.first-sample.first;
    }
    if (past == range.end) {
      cutBottom = true;
      sample.end = rowBlock(table, to)+1;
    }
    auto slice = table->cellAt(from, 0).firstCursorPosition();
    const auto bottom = table->cellAt(to-1, table->columns()-1).lastCursorPosition();
    if (from == 0 && to == table->rows()) {
      // Include the frame markers even for one cell or a fully merged grid.
      slice.setPosition(table->firstPosition()-1);
      slice.setPosition(table->lastPosition()+1, QTextCursor::KeepAnchor);
    } else {
      slice.setPosition(bottom.position(), QTextCursor::KeepAnchor);
    }
    const int before = out.blockNumber();
    out.insertFragment(QTextDocumentFragment(slice));
    const auto firstCell = paint.findBlockByNumber(before+1);
    if (!firstCell.isValid()) return false;
    auto *grid = QTextCursor(firstCell).currentTable();
    if (!grid || grid->rows() != to-from || grid->columns() != table->columns()) return false;
    grid->setFormat(table->format());
    placements.append(TablePlacement::project(table,grid));
    out.setPosition(grid->lastPosition()+1);
    return out.blockNumber() == before+1+rowBlock(table,to)-rowBlock(table,from);
  }
  // Only the viewport index may authorize the next structural band.
  friend class ViewportFlow;
  bool build(const QTextDocument *doc, BlockRange blocks, qreal width, const FlowStyle &style = {}) {
    if (!doc || width <= 0 || blocks.first >= blocks.end)
      return false;
    range = blocks;
    auto b = doc->findBlockByNumber(blocks.first);
    if (!b.isValid())
      return false;
    start = b.position();
    paint.setUndoRedoEnabled(false);
    paint.setLayoutEnabled(false);
    paint.setDefaultFont(doc->defaultFont());
    paint.setDefaultTextOption(doc->defaultTextOption());
    paint.setIndentWidth(doc->indentWidth());
    paint.setDocumentMargin(doc->documentMargin());
    paint.setTextWidth(width);
    paint.documentLayout()->setPaintDevice(doc->documentLayout()->paintDevice());
    paint.rootFrame()->setFrameFormat(doc->rootFrame()->frameFormat());
    QTextCursor out(&paint);
    QHash<const QTextList *, QTextList *> groups;
    const auto last = doc->findBlockByNumber(blocks.end-1);
    // A table is copied atomically with its frame markers. Otherwise
    // resolve each format once, as the projected text is constructed.
    bool scaleOnCopy = style.basePoints > 0;
    if (scaleOnCopy) {
      for (auto at = b; at.isValid() && at.blockNumber() < blocks.end; at = at.next()) {
        if (doc->frameAt(at.position()) != doc->rootFrame()) {
          scaleOnCopy = false;
          break;
        }
      }
    }
    BlockRange sample = blocks;
    int gridEnd = -1;
    for (int n = blocks.first; n < blocks.end; ++n, b = b.next()) {
      if (!b.isValid() || !b.isVisible()) return false;
      if (!scaleOnCopy && n >= gridEnd) {
        const auto *frame = doc->frameAt(b.position());
        if (frame != doc->rootFrame()) {
          const auto *table = qobject_cast<const QTextTable *>(frame);
          if (!table || !appendGrid(out, table, b, last, sample, gridEnd)) return false;
          frames = true;
          if (cutTop && n == blocks.first) start -= localBlock(n).position();
        }
      }
      const bool inGrid = n < gridEnd;
      if (inGrid && (localBlock(n).position() != b.position()-start || localBlock(n).text() != b.text()))
        return false;
      // A new empty fence has block metadata but no text fragments.
      // It needs the same Viewpoint projection (column, gutter, shading,
      // hit testing and caret) before the first character is entered.
      // It must also stay out of the single-prose-line rewrap shortcut.
      hasCode |= Markdown::verbatim(b);
      const auto text = b.text();
      tabs |= text.contains(u'\t');
      const bool special = inGrid || text.contains(QChar::ObjectReplacementCharacter);
      if (special) {
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto cf = it.fragment().charFormat();
          hasCode |= cf.fontFixedPitch();
          readings |= cf.hasProperty(Ruby::Reading);
          if (!cf.isImageFormat())
            continue;
          const QUrl url(cf.toImageFormat().name());
          if (!objects) {
            paint.setBaseUrl(doc->baseUrl());
            new DocumentImages(paint.documentLayout());
            objects = true;
          }
          if (FormulaMeta::isFormula(cf)) {
            hasFormula = true;
            // The vector overlay owns the ink. A newly inserted equation
            // can reach the leaf before the source document has a resource.
            QImage clear(1, 1, QImage::Format_ARGB32_Premultiplied);
            clear.fill(Qt::transparent);
            paint.addResource(QTextDocument::ImageResource, url, clear);
          } else if (Render::Images::localFile(doc->baseUrl(), url).isEmpty()) {
            // Embedded/remote resources need their document owner. A local
            // file needs only its URL and the scalar size until painting.
            const auto resource = doc->resource(QTextDocument::ImageResource, url);
            if (resource.isValid())
              paint.addResource(QTextDocument::ImageResource, url, resource);
          }
        }
      }
      readings |= b.blockFormat().hasProperty(Ruby::Rows);
      if (inGrid) continue;
      auto format = b.blockFormat();
      format.setObjectIndex(-1);
      const auto inherited = style.basePoints * guidanceHeadingScale(format.headingLevel());
      auto initial = b.charFormat();
      if (scaleOnCopy)
        initial = Render::scaledFormat(initial, inherited, style.factor, Render::Run::ParagraphMarker);
      if (n == blocks.first || n == gridEnd) {
        out.setBlockFormat(format);
        out.setBlockCharFormat(initial);
      } else {
        out.insertBlock(format, initial);
      }
      if (auto *list = b.textList()) {
        auto *&local = groups[list];
        if (!local) {
          auto marker = list->format();
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
          if (marker.style() <= QTextListFormat::ListDecimal) {
            const int index = ListMarkers::rank(list, b);
            if (index < 0) return false;
            const qint64 ordinal = qint64(marker.start()) + index;
            if (ordinal > std::numeric_limits<int>::max()) return false;
            marker.setStart(int(ordinal));
          }
#endif
          local = out.createList(marker);
        } else {
          local->add(out.block());
        }
      }
      // Build the row in one edit block. Finishing a cursor insertion
      // after each font change asks Qt to shape every partial prefix.
      out.beginEditBlock();
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        const auto cf = frag.charFormat();
        hasCode |= cf.fontFixedPitch();
        readings |= cf.hasProperty(Ruby::Reading);
        out.insertText(frag.text(), scaleOnCopy
            ? Render::scaledFormat(cf, inherited, style.factor, Render::Run::Text) : cf);
      }
      out.endEditBlock();
    }
    if (paint.blockCount() != sample.end-sample.first) return false;
    Q_ASSERT(blocks.first == sample.first + prefix && blocks.end <= sample.end);
    limit = localBlock(blocks.end-1).position()+last.length()-1;
    if (b.isValid() && !cutBottom) {
      QTextBlockFormat boundary;
      boundary.setTopMargin(b.blockFormat().topMargin());
      out.insertBlock(boundary);
    }
    if (readings) {
      paint.setProperty("guidanceReadingDraft", doc->property("guidanceReadingDraft"));
      // Explicit pt/px readings resolve against the displayed scale even
      // when no other style needs to be rescaled during projection.
      paint.setProperty("guidanceZoomFactor", style.factor > 0 ? style.factor : ZoomMeta::factor(doc));
    }
    if (style.basePoints > 0 && !scaleOnCopy) {
      const auto scaled = Render::scaleFormats(paint, style.basePoints, style.factor);
      Markdown::applyFormats(QTextCursor(&paint), scaled.runs, scaled.markers);
    }
    if (style.prepare)
      style.prepare(paint, sample, hasCode, tabs);
    // Composition belongs to the live Qt layout. Copy it only to the
    // corresponding paint layout, never into a document fragment or history.
    auto live = doc->findBlockByNumber(blocks.first);
    const int count = range.end - range.first + prefix;
    for (auto row = localBlock(range.first); row.isValid() && row.blockNumber() < count;
         row = row.next(), live = live.next()) {
      Q_ASSERT_X(live.isValid() && row.position()+start == live.position() && row.text() == live.text(),
                 "Viewpoint", "A projected row must preserve the logical UTF-16 range and spelling");
      if (readings)
        Ruby::space(row);
      row.layout()->setCacheEnabled(true);
      auto *input = live.layout();
      if (input->preeditAreaText().isEmpty())
        continue;
      composing = true;
      auto *projected = row.layout();
      projected->setPreeditArea(input->preeditAreaPosition(), input->preeditAreaText());
      // This leaf already carries its own scaled character formats.
      // A previous native measurement may refer to a different IME length.
      auto marks=input->formats();
      marks.removeIf([](const auto &r){return r.format.boolProperty(MonoMetrics::ProjectedSize);});
      projected->setFormats(marks);
      Justify::clear(row);
      if (readings)
        Ruby::space(row);
    }
    canRewrap = !frames && !tabs && !composing && !readings && !hasCode && !objects && !hasFormula &&
                range.end == range.first+1 && !localBlock(range.first).textList() &&
                !localBlock(range.first).text().contains(QChar::ObjectReplacementCharacter) && paint.textWidth() == width;
    // Only pure, bounded code leaves can carry a reusable shaped run.
    // Partial fences, embedded objects and composing rows use normal layout.
    if (hasCode && style.recall && !frames && !composing && !readings && !objects && !hasFormula &&
        range.end - range.first <= 64 && limit < 4096 && Markdown::code(paint.begin())) {
      replay = style.recall(range);
      if (replay) {
        settings = DisplayKey::of(style);
        shapedRevision = doc->revision();
      }
    }
    paint.setLayoutEnabled(true);
    if (hasFormula && style.alignFormulas)
      style.alignFormulas(paint);
    return arrange(style, b.isValid());
  }
  bool rewrap(qreal width, const FlowStyle &style) {
    // Tracking and punctuation adjustments belong to the previous
    // line breaks. Clear them before Qt measures the new width.
    auto block = localBlock(range.first);
    Justify::clear(block);
    paint.setTextWidth(width);
    return arrange(style, block.next().isValid());
  }
  bool arrange(const FlowStyle &style, bool following) {
    const int count = range.end - range.first + prefix;
    auto *layout = paint.documentLayout();
    bool dirty = false;
    for (auto projected = paint.begin(); projected.isValid() && projected.blockNumber() < count;
         projected = projected.next()) {
      layout->blockBoundingRect(projected);
      Justify::keepPunctuation(&paint, projected);
      dirty |= Justify::distribute(projected);
      dirty |= TextDecoration::prepare(projected);
    }
    if (dirty)
      paint.markContentsDirty(0, limit + 1);
    if (readings || objects)
      Ruby::arrange(&paint, localBlock(range.first), paint.findBlockByNumber(count));
    layout->documentSize();
    for (auto projected = paint.begin(); projected.isValid() && projected.blockNumber() < count;
         projected = projected.next()) {
      Justify::finish(projected);
      if (style.align) style.align(projected);
      else alignGrid(projected);
    }
    if (tabs && style.alignTabs) style.alignTabs(paint);
    origin = layout->blockBoundingRect(localBlock(range.first)).top();
    advance = (cutBottom ? layout->blockBoundingRect(localBlock(range.end)).top()
                         : following ? layout->blockBoundingRect(paint.lastBlock()).top()
                                       : layout->documentSize().height()) - origin;
    return advance > 0 && std::isfinite(advance);
  }
public:
  quint64 generation() const { return buildId; }
  QFont displayFont() const { return paint.defaultFont(); }
  QTextCharFormat formatAt(int pos) const {
    if (pos < start || pos > start+limit) return {};
    // resizeInlineObject can call this while Qt is shaping the host
    // line. Constructing/moving a cursor here requests its x coordinate
    // and recursively shapes all neighbouring objects in the projection.
    const int local = pos - start;
    const auto block = paint.findBlock(local);
    if (!block.isValid()) return {};
    if (block.length() == 1) return block.charFormat();
    const int unit = qMin(local, block.position() + block.length() - 2);
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      if (fragment.contains(unit)) return fragment.charFormat();
    }
    return {};
  }
  qreal height() const { return advance; }
  qreal width() const { return paint.documentLayout()->documentSize().width(); }
  qreal firstTop() const { return origin; }
  BlockRange blocks() const { return range; }
  int position() const { return start + localBlock(range.first).position(); }
  void rebase(int first, int position) {
    range = {first, first + (range.end-range.first)};
    start = position - localBlock(first).position();
  }
  QRectF tableBounds(int first, TableGeometry *grid = nullptr) const {
    auto *table = frames ? QTextCursor(localBlock(first)).currentTable() : nullptr;
    if (!table) return {};
    if (grid) grid->read(table);
    return paint.documentLayout()->frameBoundingRect(table).translated(0,-origin);
  }
  QFont readingFont(int position) const { return Ruby::readingFont(formatAt(position), &paint); }
  QList<Ruby::Row> readingRows(int n) const {
    return (readings || objects) && range.contains(n) ? Ruby::rows(localBlock(n).blockFormat()) : QList<Ruby::Row>{};
  }
  QRectF readingBounds(const QTextCursor &c, QPointF point) const {
    if (!readings || c.selectionStart() < position() || c.selectionEnd() > start+limit)
      return {};
    QTextCursor local(paint.begin());
    local.setPosition(c.selectionStart()-start);
    local.setPosition(c.selectionEnd()-start, QTextCursor::KeepAnchor);
    return Ruby::bounds(local, point+QPointF(0,origin)).translated(0,-origin);
  }
  QPair<int,int> readingAt(QPointF point) const {
    if (!readings) return {};
    const auto hit = Ruby::hitTest(QTextCursor(paint.begin()).document(), point+QPointF(0,origin));
    if (!hit.hasSelection() || !range.contains(hit.blockNumber()+range.first-prefix))
      return {};
    return {start+hit.selectionStart(), start+hit.selectionEnd()};
  }
  void drawReadings(QPainter &painter, QPointF at, const QRectF &clip) {
    if (!readings) return;
    const auto delta = at-QPointF(0,origin);
    painter.save();
    painter.translate(delta);
    Ruby::draw(painter, &paint, clip.translated(-delta), prefix, prefix+range.end-range.first);
    painter.restore();
  }
  QRectF bounds(int n) const {
    if (!range.contains(n))
      return {};
    return paint.documentLayout()->blockBoundingRect(localBlock(n))
        .translated(0, -origin);
  }
  QTextBlockFormat blockFormat(int n) const {
    return range.contains(n) ? localBlock(n).blockFormat() : QTextBlockFormat();
  }
  ListGutter listGutter(int n, QPointF origin) const {
    return ListGutter::measure(localBlock(n), origin);
  }
  int step(int n) const {
    return LayoutMeta::bodyStep(localBlock(n));
  }
  QList<QTextLayout::FormatRange> displayFormats(const QTextBlock &live, bool scaled) const {
    const auto block = localBlock(live.blockNumber());
    if (!scaled && !hasCode && !hasFormula)
      return block.layout()->formats();
    QList<QTextLayout::FormatRange> ranges;
    const int preedit=block.layout()->preeditAreaPosition();
    const int composing=block.layout()->preeditAreaText().size();
    auto original = scaled ? QTextBlock::iterator() : live.begin();
    auto appendSize = [&](int pos, int length, const QTextCharFormat &cf) {
      // resizeInlineObject already reads the projected object directly.
      // Duplicating an image format here permanently interns each zoomed
      // copy (including the TeX source and URL) in the editing document.
      if (cf.isImageFormat()) {
        // Qt takes the alignment from the host run even when the size
        // came from resizeInlineObject. Publish this attribute alone so
        // the caret and the painted line agree on the object's ascent.
        if (cf.verticalAlignment() != QTextCharFormat::AlignNormal) {
          QTextCharFormat anchor;
          anchor.setVerticalAlignment(cf.verticalAlignment());
          MonoMetrics::outsidePreedit(pos,length,preedit,composing,[&](int at,int count) {
            ranges.append({at,count,anchor});
          });
        }
        return;
      }
      // Fitting wide or styled glyphs to the monospace grid changes the
      // projected font even at 100%. Only publish actual differences.
      // Adjacent fragments can merge or split when the grid is applied.
      if (!scaled) {
        if (!cf.fontFixedPitch()) return;
        bool changed = false;
        while (!original.atEnd()) {
          const auto f = original.fragment();
          const int start = f.position()-live.position(), end = start+f.length();
          if (end > pos && f.charFormat().font() != cf.font()) changed = true;
          if (end >= pos+length) break;
          ++original;
        }
        if (!changed) return;
      }
      QTextCharFormat size;
      if (cf.fontFixedPitch()) {
        size.setFontLetterSpacingType(cf.fontLetterSpacingType());
        size.setFontLetterSpacing(cf.fontLetterSpacing());
        size.setFontStretch(cf.fontStretch());
        size.setFontFamilies(cf.fontFamilies().toStringList());
      }
      size.setFontPointSize(cf.fontPointSize() > 0 ? cf.fontPointSize() : paint.defaultFont().pointSizeF());
      size.setProperty(MonoMetrics::ProjectedSize,true);
      MonoMetrics::outsidePreedit(pos,length,preedit,composing,[&](int at,int count) {
        ranges.append({at,count,size});
      });
    };
    if (block.begin().atEnd())
      appendSize(0, 1, block.charFormat());
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto f = it.fragment();
      appendSize(f.position()-block.position(), f.length(), f.charFormat());
    }
    ranges.append(block.layout()->formats());
    return ranges;
  }
  const QTextLayout *lines(int n) const {
    return range.contains(n) ? localBlock(n).layout() : nullptr;
  }
  int hit(QPointF point, Qt::HitTestAccuracy accuracy) const {
    int p = paint.documentLayout()->hitTest(point + QPointF(0, origin), accuracy);
    if (p < 0 || (!cutBottom && p > limit && accuracy == Qt::ExactHit))
      return -1;
    // The blank boundary in a non-final leaf stands for the beginning
    // of the next logical block, not the previous block's final glyph.
    return start + p;
  }
private:
  QRectF cutBand(QRectF box, qreal first, qreal last) const {
    if (cutTop) box.setTop(qMax(box.top(),first));
    if (cutBottom) box.setBottom(qMin(box.bottom(),last));
    return box;
  }
  QRectF paintBand(const QTransform &device, const QRectF &clip, qreal first, qreal last) const {
    if (device.type()>QTransform::TxScale || !device.isInvertible() || device.m22()<=0)
      return cutBand(clip,first,last);
    // Round dirty edges outwards, but quantize each shared table edge
    // once in device space. An empty intersection must not be normalized
    // into a positive rectangle by the inverse transform.
    auto pixels=QRectF(device.mapRect(clip).toAlignedRect());
    if (cutTop || cutBottom) {
      const auto edge=[&device](qreal y) { return std::round(device.map(QPointF(0,y)).y()); };
      pixels=cutBand(pixels,edge(first),edge(last));
      if (pixels.isEmpty()) return {};
    }
    return device.inverted().mapRect(pixels);
  }
public:
  void draw(QPainter *p, const QPalette &palette, QPointF at, qreal past, const QRectF &clip,
            const QList<QAbstractTextDocumentLayout::Selection> &ranges, int cursor,
            Render::Images *images) const {
    QAbstractTextDocumentLayout::PaintContext context;
    const auto offset = at - QPointF(0, origin);
    context.palette = palette;
    if (cursor >= position() && cursor <= start+limit)
      context.cursorPosition = cursor-start;
    else if (cursor < -1 && composing)
      context.cursorPosition = cursor;
    for (const auto &range : ranges) {
      const int a = range.cursor.selectionStart() - start;
      const int b = range.cursor.selectionEnd() - start;
      if (b < 0 || a > limit)
        continue;
      QTextCursor c(paint.begin());
      c.setPosition(qMax(0, a));
      c.setPosition(qMin(paint.characterCount()-1, b), QTextCursor::KeepAnchor);
      context.selections.append({c, range.format});
    }
    if (clip.isEmpty()) return;
    const auto band=paintBand(p->deviceTransform(),clip,at.y(),past);
    if (band.isEmpty()) return;
    context.clip = band.translated(-offset);
    p->save();
    p->setClipRect(band, Qt::IntersectClip);
    p->translate(offset);
    DocumentImages::paintWith(&paint, images, [&] { paint.documentLayout()->draw(p, context); },
                              range.first-prefix);
    p->restore();
  }
};

// Scalar heights live in the tree. Only the intersecting leaves retain
// native glyphs and line objects. A generation change drops both together.
class ViewportFlow final {
  QPointer<const QTextDocument> source;
  int revision = -1;
  qreal width = 0;
  ViewportIndex tree;
  ResidentBlocks<std::shared_ptr<FlowLeaf>> cache;
  // Alternate layouts of currently resident code only. Re-entering a scale
  // reuses shaping, not rasterization. The live painter still selects, clips
  // and draws at the current device phase. Evict on edits and viewport exit.
  struct Leased {
    int index;
    qreal width;
    LayoutMetrics metrics;
    std::shared_ptr<FlowLeaf> leaf;
  };
  QList<Leased> hot;
  bool restoreShape(const Leased &item, int index) const {
    if (item.index != index || item.width != width || !(item.metrics == metrics) ||
        item.leaf->shapedRevision != revision || !style.recall || !item.leaf->replay ||
        !(item.leaf->settings == FlowLeaf::DisplayKey::of(style))) return false;
    const auto span = item.leaf->blocks();
    const auto live = tree.blocks(index);
    if (live.first != span.first || live.end != span.end) return false;
    auto b = source->findBlockByNumber(span.first);
    if (!b.isValid() || b.position() != item.leaf->start) return false;
    for (int i = span.first; i < span.end; ++i, b = b.next())
      if (!b.isValid() || !b.layout()->preeditAreaText().isEmpty()) return false;
    return item.leaf->replay();
  }
  // 【整帧发布】缓存只负责复用。命中、绘制和光标共用已完成的连续映射，
  // 不得逐行回查正在淘汰或替换的缓存，更不能先清空上一帧再拼下一帧。
  struct Frame {
    BlockRange span{};
    QVector<std::shared_ptr<FlowLeaf>> pieces;
    QVector<double> offsets;
    double top = 0;
    const auto &piece(int index) const {
      Q_ASSERT(span.contains(index) && pieces.size() == span.end-span.first);
      return pieces.at(index-span.first);
    }
    double local(int i) const { return offsets.at(i-span.first); }
  };
  Frame visible;
  quint64 publication = 0;
  double local(int i) const { return visible.local(i); }
  int builds = 0;
  quint64 nextId = 0;
  qreal zoom = 0;
  LayoutMetrics metrics;
  FlowStyle style;
  bool restyle = false, tailChanged = false;

  // Every request that can admit a projection owns the cache budget until
  // it returns. On cancellation or a failed jump, the previous published
  // frame is still the only window allowed to retain rows.
  struct FrameRequest final {
    ViewportFlow &flow;
    explicit FrameRequest(ViewportFlow &flow) : flow(flow) {}
    FrameRequest(const FrameRequest &) = delete;
    ~FrameRequest() {
      flow.cache.retain(flow.visible.span);
      flow.hot.removeIf([&](const Leased &item) { return !flow.visible.span.contains(item.index); });
      if (flow.style.retainRows) flow.style.retainRows(flow.blocks());
    }
  };
  const FlowLeaf *ensure(const FrameRequest &request, int i) {
    Q_ASSERT(&request.flow == this);
    if (auto leaf = cache.value(i)) {
      if (!leaf->frames || ((!style.columnEpoch || leaf->columnsAtBuild == style.columnEpoch()) &&
                            leaf->matchesTables(source)))
        return leaf.get();
      cache.mark({i,i+1}, Dirty::Layout);
    }
    const auto ticket = cache.request(i);
    const auto generation = tree.generation();
    for (auto it = hot.begin(); it != hot.end(); ++it) {
      if (!restoreShape(*it, i)) continue;
      auto restored = it->leaf;
      hot.erase(it);
      if (!current() || !tree.correct(i, restored->height(), generation)) return nullptr;
      if (!cache.publish(ticket, restored)) return nullptr;
      return restored.get();
    }
    auto leaf = cache.takeForLayout(i);
    const bool reuse = leaf && leaf->canRewrap && leaf.use_count() == 1 && leaf->paint.textWidth() != width;
    if (!reuse) leaf = std::make_shared<FlowLeaf>();
    const bool ready = reuse ? leaf->rewrap(width, style) : leaf->build(source, tree.blocks(i), width, style);
    if (!ready || !current() || !tree.correct(i, leaf->height(), generation))
      return nullptr;
    leaf->buildId = ++nextId;
    if (leaf->frames && style.columnEpoch) leaf->columnsAtBuild = style.columnEpoch();
    if (!cache.publish(ticket, leaf)) return nullptr;
    ++builds;
    if (auto *trace = LayoutTrace::current) {
      ++trace->leaves;
      if (reuse) ++trace->rewraps;
    }
    return leaf.get();
  }

public:
  // Replace the touched structural leaves plus their joins. An unchanged
  // list family on either side can become part of the edited family.
  bool changed(int position, int added) {
    hot.clear();
    if (!source || !tree.size())
      return false;
    const int first = source->findBlock(position).blockNumber();
    const int last = source->findBlock(qMin(position+added, source->characterCount()-1)).blockNumber();
    const int delta = source->blockCount() - tree.blockCount();
    const int oldLast = last-delta;
    if (first < 0 || oldLast < first || oldLast >= tree.blockCount())
      return false;
    const int a = tree.forBlock(int(RenderKernel::predecessor(first)));
    const int z = tree.forBlock(int(RenderKernel::successor(oldLast,tree.blockCount()-1)));
    if (a < 0 || z < a)
      return false;
    const int start = tree.blocks(a).first;
    const int end = tree.blocks(z).end + delta;
    if (LayoutTrace::current) LayoutTrace::current->splicedRows += end-start;
    const double factor = ZoomMeta::factor(source);
    const double em = qMax(1., source->defaultFont().pointSizeF()*96/72/factor);
    QVector<ViewportIndex::Leaf> fresh;
    for (auto b = source->findBlockByNumber(start); b.isValid() && b.blockNumber() < end; b = b.next()) {
      if (const auto *table = QTextCursor(b).currentTable()) {
        const int row = table->cellAt(b.position()).row();
        const int stop = end >= rowBlock(table, table->rows()) ? table->rows() :
                         table->cellAt(source->findBlockByNumber(end).position()).row();
        if (row < 0 || stop <= row || rowBlock(table, row) != b.blockNumber() ||
            rowBlock(table, stop) > end || tableBoundary(table, stop, 1) != stop)
          return false;
        appendRows(fresh, table, em, factor, row, stop);
        b = source->findBlockByNumber(rowBlock(table, stop)-1);
        continue;
      }
      appendParagraph(fresh, b, em, factor);
    }
    if (fresh.isEmpty() || fresh.last().blocks.end != end || !tree.splice(a, z-a+1, fresh))
      return false;
    revision = source->revision();
    // Keep only untouched residents. Their QTextDocuments use local
    // positions so a shifted suffix needs no shaping, just new origins.
    const int shift = int(fresh.size()) - (z-a+1);
    visible = {};
    decltype(cache) kept;
    cache.mark({a,z+1}, Dirty::Content);
    cache.eachReady([&](int i, const auto &leaf) {
      const int index = i + (i > z ? shift : 0);
      if (i > z) {
        // A reader may still hold the previous immutable row.
        if (leaf.use_count() != 1) return;
        const int n = leaf->blocks().first + delta;
        leaf->rebase(n, source->findBlockByNumber(n).position());
      }
      kept.publish(kept.request(index), leaf);
    });
    cache = std::move(kept);
    return true;
  }
  // Divider drags and preedit updates change neither text nor row
  // boundaries. Retain neighbouring projections even when Qt reports
  // broad damage. Never enumerate offscreen bands.
  bool geometryChanged(int position, int added) {
    hot.clear();
    if (!source || tree.blockCount() != source->blockCount()) return false;
    const int a = tree.forBlock(source->findBlock(position).blockNumber());
    const int end = qMin(position + added, source->characterCount()-1);
    const int z = tree.forBlock(source->findBlock(end).blockNumber());
    if (a < 0 || z < a) return false;
    revision = source->revision();
    visible = {};
    cache.mark({a,z+1}, Dirty::Layout);
    if (a == z) {
      tree.forget(a);
    } else {
      tree.invalidate(qMax(1., width-2*style.side), zoom, style.fitImages);
      cache.eachReady([&](int i, const auto &leaf) {
        tree.correct(i, leaf->height(), tree.generation());
      });
    }
    return true;
  }
  bool refreshRow(int block) {
    hot.clear();
    const int index = tree.forBlock(block);
    if (!current() || !visible.span.contains(index))
      return false;
    cache.mark({index,index+1}, Dirty::Content);
    return ensure(FrameRequest(*this), index) != nullptr;
  }
  quint64 columnEpoch() const { return style.columnEpoch ? style.columnEpoch() : 0; }
  void invalidateMetrics() {
    hot.clear();
    restyle = true;
  }
  bool setStyle(FlowStyle next) {
    restyle |= next.resolveSizes != style.resolveSizes || next.basePoints != style.basePoints ||
               next.factor != style.factor || next.side != style.side || next.top != style.top ||
               next.deviceRatio != style.deviceRatio || next.logicalDpi != style.logicalDpi ||
               next.fitImages != style.fitImages || next.fitTables != style.fitTables ||
               next.fullHeightInline != style.fullHeightInline ||
               next.centerObjects != style.centerObjects || next.pureMarkdown != style.pureMarkdown;
    // Only the final leaf includes the trailing page margin. A height-only
    // resize retains all other wrapped lines and their measured advances.
    tailChanged |= next.bottom != style.bottom;
    style = std::move(next);
    return restyle || tailChanged;
  }
  double factor() const { return zoom; }
  bool scaled() const { return source && (style.resolveSizes || !qFuzzyCompare(zoom, ZoomMeta::factor(source))); }
  qreal margin() const {
    return style.factor ? style.top : source->rootFrame()->frameFormat().topMargin();
  }
  bool bound() const { return !source.isNull(); }
  void bind(const QTextDocument *doc, qreal available) {
    // Only a new document can seed a partition. Edits must go through
    // changed(), never a paint-time scan to recover a missed notification.
    const bool unchanged = doc && doc == source && current() && width == available;
    if (doc && doc == source && !current()) {
      // Qt increments revision for an empty edit block as well. In that
      // case there is no contentsChange span to splice. Retain the tree
      // and invalidate only the resident data and measurement epoch.
      if (doc->blockCount() != tree.blockCount()) return;
      revision = doc->revision();
      restyle = true;
    }
    const auto nextMetrics = LayoutMetrics::of(doc);
    const double factor = style.factor ? style.factor : (doc ? ZoomMeta::factor(doc) : 1.);
    if (tailChanged) {
      tailChanged = false;
      if (tree.size()) {
        cache.mark({tree.size()-1,tree.size()}, Dirty::Content);
        tree.forget(tree.size()-1);
      }
    }
    const bool reusable = !restyle && doc && doc == source && zoom == factor && metrics == nextMetrics;
    if (reusable && current() && width == available)
      return;
    const bool widthOnly = reusable && width != available;
    restyle = false;
    width = available;
    // A live row lease must keep its old geometry. Retain only private
    // prose projections, and rewrap lazily if the new frame needs them.
    if (unchanged && style.recall && metrics == nextMetrics && zoom != factor) {
      cache.eachReady([&](int n, const auto &leaf) {
        if (!leaf->replay || leaf->shapedRevision != revision) return;
        if (hot.size() >= 16) hot.removeLast();
        hot.prepend(Leased{n, available, metrics, leaf});
      });
    } else {
      hot.clear();
    }
    if (doc != source) cache.clear();
    else cache.mark({0,tree.size()}, widthOnly ? Dirty::Layout : Dirty::Content);
    visible = {};
    builds = 0;
    if (!doc) {
      source.clear();
      return;
    }
    metrics = nextMetrics;
    zoom = factor;
    const auto column = qMax(1., width - 2*style.side);
    if (doc != source) {
      source = doc;
      revision = doc->revision();
      if (LayoutTrace::current) ++LayoutTrace::current->partitions;
      tree.reset(partition(doc, ZoomMeta::factor(doc)), column, zoom, style.fitImages);
    } else {
      if (widthOnly) tree.resize(column);
      else tree.invalidate(column, zoom, style.fitImages);
    }
  }
  bool current() const { return source && revision == source->revision(); }
  bool metricsCurrent() const { return metrics == LayoutMetrics::of(source); }
  int measuredCount() const { return builds; }
  int residentCount() const { return int(cache.size()); }
  double estimatedHeight() const { return tree.total(); }
  // The measured final leaf includes the document's original root padding.
  // Replace that padding on the scroll track only. A height-only resize must
  // not alter text geometry or leave the last line above the entire viewport.
  int tailAdjustment(int viewportHeight) const {
    if (style.scrollLine <= 0 || !tree.measured(tree.size()-1)) return 0;
    return qMax(0, viewportHeight - style.scrollLine) - style.bottom;
  }
  int trackLimit(double height, int viewportHeight) const {
    return qMax(0, qRound(height) + tailAdjustment(viewportHeight) - viewportHeight);
  }
  Band estimate(int block) const {
    const int leaf = current() ? tree.forBlock(block) : -1;
    if (leaf < 0) return {};
    return {margin()+tree.prefix(leaf), margin()+tree.prefix(leaf+1)};
  }
  // The position is in the logical document. It pins the same visual line
  // even when a new width moves that character to a different wrap.
  enum class Placement { Preserve, Scroll, Bottom };
  // Resolve a proportional anchor only after shaping its new line. An
  // unchanged absolute anchor preserves the original fractional displacement.
  static constexpr double lineTarget(double top, double before, double after) {
    return before > 0 ? top * after / qMax(1., before) : top;
  }
  static constexpr double placementTop(double within, double y, Placement placement) {
    const auto delta = anchored(0., within, y);
    return placement == Placement::Scroll ? -qRound(delta) : -delta;
  }
  // A repeated alignment is a no-op only if it produces the exact same
  // projected leaf origin. Do not compare a fractional request directly
  // to a line translated by Qt's integer scrollbar.
  bool alreadyPlaced(const QTextCursor &cursor, double y) const {
    if (!publishedFrame() || restyle || tailChanged || !metricsCurrent() ||
        cursor.document() != source || !std::isfinite(y)) return false;
    const int n = cursor.blockNumber(), i = tree.forBlock(n);
    if (!visible.span.contains(i)) return false;
    const auto &leaf = visible.piece(i);
    const auto line = leaf->lines(n)->lineForTextPosition(cursor.positionInBlock());
    if (!line.isValid()) return false;
    const auto within = leaf->bounds(n).top() + line.y();
    return local(i) == placementTop(within, y, Placement::Scroll);
  }
  bool cover(int position, qreal screenY, Band viewport, Placement placement = Placement::Preserve,
             qreal previousHeight = 0) {
    if (!current() || position < 0 || position >= source->characterCount() ||
        !std::isfinite(screenY) || !(viewport.bottom > viewport.top))
      return false;
    const auto block = source->findBlock(position);
    const int n = block.blockNumber(), anchor = tree.forBlock(n);
    if (anchor < 0)
      return false;
    FrameRequest request(*this);
    const auto *pinned = ensure(request, anchor);
    if (!pinned)
      return false;
    const auto line = pinned->lines(n)->lineForTextPosition(position - block.position());
    if (!line.isValid())
      return false;
    const double within = pinned->bounds(n).top() + line.y();
    // Measure the incoming line before aligning it to the bottom.
    // An oversized line can only be placed at the top.
    const auto target = placement == Placement::Bottom
        ? qMax(viewport.top, viewport.bottom - line.height())
        : lineTarget(screenY, previousHeight, line.height());
    // Preserve the result of the original pin followed by a scroll, without
    // publishing a provisional viewport at the unscaled displacement.
    if (target != screenY) placement = Placement::Scroll;
    return fill(request, anchor, placementTop(within, target, placement), viewport);
  }
  // A wheel moves the previously displayed frame, independently of the
  // scrollbar. Its estimated maximum can move as new leaves become exact.
  struct Translation { int leaf; double top; };
  std::optional<Translation> translation(double distance) const {
    if (!publishedFrame() || visible.offsets.isEmpty()) return {};
    const auto it=std::upper_bound(visible.offsets.cbegin(),visible.offsets.cend(),distance);
    const int i=qBound(visible.span.first,visible.span.first+int(it-visible.offsets.cbegin())-1,
                       visible.span.end-1);
    return Translation{i,visible.local(i)-distance};
  }
  bool translate(Translation requested, Band viewport) {
    FrameRequest request(*this);
    if (!fill(request,requested.leaf,requested.top,viewport)) return false;
    if (visible.span.end==tree.size() &&
        visible.offsets.constLast()+tailAdjustment(qRound(viewport.bottom-viewport.top))<viewport.bottom &&
        (visible.span.first || visible.local(0)<margin()))
      return end(viewport);
    return true;
  }
  // Use an estimate only to choose the first leaf. Resolve its local offset
  // against its measured height before publishing any visible coordinates.
  bool seek(double requested, Band viewport) {
    if (!current() || !std::isfinite(requested) || !(viewport.bottom > viewport.top) || !tree.size())
      return false;
    const auto y = qBound(0., requested, std::nextafter(tree.total(), 0.));
    const int anchor = tree.locate(y);
    if (anchor < 0)
      return false;
    const auto previous = tree.prefix(anchor);
    const auto fraction = (y - previous) / (tree.prefix(anchor + 1) - previous);
    FrameRequest request(*this);
    const auto *leaf = ensure(request, anchor);
    if (!leaf)
      return false;
    return fill(request, anchor, requested < 0 ? -requested : -fraction * leaf->height(), viewport);
  }
  bool end(Band viewport) {
    if (!current() || !tree.size())
      return false;
    const int i = tree.size()-1;
    FrameRequest request(*this);
    const auto *leaf = ensure(request, i);
    return leaf && fill(request, i, viewport.bottom - leaf->height() -
                        tailAdjustment(qRound(viewport.bottom - viewport.top)), viewport);
  }
  BlockRange blocks() const {
    const auto span = visible.span;
    if (!current() || span.first == span.end) return {};
    return {visible.piece(span.first)->blocks().first, visible.piece(span.end-1)->blocks().end};
  }
  double scrollOrigin() const { return visible.top; }
  quint64 publishedFrame() const { return current() && !visible.pieces.isEmpty() ? publication : 0; }
private:
  bool fill(const FrameRequest &request, int anchor, double anchorTop, Band viewport) {
    const auto generation = tree.generation();
    const auto span = tree.cover(anchor, anchorTop, viewport, [&](int i, BlockRange) {
      auto *piece = ensure(request, i);
      return piece ? piece->height() : 0.;
    });
    if (!span.contains(anchor) || !current()) return false;
    Frame frame;
    frame.span = span;
    frame.pieces.reserve(span.end-span.first);
    // A known height does not imply a resident projection. Pin every owner
    // before publishing the first coordinate. An expired ticket cannot turn
    // a complete band into a mixture of two document revisions.
    for (int i = span.first; i < span.end; ++i) {
      if (!ensure(request, i)) return false;
      const auto piece = cache.value(i);
      if (!piece || !current() || generation != tree.generation()) return false;
      const auto expected = tree.blocks(i);
      if (piece->blocks().first != expected.first || piece->blocks().end != expected.end) return false;
      Q_ASSERT(frame.pieces.isEmpty() || frame.pieces.last()->blocks().end == expected.first);
      frame.pieces.append(piece);
    }
    if (style.factor && !span.first && tree.prefix(anchor) - anchorTop < -margin())
      return fill(request, 0, margin(), viewport);
    frame.top = tree.prefix(anchor) - anchorTop;
    // Anchor-relative sums use measured heights, never estimates.
    frame.offsets.resize(span.end-span.first+1);
    frame.offsets[anchor-span.first] = anchorTop;
    for (int i = anchor-1; i >= span.first; --i)
      frame.offsets[i-span.first] = frame.local(i+1) - frame.piece(i)->height();
    for (int i = anchor; i < span.end; ++i)
      frame.offsets[i+1-span.first] = frame.local(i) + frame.piece(i)->height();
    Q_ASSERT(frame.pieces.size()+1 == frame.offsets.size());
    visible = std::move(frame);
    ++publication;
    return true;
  }
public:
  struct Row {
    QRectF box;
    const QTextLayout *lines;
    std::shared_ptr<const FlowLeaf> owner;
    bool prose = false;
  };
  // Never measure in response to a passive cursor or overlay query.
  Row row(int number) const {
    if (!current())
      return {};
    const int i = tree.forBlock(number);
    if (!visible.span.contains(i))
      return {};
    const auto leaf = visible.piece(i);
    return {leaf->bounds(number).translated(0, local(i)), leaf->lines(number), leaf, leaf->canRewrap};
  }
  QRectF tableBounds(int first, int last, TableGeometry *grid = nullptr) const {
    if (!current()) return {};
    const int a = tree.forBlock(first), z = tree.forBlock(last);
    if (a < 0 || z < a || z < visible.span.first || a >= visible.span.end) return {};
    const int i = qMax(a, visible.span.first);
    const auto leaf = visible.piece(i);
    auto box = leaf->tableBounds(qMax(first,leaf->blocks().first), grid).translated(0,local(i));
    if (box.isEmpty() || a == z) return box;
    // Offscreen ends only need estimates. Every handle in the viewport
    // is placed from exact cell geometry below.
    if (i != a) box.setTop(local(i) - (tree.prefix(i)-tree.prefix(a)));
    if (visible.span.contains(z)) {
      TableGeometry tail;
      box.setBottom(visible.piece(z)->tableBounds(last, grid ? &tail : nullptr).bottom()+local(z));
      if (grid) grid->format.setBottomMargin(tail.format.bottomMargin());
    } else
      box.setBottom(local(i)+tree.prefix(z+1)-tree.prefix(i));
    return box;
  }
  int hit(QPointF point, Qt::HitTestAccuracy accuracy = Qt::FuzzyHit) const {
    if (!current() || visible.pieces.isEmpty())
      return -1;
    const int i = visible.span.first + int(std::upper_bound(visible.offsets.cbegin(), visible.offsets.cend(), point.y()) -
                                      visible.offsets.cbegin()) - 1;
    if (i < visible.span.first && visible.span.first < visible.span.end)
      return visible.piece(visible.span.first)->hit(point - QPointF(0, local(visible.span.first)), accuracy);
    if (!visible.span.contains(i))
      return accuracy == Qt::FuzzyHit && visible.span.end == tree.size() && i >= visible.span.end
          ? source->characterCount()-1 : -1;
    const int pos = visible.piece(i)->hit(point - QPointF(0, local(i)), accuracy);
    // A line may extend above its block box after baseline alignment.
    // Resolve the boundary placeholder against the actual resident line.
    if (visible.span.contains(i+1) && pos == visible.piece(i+1)->position())
      return visible.piece(i+1)->hit(point - QPointF(0, local(i+1)), accuracy);
    return pos;
  }
  void drawReadings(QPainter &painter, const QRectF &clip) const {
    if (!current()) return;
    for (int i = visible.span.first; i < visible.span.end; ++i)
      visible.piece(i)->drawReadings(painter, {0, local(i)}, clip);
  }
  void draw(QPainter *p, const QPalette &palette, const QRectF &clip,
            const QList<QAbstractTextDocumentLayout::Selection> &ranges = {}, int cursor = -1,
            Render::Images *images = nullptr) const {
    if (!current())
      return;
    for (int i = visible.span.first; i < visible.span.end; ++i)
      visible.piece(i)->draw(p, palette, {0, local(i)}, local(i+1), clip, ranges, cursor, images);
  }
};
static_assert(ViewportFlow::lineTarget(-3.75, 15, 20) == -5. &&
              ViewportFlow::lineTarget(-3.75, 0, 20) == -3.75 &&
              ViewportFlow::placementTop(1.25, -3.5, ViewportFlow::Placement::Preserve) == -4.75 &&
              ViewportFlow::placementTop(1.25, -3.5, ViewportFlow::Placement::Scroll) == -5.);
} // namespace Rendering
