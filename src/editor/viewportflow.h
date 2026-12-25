#pragma once
#include "editor/justify.h"
#include "editor/layouttrace.h"
#include "editor/viewportpartition.h"
#include <QAbstractTextDocumentLayout>
#include <QPainter>
#include <QTextList>
#include <memory>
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
  const int baseline = qRound(natural * 0.8);
  const auto *layout = block.layout();
  for (int i = 0; i < layout->lineCount(); ++i) {
    auto line = layout->lineAt(i);
    const int y = grid.size() == layout->lineCount() ? grid.at(i).baseline : i * step + baseline;
    line.setPosition({line.x(), y - line.ascent()});
    Q_ASSERT(std::isfinite(line.x()) && std::isfinite(line.y()) && std::isfinite(line.ascent()));
  }
}

// Applied exclusively to a private, unlaid-out leaf. Zoom and gutters are
// view state. The logical document keeps its original fonts and revision.
struct FlowStyle {
  double factor = 0;
  int side = 0;
  int top = 0;
  int bottom = 0;
  std::function<void(QTextDocument &, BlockRange)> prepare;
};

// A projected leaf has no editing, history, serialization or source API.
// Qt shapes only this complete structural unit. The final empty block, when
// needed, contributes the following margin, never the following text.
class FlowLeaf final {
  QTextDocument paint;
  BlockRange range{};
  int start = 0, limit = 0;
  qreal origin = 0, advance = 0;
public:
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
    for (int n = blocks.first; n < blocks.end; ++n, b = b.next()) {
      if (!b.isValid() || !b.isVisible() || QTextCursor(b).currentFrame() != doc->rootFrame() ||
          Markdown::code(b) || b.blockFormat().hasProperty(Ruby::Rows) ||
          b.blockFormat().hasProperty(LayoutMeta::TabGrid) ||
          b.text().contains(QChar::ObjectReplacementCharacter))
        return false;
      auto format = b.blockFormat();
      format.setObjectIndex(-1);
      const auto initial = QTextCursor(b).blockCharFormat();
      if (n == blocks.first) {
        out.setBlockFormat(format);
        out.setBlockCharFormat(initial);
      } else {
        out.insertBlock(format, initial);
      }
      if (auto *list = b.textList()) {
        auto *&local = groups[list];
        if (!local)
          local = out.createList(list->format());
        else
          local->add(out.block());
      }
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        out.insertText(frag.text(), frag.charFormat());
      }
    }
    limit = out.position();
    if (b.isValid()) {
      QTextBlockFormat boundary;
      boundary.setTopMargin(b.blockFormat().topMargin());
      out.insertBlock(boundary);
    }
    if (style.prepare)
      style.prepare(paint, blocks);
    paint.setLayoutEnabled(true);
    auto *layout = paint.documentLayout();
    const int count = range.end - range.first;
    bool dirty = false;
    for (auto projected = paint.begin(); projected.isValid() && projected.blockNumber() < count;
         projected = projected.next()) {
      layout->blockBoundingRect(projected);
      Justify::keepPunctuation(&paint, projected);
      dirty |= Justify::distribute(projected);
    }
    if (dirty)
      paint.markContentsDirty(0, limit + 1);
    layout->documentSize();
    for (auto projected = paint.begin(); projected.isValid() && projected.blockNumber() < count;
         projected = projected.next()) {
      Justify::finish(projected);
      alignGrid(projected);
    }
    origin = layout->blockBoundingRect(paint.begin()).top();
    advance = (b.isValid() ? layout->blockBoundingRect(paint.lastBlock()).top()
                           : layout->documentSize().height()) - origin;
    return advance > 0 && std::isfinite(advance);
  }
  qreal height() const { return advance; }
  qreal firstTop() const { return origin; }
  BlockRange blocks() const { return range; }
  int position() const { return start; }
  QRectF bounds(int n) const {
    if (!range.contains(n))
      return {};
    return paint.documentLayout()->blockBoundingRect(paint.findBlockByNumber(n-range.first))
        .translated(0, -origin);
  }
  int step(int n) const {
    return LayoutMeta::bodyStep(paint.findBlockByNumber(n-range.first));
  }
  QList<QTextLayout::FormatRange> displayFormats(int n) const {
    const auto block = paint.findBlockByNumber(n-range.first);
    QList<QTextLayout::FormatRange> ranges;
    auto appendSize = [&](int pos, int length, const QTextCharFormat &cf) {
      QTextCharFormat size;
      size.setFontPointSize(cf.fontPointSize() > 0 ? cf.fontPointSize() : paint.defaultFont().pointSizeF());
      ranges.append({pos, length, size});
    };
    if (block.begin().atEnd())
      appendSize(0, 1, QTextCursor(block).blockCharFormat());
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto f = it.fragment();
      appendSize(f.position()-block.position(), f.length(), f.charFormat());
    }
    ranges.append(block.layout()->formats());
    return ranges;
  }
  const QTextLayout *lines(int n) const {
    return range.contains(n) ? paint.findBlockByNumber(n-range.first).layout() : nullptr;
  }
  int hit(QPointF point, Qt::HitTestAccuracy accuracy) const {
    int p = paint.documentLayout()->hitTest(point + QPointF(0, origin), accuracy);
    if (p < 0 || (p > limit && accuracy == Qt::ExactHit))
      return -1;
    return start + qMin(p, limit);
  }
  void draw(QPainter *p, const QPalette &palette, QPointF at, const QRectF &clip,
            const QList<QAbstractTextDocumentLayout::Selection> &ranges) const {
    QAbstractTextDocumentLayout::PaintContext context;
    const auto offset = at - QPointF(0, origin);
    context.palette = palette;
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
    context.clip = clip.translated(-offset);
    p->save();
    p->setClipRect(clip, Qt::IntersectClip);
    p->translate(offset);
    paint.documentLayout()->draw(p, context);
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
  QHash<int, std::shared_ptr<FlowLeaf>> cache;
  BlockRange visible{};
  double top = 0;
  int builds = 0;
  qreal zoom = 0;
  QFont font;
  int dpi = 0;
  FlowStyle style;
  bool restyle = false;

  const FlowLeaf *ensure(int i) {
    if (auto it = cache.constFind(i); it != cache.cend())
      return it.value().get();
    const auto generation = tree.generation();
    auto leaf = std::make_shared<FlowLeaf>();
    if (!leaf->build(source, tree.blocks(i), width, style) || !current() ||
        !tree.correct(i, leaf->height(), generation))
      return nullptr;
    cache.insert(i, leaf);
    ++builds;
    if (LayoutTrace::current) ++LayoutTrace::current->leaves;
    return leaf.get();
  }

public:
  void setStyle(FlowStyle next) {
    restyle |= next.factor != style.factor || next.side != style.side ||
               next.top != style.top || next.bottom != style.bottom;
    style = std::move(next);
  }
  bool scaled() const { return source && !qFuzzyCompare(zoom, ZoomMeta::factor(source)); }
  qreal margin() const {
    return style.factor ? style.top : source->rootFrame()->frameFormat().topMargin();
  }
  void bind(const QTextDocument *doc, qreal available) {
    const auto *device = doc ? doc->documentLayout()->paintDevice() : nullptr;
    const int deviceDpi = device ? device->logicalDpiY() : 0;
    const double factor = style.factor ? style.factor : (doc ? ZoomMeta::factor(doc) : 1.);
    if (!restyle && doc && doc == source && current() && width == available &&
        zoom == factor && font == doc->defaultFont() && dpi == deviceDpi)
      return;
    restyle = false;
    width = available;
    cache.clear();
    visible = {};
    builds = 0;
    if (!doc) {
      source.clear();
      return;
    }
    dpi = deviceDpi;
    font = doc->defaultFont();
    zoom = factor;
    const auto column = qMax(1., width - 2*style.side);
    if (doc != source || revision != doc->revision()) {
      source = doc;
      revision = doc->revision();
      if (LayoutTrace::current) ++LayoutTrace::current->partitions;
      tree.reset(partition(doc, ZoomMeta::factor(doc)), column, zoom);
    } else {
      tree.invalidate(column, zoom);
    }
  }
  bool current() const { return source && revision == source->revision(); }
  int measuredCount() const { return builds; }
  int residentCount() const { return int(cache.size()); }
  double estimatedHeight() const { return tree.total(); }
  // The position is in the logical document. It pins the same visual line
  // even when a new width moves that character to a different wrap.
  bool cover(int position, qreal screenY, Band viewport, bool pixelAnchor = false) {
    visible = {};
    if (!current() || position < 0 || position >= source->characterCount() ||
        !(viewport.bottom > viewport.top))
      return false;
    const auto block = source->findBlock(position);
    const int n = block.blockNumber(), anchor = tree.forBlock(n);
    if (anchor < 0)
      return false;
    const auto *pinned = ensure(anchor);
    if (!pinned)
      return false;
    const auto line = pinned->lines(n)->lineForTextPosition(position - block.position());
    if (!line.isValid())
      return false;
    const double within = pinned->bounds(n).top() + line.y();
    // QTextEdit exposes an integer caret rectangle. Snap the displacement
    // once, preserving the fractional glyph bearings inside the row.
    const double anchorTop = screenY - (pixelAnchor ? qRound(within) : within);
    return fill(anchor, anchorTop, viewport);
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
    const auto *leaf = ensure(anchor);
    if (!leaf)
      return false;
    return fill(anchor, requested < 0 ? -requested : -qRound(fraction * leaf->height()), viewport);
  }
  bool end(Band viewport) {
    if (!current() || !tree.size())
      return false;
    const int i = tree.size()-1;
    const auto *leaf = ensure(i);
    return leaf && fill(i, viewport.bottom - leaf->height(), viewport);
  }
  BlockRange blocks() const {
    if (!current() || visible.first == visible.end)
      return {};
    return {tree.blocks(visible.first).first, tree.blocks(visible.end-1).end};
  }
  double scrollOrigin() const { return top; }
private:
  bool fill(int anchor, double anchorTop, Band viewport) {
    visible = {};
    auto span = tree.cover(anchor, anchorTop, viewport, [&](int i, BlockRange) {
      auto *piece = ensure(i);
      return piece ? piece->height() : 0.;
    });
    if (span.first == span.end) {
      cache.clear();
      return false;
    }
    // A previously visited leaf may have a height but no longer have lines.
    for (int i = span.first; i < span.end; ++i)
      if (!ensure(i)) {
        cache.clear();
        return false;
      }
    if (style.factor && !span.first && tree.prefix(anchor) - anchorTop < -margin())
      return fill(0, margin(), viewport);
    cache.removeIf([&](auto it) { return !span.contains(it.key()); });
    top = tree.prefix(anchor) - anchorTop;
    visible = span;
    return true;
  }
public:
  struct Row {
    QRectF box;
    const QTextLayout *lines;
    std::shared_ptr<const FlowLeaf> owner;
  };
  // Never measure in response to a passive cursor or overlay query.
  Row row(int number) const {
    if (!current())
      return {};
    const int i = tree.forBlock(number);
    if (!visible.contains(i))
      return {};
    const auto leaf = cache.value(i);
    return {leaf->bounds(number).translated(0, tree.prefix(i) - top), leaf->lines(number), leaf};
  }
  int hit(QPointF point, Qt::HitTestAccuracy accuracy = Qt::FuzzyHit) const {
    if (!current())
      return -1;
    const auto i = tree.locate(point.y() + top);
    if (!visible.contains(i))
      return -1;
    return cache.value(i)->hit(point - QPointF(0, tree.prefix(i)-top), accuracy);
  }
  void draw(QPainter *p, const QPalette &palette, const QRectF &clip,
            const QList<QAbstractTextDocumentLayout::Selection> &ranges = {}) const {
    if (!current())
      return;
    for (int i = visible.first; i < visible.end; ++i)
      cache.value(i)->draw(p, palette, {0, tree.prefix(i) - top}, clip, ranges);
  }
};
} // namespace Rendering
