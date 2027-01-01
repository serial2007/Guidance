#pragma once
#include "document/markdown.h"
#include "document/logicalselection.h"
#include "editor/codesyntax.h"
#include "editor/overlay.h"
#include "editor/viewpoint.h"
#include <QPaintEvent>
#include <QPainter>
#include <QPlainTextEdit>

namespace MonoMetrics {

// Only bridge block backgrounds in verbatim text. Qt paints character
// backgrounds with each visual line's own metrics, including inline objects.
inline void drawCodeUnderlay(QWidget *canvas, const Rendering::Viewpoint::Frame &frame,
                         const QRegion &dirty) {
  QPainter painter;
  for (const auto &shade : frame.codeShades) {
    if (!dirty.intersects(shade.bounds.translated(-frame.offset).toAlignedRect())) continue;
    if (!painter.isActive()) {
      painter.begin(canvas);
      Rendering::alignCanvas(painter);
      painter.setClipRegion(dirty);
      painter.translate(-frame.offset);
    }
    painter.fillRect(shade.bounds, shade.brush);
  }
}

// Preserve each run's ink instead of replacing it with HighlightedText.
// Block selections are inverted later, after painting all objects.
inline void drawRichText(Rendering::BodyEdit *view, const QRect &dirty, const Rendering::viewpoint::Frame &frame,
                         int cursor) {
  const auto offset = frame.offset;
  QPainter painter(view->viewport());
  Rendering::alignCanvas(painter);
  // Preserve fractional coverage in the native stroke itself. Rounding
  // both edges independently makes rules change thickness on scroll.
  const auto dpr = view->viewport()->devicePixelRatioF();
  painter.setRenderHint(QPainter::Antialiasing, !qFuzzyCompare(dpr, qreal(qRound(dpr))));
  painter.translate(-offset);
  QAbstractTextDocumentLayout::PaintContext context;
  context.cursorPosition = cursor;
  context.palette = view->palette();
  context.clip = dirty.translated(offset);
  for (const auto &extra : view->extraSelections())
    context.selections.append({extra.cursor, extra.format});
  auto *layout = view->document()->documentLayout();
  // Supplement only unpainted leading. No repeated layout or glyph pass.
  for (const auto &strip:frame.highlights) {
    const auto fill=strip.raster(painter.deviceTransform());
    if (context.clip.intersects(fill)) painter.fillRect(fill,strip.brush);
  }
  // The layout owns list markers and horizontal rules at every scale.
  // An overlay using the source block's geometry can disagree with the
  // projected layout and leave a second stroke after zooming.
  layout->draw(&painter, context);
}

template<class Edit>
void drawUnselected(Edit *view, const QRect &dirty, QTextBlock first, QPointF offset,
                    const Rendering::Viewpoint::Frame &frame) {
  static_assert(std::is_base_of_v<Rendering::CursorHost, Edit>);
  if (!view->viewpoint().current(frame)) return;
  QPainter painter(view->viewport());
  painter.setPen(view->palette().text().color());
  painter.setBrushOrigin(offset);
  const auto extras = view->extraSelections();
  auto *doc = view->document()->documentLayout();
  const qreal bottom = QRectF(dirty).bottom();
  for (auto b = first; b.isValid() && b.blockNumber() < frame.blocks.end && offset.y() < bottom;
       b = b.next()) {
    const auto rect = doc->blockBoundingRect(b).translated(offset);
    if (b.isVisible() && rect.bottom() >= dirty.top()) {
      const auto paper = b.blockFormat().background();
      if (paper.style() != Qt::NoBrush)
        painter.fillRect(rect, paper);
      QList<QTextLayout::FormatRange> ranges;
      for (const auto &extra : extras) {
        const int from = extra.cursor.selectionStart() - b.position();
        const int to = extra.cursor.selectionEnd() - b.position();
        if (from < b.length() && to > 0 && from < to)
          ranges.append({from, to - from, extra.format});
      }
      b.layout()->draw(&painter, offset, ranges, dirty);
    }
    offset.ry() += rect.height();
  }
}

inline void addSelection(QRegion &area, const QTextBlock &block, QPointF origin,
                         const Logical::Selection &selection, int onlyLine = -1) {
  const auto part = selection.project(block);
  if (part.empty())
    return;
  const int from = part.text.empty() ? block.length()-1 : part.text.first - block.position();
  const int to = part.separator ? block.length() : part.text.end - block.position();
  const auto *window = dynamic_cast<const Rendering::ViewportLayout *>(block.document()->documentLayout());
  const auto *layout=Rendering::ViewportLayout::visualLines(block);
  if (!layout || !layout->lineCount() || onlyLine>=layout->lineCount()) return;
  const int step = window ? window->step(block.blockNumber()) : LayoutMeta::bodyStep(block);
  const auto grid = window ? window->readingRows(block.blockNumber()) : Ruby::rows(block.blockFormat());
  const int stop = onlyLine < 0 ? layout->lineCount() : onlyLine + 1;
  for (int i = qMax(0, onlyLine); i < stop; ++i) {
    const auto line = layout->lineAt(i);
    const int left = qMax(line.textStart(), from);
    const int right = qMin(line.textStart() + line.textLength(), to);
    const bool newline = i == layout->lineCount() - 1 && to >= block.length();
    if (left >= right && !newline)
      continue;
    const auto x = origin.x() + line.cursorToX(left);
    const auto end = origin.x() + line.cursorToX(right);
    const auto space = newline ? qMax(1., line.height() / 4) : 0.;
    const auto row = grid.value(i, {i * step, step});
    const auto natural=line.naturalTextRect();
    const auto top=step ? qMin(qreal(row.top),natural.top()) : natural.top();
    const auto bottom=step ? qMax(qreal(row.top+row.height),natural.bottom()) : natural.bottom();
    area += Rendering::LineBox::pixels({qMin(x, end),origin.y()+top,qAbs(end-x)+space,bottom-top});
  }
}

inline void invertSelection(QPainter &painter, const QRegion &area) {
  if (area.isEmpty())
    return;
  painter.setCompositionMode(QPainter::CompositionMode_Difference);
  painter.setClipRegion(area, Qt::IntersectClip);
  painter.fillRect(area.boundingRect(), Qt::white);
}

inline void tintSelection(QPainter &painter, const QRegion &area, const QPalette &palette) {
  if (area.isEmpty())
    return;
  auto tint = palette.highlight().color();
  tint.setAlpha(72);
  painter.setCompositionMode(QPainter::CompositionMode_Multiply);
  painter.setClipRegion(area, Qt::IntersectClip);
  painter.fillRect(area.boundingRect(), tint);
}

// Paint selection after the complete glyph runs. Splitting a run at the
// endpoints clips overhangs and can shift centered CJK cells.
template<class Edit>
void paintSelection(Edit *view, QPainter &painter, const QRegion &area) {
  if (view->cursorWidth())
    tintSelection(painter, area, view->palette());
  else
    invertSelection(painter, area);
}

// Draw only the glyphs explicitly deferred by the layout. Never erase
// the native line or move adjacent text, objects, or decoration strokes.
inline void centerBlock(QPainter &p, const QTextLayout *layout, QPointF origin, const QBrush &fallback) {
  if (!layout || !layout->lineCount()) return;
  const auto ranges=layout->formats();
  const int preedit=layout->preeditAreaPosition();
  const int preeditEnd=preedit<0 ? preedit : preedit+int(layout->preeditAreaText().size());
  auto syntax=ranges.cbegin(), hidden=ranges.cbegin();
  const auto clip=p.hasClipping() ? p.clipBoundingRect() : QRectF(p.viewport());
  for (const auto &range:ranges) {
    const auto &face=range.format;
    if (!face.hasProperty(CellInk)) continue;
    const auto offset=origin+QPointF(face.doubleProperty(CellPadding)/2,0);
    auto ink=face.property(CellInk).value<QBrush>();
    if (ink.style()==Qt::NoBrush) ink=fallback;
    auto draw=[&](int a,int z,const QBrush &brush) {
      if (a>=z) return;
      const auto first=layout->lineForTextPosition(a);
      if (!first.isValid()) return;
      p.setPen(QPen(brush,1));
      for (int i=first.lineNumber();i<layout->lineCount();++i) {
        const auto line=layout->lineAt(i);
        if (line.textStart()>=z || origin.y()+line.y()>clip.bottom()) break;
        if (origin.y()+line.y()+line.height()<clip.top()) continue;
        const int from=qMax(a,line.textStart());
        const int to=qMin(z,line.textStart()+line.textLength());
        if (to<=from) continue;
        for (auto glyphs:line.glyphRuns(from,to-from)) {
          glyphs.setFlags(glyphs.flags() & ~(QGlyphRun::Underline | QGlyphRun::Overline | QGlyphRun::StrikeOut));
          p.drawGlyphRun(offset,glyphs);
        }
      }
    };
    int start=range.start;
    const int stop=start+range.length;
    if (face.boolProperty(PreeditGrid)) {
      if (preedit>=0) draw(qMax(start,preedit),qMin(stop,preeditEnd),ink);
      continue;
    }
    // Syntax spans and horizontally hidden cells each form an ordered
    // stream independent of the wide runs.
    auto colored=[&](int a,int z) {
      while (syntax!=ranges.cend() && (!syntax->format.boolProperty(CodeSyntax::SyntaxInk) ||
             syntax->start+syntax->length<=a)) ++syntax;
      for (auto it=syntax;it!=ranges.cend() && it->start<z;++it) {
        if (!it->format.boolProperty(CodeSyntax::SyntaxInk)) continue;
        draw(a,it->start,ink);
        const int end=qMin(z,it->start+it->length);
        draw(qMax(a,it->start),end,it->format.foreground());
        a=qMax(a,end);
      }
      draw(a,z,ink);
    };
    auto visible=[&](int a,int z) {
      if (preeditEnd<=a || preedit>=z) return colored(a,z);
      if (a<preedit) colored(a,preedit);
      if (preeditEnd<z) colored(preeditEnd,z);
    };
    auto clipped=[](const QTextLayout::FormatRange &r) {
      return r.format.boolProperty(LayoutMeta::CodeDecoration) &&
             r.format.hasProperty(QTextFormat::ForegroundBrush) && r.format.foreground().color().alpha()==0;
    };
    while (hidden!=ranges.cend() && (!clipped(*hidden) || hidden->start+hidden->length<=start))
      ++hidden;
    for (auto it=hidden;it!=ranges.cend() && it->start<stop;++it) {
      if (!clipped(*it)) continue;
      if (start<it->start) visible(start,it->start);
      start=qMax(start,it->start+it->length);
    }
    if (start<stop) visible(start,stop);
  }
}

// A block cursor over delayed ink must be inverted after that ink,
// never both by the native pass and by the overlay.
template<class Edit>
QRect gridCaret(Edit *view, const Rendering::Viewpoint::Frame &frame) {
  const auto c=view->textCursor();
  if (view->cursorWidth()<=1 || !view->hasFocus() || c.hasSelection() ||
      !frame.row(c.blockNumber())) return {};
  const auto *lines=Rendering::ViewportLayout::visualLines(c.block());
  if (!lines || !lines->preeditAreaText().isEmpty()) return {};
  const int pos=c.positionInBlock();
  const auto ranges=lines->formats();
  for (const auto &r:ranges)
    if (r.format.hasProperty(CellInk) && r.start<=pos && pos<r.start+r.length)
      return view->cursorRect();
  return {};
}

// Keep the top edge on a device pixel. Only the fractional bottom row
// needs antialiasing, independent of the line's position or scroll offset.
inline void fillHorizontalLine(QPainter &painter, QRectF line, const QBrush &ink) {
  const auto device = painter.deviceTransform();
  const qreal top = device.map(line.topLeft()).y();
  line.translate(0, (qRound(top) - top) / device.m22());
  painter.save();
  painter.setRenderHint(QPainter::Antialiasing);
  painter.fillRect(line, ink);
  painter.restore();
}

template <typename Edit>
QRegion centerVisible(Edit *view, QPainter &painter, const Rendering::viewpoint::Frame &frame, const QRegion &dirty,
                      bool nativeCaret = true) {
  static_assert(std::is_base_of_v<Rendering::CursorHost, Edit>,
                "Painting must retain its Viewpoint host, never an erased Qt base");
  if (!view->viewpoint().current(frame)) return {};
  QRegion selected;
  const auto selection = view->textCursor();
  const Logical::Selection logical(selection);
  if (nativeCaret && view->hasFocus() && view->cursorWidth() == 1 && !selection.hasSelection() &&
      frame.row(selection.blockNumber()))
    painter.setClipRegion(dirty.subtracted(view->cursorRect()), Qt::IntersectClip);
  const auto bottom = dirty.boundingRect().bottom();
  const auto ink=view->palette().text();
  for (const auto &row : frame.rows) {
    const auto b = view->document()->findBlockByNumber(row.number);
    const auto origin = row.origin - frame.offset;
    if (origin.y() >= bottom + 1) continue;
    centerBlock(painter,Rendering::ViewportLayout::visualLines(b),origin,ink);
    if (selection.hasSelection())
      addSelection(selected, b, origin, logical);
  }
  // Padding the damage must not extend selection ink past the viewport.
  return selected.intersected(frame.viewport).intersected(dirty);
}

template<class Edit, class... Extra>
void plainOverlays(Edit *view, const QRegion &dirty, const Rendering::viewpoint::Frame &frame,
                   QRect centeredCaret, const Extra &...extra) {
  using Layer = Rendering::Overlay::Layer;
  using Rendering::pass;
  QRegion selected;
  QPainter painter(view->viewport());
  Rendering::compose(painter, dirty,
      pass<Layer::Typography>([&](QPainter &p) {
        selected = centerVisible(view, p, frame, dirty);
      }),
      pass<Layer::Selection>([&](QPainter &p) { paintSelection(view, p, selected); }),
      extra...,
      pass<Layer::Caret>([&](QPainter &p) { invertSelection(p, centeredCaret); }));
}
} // namespace MonoMetrics
