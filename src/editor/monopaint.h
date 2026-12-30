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

// Fill the common highlight bands and the joins between shaded code
// rows before Qt paints its native backgrounds and glyphs.
inline void drawUnderlay(QWidget *canvas, const Rendering::Viewpoint::Frame &frame,
                         const QRegion &dirty) {
  QPainter painter;
  for (const auto &shade : frame.shades) {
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
  painter.translate(-offset);
  QAbstractTextDocumentLayout::PaintContext context;
  context.cursorPosition = cursor;
  context.palette = view->palette();
  context.clip = dirty.translated(offset);
  for (const auto &extra : view->extraSelections())
    context.selections.append({extra.cursor, extra.format});
  auto *layout = view->document()->documentLayout();
  // Clip in document space. Group equal translations so a long run of
  // identical markers needs only one gutter pass, independent of its size.
  QMap<int, QRegion> shifts;
  QRegion body(context.clip.toAlignedRect());
  for (const auto &gutter : frame.gutters) {
    if (!body.intersects(gutter.native.united(gutter.aligned()))) continue;
    body -= gutter.native;
    shifts[gutter.shift] += gutter.native;
  }
  if (shifts.isEmpty()) {
    layout->draw(&painter, context);
    return;
  }
  painter.save();
  painter.setClipRegion(body, Qt::IntersectClip);
  layout->draw(&painter, context);
  painter.restore();
  context.cursorPosition = -1;
  for (auto it = shifts.cbegin(); it != shifts.cend(); ++it) {
    painter.save();
    painter.translate(0, it.key());
    painter.setClipRegion(it.value(), Qt::IntersectClip);
    context.clip = it.value().boundingRect();
    layout->draw(&painter, context);
    painter.restore();
  }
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
  const auto *layout = block.layout();
  if (!layout->lineCount())
    return;
  const auto *window = dynamic_cast<const Rendering::ViewportLayout *>(block.document()->documentLayout());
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
    const auto y = origin.y() + (step ? row.top : line.y());
    area += Rendering::LineBox::pixels({qMin(x, end), y, qAbs(end-x) + space,
                                       step ? row.height : line.height()});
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

// Qt puts absolute letter spacing after the glyph. Keep its advances for
// wrapping, selection and hit testing; move only the ink by half the padding.
inline void centerRun(QPainter &p, const QTextLine &line, QPointF origin,
                      int from, int to, qreal padding, const QBrush &background,
                      const QBrush &foreground, const QTextLayout *styled = nullptr,
                      qreal gridPitch = 0) {
  const auto left = line.cursorToX(from);
  const auto right = line.cursorToX(to);
  if (right <= left || padding < 1.0)
    return;
  QRectF rect(origin.x() + left, origin.y() + line.y(), right - left, line.height());
  // The fallback face for one symbol may extend beyond the regular
  // baseline grid. Never erase ink in an adjacent row when centering.
  if (gridPitch > 0) {
    const auto top = origin.y() + line.lineNumber()*gridPitch;
    rect = rect.intersected(QRectF(rect.left(), top, rect.width(), gridPitch));
  }
  if (!rect.intersects(p.viewport()) || (p.hasClipping() && !rect.intersects(p.clipBoundingRect())))
    return;
  p.save();
  p.setClipRect(rect, Qt::IntersectClip);
  p.fillRect(rect, background);
  p.setPen(QPen(foreground, 1));
  if (styled) {
    // Glyph runs omit Qt's decorations. Replay the formatted line, moving
    // half its trailing blank padding to the left so decoration edges stay put.
    const auto draw = [&](QRectF clip, qreal dx) {
      p.save();
      p.setClipRect(clip, Qt::IntersectClip);
      styled->draw(&p, origin - styled->position() + QPointF(dx, 0), {}, clip);
      p.restore();
    };
    const qreal half = padding / 2;
    draw(rect.adjusted(half, 0, 0, 0), half);
    draw(QRectF(rect.topLeft(), QSizeF(half, rect.height())), half - rect.width());
  } else {
    for (const auto &run : line.glyphRuns(from, to - from))
      p.drawGlyphRun(origin + QPointF(padding / 2, 0), run);
  }
  p.restore();
}

template <typename Edit>
void centerBlock(Edit *view, QPainter &p, const QTextBlock &b, QPointF origin,
                 const QBrush &background, QRect *centeredCaret, qreal gridPitch) {
  const auto *layout = b.layout();
  if (!layout || !layout->lineCount())
    return;
  const int preedit = layout->preeditAreaPosition();
  const int composing = layout->preeditAreaText().size();
  const auto selection = view->textCursor();
  const int begin = selection.selectionStart() - b.position();
  const bool blockCursor = centeredCaret && view->cursorWidth() > 1 && !selection.hasSelection() &&
                           selection.block() == b && !composing;
  const auto palette = view->palette();
  auto paint = [&](int start, int stop, const QTextCharFormat &f, const QBrush &paper) {
    if (f.fontLetterSpacingType() != QFont::AbsoluteSpacing || f.fontLetterSpacing() < 1)
      return;
    const auto ink = f.foreground().style() == Qt::NoBrush ? palette.text() : f.foreground();
    const bool styled = f.underlineStyle() != QTextCharFormat::NoUnderline ||
                        f.fontStrikeOut() || f.fontOverline() || f.hasProperty(QTextFormat::TextOutline);
    const auto initial = layout->lineForTextPosition(start);
    if (!initial.isValid())
      return;
    for (int i = initial.lineNumber(); i < layout->lineCount() && start < stop; ++i) {
      const auto line = layout->lineAt(i);
      const auto last = qMin(stop, line.textStart() + line.textLength());
      while (start < last) {
        // An authored span may cross the preedit position. Only the
        // candidate's own grid can draw this interval, never both spans.
        if (composing && !f.boolProperty(PreeditGrid) && start >= preedit && start < preedit + composing) {
          start = qMin(last, preedit + composing);
          continue;
        }
        int next = last;
        if (composing && start < preedit)
          next = qMin(next, preedit);
        centerRun(p, line, origin, start, next, f.fontLetterSpacing(), paper, ink, styled ? layout : nullptr, gridPitch);
        // Centering replaced the native block cursor. Restore it exactly
        // once, in the caret layer after all glyphs and decorations.
        if (blockCursor && start <= begin && begin < next)
          *centeredCaret = view->cursorRect();
        start = next;
      }
    }
  };
  const auto ranges = layout->formats();
  if constexpr (std::is_base_of_v<QPlainTextEdit, Edit>) {
    for (const auto &r : ranges) {
      if (r.format.boolProperty(PreeditGrid)) continue;
      paint(r.start, r.start + r.length, r.format,
            r.format.hasProperty(QTextFormat::BackgroundBrush) ? r.format.background() : background);
    }
  } else {
    // Both the clipping ranges and the inline backgrounds are in document order.
    const auto *window = dynamic_cast<const Rendering::ViewportLayout *>(b.document()->documentLayout());
    auto decoration = ranges.cbegin();
    auto syntax = ranges.cbegin();
    auto drawPart = [&](int start, int stop, const QTextCharFormat &f, const QBrush &paper) {
      // Syntax spans and clipping spans each have their own ordered
      // stream. Never rescan all preceding layout formats per fragment.
      while (syntax!=ranges.cend() && (syntax->start+syntax->length<=start ||
             !syntax->format.boolProperty(CodeSyntax::SyntaxInk))) ++syntax;
      for (auto it=syntax; it!=ranges.cend() && it->start<stop; ++it) {
        const auto &r=*it;
        if (!r.format.boolProperty(CodeSyntax::SyntaxInk) || r.start+r.length<=start) continue;
        if (r.start > start)
          paint(start, r.start, f, paper);
        auto colored = f;
        colored.setForeground(r.format.foreground());
        const int end = qMin(stop, r.start + r.length);
        paint(qMax(start, r.start), end, colored, paper);
        start = end;
      }
      if (start < stop)
        paint(start, stop, f, paper);
    };
    auto draw = [&](int start,int stop,const QTextCharFormat &f,const QBrush &paper) {
      outsidePreedit(start,stop-start,preedit,composing,[&](int at,int count){
        drawPart(at,at+count,f,paper);
      });
    };
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      auto f = frag.charFormat();
      if (!f.boolProperty(MonoMeta::Cjk))
        continue;
      int start = frag.position() - b.position();
      const int stop = start + frag.length();
      while (decoration != ranges.cend() && (decoration->start + decoration->length <= start ||
             !decoration->format.boolProperty(LayoutMeta::CodeDecoration)))
        ++decoration;
      if (decoration!=ranges.cend() && decoration->start<=start &&
          decoration->start+decoration->length>=stop &&
          decoration->format.hasProperty(QTextFormat::ForegroundBrush) &&
          decoration->format.foreground().color().alpha()==0)
        continue;
      if (window) f = window->displayFormat(frag.position());
      auto paper = f.hasProperty(QTextFormat::BackgroundBrush) ? f.background() : background;
      for (auto range = decoration; range != ranges.cend() && range->start < stop; ++range) {
        const auto &r = *range;
        if (!r.format.boolProperty(LayoutMeta::CodeDecoration))
          continue;
        if (r.format.background().style() != Qt::NoBrush)
          paper = r.format.background();
        if (r.format.hasProperty(QTextFormat::ForegroundBrush) &&
            r.format.foreground().color().alpha() == 0) {
          if (start < r.start)
            draw(start, r.start, f, paper);
          start = r.start + r.length;
        }
      }
      if (start < stop)
        draw(start, stop, f, paper);
    }
  }
  // The IME owns its layout interval, never a document fragment. Replay
  // only its own wide glyphs once, with the input method's decorations.
  if (composing && preedit>=0) {
    for (const auto &r:ranges) {
      if (!r.format.boolProperty(PreeditGrid)) continue;
      const int start=qMax(preedit,r.start),stop=qMin(preedit+composing,r.start+r.length);
      if (start<stop)
        paint(start,stop,r.format,r.format.hasProperty(QTextFormat::BackgroundBrush)
              ? r.format.background() : background);
    }
  }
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

// Qt draws <hr> with an unfiltered one-unit pen. At fractional scaling
// it can cover one or two solid rows depending on the scroll offset.
inline void drawRule(Rendering::BodyEdit *view, QPainter &painter, const QTextBlock &block,
                     const QPointF &origin) {
  const auto device = painter.deviceTransform();
  if (qFuzzyCompare(device.m22(), qreal(qRound(device.m22()))))
    return;
  // Use the frame's layout origin and scroll offset together. A live
  // scrollbar may have advanced while Qt was drawing the preceding layer.
  const auto rect = block.layout()->boundingRect().translated(origin);
  const auto format = block.blockFormat();
  const auto width = format.lengthProperty(QTextFormat::BlockTrailingHorizontalRulerWidth).value(rect.width());
  if (width <= 0)
    return;
  const auto color = format.hasProperty(QTextFormat::BackgroundBrush)
                         ? format.background().color()
                         : view->palette().color(QPalette::Inactive, QPalette::WindowText);
  // Replace the native stroke before selection tinting.
  QRectF line(rect.center().x() - width / 2, rect.center().y() - 0.5, width, 1);
  painter.fillRect(line.adjusted(-1, -1, 1, 1), view->palette().base());
  fillHorizontalLine(painter, line, color);
}

template <typename Edit>
QRegion centerVisible(Edit *view, QPainter &painter, const Rendering::viewpoint::Frame &frame, const QRegion &dirty,
                      QRect *centeredCaret = nullptr, bool nativeCaret = true) {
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
  qreal gridPitch = 0;
  if constexpr (std::is_base_of_v<QPlainTextEdit,Edit>) {
    if (auto *grid = dynamic_cast<const SourceLayout *>(view->document()->documentLayout()))
      gridPitch = grid->rowPitch();
  }
  for (const auto &row : frame.rows) {
    const auto b = view->document()->findBlockByNumber(row.number);
    const auto origin = row.origin - frame.offset;
    if (origin.y() >= bottom + 1) continue;
    auto paper = b.blockFormat().background();
    if (paper.style() == Qt::NoBrush)
      paper = view->palette().base();
    if constexpr (std::is_base_of_v<QTextEdit, Edit>) {
      if (b.length() == 1 && Markdown::horizontalRule(b))
        drawRule(view, painter, b, origin);
    }
    centerBlock(view, painter, b, origin, paper, centeredCaret, gridPitch);
    if (selection.hasSelection())
      addSelection(selected, b, origin, logical);
  }
  // Padding the damage must not extend selection ink past the viewport.
  return selected.intersected(frame.viewport).intersected(dirty);
}

template<class Edit, class... Extra>
void plainOverlays(Edit *view, const QRegion &dirty, const Rendering::viewpoint::Frame &frame,
                   bool cursorOn, const Extra &...extra) {
  using Layer = Rendering::Overlay::Layer;
  using Rendering::pass;
  QRegion selected;
  QRect centeredCaret;
  QPainter painter(view->viewport());
  Rendering::compose(painter, dirty,
      pass<Layer::Typography>([&](QPainter &p) {
        selected = centerVisible(view, p, frame, dirty, cursorOn ? &centeredCaret : nullptr);
      }),
      pass<Layer::Selection>([&](QPainter &p) { paintSelection(view, p, selected); }),
      extra...,
      pass<Layer::Caret>([&](QPainter &p) { invertSelection(p, centeredCaret); }));
}
} // namespace MonoMetrics
