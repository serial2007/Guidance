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

// Join shaded code rows underneath the text. Qt paints the glyph box of
// each paragraph separately, which can leave exposed leading on either
// side of a join. Painting from centre to centre also handles a dirty strip
// that does not contain either baseline. Never bridge two separate fences.
inline void codeUnderlay(Rendering::BodyEdit *view, const Rendering::viewpoint::Frame &frame,
                         const QRegion &dirty) {
  QPainter painter;
  auto *doc = view->document();
  for (const auto &row : frame.rows) {
    const auto b = doc->findBlockByNumber(row.number);
    const auto brush = b.blockFormat().background();
    if (brush.style() == Qt::NoBrush || !Markdown::code(b))
      continue;
    const auto next = b.next();
    if (!Markdown::sameCodeBlock(b, next) || next.blockFormat().background() != brush)
      continue;
    const auto *following = frame.row(row.number+1);
    const auto other = following ? following->bounds : doc->documentLayout()->blockBoundingRect(next);
    const auto a = b.layout()->boundingRect().translated(row.bounds.topLeft());
    const auto z = next.layout()->boundingRect().translated(other.topLeft());
    const auto left = qMax(a.left(), z.left());
    const auto right = qMin(a.right(), z.right());
    const QRectF join(left, a.center().y(), right-left, z.center().y()-a.center().y());
    if (!join.isValid() || !dirty.intersects(join.translated(-frame.offset).toAlignedRect()))
      continue;
    if (!painter.isActive()) {
      painter.begin(view->viewport());
      painter.setClipRegion(dirty);
      painter.translate(-frame.offset);
    }
    painter.fillRect(join, brush);
  }
}

// Preserve each run's ink instead of replacing it with HighlightedText.
// Block selections are inverted later, after painting all objects.
inline void drawRichText(Rendering::BodyEdit *view, const QRect &dirty, const Rendering::viewpoint::Frame &frame) {
  const auto offset = frame.offset;
  QPainter painter(view->viewport());
  painter.translate(-offset);
  QAbstractTextDocumentLayout::PaintContext context;
  context.palette = view->palette();
  context.clip = dirty.translated(offset);
  for (const auto &extra : view->extraSelections())
    context.selections.append({extra.cursor, extra.format});
  view->document()->documentLayout()->draw(&painter, context);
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
  for (auto b = first; b.isValid() && b.blockNumber() < frame.blocks.end && offset.y() <= dirty.bottom();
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

inline void addSelection(QRegion &area, const QTextBlock &block, QPointF start,
                         const Logical::Selection &selection, int onlyLine = -1) {
  const auto part = selection.project(block);
  if (part.empty())
    return;
  const int from = part.text.empty() ? block.length()-1 : part.text.first - block.position();
  const int to = part.separator ? block.length() : part.text.end - block.position();
  const auto *layout = block.layout();
  if (!layout->lineCount())
    return;
  const auto first = layout->lineAt(0);
  const auto origin = start - QPointF(first.cursorToX(0), first.y());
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
    const int x = qRound(origin.x() + line.cursorToX(left));
    const int end = qRound(origin.x() + line.cursorToX(right));
    const int space = newline ? qMax(1, qRound(line.height() / 4)) : 0;
    const auto row = grid.value(i, {i * step, step});
    const int y = qRound(origin.y() + (step ? row.top : line.y()));
    area += QRect(qMin(x, end), y, qAbs(end - x) + space, step ? row.height : qCeil(line.height()));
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

// Qt puts absolute letter spacing after the glyph. Keep its advances for
// wrapping, selection and hit testing; move only the ink by half the padding.
inline void centerRun(QPainter &p, const QTextLine &line, QPointF origin,
                      int from, int to, qreal padding, const QBrush &background,
                      const QBrush &foreground, const QTextLayout *styled = nullptr,
                      bool selected = false) {
  const auto left = line.cursorToX(from);
  const auto right = line.cursorToX(to);
  if (right <= left || padding < 1.0)
    return;
  QRectF rect(origin.x() + left, origin.y() + line.y(), right - left, line.height());
  if (!rect.intersects(p.viewport()) || (p.hasClipping() && !rect.intersects(p.clipBoundingRect())))
    return;
  p.save();
  p.setClipRect(rect, Qt::IntersectClip);
  p.fillRect(rect, background);
  p.setPen(QPen(foreground, 1));
  if (styled) {
    // Glyph runs omit Qt's decorations. Replay the formatted line, moving
    // half its trailing blank padding to the left so decoration edges stay put.
    QList<QTextLayout::FormatRange> selections;
    if (selected) {
      QTextCharFormat highlight;
      highlight.setForeground(foreground);
      highlight.setBackground(background);
      selections.append({from, to - from, highlight});
    }
    const auto draw = [&](QRectF clip, qreal dx) {
      p.save();
      p.setClipRect(clip, Qt::IntersectClip);
      styled->draw(&p, origin - styled->position() + QPointF(dx, 0), selections, clip);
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
void centerBlock(Edit *view, QPainter &p, const QTextBlock &b, QPointF startPoint,
                 const QBrush &background, QRect *centeredCaret) {
  const auto *layout = b.layout();
  if (!layout || !layout->lineCount())
    return;
  const auto first = layout->lineAt(0);
  const auto origin = startPoint - QPointF(first.cursorToX(0), first.y());
  const int preedit = layout->preeditAreaPosition();
  const int composing = layout->preeditAreaText().size();
  const auto selection = view->textCursor();
  const int begin = selection.selectionStart() - b.position();
  const int end = selection.selectionEnd() - b.position();
  const bool nativeSelection = std::is_base_of_v<QPlainTextEdit, Edit> &&
                               selection.hasSelection() && view->cursorWidth() != 0;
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
        // The candidate string belongs to the input method, not the document.
        if (composing && start >= preedit && start < preedit + composing) {
          start = qMin(last, preedit + composing);
          continue;
        }
        const bool selected = nativeSelection && start >= begin && start < end;
        int next = last;
        if (nativeSelection && start < end)
          next = qMin(start < begin ? begin : end, last);
        if (composing && start < preedit)
          next = qMin(next, preedit);
        centerRun(p, line, origin, start, next, f.fontLetterSpacing(),
                  selected ? palette.highlight() : paper, selected ? palette.highlightedText() : ink,
                  styled ? layout : nullptr, selected);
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
    for (const auto &r : ranges)
      paint(r.start, r.start + r.length, r.format,
            r.format.hasProperty(QTextFormat::BackgroundBrush) ? r.format.background() : background);
  } else {
    // Both the clipping ranges and the inline backgrounds are in document order.
    auto decoration = ranges.cbegin();
    auto draw = [&](int start, int stop, const QTextCharFormat &f, const QBrush &paper) {
      if (composing) {
        if (start >= preedit)
          start += composing;
        if (stop > preedit)
          stop += composing;
      }
      for (const auto &r : ranges) {
        if (!r.format.boolProperty(CodeSyntax::SyntaxInk) || r.start + r.length <= start)
          continue;
        if (r.start >= stop)
          break;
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
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      auto f = frag.charFormat();
      if (!f.boolProperty(MonoMeta::Cjk))
        continue;
      if (const auto *window = dynamic_cast<const Rendering::ViewportLayout *>(b.document()->documentLayout()))
        f = window->displayFormat(frag.position());
      int start = frag.position() - b.position();
      const int stop = start + frag.length();
      auto paper = f.hasProperty(QTextFormat::BackgroundBrush) ? f.background() : background;
      while (decoration != ranges.cend() && (decoration->start + decoration->length <= start ||
             !decoration->format.boolProperty(LayoutMeta::CodeDecoration)))
        ++decoration;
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
  for (const auto &row : frame.rows) {
    const auto b = view->document()->findBlockByNumber(row.number);
    // Plain-text frames already contain the exact caret at row start,
    // including hanging indents. Rich rows store the whole block box.
    const QPoint start = [&] {
      if constexpr (std::is_base_of_v<QPlainTextEdit, Edit>)
        return row.bounds.topLeft().toPoint()-frame.offset;
      else
        return view->cursorRect(QTextCursor(b)).topLeft();
    }();
    if (start.y() > bottom) {
      // The first reading can start above the native text line.
      if (!b.blockFormat().hasProperty(Ruby::Rows) || !b.layout()->lineCount() ||
          start.y() - qCeil(b.layout()->lineAt(0).y()) > bottom)
        continue; // A later table cell may start higher on the same page.
    }
    auto paper = b.blockFormat().background();
    if (paper.style() == Qt::NoBrush)
      paper = view->palette().base();
    if constexpr (std::is_base_of_v<QTextEdit, Edit>) {
      if (b.length() == 1 && Markdown::horizontalRule(b))
        drawRule(view, painter, b, row.bounds.topLeft() - frame.offset);
    }
    centerBlock(view, painter, b, start, paper, centeredCaret);
    if (selection.hasSelection() && (!view->cursorWidth() || std::is_base_of_v<QTextEdit, Edit>))
      addSelection(selected, b, start, logical);
  }
  return selected.intersected(dirty);
}

template<class Edit, class... Extra>
void plainOverlays(Edit *view, const QRegion &dirty, const Rendering::viewpoint::Frame &frame,
                   bool cursorOn, const Extra &...extra) {
  using Layer = Rendering::Overlay::Layer;
  using Rendering::pass;
  QRegion selected;
  QRect centeredCaret;
  Rendering::compose(view->viewport(), dirty,
      pass<Layer::Typography>([&](QPainter &p) {
        selected = centerVisible(view, p, frame, dirty, cursorOn ? &centeredCaret : nullptr);
      }),
      pass<Layer::Selection>([&](QPainter &p) { invertSelection(p, selected); }),
      extra...,
      pass<Layer::Caret>([&](QPainter &p) { invertSelection(p, centeredCaret); }));
}
} // namespace MonoMetrics
