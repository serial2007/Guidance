#pragma once
#include "markdown.h"
#include <QPainter>
#include <QPlainTextEdit>

namespace MonoMetrics {

// Qt puts absolute letter spacing after the glyph. Keep its advances for
// wrapping, selection and hit testing; move only the ink by half the padding.
inline void centerRun(QPainter &p, const QTextLine &line, QPointF origin,
                      int from, int to, qreal padding, const QBrush &background,
                      const QBrush &foreground) {
  const auto left = line.cursorToX(from);
  const auto right = line.cursorToX(to);
  if (right <= left || padding < 1.0)
    return;
  QRectF rect(origin.x() + left, origin.y() + line.y(), right - left, line.height());
  if (!rect.intersects(p.viewport()) || (p.hasClipping() && !rect.intersects(p.clipBoundingRect())))
    return;
  const auto runs = line.glyphRuns(from, to - from);
  if (runs.isEmpty())
    return;
  p.save();
  p.setClipRect(rect, Qt::IntersectClip);
  p.fillRect(rect, background);
  p.setPen(QPen(foreground, 1));
  for (const auto &run : runs)
    p.drawGlyphRun(origin + QPointF(padding / 2, 0), run);
  p.restore();
}

template <typename Edit>
void centerBlock(Edit *view, QPainter &p, const QTextBlock &b, QPointF startPoint,
                 const QBrush &background) {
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
  const auto palette = view->palette();
  auto paint = [&](int start, int stop, const QTextCharFormat &f, const QBrush &paper) {
    if (f.fontLetterSpacingType() != QFont::AbsoluteSpacing || f.fontLetterSpacing() < 1)
      return;
    const auto ink = f.foreground().style() == Qt::NoBrush ? palette.text() : f.foreground();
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
        const bool selected = start >= begin && start < end;
        int next = start < begin ? qMin(begin, last) : selected ? qMin(end, last) : last;
        if (composing && start < preedit)
          next = qMin(next, preedit);
        centerRun(p, line, origin, start, next, f.fontLetterSpacing(),
                  selected ? palette.highlight() : paper, selected ? palette.highlightedText() : ink);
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
      paint(start, stop, f, paper);
    };
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto f = frag.charFormat();
      if (!f.boolProperty(MonoMeta::Cjk))
        continue;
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
        if (r.format.fontLetterSpacing() < 0) {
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

template <typename Edit>
void centerVisible(Edit *view, QTextBlock first, const QRect &dirty) {
  QPainter painter(view->viewport());
  QRegion area(dirty);
  if (view->hasFocus() && !view->textCursor().hasSelection())
    area -= view->cursorRect();
  painter.setClipRegion(area);
  for (auto b = first; b.isValid(); b = b.next()) {
    if (!b.isVisible())
      continue;
    const auto start = view->cursorRect(QTextCursor(b)).topLeft();
    if (start.y() > dirty.bottom())
      break;
    auto paper = b.blockFormat().background();
    if (paper.style() == Qt::NoBrush)
      paper = view->palette().base();
    centerBlock(view, painter, b, start, paper);
  }
}
} // namespace MonoMetrics
