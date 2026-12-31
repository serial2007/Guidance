#pragma once
#include "document/markdown.h"
#include "editor/monometrics.h"
#include <QTextBlock>
#include <QTextLayout>

namespace TextDecoration {
// This key is only attached to transient layout ranges. Leaving the source
// format alone preserves Markdown, clipboard, printing and link hit testing.
constexpr int Ink = QTextFormat::UserProperty + 154;
// Native decoration metrics vary between fallback faces. All three
// solid rules share one em-based weight across scripts and soft wraps.
constexpr qreal thickness(qreal em, qreal dpr) {
  return qMax(1 / dpr, em / 18);
}
static_assert(thickness(9, 1) == 1 && thickness(9, 2) == .5 &&
              thickness(36, 1) == 2 && thickness(36, 2) == 2);

struct Stroke { qreal y, weight; };
inline Stroke stroke(qreal baseline, qreal em, qreal dpr) {
  const auto weight = thickness(em, dpr);
  return {baseline + qMax(weight, em / 12), weight};
}

// Match the text next to an object, even if the formula itself was
// resized. With no text use the paragraph font and the padded baseline.
inline Stroke formulaStroke(const QTextBlock &block, const QTextLine &line, int pos,
                            const QTextImageFormat &image, const QFont &body, qreal top,
                            qreal ascent, qreal dpr) {
  const int start = line.textStart(), end = start + line.textLength();
  auto object = [&](int at) {
    return block.document()->characterAt(block.position()+at) == QChar::ObjectReplacementCharacter;
  };
  int neighbor = pos-1;
  while (neighbor >= start && object(neighbor)) --neighbor;
  if (neighbor < start) {
    neighbor = pos+1;
    while (neighbor < end && object(neighbor)) ++neighbor;
  }
  if (neighbor < end) {
    const auto runs = line.glyphRuns(neighbor, 1);
    if (!runs.isEmpty() && runs.first().rawFont().isValid())
      return stroke(top + ascent, runs.first().rawFont().pixelSize(), dpr);
  } else {
    ascent = FormulaMeta::baselineFromTop(image, ascent);
  }
  const auto paragraph = block.charFormat().font().resolve(body);
  return stroke(top + ascent, QFontInfo(paragraph).pixelSize(), dpr);
}

inline bool prepare(const QTextBlock &block) {
  auto *layout = block.layout();
  auto ranges = layout->formats();
  const bool previous = ranges.removeIf([](const auto &r) {
    return r.format.hasProperty(Ink) || (r.format.hasProperty(MonoMetrics::CellInk) &&
                                        !r.format.boolProperty(MonoMetrics::PreeditGrid));
  });
  bool added = false;
  const int composing = layout->preeditAreaText().size();
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto part = it.fragment();
    const auto f = part.charFormat();
    if (f.isImageFormat() && (!FormulaMeta::isFormula(f) || f.boolProperty(FormulaMeta::Display)))
      continue;
    QTextCharFormat display;
    if (!composing) {
      // Each explicit false suppresses exactly one native rule and also
      // tells the frame collector which strokes it owns.
      if (f.underlineStyle() == QTextCharFormat::SingleUnderline) {
        display.setFontUnderline(false);
        if (f.underlineColor().isValid()) display.setUnderlineColor(f.underlineColor());
      }
      if (!f.isImageFormat() && f.fontStrikeOut()) display.setFontStrikeOut(false);
      if (!f.isImageFormat() && f.fontOverline()) display.setFontOverline(false);
      if (!display.isEmpty())
        display.setProperty(Ink, f.foreground().style() == Qt::NoBrush ? QColor() : f.foreground().color());
    }
    if (f.boolProperty(MonoMeta::Cjk) && !f.hasProperty(Ruby::Reading))
      MonoMetrics::centerInk(display, f);
    if (display.isEmpty()) continue;
    MonoMetrics::outsidePreedit(part.position()-block.position(), part.length(),
        layout->preeditAreaPosition(), composing, [&](int start, int length) {
          ranges.append({start, length, display});
          added = true;
        });
  }
  if ((!previous && !added) || ranges == layout->formats()) return false;
  layout->setFormats(ranges);
  return true;
}
} // namespace TextDecoration
