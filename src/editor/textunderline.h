#pragma once
#include <QTextBlock>
#include <QTextLayout>

namespace TextUnderline {
// This key is only attached to transient layout ranges. Leaving the source
// format alone preserves Markdown, clipboard, printing and link hit testing.
constexpr int Ink = QTextFormat::UserProperty + 154;
// Qt takes the widest underline from the fonts on each visual line.
// A single em-based stroke stays constant when the same text rewraps.
constexpr qreal thickness(qreal em, qreal dpr) {
  return qMax(1 / dpr, em / 18);
}
static_assert(thickness(9, 1) == 1 && thickness(9, 2) == .5 &&
              thickness(36, 1) == 2 && thickness(36, 2) == 2);

inline bool prepare(const QTextBlock &block) {
  auto *layout = block.layout();
  auto ranges = layout->formats();
  const bool previous = ranges.removeIf([](const auto &r) { return r.format.hasProperty(Ink); });
  bool added = false;
  if (layout->preeditAreaText().isEmpty()) {
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto part = it.fragment();
      const auto f = part.charFormat();
      if (f.isImageFormat() || f.underlineStyle() != QTextCharFormat::SingleUnderline)
        continue;
      auto color = f.underlineColor();
      if (!color.isValid() && f.foreground().style() != Qt::NoBrush)
        color = f.foreground().color();
      QTextCharFormat display;
      display.setFontUnderline(false);
      display.setProperty(Ink, color);
      ranges.append({part.position()-block.position(), part.length(), display});
      added = true;
    }
  }
  if ((!previous && !added) || ranges == layout->formats()) return false;
  layout->setFormats(ranges);
  return true;
}
} // namespace TextUnderline
