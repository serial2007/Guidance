#pragma once
#include <QTextBlock>
#include <QTextLayout>

namespace LinkUnderline {
// This key is only attached to transient layout ranges. Leaving the source
// format alone preserves Markdown, clipboard, printing and link hit testing.
constexpr int Ink = QTextFormat::UserProperty + 154;
inline bool prepare(const QTextBlock &block) {
  auto *layout = block.layout();
  auto ranges = layout->formats();
  const bool previous = ranges.removeIf([](const auto &r) { return r.format.hasProperty(Ink); });
  bool added = false;
  if (layout->preeditAreaText().isEmpty()) {
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto part = it.fragment();
      const auto f = part.charFormat();
      if (!f.isAnchor() || f.anchorHref().isEmpty() || f.isImageFormat() ||
          f.underlineStyle() != QTextCharFormat::SingleUnderline)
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
} // namespace LinkUnderline
