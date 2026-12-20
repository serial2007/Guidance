#pragma once
#include <QTextBlock>
#include <QTextDocument>
#include <QTextLayout>

namespace Justify {
// Display-only ranges: no inserted spaces, cursor offsets or stored formats.
constexpr int Spacing = QTextFormat::UserProperty + 124;

inline bool clear(const QTextBlock &block) {
  auto *layout = block.layout();
  auto ranges = layout->formats();
  if (!ranges.removeIf([](const auto &range) { return range.format.boolProperty(Spacing); }))
    return false;
  layout->setFormats(ranges);
  return true;
}

inline bool distribute(const QTextBlock &block) {
  auto *layout = block.layout();
  if (layout->lineCount() < 2 || !block.blockFormat().alignment().testFlag(Qt::AlignJustify) ||
      !layout->preeditAreaText().isEmpty())
    return false;
  const auto text = block.text();
  if (!text.contains(' ') || text.contains('\t') || text.isRightToLeft())
    return false;
  auto ranges = layout->formats();
  for (const auto &range : std::as_const(ranges))
    if (range.format.boolProperty(Spacing))
      return false;
  const int original = ranges.size();
  // Qt stretches word spaces before it considers any Han boundaries.
  // Share the slack with those boundaries, leaving Qt to finish the line.
  for (int i = 0; i + 1 < layout->lineCount(); ++i) {
    const auto line = layout->lineAt(i);
    const int start = line.textStart();
    int end = start + line.textLength();
    if (end <= start || end > text.size() || text.at(end - 1) == QChar::LineSeparator)
      continue;
    while (end > start && text.at(end - 1).isSpace())
      --end;
    const auto part = QStringView(text).sliced(start, end - start);
    const int spaces = part.count(' ');
    const qreal spare = line.width() - line.horizontalAdvance();
    if (!spaces || spare <= 0 || part.contains(QChar::ObjectReplacementCharacter))
      continue;
    int count = 0;
    const int first = ranges.size();
    for (int j = start; j + 1 < end; ++j) {
      if (text.at(j).script() != QChar::Script_Han || text.at(j + 1).script() != QChar::Script_Han)
        continue;
      if (ranges.size() == first || ranges.last().start + ranges.last().length != j)
        ranges.append(QTextLayout::FormatRange{j, 0, {}});
      ++ranges.last().length;
      ++count;
    }
    if (!count)
      continue;
    // Round down to Qt's 1/64 pixel grid to avoid pushing a glyph to the next line.
    const qreal step = qFloor(spare * 64 / (count + spaces)) / 64.0;
    QTextCharFormat spacing;
    spacing.setProperty(Spacing, true);
    spacing.setFontLetterSpacingType(QFont::AbsoluteSpacing);
    spacing.setFontLetterSpacing(step);
    for (int j = first; j < ranges.size(); ++j)
      ranges[j].format = spacing;
  }
  if (ranges.size() == original)
    return false;
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto format = it.fragment().charFormat();
    if (format.fontFixedPitch() || format.hasProperty(QTextFormat::FontLetterSpacing))
      return false;
  }
  layout->setFormats(ranges);
  return true;
}
} // namespace Justify
