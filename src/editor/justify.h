#pragma once
#include <QAbstractTextDocumentLayout>
#include <QTextBlock>
#include <QTextDocument>
#include <QTextLayout>

namespace Justify {
// Display-only ranges: no inserted spaces, cursor offsets or stored formats.
constexpr int Spacing = QTextFormat::UserProperty + 124;
constexpr int BreakSpacing = QTextFormat::UserProperty + 125;

inline bool clear(const QTextBlock &block) {
  auto *layout = block.layout();
  auto ranges = layout->formats();
  if (!ranges.removeIf([](const auto &range) {
        return range.format.boolProperty(Spacing) || range.format.boolProperty(BreakSpacing);
      }))
    return false;
  layout->setFormats(ranges);
  return true;
}

inline bool closingMark(QChar ch) {
  return ch.category() == QChar::Punctuation_Close || ch.category() == QChar::Punctuation_FinalQuote ||
         QStringView(u"，。、；：？！…％·～．｡､,.;:!?%").contains(ch);
}

// Qt handles ordinary word boundaries, but permits a break before punctuation
// after inline objects, spaces and words wider than the available line.
inline void keepPunctuation(QTextDocument *doc, const QTextBlock &block) {
  auto *layout = block.layout();
  if (layout->lineCount() < 2 || !layout->preeditAreaText().isEmpty())
    return;
  for (const auto &range : layout->formats())
    if (range.format.boolProperty(BreakSpacing))
      return;
  const auto text = block.text();
  for (int i = 1; i < layout->lineCount(); ++i) {
    const int mark = layout->lineAt(i).textStart();
    if (mark >= text.size() || !closingMark(text.at(mark)))
      continue;
    const auto line = layout->lineAt(i - 1);
    const int start = line.textStart();
    int end = mark;
    while (end > start && text.at(end - 1) == ' ')
      --end;
    if (end <= start || text.at(end - 1) == QChar::LineSeparator)
      continue;
    // Leave the last grapheme with the punctuation. Only widen the preceding
    // text enough to let Qt select the previous legal word boundary.
    end = layout->previousCursorPosition(end);
    if (end <= start)
      continue;
    auto ranges = layout->formats();
    const auto original = ranges.size();
    int count = 0;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      const int from = fragment.position() - block.position();
      if (from >= end)
        break;
      const auto format = fragment.charFormat();
      if (format.fontFixedPitch() || format.hasProperty(QTextFormat::FontLetterSpacing))
        continue;
      for (int j = qMax(start, from); j < qMin(end, from + fragment.length()); ++j) {
        const auto ch = text.at(j);
        if (ch == QChar::ObjectReplacementCharacter || ch == '\t' || ch.isSurrogate() || ch.isMark())
          continue;
        if (ranges.size() == original || ranges.last().start + ranges.last().length != j)
          ranges.append(QTextLayout::FormatRange{j, 0, {}});
        ++ranges.last().length;
        ++count;
      }
    }
    if (!count)
      continue;
    QTextCharFormat spacing;
    spacing.setProperty(BreakSpacing, true);
    spacing.setFontLetterSpacingType(QFont::AbsoluteSpacing);
    const auto room = qMax(0., line.width() - line.horizontalAdvance());
    spacing.setFontLetterSpacing((qFloor((room + 0.5) * 64 / count) + 1) / 64.);
    for (auto n = original; n < ranges.size(); ++n)
      ranges[n].format = spacing;
    layout->setFormats(ranges);
    doc->markContentsDirty(block.position(), block.length());
    doc->documentLayout()->blockBoundingRect(block);
  }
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
    if (range.format.boolProperty(Spacing) || range.format.boolProperty(BreakSpacing))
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
