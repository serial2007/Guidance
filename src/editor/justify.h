#pragma once
#include <QAbstractTextDocumentLayout>
#include <QTextBlock>
#include <QTextBoundaryFinder>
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

// A legal line break alone is not a spacing opportunity: Unicode permits
// wrapping after a hyphen or slash inside a word, URL or numeric range.
inline bool gap(const QString &text, int at, QTextBoundaryFinder &breaks) {
  const auto left = text.at(at - 1), right = text.at(at);
  if (right.isSpace() || right.isMark() || closingMark(right))
    return false;
  const auto u = left.unicode();
  const bool cjkMark = left.isPunct() && ((u >= 0x3000 && u <= 0x303f) || (u >= 0xff01 && u <= 0xff65));
  if (left != ' ' && left.script() != QChar::Script_Han && !cjkMark)
    return false;
  breaks.setPosition(at);
  return breaks.isAtBoundary();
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
  QTextBoundaryFinder breaks;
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
    if (!breaks.isValid())
      breaks = QTextBoundaryFinder(QTextBoundaryFinder::Line, text);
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
        if (!gap(text, j + 1, breaks))
          continue;
        if (ranges.size() == original || ranges.last().start + ranges.last().length != j)
          ranges.append(QTextLayout::FormatRange{j, 0, {}});
        ++ranges.last().length;
        ++count;
      }
    }
    if (!count) {
      // An overlong word has no gap. Pad its new line end only, never
      // spread the letters that stay together on the preceding line.
      const int prev = layout->previousCursorPosition(end);
      if (prev < start || text.at(prev) == QChar::ObjectReplacementCharacter || text.at(prev) == '\t')
        continue;
      ranges.append(QTextLayout::FormatRange{prev, end - prev, {}});
      count = 1;
    }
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
  if (!layout->textOption().alignment().testFlag(Qt::AlignJustify))
    return false;
  const auto text = block.text();
  if (text.contains('\t'))
    return true; // Keep the tab grid, without Qt's inter-letter expansion.
  auto ranges = layout->formats();
  for (const auto &range : std::as_const(ranges))
    if (range.format.boolProperty(Spacing))
      return false;
  const int original = ranges.size();
  QTextBoundaryFinder breaks(QTextBoundaryFinder::Line, text);
  // With no word spaces Qt stretches every letter and digit. Allocate
  // the spare width explicitly, only at safe boundaries.
  for (int i = 0; i + 1 < layout->lineCount(); ++i) {
    const auto line = layout->lineAt(i);
    const int start = line.textStart();
    int end = start + line.textLength();
    if (end <= start || end > text.size() || text.at(end - 1) == QChar::LineSeparator)
      continue;
    while (end > start && text.at(end - 1).isSpace())
      --end;
    if (end <= start)
      continue;
    // At a tight fit Qt can discover a negative right bearing only when
    // wrapping a second time. Leave room for the overhang of a final letter.
    const auto last = text.at(end - 1);
    const qreal bearing = last.isLetter() && last.script() != QChar::Script_Han ? 1. : 0.;
    const qreal spare = line.width() - line.naturalTextWidth() - bearing;
    if (spare <= 0)
      continue;
    bool adjusted = false;
    for (int j = 0; j < original; ++j) {
      const auto &r = ranges.at(j);
      if (r.start < end && r.start + r.length > start && r.format.boolProperty(BreakSpacing)) {
        adjusted = true;
        break;
      }
    }
    if (adjusted)
      continue;
    int count = 0;
    const int first = ranges.size();
    for (int j = start; j + 1 < end; ++j) {
      if (!gap(text, j + 1, breaks))
        continue;
      if (ranges.size() == first || ranges.last().start + ranges.last().length != j)
        ranges.append(QTextLayout::FormatRange{j, 0, {}});
      ++ranges.last().length;
      ++count;
    }
    if (!count)
      continue;
    // Round down to Qt's 1/64 pixel grid to avoid pushing a glyph to the next line.
    const qreal step = qFloor(qMin(spare / count, line.ascent() / 3) * 64) / 64.0;
    QTextCharFormat spacing;
    spacing.setProperty(Spacing, true);
    spacing.setFontLetterSpacingType(QFont::AbsoluteSpacing);
    spacing.setFontLetterSpacing(step);
    for (int j = first; j < ranges.size(); ++j)
      ranges[j].format = spacing;
  }
  if (ranges.size() != original)
    layout->setFormats(ranges);
  // Even lines without a single gap may already have cached Qt expansion
  // from a hit test. Request a fresh layout before setting the final alignment.
  return true;
}

// Keep the paragraph's alignment and line breaks. Only the display layout
// needs to stop Qt from spreading residual slack across letters and digits.
inline void finish(const QTextBlock &block) {
  auto *layout = block.layout();
  if (layout->lineCount() < 2 || !layout->textOption().alignment().testFlag(Qt::AlignJustify) ||
      !layout->preeditAreaText().isEmpty())
    return;
  auto option = layout->textOption();
  option.setAlignment(option.textDirection() == Qt::RightToLeft ? Qt::AlignRight : Qt::AlignLeft);
  layout->setTextOption(option);
}
} // namespace Justify
