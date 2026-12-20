#pragma once
#include <QAbstractTextDocumentLayout>
#include <QTextBlock>
#include <QTextBoundaryFinder>
#include <QTextDocument>
#include <QTextLayout>
#include <QVarLengthArray>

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

inline bool fullWidthMark(QChar ch) {
  const auto u = ch.unicode();
  return ch.isPunct() && ((u >= 0x3000 && u <= 0x303f) || (u >= 0xff01 && u <= 0xff65));
}

// A legal line break alone is not a spacing opportunity: Unicode permits
// wrapping after a hyphen or slash inside a word, URL or numeric range.
inline bool gap(const QString &text, int at, QTextBoundaryFinder &breaks) {
  const auto left = text.at(at - 1), right = text.at(at);
  // Full-width punctuation occupies one cell in Chinese prose. Its
  // no-break side still needs the same tracking as the surrounding Han.
  // These are display offsets, not new line-break opportunities.
  if ((left.script() == QChar::Script_Han && fullWidthMark(right)) ||
      (fullWidthMark(left) && right.script() == QChar::Script_Han))
    return true;
  if (right.isSpace() || right.isMark() || closingMark(right))
    return false;
  if (left != ' ' && left.script() != QChar::Script_Han && !fullWidthMark(left))
    return false;
  breaks.setPosition(at);
  return breaks.isAtBoundary();
}

// If a Han character and its stop miss the line by less than half a
// cell, use the empty right side of the stop. Otherwise a one-pixel
// shortfall can add nearly two cells of tracking across the whole row.
inline bool fitClosingPair(QTextDocument *doc, const QTextBlock &block, int row, const QString &text) {
  auto *layout = block.layout();
  const int start = layout->lineAt(row).textStart();
  if (start + 1 >= text.size() || text.at(start).script() != QChar::Script_Han ||
      !QStringView(u"，。、").contains(text.at(start + 1)))
    return false;
  const auto previous = layout->lineAt(row - 1);
  const auto room = previous.width() - previous.naturalTextWidth();
  if (room <= 0 || !start || text.at(start - 1) == QChar::LineSeparator)
    return false;
  const auto runs = layout->lineAt(row).glyphRuns(start + 1, 1);
  if (runs.size() != 1 || runs.first().glyphIndexes().size() != 1)
    return false;
  const auto &run = runs.first();
  const auto font = run.rawFont();
  const auto cell = font.advancesForGlyphIndexes(run.glyphIndexes()).value(0).x();
  // Some fonts centre punctuation. Never trim into its ink.
  if (cell <= 0 || room < cell * 1.5 - 0.5 || font.boundingRect(run.glyphIndexes().first()).right() > cell / 2)
    return false;
  auto ranges = layout->formats();
  auto apply = [&] {
    layout->setFormats(ranges);
    doc->markContentsDirty(block.position(), block.length());
    doc->documentLayout()->blockBoundingRect(block);
  };
  QTextCharFormat format;
  format.setProperty(BreakSpacing, true);
  format.setFontLetterSpacingType(QFont::AbsoluteSpacing);
  format.setFontLetterSpacing(-qFloor(cell * 32) / 64.);
  ranges.append(QTextLayout::FormatRange{start + 1, 1, format});
  apply();
  const auto line = layout->lineAt(row - 1);
  int end = line.textStart() + line.textLength();
  while (end > start + 2 && text.at(end - 1) == ' ')
    --end;
  if (end == start + 2)
    return true;
  // A font change, list indent or a second mark can invalidate the estimate.
  ranges.removeLast();
  apply();
  return false;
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
  const bool justify = layout->textOption().alignment().testFlag(Qt::AlignJustify) && !text.contains('\t');
  QTextBoundaryFinder breaks;
  for (int i = 1; i < layout->lineCount(); ++i) {
    if (justify && fitClosingPair(doc, block, i, text))
      continue;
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
  QVarLengthArray<int, 128> gaps;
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
      if (r.start < end && r.start + r.length > start && r.format.boolProperty(BreakSpacing) &&
          r.format.fontLetterSpacing() >= 0) {
        adjusted = true;
        break;
      }
    }
    if (adjusted)
      continue;
    gaps.clear();
    for (int j = start; j + 1 < end; ++j)
      if (gap(text, j + 1, breaks))
        gaps.append(j);
    const int count = gaps.size();
    if (!count)
      continue;

    // Qt stores advances in 1/64 px. Round the line budget down once, then
    // round cumulative offsets to the nearest unit. Every prefix stays
    // within half a unit of its ideal position, without widening the line.
    const qint64 units = qint64(qMin(spare, count * line.ascent() / 3) * 64);
    const auto base = units / count;
    const int remainder = units % count;
    QTextCharFormat spacing[2];
    for (int k = 0; k < 2; ++k) {
      spacing[k].setProperty(Spacing, true);
      spacing[k].setFontLetterSpacingType(QFont::AbsoluteSpacing);
      spacing[k].setFontLetterSpacing((base + k) / 64.0);
    }
    int carry = count / 2;
    int previous = -1;
    for (int j : std::as_const(gaps)) {
      carry += remainder;
      const int extra = carry >= count;
      if (extra)
        carry -= count;
      // Applying letter spacing to the space alone splits the shaping
      // run. Times New Roman then loses the kerning of "A " in "DMA ",
      // which can push a Han character onto the next line. Include the
      // word in a word-spacing range so only the gap grows.
      if (text.at(j) == ' ' && j > start && text.at(j - 1).script() == QChar::Script_Latin) {
        int from = j - 1;
        while (from > start && text.at(from - 1).script() == QChar::Script_Latin)
          --from;
        QTextCharFormat word;
        word.setProperty(Spacing, true);
        word.setFontWordSpacing((base + extra) / 64.0);
        ranges.append(QTextLayout::FormatRange{from, j + 1 - from, word});
        previous = -1;
        continue;
      }
      if (extra != previous || ranges.last().start + ranges.last().length != j)
        ranges.append(QTextLayout::FormatRange{j, 0, spacing[extra]});
      ++ranges.last().length;
      previous = extra;
    }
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
