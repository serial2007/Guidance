#pragma once
#include "document/ruby.h"
#include <QAbstractTextDocumentLayout>
#include <QBitArray>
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

inline bool katakana(QChar ch) {
  return ch.script() == QChar::Script_Katakana || ch == u'ー' || ch == u'ｰ';
}

inline bool kana(QChar ch) {
  return ch.script() == QChar::Script_Hiragana || katakana(ch);
}

inline bool cjkLetter(QChar ch) {
  return ch.script() == QChar::Script_Han || kana(ch);
}

// A legal line break alone is not a spacing opportunity: Unicode permits
// wrapping after a hyphen or slash inside a word, URL or numeric range.
inline bool gap(const QString &text, int at, QTextBoundaryFinder &breaks) {
  const auto left = text.at(at - 1), right = text.at(at);
  // Most adjacent Latin letters and digits can never receive spacing.
  if (left.unicode() < 128 && left != ' ')
    return false;
  // Treat a katakana word, including long vowels and half-width voice
  // marks, as a unit even when Qt permits wrapping between its letters.
  if ((katakana(left) && katakana(right)) || left == u'ﾞ' || left == u'ﾟ' ||
      right == u'ﾞ' || right == u'ﾟ')
    return false;
  // Ruby bases own their width. Include kana around them, or a single
  // punctuation mark can receive the entire line's spare width.
  // Full-width punctuation takes the same tracking on its no-break side.
  // These are display offsets, not new line-break opportunities.
  if ((kana(left) && kana(right) && !right.isMark()) ||
      (cjkLetter(left) && fullWidthMark(right)) ||
      (fullWidthMark(left) && cjkLetter(right)))
    return true;
  if (right.isSpace() || right.isMark() || closingMark(right))
    return false;
  if (left != ' ' && !cjkLetter(left) && !fullWidthMark(left))
    return false;
  if (!breaks.isValid())
    breaks = QTextBoundaryFinder(QTextBoundaryFinder::Line, text);
  breaks.setPosition(at);
  return breaks.isAtBoundary();
}

// Each tab ends a fixed-width field. Only the final field can absorb
// extra width without moving tab stops or undoing a leading indent.
inline int fieldStart(const QString &text, const QTextLine &line) {
  const auto row = QStringView(text).mid(line.textStart(), line.textLength());
  return line.textStart() + row.lastIndexOf(u'\t') + 1;
}

// Layout positions include the input method's provisional text. Map block
// ranges onto that same coordinate space without mutating the document.
inline QString layoutText(const QTextBlock &block, int *preeditPos, int *preeditLength) {
  const auto *layout = block.layout();
  const QString preedit = layout ? layout->preeditAreaText() : QString();
  const int pos = layout ? qBound(0, layout->preeditAreaPosition(), int(block.text().size())) : 0;
  if (preeditPos)
    *preeditPos = preedit.isEmpty() ? -1 : pos;
  if (preeditLength)
    *preeditLength = preedit.size();
  return preedit.isEmpty() ? block.text() : block.text().left(pos) + preedit + block.text().mid(pos);
}

// Inline code uses absolute letter spacing for its column grid. Even
// the last character owns its full cell, including any trailing padding.
inline QBitArray fixedColumns(const QTextBlock &block, const QString &text,
                              int preeditPos, int preeditLength) {
  QBitArray base;
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto fragment = it.fragment();
    const auto f = fragment.charFormat();
    if (!f.hasProperty(Ruby::Reading) && !f.fontFixedPitch() && !f.hasProperty(QTextFormat::FontLetterSpacing) &&
        !f.hasProperty(QTextFormat::FontWordSpacing))
      continue;
    if (base.isEmpty())
      base.resize(block.length());
    const int from = fragment.position() - block.position();
    base.fill(true, from, from + fragment.length());
  }
  if (!preeditLength)
    return base;
  QBitArray fixed(text.size() + 1);
  for (int i = 0; !base.isEmpty() && i < block.length(); ++i) {
    const int mapped = i + (i >= preeditPos ? preeditLength : 0);
    if (base.testBit(i) && mapped < fixed.size())
      fixed.setBit(mapped);
  }
  fixed.fill(true, preeditPos, preeditPos + preeditLength);
  return fixed;
}

inline bool touchesPreedit(int gapIndex, int preeditPos, int preeditLength) {
  return preeditLength > 0 &&
         gapIndex + 1 >= preeditPos && gapIndex < preeditPos + preeditLength;
}

// If a CJK letter and its stop miss the line by less than half a
// cell, use the empty right side of the stop. Otherwise a one-pixel
// shortfall can add nearly two cells of tracking across the whole row.
inline bool fitClosingPair(QTextDocument *doc, const QTextBlock &block, int row, const QString &text,
                           const QBitArray &fixed) {
  auto *layout = block.layout();
  const int start = layout->lineAt(row).textStart();
  if (start + 1 >= text.size() || (!fixed.isEmpty() && fixed.testBit(start + 1)) ||
      !cjkLetter(text.at(start)) ||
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
  if (layout->lineCount() < 2)
    return;
  for (const auto &range : layout->formats())
    if (range.format.boolProperty(BreakSpacing))
      return;
  int preeditPos = -1, preeditLength = 0;
  const auto text = layoutText(block, &preeditPos, &preeditLength);
  const auto fixed = fixedColumns(block, text, preeditPos, preeditLength);
  const bool justify = layout->textOption().alignment().testFlag(Qt::AlignJustify);
  QTextBoundaryFinder breaks;
  for (int i = 1; i < layout->lineCount(); ++i) {
    if (justify && fitClosingPair(doc, block, i, text, fixed))
      continue;
    const int mark = layout->lineAt(i).textStart();
    if (mark >= text.size() || !closingMark(text.at(mark)))
      continue;
    const auto line = layout->lineAt(i - 1);
    const int start = fieldStart(text, line);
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
    for (int j = start; j < end; ++j) {
      if ((!fixed.isEmpty() && fixed.testBit(j)) ||
          touchesPreedit(j, preeditPos, preeditLength) || !gap(text, j + 1, breaks))
        continue;
      if (ranges.size() == original || ranges.last().start + ranges.last().length != j)
        ranges.append(QTextLayout::FormatRange{j, 0, {}});
      ++ranges.last().length;
      ++count;
    }
    if (!count) {
      // An overlong word has no gap. Pad its new line end only, never
      // spread the letters that stay together on the preceding line.
      const int prev = layout->previousCursorPosition(end);
      if (prev < start || (!fixed.isEmpty() && fixed.testBit(prev)) ||
          text.at(prev) == QChar::ObjectReplacementCharacter || text.at(prev) == '\t')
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
  if (layout->lineCount() < 2 || !block.blockFormat().alignment().testFlag(Qt::AlignJustify))
    return false;
  if (!layout->textOption().alignment().testFlag(Qt::AlignJustify))
    return false;
  int preeditPos = -1, preeditLength = 0;
  const auto text = layoutText(block, &preeditPos, &preeditLength);
  auto ranges = layout->formats();
  for (const auto &range : std::as_const(ranges))
    if (range.format.boolProperty(Spacing))
      return false;
  const int original = ranges.size();
  const auto fixed = fixedColumns(block, text, preeditPos, preeditLength);
  auto adjustable = [&](int at) { return fixed.isEmpty() || !fixed.testBit(at); };
  QTextBoundaryFinder breaks;
  bool slack = false;
  QVarLengthArray<int, 128> gaps;
  // With no word spaces Qt stretches every letter and digit. Allocate
  // the spare width explicitly, only at safe boundaries.
  for (int i = 0; i + 1 < layout->lineCount(); ++i) {
    const auto line = layout->lineAt(i);
    slack |= line.horizontalAdvance() != line.width();
    const int start = fieldStart(text, line);
    int end = line.textStart() + line.textLength();
    if (end <= start || end > text.size() || text.at(end - 1) == QChar::LineSeparator)
      continue;
    while (end > start && text.at(end - 1).isSpace())
      --end;
    if (end <= start)
      continue;
    // At a tight fit Qt can discover a negative right bearing only when
    // wrapping a second time. Leave room for the overhang of a final letter.
    const auto last = text.at(end - 1);
    const qreal bearing = last.isLetter() && last.script() != QChar::Script_Han ? 0.5 : 0.;
    const qreal spare = line.width() - qMax(line.naturalTextWidth(), line.horizontalAdvance() + bearing);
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
      if (adjustable(j) && !touchesPreedit(j, preeditPos, preeditLength) &&
          gap(text, j + 1, breaks))
        gaps.append(j);
    const int count = gaps.size();
    if (!count)
      continue;

    // Qt stores advances in 1/64 px. Round the line budget down once, then
    // round cumulative offsets to the nearest unit. Every prefix stays
    // within half a unit of its ideal position, without widening the line.
    const qint64 units = qint64(spare * 64);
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
    for (int index = 0; index < count; ++index) {
      const auto j = gaps.at(index);
      carry += remainder;
      const bool roundUp = carry >= count;
      if (roundUp)
        carry -= count;
      // A formatting boundary between kana drops pair kerning in some
      // Japanese fonts. Keep one tracking value throughout each run.
      const int extra = roundUp && !kana(text.at(j));
      // Keep both sides of a Latin space in the same shaping run. In
      // Times New Roman either "A " or " A" can be a kerning pair.
      if (text.at(j) == ' ' && j > start && (text.at(j - 1).script() == QChar::Script_Latin ||
                                            (text.at(j - 1).unicode() < 128 && text.at(j + 1).script() == QChar::Script_Latin))) {
        int from = j;
        while (from > start && adjustable(from - 1) && text.at(from - 1).script() == QChar::Script_Latin)
          --from;
        int to = j + 1;
        while (to < end && adjustable(to) && text.at(to).script() == QChar::Script_Latin) {
          ++to;
          if (index + 1 < count && gaps.at(index + 1) == to && text.at(to) == ' ') {
            ++index;
            ++to;
          }
        }
        QTextCharFormat word;
        word.setProperty(Spacing, true);
        word.setFontWordSpacing(base / 64.);
        ranges.append(QTextLayout::FormatRange{from, to - from, word});
        previous = -1;
        continue;
      }
      if (extra != previous || ranges.last().start + ranges.last().length != j)
        ranges.append(QTextLayout::FormatRange{j, 0, spacing[extra]});
      ++ranges.last().length;
      previous = extra;
    }
  }
  if (ranges.size() != original) {
    layout->setFormats(ranges);
    return true;
  }
  // Even lines without a single gap may already have cached Qt expansion
  // from a hit test. Exactly full rows have no expansion to discard.
  return slack;
}

// Keep the paragraph's alignment and line breaks. Only the display layout
// needs to stop Qt from spreading residual slack across letters and digits.
inline void finish(const QTextBlock &block) {
  auto *layout = block.layout();
  if (layout->lineCount() < 2 || !layout->textOption().alignment().testFlag(Qt::AlignJustify))
    return;
  auto option = layout->textOption();
  option.setAlignment(option.textDirection() == Qt::RightToLeft ? Qt::AlignRight : Qt::AlignLeft);
  layout->setTextOption(option);
}
} // namespace Justify
