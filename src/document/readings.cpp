#include "document/readings.h"
#include "document/dictionary.h"
#include "document/japanesereading.h"
#include "document/markdown.h"
#include "storage/languagedata.h"
#include <unicode/ubrk.h>

namespace Readings {
namespace {
bool han(char32_t c) {
  return QChar::script(c) == QChar::Script_Han && QChar::category(c) == QChar::Letter_Other;
}
int category(char32_t c) {
  if (han(c)) return Han;
  if (QChar::isNumber(c)) return Digit;
  if (QChar::script(c) == QChar::Script_Latin) return Latin;
  if (QChar::script(c) == QChar::Script_Hiragana) return Hiragana;
  if (QChar::script(c) == QChar::Script_Katakana || c == U'ー') return Katakana;
  return QChar::isLetter(c) ? Other : Symbol;
}
bool kana(char32_t c) {
  return QChar::script(c) == QChar::Script_Hiragana || QChar::script(c) == QChar::Script_Katakana;
}

QSet<char32_t> hints(const QString &name) {
  QSet<char32_t> result;
  const QString path = LanguageData::path(QStringLiteral("readings"), name);
  QFile file(path);
  if (!path.isEmpty() && file.open(QIODevice::ReadOnly))
    for (auto ch : QString::fromUtf8(file.readAll()).toUcs4())
      result.insert(ch);
  return result;
}

// ICU boundaries are UTF-16 offsets. Resolve language before clipping to
// the selection and prevent a longer dictionary match crossing languages.
QBitArray japaneseRuns(QStringView text, const QList<uint> &points, Language requested,
                       const QList<Dictionary::NumberWord> &numbers) {
  if (requested != Language::Auto)
    return QBitArray(text.size(), requested == Language::Japanese);
  static const auto japanese = hints("variants.txt");
  static const auto simplified = hints("simplified.txt");
  const bool useJapanese = std::any_of(points.begin(), points.end(), [](char32_t c) {
    return kana(c) || japanese.contains(c);
  });
  QBitArray result(text.size(), useJapanese);
  if (!useJapanese) {
    // Resolve isolated dates and counts independently of adjacent prose.
    for (int i = 0; i < numbers.size();) {
      const int start = numbers[i].start;
      int end = start;
      while (i < numbers.size() && numbers[i].start == end)
        end += numbers[i++].length;
      if ((!start || !text.at(start-1).isLetter()) &&
          (end == text.size() || !text.at(end).isLetter()))
        result.fill(true, start, end);
    }
    return result;
  }
  if (std::none_of(points.begin(), points.end(), [](char32_t c) { return simplified.contains(c); }))
    return result;

  UErrorCode status = U_ZERO_ERROR;
  icu::LocalUBreakIteratorPointer words(ubrk_open(UBRK_WORD, "zh", text.utf16(), text.size(), &status));
  int start = 0, first = 0, last = 0;
  for (const auto ch : points) {
    const int end = start + (ch > 0xffff ? 2 : 1);
    if (simplified.contains(ch)) {
      while (U_SUCCESS(status) && last != UBRK_DONE && last <= start) {
        first = last;
        last = ubrk_next(words.getAlias());
      }
      if (last >= end)
        result.fill(false, first, last);
      else
        result.fill(false, start, end);
    }
    start = end;
  }
  return result;
}

struct Reading { int start, length; QString text; };

// A compound may have a different reading from its constituents (連濁).
// Only merge complete nominal tokens, never a fragment of a conjugation.
JapaneseReading::Token compound(const QList<uint> &points, int begin,
                                const QList<JapaneseReading::Token> &tokens, int at) {
  auto best = tokens.at(at);
  QByteArray key;
  const int limit = qMin(int(tokens.size()), at + Dictionary::readingLimit(true));
  for (int j = at; j < limit;) {
    const auto &part = tokens.at(j);
    if (!part.length || !part.lemma.isEmpty() || j + part.length > limit)
      break;
    for (int k = 0; k < part.length; ++k) {
      const char32_t c = points.at(begin + j + k);
      if (!han(c) && c != U'々')
        return best;
      key += QString::fromUcs4(&c, 1).toUtf8();
    }
    j += part.length;
    if (j - at > best.length) {
      const auto parts = Dictionary::readingParts(key, true);
      if (!parts.isEmpty())
        best = {j - at, parts, {}};
    }
  }
  return best;
}

QList<Reading> lookup(QStringView text, int offset, Language language, int categories) {
  QList<Reading> result;
  if (text.isEmpty())
    return result;
  const auto points = text.toUcs4();
  const auto numbers = language == Language::Chinese ? QList<Dictionary::NumberWord>()
                                                      : Dictionary::numberedWords(text, true);
  const auto languages = japaneseRuns(text, points, language, numbers);
  QList<int> positions{offset};
  for (char32_t c : points)
    positions.append(positions.last() + (c > 0xffff ? 2 : 1));
  auto append = [&](int i, int length, QByteArrayView aligned, bool lexical = false) {
    const auto parts = QString::fromUtf8(aligned).split(' ');
    for (int k = 0; k < length && k < parts.size(); ++k) {
      if (parts[k] == "." || parts[k] == "-")
        continue;
      int end = k + 1;
      while (end < length && end < parts.size() && parts[end] == "-")
        ++end;
      const int kind = QChar::isDigit(points[i+k]) ? (lexical ? Digit | Han : Digit) : Han;
      if (!(categories & kind))
        continue;
      result.append({positions[i+k], positions[i+end] - positions[i+k], parts[k]});
    }
  };
  int runStart = 0, runEnd = 0, nextNumber = 0;
  QList<JapaneseReading::Token> tokens;
  for (int i = 0; i < points.size();) {
    const bool japanese = languages.at(positions[i] - offset);
    while (nextNumber < numbers.size() && numbers[nextNumber].start < positions[i] - offset)
      ++nextNumber;
    if (japanese && nextNumber < numbers.size() && numbers[nextNumber].start == positions[i] - offset) {
      const auto &word = numbers.at(nextNumber++);
      int length = word.length;
      // A counter may also begin a longer dictionary compound. Keep its
      // numeric reading, but let the compound supply the remaining fields
      // when both sources agree on the boundary and the counter's sound.
      if (han(points[i+length-1]) && i+length < points.size() && han(points[i+length])) {
        const auto tail = word.parts.lastIndexOf(' ') + 1;
        const auto sound = QByteArrayView(word.parts).sliced(tail);
        QByteArray key;
        for (int j = i + length - 1; j < points.size() && han(points[j]) &&
             j < i + word.length - 1 + Dictionary::readingLimit(true) &&
             languages.at(positions[j] - offset); ++j) {
          const char32_t c = points[j];
          key += QString::fromUcs4(&c, 1).toUtf8();
          const auto compoundParts = Dictionary::readingParts(key, true);
          if (compoundParts.startsWith(sound) && compoundParts.size() > sound.size() &&
              compoundParts.at(sound.size()) == ' ') {
            --length;
            break;
          }
        }
      }
      append(i, length, word.parts, !word.headword.isEmpty());
      i += length;
      runEnd = i;
      tokens.clear();
      continue;
    }
    if (japanese && i >= runEnd) {
      runStart = runEnd = i;
      bool hasHan = false;
      while (runEnd < points.size() && languages.at(positions[runEnd] - offset) &&
             (nextNumber >= numbers.size() || positions[runEnd] - offset < numbers[nextNumber].start) &&
             (han(points[runEnd]) || kana(points[runEnd]) || points[runEnd] == U'ー' ||
              points[runEnd] == U'々' || QChar::isDigit(points[runEnd]))) {
        hasHan |= han(points[runEnd]);
        ++runEnd;
      }
      tokens.clear();
      if (hasHan)
        tokens = JapaneseReading::segment(points, runStart, runEnd);
    }
    auto token = japanese ? tokens.value(i - runStart) : JapaneseReading::Token{};
    if (token.length) {
      if (han(points[i]) && token.lemma.isEmpty())
        token = compound(points, runStart, tokens, i - runStart);
      if (!token.parts.isEmpty())
        append(i, token.length, token.parts);
      i += token.length;
      continue;
    }
    if (!han(points[i])) {
      ++i;
      continue;
    }
    const int limit = Dictionary::readingLimit(japanese);
    QByteArray word;
    QByteArrayView found;
    int consumed = 0;
    for (int j = i; j < points.size() && j < i + limit; ++j) {
      if (languages.at(positions[j] - offset) != japanese)
        break;
      if (japanese && j > i && tokens.value(j - runStart).length)
        break;
      char32_t ch = points[j];
      if (!han(ch) && !(japanese && (kana(ch) || ch == U'ー')))
        break;
      if (ch >= U'ァ' && ch <= U'ヶ')
        ch -= U'ァ' - U'ぁ';
      word += QString::fromUcs4(&ch, 1).toUtf8();
      const auto candidate = Dictionary::readingParts(word, japanese);
      if (!candidate.isEmpty()) {
        found = candidate;
        consumed = j - i + 1;
      }
    }
    if (!found.isEmpty())
      append(i, consumed, found);
    i += qMax(1, consumed);
  }
  return result;
}

// Use the surrounding word to disambiguate a selected syllable. No result
// may extend outside the selection, even when the full word is irregular.
void generate(QList<Reading> &result, const QString &text, int block, int from, int to,
              Language language, bool typed, int categories) {
  from -= block;
  to -= block;
  const auto selected = QStringView(text).mid(from, to - from);
  if (typed && !affectsReading(selected))
    return;
  const int left = qMax(0, from - 32);
  const int right = qMin(int(text.size()), to + 32);
  auto context = QStringView(text).mid(left, right - left);
  const auto notes = categories & (Han | Digit) ? lookup(context, left, language, categories) : QList<Reading>();
  int cursor = from;
  auto literal = [&](int end) {
    if (typed || cursor >= end)
      return;
    // Create independent, editable slots for words, kana and punctuation.
    static const QRegularExpression token(
        R"(\p{Latin}[\p{Latin}\p{M}]*|\p{N}+|\p{Hiragana}+|[\p{Katakana}ー]+|\X)");
    for (const auto &m : token.globalMatch(text.mid(cursor, end - cursor))) {
      if (!m.capturedView().trimmed().isEmpty() && (categories & category(m.captured().toUcs4().first())))
        result.append({block + cursor + int(m.capturedStart()), int(m.capturedLength()), m.captured()});
    }
  };
  for (const auto &r : notes) {
    if (r.start >= to || r.start + r.length <= from)
      continue;
    if (r.start < from || r.start + r.length > to) {
      const int start = qMax(from, r.start), end = qMin(to, r.start + r.length);
      literal(start);
      // Only a grouped Japanese reading can span a selection edge.
      const auto local = lookup(QStringView(text).mid(start, end - start), block + start, Language::Japanese, categories);
      result.append(local);
      cursor = end;
      continue;
    }
    literal(r.start);
    result.append({block + r.start, r.length, r.text});
    cursor = r.start + r.length;
  }
  literal(to);
}
} // namespace

bool affectsReading(QStringView text) {
  for (qsizetype i = 0; i < text.size(); ++i) {
    const auto c = text[i];
    if (c.isHighSurrogate() && i + 1 < text.size() && text[i+1].isLowSurrogate()) {
      if (han(QChar::surrogateToUcs4(c, text[++i])))
        return true;
    } else if (han(c.unicode()) || kana(c.unicode()) || c.isDigit()) {
      return true;
    }
  }
  return false;
}

bool annotate(const QTextCursor &selection, Language language, Action action, int categories) {
  if (!selection.hasSelection() || selection.hasComplexSelection())
    return false;
  auto *doc = selection.document();
  const bool typed = action == Action::Typed;
  if (typed)
    categories &= Han | Digit;
  const int start = selection.selectionStart(), end = selection.selectionEnd();
  QList<Reading> additions;
  QList<Markdown::FormatChange> removals;
  for (auto b = doc->findBlock(start); b.isValid() && b.position() < end; b = b.next()) {
    if (Markdown::code(b))
      continue;
    const auto text = b.text();
    int inputStart = start;
    const auto numbers = language == Language::Chinese ? QList<Dictionary::NumberWord>()
                                                        : Dictionary::numberedWords(text);
    if (typed) {
      for (const auto &word : numbers) {
        const int at = b.position() + word.start;
        if (at < start && at + word.length > start)
          inputStart = at;
      }
    }
    int run = -1, stop = -1;
    auto flush = [&] {
      if (run >= 0)
        generate(additions, text, b.position(), run, stop, language, typed, categories);
      run = stop = -1;
    };
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const int begin = frag.position(), last = begin + frag.length();
      auto f = frag.charFormat();
      // Context can cross the edited range, but only this session's
      // untouched automatic readings can be revised outside that range.
      const bool revisit = typed && f.boolProperty(Ruby::Generated) &&
                           begin < end + 32 && last > start - 32;
      const int from = revisit ? begin : qMax(inputStart, begin);
      const int to = revisit ? last : qMin(end, last);
      if (from >= to || !Markdown::supportsScriptFont(f))
        continue;
      if (f.hasProperty(Ruby::Reading)) {
        int kind = category(frag.text().toUcs4().first());
        if (kind == Digit && std::any_of(numbers.begin(), numbers.end(), [&](const auto &word) {
              return word.start <= begin - b.position() && begin - b.position() < word.start + word.length;
            }))
          kind |= Han;
        if (!revisit && (typed || action == Action::Add ||
            (action == Action::Replace && !(kind & categories))))
          continue;
        Ruby::clear(f);
        removals.append({from, to, f});
      }
      if (action == Action::Clear)
        continue;
      if (stop != from)
        flush();
      if (run < 0)
        run = from;
      stop = to;
    }
    flush();
  }
  if (additions.isEmpty() && removals.isEmpty())
    return false;
  QTextCursor edit(doc);
  edit.beginEditBlock();
  Markdown::setFormats(edit, removals);
  for (const auto &reading : additions) {
    edit.setPosition(reading.start);
    edit.setPosition(reading.start + reading.length, QTextCursor::KeepAnchor);
    Ruby::apply(edit, {reading.text, {}}, typed);
  }
  edit.endEditBlock();
  return true;
}
} // namespace Readings
