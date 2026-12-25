#include "document/dictionary.h"
#include "document/japanesereading.h"
#include "storage/languagedata.h"
#include <QFile>
#include <QHash>
#include <QVector>
#include <unicode/ubrk.h>

namespace Dictionary {
namespace {
struct Info {
  QString reading;
  QString pos;
  QString gloss;
};

// Compact UTF-8 table index shared by the reading and gloss tables.
class Table {
  QByteArray data;
  QVector<int> offsets;
  int limit = 0;
public:
  explicit Table(const QString &path) {
    if (path.isEmpty())
      return;
    QFile file(path);
    if (!file.open(QIODevice::ReadOnly))
      return;
    data = qUncompress(file.readAll());
    for (int pos = 0; pos < data.size();) {
      const int tab = data.indexOf('\t', pos);
      const int end = data.indexOf('\n', tab);
      if (tab < pos || end < 0)
        break;
      offsets.append(pos);
      limit = qMax(limit, (tab - pos) / 3);
      pos = end + 1;
    }
  }
  QByteArrayView lookup(QByteArrayView key) const {
    const QByteArrayView bytes(data);
    auto word = [bytes](int pos) { return bytes.sliced(pos, bytes.indexOf('\t', pos) - pos); };
    auto it = std::lower_bound(offsets.cbegin(), offsets.cend(), key,
                               [&](int pos, QByteArrayView needle) { return word(pos) < needle; });
    if (it == offsets.cend() || word(*it) != key)
      return {};
    const int start = *it + key.size() + 1;
    return bytes.sliced(start, bytes.indexOf('\n', start) - start);
  }
  bool contains(QStringView word) const {
    return !lookup(word.toUtf8()).isEmpty();
  }
  int maxLength() const { return limit; }
};

const Table &readingTable(bool japanese = true) {
  if (!japanese) {
    static const Table zh(LanguageData::path(QStringLiteral("readings"), QStringLiteral("zh.z")));
    return zh;
  }
  static const Table table(
      LanguageData::path(QStringLiteral("readings"), QStringLiteral("ja.z")));
  return table;
}

const Table &extraTable() {
  static const Table table(
      LanguageData::path(QStringLiteral("readings"), QStringLiteral("ja-zh-extra.z")));
  return table;
}

const Table &numberTable() {
  static const Table table(LanguageData::path("readings", "ja-numbers.z"));
  return table;
}

const Table &countTable() {
  static const Table table(LanguageData::path("readings", "ja-counts.z"));
  return table;
}

const Table &aliasTable() {
  static const Table table(
      LanguageData::path(QStringLiteral("readings"), QStringLiteral("ja-zh-alias.z")));
  return table;
}

const Table &readingMapTable() {
  static const Table table(
      LanguageData::path(QStringLiteral("readings"), QStringLiteral("ja-zh-reading.z")));
  return table;
}

const Table &englishTable() {
  static const Table table(
      LanguageData::path(QStringLiteral("readings"), QStringLiteral("en-zh.z")));
  return table;
}

const Table &englishFormsTable() {
  static const Table table(
      LanguageData::path(QStringLiteral("readings"), QStringLiteral("en-forms.z")));
  return table;
}

QString readingFromTable(QStringView word) {
  const auto found = readingTable().lookup(word.toUtf8());
  if (found.isEmpty())
    return {};
  const auto parts = QString::fromUtf8(found).split(' ');
  const auto points = word.toUcs4();
  QString out;
  out.reserve(word.size() * 2);
  for (int i = 0; i < points.size(); ++i) {
    const QString part = i < parts.size() ? parts[i] : QString();
    if (part == "." || part.isEmpty())
      out += QChar::fromUcs4(points[i]);
    else if (part != "-") // Previous field already contains the entire group.
      out += part;
  }
  return out;
}

QHash<QString, Info> loadGlosses() {
  QHash<QString, Info> result;
  const QString path =
      LanguageData::path(QStringLiteral("readings"), QStringLiteral("ja-zh.z"));
  if (path.isEmpty())
    return result;
  QFile file(path);
  if (!file.open(QIODevice::ReadOnly))
    return result;
  const QByteArray data = qUncompress(file.readAll());
  for (int pos = 0; pos < data.size();) {
    const int end = data.indexOf('\n', pos);
    if (end < 0)
      break;
    const QList<QByteArray> fields = data.mid(pos, end - pos).split('\t');
    if (!fields.isEmpty() && !fields.first().isEmpty()) {
      Info info;
      if (fields.size() > 1)
        info.reading = QString::fromUtf8(fields[1]);
      if (fields.size() > 2)
        info.pos = QString::fromUtf8(fields[2]);
      if (fields.size() > 3)
        info.gloss = QString::fromUtf8(fields[3]);
      result.insert(QString::fromUtf8(fields[0]), info);
    }
    pos = end + 1;
  }
  return result;
}

const QHash<QString, Info> &glosses() {
  static const QHash<QString, Info> table = loadGlosses();
  return table;
}

Info parseFields(QByteArrayView data, bool unescapeNewlines = false);

bool extraInfo(QStringView word, Info *out = nullptr) {
  const QByteArrayView data = extraTable().lookup(word.toUtf8());
  if (data.isEmpty())
    return false;
  if (out)
    *out = parseFields(data);
  return true;
}

bool infoFor(const QString &word, Info *out = nullptr) {
  const auto it = glosses().constFind(word);
  if (it != glosses().cend()) {
    if (out)
      *out = *it;
    return true;
  }
  return extraInfo(word, out);
}

Info parseFields(QByteArrayView data, bool unescapeNewlines) {
  Info info;
  const qsizetype first = data.indexOf('\t');
  const qsizetype second = first < 0 ? -1 : data.indexOf('\t', first + 1);
  const qsizetype third = second < 0 ? -1 : data.indexOf('\t', second + 1);
  auto field = [&](qsizetype start, qsizetype end) {
    if (start < 0 || end < start)
      return QString();
    return QString::fromUtf8(data.constData() + start, int(end - start));
  };
  info.reading = field(0, first < 0 ? data.size() : first);
  info.pos = first < 0 ? QString() : field(first + 1, second < 0 ? data.size() : second);
  info.gloss = second < 0 ? QString() : field(second + 1, third < 0 ? data.size() : third);
  if (unescapeNewlines)
    info.gloss.replace(QStringLiteral("\\n"), QStringLiteral("\n"));
  return info;
}

bool englishInfo(QStringView word, Info *out = nullptr) {
  const QString lower = word.toString().toLower();
  const QByteArrayView data = englishTable().lookup(lower.toUtf8());
  if (data.isEmpty())
    return false;
  if (out)
    *out = parseFields(data, true);
  return true;
}

QString englishFormBase(const QString &lower) {
  const QByteArrayView data = englishFormsTable().lookup(lower.toUtf8());
  return data.isEmpty() ? QString()
                        : QString::fromUtf8(data.constData(), int(data.size()));
}

bool isWordChar(QChar ch) {
  return ch.isLetterOrNumber() || ch.category() == QChar::Mark_NonSpacing ||
         ch == QChar(0x30FC) || ch == QChar(0x3005) || ch == QChar(0x309D) ||
         ch == QChar(0x309E);
}

bool startsWithKana(QStringView word) {
  for (QChar ch : word) {
    if (ch == QChar(0x30FC) || ch == QChar(0x3005))
      continue;
    return QChar::script(ch.unicode()) == QChar::Script_Hiragana ||
           QChar::script(ch.unicode()) == QChar::Script_Katakana;
  }
  return true;
}

QString hiraganaKey(QStringView word) {
  QString out;
  out.reserve(word.size());
  for (QChar ch : word) {
    const ushort u = ch.unicode();
    out += (u >= 0x30a1 && u <= 0x30f6) ? QChar(u - 0x60) : ch;
  }
  return out;
}

bool kanaOnly(QStringView word) {
  if (word.isEmpty())
    return false;
  for (QChar ch : word) {
    const ushort u = ch.unicode();
    const bool kana = (u >= 0x3041 && u <= 0x3096) || (u >= 0x30a1 && u <= 0x30f6) ||
                      u == 0x30fc;
    if (!kana)
      return false;
  }
  return true;
}

bool latinLetter(QChar ch) {
  const ushort u = ch.unicode();
  return (u >= 'A' && u <= 'Z') || (u >= 'a' && u <= 'z');
}

bool englishWordChar(QChar ch) {
  return latinLetter(ch) || ch == QChar('\'') || ch == QChar(0x2019) || ch == QChar('-');
}

bool englishWordSelection(QStringView word) {
  if (word.isEmpty())
    return false;
  bool letter = false;
  for (QChar ch : word) {
    if (latinLetter(ch))
      letter = true;
    else if (!englishWordChar(ch))
      return false;
  }
  return letter;
}

DictionaryEntry lookupEnglish(QStringView text, int start, int length) {
  DictionaryEntry entry;
  entry.surface = text.mid(start, length).toString();
  entry.start = start;
  entry.length = length;
  const QString lower = entry.surface.toLower();
  QString base;
  auto accept = [&](const QString &candidate) {
    QString value = candidate;
    const QString form = englishFormBase(candidate);
    if (!form.isEmpty() && englishInfo(form))
      value = form;
    if (!englishInfo(value))
      return false;
    base = value;
    return true;
  };
  if (accept(lower)) {
    // exact headword or a form listed in ECDICT's exchange column
  } else {
    QStringList candidates;
    auto add = [&](const QString &candidate) {
      if (candidate.size() >= 1 && candidate.size() < lower.size() &&
          !candidates.contains(candidate))
        candidates.append(candidate);
    };
    auto doubled = [&](const QString &stem) {
      if (stem.size() >= 2 && stem.at(stem.size() - 1) == stem.at(stem.size() - 2))
        add(stem.left(stem.size() - 1));
    };
    if (lower.endsWith(QStringLiteral("'s")) || lower.endsWith(QChar(0x2019) + QStringLiteral("s")))
      add(lower.left(lower.size() - 2));
    if (lower.endsWith(QStringLiteral("ies")) && lower.size() > 3)
      add(lower.left(lower.size() - 3) + QStringLiteral("y"));
    if (lower.endsWith(QStringLiteral("ied")) && lower.size() > 3)
      add(lower.left(lower.size() - 3) + QStringLiteral("y"));
    if (lower.endsWith(QStringLiteral("es")) && lower.size() > 2) {
      add(lower.left(lower.size() - 2));
      add(lower.left(lower.size() - 1));
    }
    if (lower.endsWith(QLatin1Char('s')) && !lower.endsWith(QStringLiteral("ss")) &&
        lower.size() > 1)
      add(lower.left(lower.size() - 1));
    if (lower.endsWith(QStringLiteral("ed")) && lower.size() > 2) {
      const QString stem = lower.left(lower.size() - 2);
      add(stem);
      doubled(stem);
      add(stem + QStringLiteral("e"));
    }
    if (lower.endsWith(QStringLiteral("ing")) && lower.size() > 3) {
      const QString stem = lower.left(lower.size() - 3);
      add(stem);
      doubled(stem);
      add(stem + QStringLiteral("e"));
    }
    if (lower.endsWith(QStringLiteral("ier")) && lower.size() > 3)
      add(lower.left(lower.size() - 3) + QStringLiteral("y"));
    if (lower.endsWith(QStringLiteral("iest")) && lower.size() > 4)
      add(lower.left(lower.size() - 4) + QStringLiteral("y"));
    if (lower.endsWith(QStringLiteral("er")) && lower.size() > 2) {
      const QString stem = lower.left(lower.size() - 2);
      add(stem);
      doubled(stem);
      add(stem + QStringLiteral("e"));
    }
    if (lower.endsWith(QStringLiteral("est")) && lower.size() > 3) {
      const QString stem = lower.left(lower.size() - 3);
      add(stem);
      doubled(stem);
      add(stem + QStringLiteral("e"));
    }
    if (lower.endsWith(QStringLiteral("ily")) && lower.size() > 3)
      add(lower.left(lower.size() - 3) + QStringLiteral("y"));
    if (lower.endsWith(QStringLiteral("ly")) && lower.size() > 2)
      add(lower.left(lower.size() - 2));
    for (const QString &candidate : std::as_const(candidates))
      if (accept(candidate))
        break;
  }
  if (base.isEmpty())
    return entry;
  Info info;
  englishInfo(base, &info);
  entry.headword = base;
  entry.reading = info.reading;
  entry.pos = info.pos;
  entry.gloss = info.gloss;
  entry.found = true;
  entry.hasGloss = true;
  entry.deinflected = lower != base;
  return entry;
}

QByteArrayView mappedTarget(const QString &word) {
  QByteArrayView target;
  if (kanaOnly(word))
    target = readingMapTable().lookup(hiraganaKey(word).toUtf8());
  if (target.isEmpty())
    target = aliasTable().lookup(word.toUtf8());
  return target;
}

DictionaryEntry entryFor(const QString &surface, QString base, int start) {
  Info info;
  bool hasGloss = infoFor(base, &info);
  if (!hasGloss && base.size() > 1) {
    const auto mapped = mappedTarget(base);
    if (!mapped.isEmpty() && infoFor(QString::fromUtf8(mapped), &info)) {
      base = QString::fromUtf8(mapped);
      hasGloss = true;
    }
  }
  if (!hasGloss && !readingTable().contains(base))
    return {};
  DictionaryEntry entry;
  entry.start = start;
  entry.length = surface.size();
  entry.surface = surface;
  entry.headword = base;
  entry.found = true;
  entry.deinflected = surface != base;
  entry.hasGloss = hasGloss;
  entry.gloss = info.gloss;
  entry.pos = info.pos;
  entry.reading = info.reading;
  if (entry.reading.isEmpty())
    entry.reading = readingFromTable(base);
  if (entry.reading.isEmpty() && startsWithKana(base))
    entry.reading = base;
  // Remove readings that only repeat the headword (common for kana words).
  if (entry.reading == base)
    entry.reading.clear();
  return entry;
}

DictionaryEntry japaneseWord(QStringView run, int offset, int target, bool selected) {
  using JapaneseReading::Role;
  const auto whole = run.toString();
  const auto points = run.toUcs4();
  const auto tokens = JapaneseReading::segment(points, 0, points.size());
  // A full kana alias beats unrelated short tokens, but not a complete
  // inflection. Reverse lookup alone cannot distinguish these homophones.
  if (kanaOnly(run) && run.size() > 1) {
    const auto direct = entryFor(whole, whole, offset);
    if (direct.hasGloss && direct.headword != whole &&
        (direct.pos.contains("名词") || direct.pos == "名")) {
      int end = tokens.isEmpty() || tokens.first().lemma.isEmpty() ? 0 : tokens.first().length;
      if (end && end < tokens.size() && tokens[end].role == Role::Ending)
        end += tokens[end].length;
      if (!end || end < tokens.size())
        return direct;
    }
  }
  QList<int> positions{0};
  for (uint c : points)
    positions.append(positions.last() + (c > 0xffff ? 2 : 1));

  // The token containing the cursor and its attached endings share a
  // headword. A non-independent verb can follow a connective or verbal noun.
  DictionaryEntry fallback;
  for (int i = 0; i < tokens.size();) {
    const auto &root = tokens.at(i);
    int end = i + qMax(1, root.length);
    const bool verbal = root.role == Role::VerbalNoun;
    if (!root.lemma.isEmpty() || verbal) {
      bool dependent = verbal;
      while (end < tokens.size()) {
        const auto &next = tokens.at(end);
        if (!next.length || (next.role != Role::Ending &&
            !(dependent && next.role == Role::Dependent && next.parts.isEmpty())))
          break;
        dependent = next.role == Role::Ending;
        end += next.length;
      }
    }
    if (target < positions.at(end)) {
      const int start = positions.at(i);
      if (!selected || (!start && end == tokens.size())) {
        const auto surface = run.mid(start, positions.at(end) - start).toString();
        const auto base = root.lemma.isEmpty() ? run.mid(start, positions.at(i + root.length) - start).toString()
                                               : QString::fromUtf8(root.lemma);
        if (root.length)
          fallback = entryFor(surface, base, offset + start);
        if (!root.lemma.isEmpty() && kanaOnly(base) && fallback.headword != base &&
            !fallback.pos.contains("动") && !fallback.pos.contains("形") &&
            !fallback.pos.contains("段") && !fallback.pos.contains("変"))
          fallback = entryFor(surface, surface, offset + start);
        if (fallback.hasGloss && (!root.lemma.isEmpty() || end > i + root.length))
          return fallback;
      }
      break;
    }
    i = end;
  }
  // Preserve whole spelling and reading aliases, including words absent
  // from UniDic. Never shorten a selection to make a different word match.
  if (selected || !fallback.hasGloss || (fallback.length < run.size() && fallback.headword == fallback.surface)) {
    auto exact = entryFor(whole, whole, offset);
    if (exact.hasGloss || selected || !fallback.found)
      return exact;
  }
  return fallback;
}

QString fallbackSurface(QStringView text, int target, int *startOut = nullptr,
                        int *lengthOut = nullptr) {
  const QString copy = text.toString();
  UErrorCode status = U_ZERO_ERROR;
  icu::LocalUBreakIteratorPointer words(
      ubrk_open(UBRK_WORD, "ja", reinterpret_cast<const UChar *>(copy.utf16()),
                copy.size(), &status));
  if (U_SUCCESS(status)) {
    int start = ubrk_first(words.getAlias());
    while (start != UBRK_DONE) {
      const int end = ubrk_next(words.getAlias());
      if (end == UBRK_DONE)
        break;
      if (start <= target && target < end) {
        const QString segment = copy.mid(start, end - start);
        if (!segment.trimmed().isEmpty()) {
          if (startOut)
            *startOut = start;
          if (lengthOut)
            *lengthOut = end - start;
          return segment;
        }
        break;
      }
      start = end;
    }
  }
  int begin = target, finish = target + 1;
  while (begin > 0 && isWordChar(text.at(begin - 1)) && finish - begin < 12)
    --begin;
  while (finish < text.size() && isWordChar(text.at(finish)) && finish - begin < 12)
    ++finish;
  if (startOut)
    *startOut = begin;
  if (lengthOut)
    *lengthOut = finish - begin;
  return text.mid(begin, finish - begin).toString();
}

DictionaryEntry lookupAt(QStringView text, int target) {
  if (latinLetter(text.at(target))) {
    int begin = target, end = target + 1;
    while (begin > 0 && englishWordChar(text.at(begin - 1)))
      --begin;
    while (end < text.size() && englishWordChar(text.at(end)))
      ++end;
    while (begin < target && !latinLetter(text.at(begin)))
      ++begin;
    while (end > target + 1 && !latinLetter(text.at(end - 1)))
      --end;
    return lookupEnglish(text, begin, end - begin);
  }
  constexpr int maxLength = 32;
  int begin = target, end = target + 1;
  while (begin > 0 && target - begin + 1 < maxLength && isWordChar(text.at(begin - 1)))
    --begin;
  while (end < text.size() && end - target < maxLength && isWordChar(text.at(end)))
    ++end;
  const auto run = text.mid(begin, end - begin);
  for (const auto &word : numberedWords(run)) {
    const int i = begin + word.start;
    if (target < i || target >= i + word.length)
      continue;
    const auto surface = text.mid(i, word.length).toString();
    auto entry = entryFor(surface, QString::fromUtf8(word.headword), i);
    if (entry.hasGloss) {
      entry.headword = surface;
      entry.deinflected = false;
      return entry;
    }
    break;
  }
  return japaneseWord(run, begin, target - begin, false);
}
} // namespace

DictionaryEntry lookup(QStringView text, int position, int selectionStart, int selectionEnd) {
  DictionaryEntry empty;
  if (text.isEmpty())
    return empty;
  // A selection is looked up as a whole. Never fall back to guessing a word
  // at the selection edge: a whole selected sentence has no single headword.
  if (selectionStart >= 0 && selectionEnd > selectionStart) {
    const QString selected =
        text.mid(selectionStart, selectionEnd - selectionStart).trimmed().toString();
    int lead = selectionStart;
    while (lead < selectionEnd && text.at(lead).isSpace())
      ++lead;
    if (selected.isEmpty() || selected.size() > 24) {
      DictionaryEntry entry;
      entry.start = lead;
      entry.length = selected.size();
      return entry;
    }
    if (englishWordSelection(selected)) {
      DictionaryEntry entry = lookupEnglish(text, lead, selected.size());
      entry.start = lead;
      entry.length = selected.size();
      return entry;
    }
    const auto numbers = numberedWords(selected);
    if (!numbers.isEmpty() && numbers.first().length == selected.size()) {
      auto entry = entryFor(selected, QString::fromUtf8(numbers.first().headword), lead);
      entry.headword = selected;
      entry.deinflected = false;
      return entry;
    }
    auto entry = japaneseWord(selected, lead, 0, true);
    entry.surface = selected;
    entry.start = lead;
    entry.length = selected.size();
    return entry;
  }
  // Resolve the side of the insertion point before choosing a dictionary.
  // A space after an English word must not send it to the Japanese matcher.
  position = qBound(0, position, int(text.size()));
  int target = -1;
  for (const int probe : {position - 1, position}) {
    if (probe < 0 || probe >= text.size() || !isWordChar(text.at(probe)))
      continue;
    if (empty.start <= probe && probe < empty.start + empty.length)
      continue;
    auto entry = lookupAt(text, probe);
    if (entry.found)
      return entry;
    if (target < 0) {
      target = probe;
      empty = entry;
    }
  }
  if (target < 0 || !empty.surface.isEmpty())
    return empty;
  DictionaryEntry entry;
  entry.surface = fallbackSurface(text, target, &entry.start, &entry.length);
  entry.found = false;
  entry.reading = readingFromTable(entry.surface);
  if (entry.reading == entry.surface)
    entry.reading.clear();
  return entry;
}

int readingLimit(bool japanese) {
  return readingTable(japanese).maxLength();
}

QByteArrayView readingParts(QByteArrayView key, bool japanese) {
  return readingTable(japanese).lookup(key);
}

static QByteArray countParts(QStringView digits, QStringView suffix) {
  const auto &table = countTable();
  // Japanese groups places in fours. Attach a large-unit marker to the
  // last nonzero component of its group, and a counter only at the end.
  QByteArray prefix;
  QByteArray last;
  for (int i = 0; i < digits.size(); ++i) {
    const int value = digits.at(i).digitValue();
    const int power = digits.size() - i - 1;
    if (value || (last.isEmpty() && !power)) {
      if (!last.isEmpty()) {
        const auto part = table.lookup(last);
        if (part.isEmpty())
          return {};
        prefix += part;
      }
      last = QByteArray::number(value) + QByteArray(power % 4, '0');
    }
    if (power && power % 4 == 0 && !last.isEmpty() && !last.contains('e'))
      last += "e" + QByteArray::number(power);
  }
  int limit = 0;
  while (limit < suffix.size() && limit < table.maxLength() &&
         suffix.at(limit).isLetter() && !latinLetter(suffix.at(limit)))
    ++limit;
  for (int n = limit; n >= 0; --n) {
    const auto part = table.lookup(last + suffix.left(n).toUtf8());
    if (part.isEmpty())
      continue;
    const auto split = n ? part.indexOf(' ') : part.size();
    if (split < 0)
      continue;
    return prefix + part.first(split).toByteArray() + QByteArray(" -").repeated(digits.size() - 1)
        + part.sliced(split).toByteArray();
  }
  return {};
}

QList<NumberWord> numberedWords(QStringView text, bool productive) {
  QList<NumberWord> result;
  if (std::none_of(text.begin(), text.end(), [](QChar c) { return c.isDigit(); }))
    return result;
  auto normalized = text.toString();
  for (auto &c : normalized)
    if (c.isDigit())
      c = QChar('0' + c.digitValue());
  const auto &table = numberTable();
  const QStringView run(normalized);
  int consumed = 0;
  for (int at = 0; at < run.size();) {
    if (!run.at(at).isDigit()) {
      ++at;
      continue;
    }
    const int digit = at;
    while (at < run.size() && run.at(at).isDigit())
      ++at;
    // Never accept a prefix or suffix of an uninterrupted decimal number.
    int begin = digit, end = at;
    while (begin > consumed && digit - begin < table.maxLength() && run.at(begin-1).isLetter())
      --begin;
    while (end < run.size() && end - at < table.maxLength() && isWordChar(run.at(end)))
      ++end;
    NumberWord best{digit, 0, {}, {}};
    for (int i = begin; i <= digit; ++i) {
      for (int j = end; j >= at && j - i > best.length; --j) {
        if (j < run.size() && run.at(j).isDigit() && run.at(j-1).isDigit())
          continue;
        const auto row = table.lookup(run.mid(i, j-i).toUtf8());
        const auto tab = row.indexOf('\t');
        if (tab > 0) {
          best = {i, j-i, row.first(tab), row.sliced(tab+1).toByteArray()};
          break;
        }
      }
    }
    if (productive && !best.length) {
      auto parts = countParts(run.mid(digit, at-digit), run.sliced(at));
      if (!parts.isEmpty())
        best = {digit, int(parts.count(' ')) + 1, {}, std::move(parts)};
    }
    if (best.length) {
      consumed = at = best.start + best.length;
      result.append(std::move(best));
    } else {
      consumed = at;
    }
  }
  return result;
}

QString readingFor(QStringView word) {
  QString reading = readingFromTable(word);
  if (reading.isEmpty()) {
    Info info;
    if (infoFor(word.toString(), &info))
      reading = info.reading;
  }
  if (reading == word)
    reading.clear();
  return reading;
}

void warmUp() {
  glosses();
  readingTable();
  extraTable();
  aliasTable();
  readingMapTable();
  englishTable();
  englishFormsTable();
  numberTable();
  countTable();
  JapaneseReading::segment({}, 0, 0);
}
} // namespace Dictionary
