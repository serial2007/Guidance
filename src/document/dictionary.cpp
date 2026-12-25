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
  QByteArrayView lookup(QByteArrayView key, bool *longer = nullptr) const {
    if (longer)
      *longer = false;
    const QByteArrayView bytes(data);
    auto word = [bytes](int pos) { return bytes.sliced(pos, bytes.indexOf('\t', pos) - pos); };
    auto it = std::lower_bound(offsets.cbegin(), offsets.cend(), key,
                               [&](int pos, QByteArrayView needle) { return word(pos) < needle; });
    if (it == offsets.cend())
      return {};
    const bool exact = word(*it) == key;
    if (longer) {
      const auto next = it + int(exact);
      *longer = next != offsets.cend() && word(*next).startsWith(key);
    }
    if (!exact)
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

QString alignedReading(QStringView word, QByteArrayView found) {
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

QString readingFromTable(QStringView word) {
  return alignedReading(word, readingTable().lookup(word.toUtf8()));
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

constexpr bool matchesLookup(int start, int end, int target, int selectionLength) {
  return start <= target && target < end &&
         (!selectionLength || (target == start && selectionLength == end - start));
}
static_assert(matchesLookup(2, 5, 4, 0) && !matchesLookup(2, 5, 5, 0) &&
              matchesLookup(2, 5, 2, 3) && !matchesLookup(2, 5, 2, 2) &&
              !matchesLookup(2, 5, 3, 2));

DictionaryEntry japaneseWord(QStringView run, int offset, int target, int selectionLength,
                             uint preceding) {
  using JapaneseReading::Role;
  auto points = run.toUcs4();
  // Match the annotator's view of the character just outside this run.
  // It can condition the first reading but is never part of the hit.
  const int begin = preceding != 0;
  if (begin)
    points.prepend(preceding);
  const auto numbers = numberedWords(run, true);
  const auto tokens = japaneseTokens(points, begin, points.size(), numbers, 0);
  const auto whole = run.toString();
  const bool allowWhole = matchesLookup(0, run.size(), target, selectionLength);
  // A full kana alias beats unrelated short tokens, but not a complete
  // inflection. Reverse lookup alone cannot distinguish these homophones.
  if (allowWhole && kanaOnly(run) && run.size() > 1) {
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
  for (int i = begin; i < points.size(); ++i)
    positions.append(positions.last() + (points.at(i) > 0xffff ? 2 : 1));

  // Use exactly the ruby fields of the chosen path, including attached
  // endings. Keep the headword's citation reading separate.
  auto withReading = [&](DictionaryEntry entry, int first, int end) {
    if (!entry.found || kanaOnly(entry.surface))
      return entry;
    QString sound;
    for (int j = first; j < end;) {
      const auto &token = tokens.at(j);
      const int stop = j + qMax(1, token.length);
      auto word = run.mid(positions[j], positions[stop] - positions[j]);
      if (!token.parts.isEmpty())
        sound += alignedReading(word, token.parts);
      else if (kanaOnly(word))
        sound += word;
      else
        return entry;
      j = stop;
    }
    entry.surfaceReading = sound;
    return entry;
  };

  // A verbal noun only takes verb endings once a dependent verb follows it.
  // A connective can in turn introduce another dependent verb.
  auto withEndings = [&](int i) {
    const auto &root = tokens.at(i);
    int end = i + qMax(1, root.length);
    auto takeDependent = [&] {
      if (end >= tokens.size())
        return false;
      const auto &next = tokens.at(end);
      if (!next.length || next.role != Role::Dependent || !next.parts.isEmpty())
        return false;
      end += next.length;
      return true;
    };
    if (root.lemma.isEmpty() && (root.role != Role::VerbalNoun || !takeDependent()))
      return end;
    while (end < tokens.size() && tokens.at(end).role == Role::Ending && tokens.at(end).length) {
      end += tokens.at(end).length;
      takeDependent();
    }
    return end;
  };

  DictionaryEntry fallback;
  for (int i = 0; i < tokens.size();) {
    const auto &root = tokens.at(i);
    // Ruby may split a dictionary compound into individually readable parts.
    // Prefer its gloss anywhere in the word, but respect a smaller selection.
    const int start = positions.at(i);
    if (root.compoundPrefix && root.lemma.isEmpty()) {
      const int last = i + root.compoundPrefix;
      const int end = withEndings(last);
      if (matchesLookup(start, positions.at(end), target, selectionLength)) {
        const int stop = last + tokens.at(last).length;
        const auto base = run.mid(start, positions.at(stop) - start).toString();
        const auto surface = end == stop ? base : run.mid(start, positions.at(end) - start).toString();
        auto entry = entryFor(surface, base, offset + start);
        if (entry.hasGloss)
          return withReading(entry, i, end);
      }
    }
    const int end = withEndings(i);
    if (target < positions.at(end)) {
      if (matchesLookup(start, positions.at(end), target, selectionLength)) {
        const auto surface = run.mid(start, positions.at(end) - start).toString();
        if (!root.numberHeadword.isEmpty()) {
          auto entry = entryFor(surface, QString::fromUtf8(root.numberHeadword), offset + start);
          if (entry.found) {
            entry.headword = surface;
            entry.deinflected = false;
            return withReading(entry, i, end);
          }
        }
        const auto base = root.lemma.isEmpty()
            ? run.mid(start, positions.at(i + root.length) - start).toString()
            : run.mid(start, positions.at(i + root.compoundPrefix) - start).toString() +
                  QString::fromUtf8(root.lemma);
        if (root.length)
          fallback = entryFor(surface, base, offset + start);
        if (!root.lemma.isEmpty() && kanaOnly(base) && fallback.headword != base &&
            !fallback.pos.contains("动") && !fallback.pos.contains("形") &&
            !fallback.pos.contains("段") && !fallback.pos.contains("変"))
          fallback = entryFor(surface, surface, offset + start);
        fallback = withReading(fallback, i, end);
        if (fallback.hasGloss && (!root.lemma.isEmpty() || end > i + root.length))
          return fallback;
      }
      break;
    }
    i = end;
  }
  // A surrounding compound must not override an explicitly selected member.
  if (!allowWhole)
    return fallback;
  // Preserve whole spelling and reading aliases, including words absent from UniDic.
  const bool selected = selectionLength > 0;
  if (selected || !fallback.hasGloss || (fallback.length < run.size() && fallback.headword == fallback.surface)) {
    auto exact = entryFor(whole, whole, offset);
    if (exact.hasGloss || selected || !fallback.found)
      return withReading(exact, 0, tokens.size());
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

DictionaryEntry lookupAt(QStringView text, int target, int selectionLength = 0) {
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
  int begin = target, end = target + 1;
  while (begin > 0 && japaneseChar(text.at(begin - 1).unicode()))
    --begin;
  while (end < text.size() && japaneseChar(text.at(end).unicode()))
    ++end;
  return japaneseWord(text.mid(begin, end - begin), begin, target - begin, selectionLength,
                      begin ? text.at(begin - 1).unicode() : 0);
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
    if ((lead || selected.size() < text.size()) && isWordChar(text.at(lead))) {
      const auto inContext = lookupAt(text, lead, selected.size());
      if (inContext.found && inContext.start == lead && inContext.length == selected.size())
        return inContext;
    }
    auto entry = japaneseWord(selected, lead, 0, selected.size(), lead ? text.at(lead - 1).unicode() : 0);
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

// An inflected compound can change its final member's pronunciation only
// to a form attested for this exact surface, lemma and conjugation class.
static bool acceptsStem(const JapaneseReading::Token &token, QByteArrayView parts) {
  auto stem = [](QByteArrayView value) {
    while (value.endsWith(" ."))
      value.chop(2);
    return value;
  };
  const auto expected = stem(parts);
  if (stem(token.parts) == expected)
    return true;
  auto rest = token.forms;
  while (!rest.isEmpty()) {
    const auto split = rest.indexOf('|');
    if (stem(split < 0 ? rest : rest.first(split)) == expected)
      return true;
    if (split < 0)
      break;
    rest = rest.sliced(split + 1);
  }
  return false;
}

static QByteArrayView takeFields(QByteArrayView &rest, int count) {
  const auto fields = rest;
  while (count-- > 0) {
    const auto space = rest.indexOf(' ');
    if (space < 0) {
      rest = {};
      return fields;
    }
    rest = rest.sliced(space + 1);
  }
  return fields.first(fields.size() - rest.size() - 1);
}

static QList<JapaneseReading::Token> compounds(const QList<uint> &points, int begin, int end,
                                               int quantityStart) {
  using JapaneseReading::Role;
  const auto tokens = JapaneseReading::segment(points, begin, end, quantityStart);
  auto best = tokens;
  const int size = tokens.size();
  QList<int> score(size + 1);
  // Dynamic programming over complete morphemes. Maximize the number of
  // internal boundaries supported by dictionary entries across the run.
  for (int i = size - 1; i >= 0; --i) {
    const auto &first = tokens.at(i);
    score[i] = score[i + qMax(first.length, 1)];
    if (!first.length || !first.lemma.isEmpty() || first.parts.isEmpty() ||
        (first.role == Role::Numeral && QChar::isDigit(points.value(begin + i - 1))))
      continue;
    QByteArray key;
    for (int j = i, joins = 0; j < size; ++joins) {
      const auto &part = tokens.at(j);
      if (!part.length || j + part.length - i > readingLimit(true))
        break;
      const int stop = j + part.length;
      const bool inflected = !part.lemma.isEmpty();
      if (inflected) {
        key += part.lemma;
      } else {
        for (int k = j; k < stop; ++k) {
          const char32_t ch = points.at(begin + k);
          key += QString::fromUcs4(&ch, 1).toUtf8();
        }
      }
      bool longer = false;
      const auto fields = readingTable().lookup(key, &longer);
      // A particle alone cannot reinterpret its host. Kana-ending keys
      // may be generated stems, so require a complete dictionary entry.
      if (joins && !part.parts.isEmpty() && !fields.isEmpty() &&
          joins + score[stop] >= score[i] && (!fields.endsWith('.') || infoFor(QString::fromUtf8(key)))) {
        auto tail = fields;
        takeFields(tail, j - i);
        if (!inflected || acceptsStem(part, tail)) {
          score[i] = joins + score[stop];
          best[i] = {stop - i, fields, part.lemma, part.role, {}, j - i};
        }
      }
      if (!longer || inflected)
        break;
      j = stop;
    }
  }
  // Keep both the chosen compound span and its constituent readings.
  for (int i = 0; i < size;) {
    const int stop = i + qMax(1, best[i].length);
    if (best[i].compoundPrefix && best[i].lemma.isEmpty()) {
      auto rest = best[i].parts;
      for (int j = i; j < stop;) {
        const int start = j;
        const auto fields = rest;
        do {
          const int length = tokens.at(j).length;
          takeFields(rest, length);
          j += length;
        } while (j < stop && rest.startsWith('-'));
        auto &token = best[start];
        token = tokens.at(start);
        token.length = j - start;
        token.parts = fields.first(fields.size() - rest.size() - int(!rest.isEmpty()));
        if (token.parts.startsWith('.') && token.parts.count('.') == token.length)
          token.parts = {};
        if (j == stop)
          best[i].compoundPrefix = start - i;
      }
    }
    i = stop;
  }
  return best;
}

bool japaneseChar(char32_t ch) {
  const auto script = QChar::script(ch);
  return script == QChar::Script_Han || script == QChar::Script_Hiragana ||
         script == QChar::Script_Katakana || ch == U'ー' || QChar::isDigit(ch);
}

QList<JapaneseReading::Token> japaneseTokens(const QList<uint> &points, int begin, int end,
                                            const QList<NumberWord> &numbers, int utf16Start) {
  using JapaneseReading::Role;
  using JapaneseReading::Token;
  QList<Token> result;
  int at = begin;
  auto next = std::lower_bound(numbers.cbegin(), numbers.cend(), utf16Start,
                               [](const auto &word, int pos) { return word.start < pos; });
  auto appendRun = [&](int stop, int context) {
    if (stop <= at)
      return;
    auto words = compounds(points, at, stop, context);
    words.resize(stop - at);
    result.append(std::move(words));
    at = stop;
  };
  // Numeric words use BMP digits and kana/kanji. Only the intervening
  // text needs a conversion from UTF-16 offsets to code point indices.
  int cursor = begin;
  auto position = [&](int offset) {
    while (cursor < end && utf16Start < offset)
      utf16Start += points.at(cursor++) > 0xffff ? 2 : 1;
    return cursor;
  };
  int context = -1;
  while (next != numbers.cend()) {
    const auto &number = *next++;
    const int start = position(number.start);
    const int stop = start + number.length;
    if (stop > end)
      break;
    appendRun(start, context);
    context = start;
    auto fields = QByteArrayView(number.parts);
    if (!number.headword.isEmpty()) {
      result.append(Token{number.length, fields, {}, Role::Numeral, {}, 0, number.headword});
      result.resize(stop - begin);
      at = stop;
      continue;
    }
    int unit = start;
    while (unit < stop && QChar::isDigit(points.at(unit)))
      ++unit;
    result.append(Token{unit - start, takeFields(fields, unit - start), {}, Role::Numeral});
    result.resize(unit - begin);
    at = unit;
    if (unit == stop)
      continue;
    // Let the full word compete with a productive counter prefix. Do
    // not split a longer noun just because its first kanji can count.
    const int limit = next == numbers.cend() ? end : position(next->start);
    appendRun(limit, start);
    auto &word = result[unit - begin];
    if (word.length <= stop - unit) {
      word = {stop - unit, fields, {}, Role::Suffix};
    }
  }
  appendRun(end, context);
  return result;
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
