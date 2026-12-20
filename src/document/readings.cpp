#include "document/readings.h"
#include "document/markdown.h"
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

// Keep one compact UTF-8 buffer per language. Offsets into sorted lines
// avoid allocating hundreds of thousands of strings in the editor.
class Dictionary {
  QByteArray table;
  QList<int> offsets;
  int limit = 0;
public:
  explicit Dictionary(const QString &name) {
    QFile file(":/readings/" + name);
    if (!file.open(QIODevice::ReadOnly))
      return;
    table = qUncompress(file.readAll());
    for (int pos = 0; pos < table.size();) {
      const int tab = table.indexOf('\t', pos);
      const int end = table.indexOf('\n', tab);
      if (tab < pos || end < 0)
        break;
      offsets.append(pos);
      limit = qMax(limit, (tab - pos) / 3);
      pos = end + 1;
    }
  }
  int maxLength() const { return limit; }
  QByteArrayView lookup(QByteArrayView key) const {
    const QByteArrayView bytes(table);
    auto word = [bytes](int pos) { return bytes.sliced(pos, bytes.indexOf('\t', pos) - pos); };
    auto it = std::lower_bound(offsets.cbegin(), offsets.cend(), key,
                              [&](int pos, QByteArrayView needle) { return word(pos) < needle; });
    if (it == offsets.cend() || word(*it) != key)
      return {};
    const int start = *it + key.size() + 1;
    return bytes.sliced(start, bytes.indexOf('\n', start) - start);
  }
};
const Dictionary &dictionary(bool japanese) {
  if (japanese) {
    static const Dictionary ja("ja.z");
    return ja;
  }
  static const Dictionary zh("zh.z");
  return zh;
}

QSet<char32_t> hints(const QString &name) {
  QFile file(":/readings/" + name);
  QSet<char32_t> result;
  if (file.open(QIODevice::ReadOnly))
    for (auto ch : QString::fromUtf8(file.readAll()).toUcs4())
      result.insert(ch);
  return result;
}

// ICU boundaries are UTF-16 offsets. Resolve language before clipping to
// the selection and prevent a longer dictionary match crossing languages.
QBitArray japaneseRuns(QStringView text, const QList<uint> &points, Language requested) {
  if (requested != Language::Auto)
    return QBitArray(text.size(), requested == Language::Japanese);
  static const auto japanese = hints("variants.txt");
  static const auto simplified = hints("simplified.txt");
  const bool useJapanese = std::any_of(points.begin(), points.end(), [](char32_t c) {
    return kana(c) || japanese.contains(c);
  });
  QBitArray result(text.size(), useJapanese);
  if (!useJapanese || std::none_of(points.begin(), points.end(), [](char32_t c) { return simplified.contains(c); }))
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
QList<Reading> lookup(QStringView text, int offset, Language language) {
  QList<Reading> result;
  if (text.isEmpty())
    return result;
  const auto points = text.toUcs4();
  const auto languages = japaneseRuns(text, points, language);
  QList<int> positions{offset};
  for (char32_t c : points)
    positions.append(positions.last() + (c > 0xffff ? 2 : 1));
  for (int i = 0; i < points.size();) {
    if (!han(points[i])) {
      ++i;
      continue;
    }
    const bool japanese = languages.at(positions[i] - offset);
    const auto &dict = dictionary(japanese);
    QByteArray word;
    QByteArrayView found;
    int consumed = 1;
    for (int j = i; j < points.size() && j < i + dict.maxLength(); ++j) {
      if (languages.at(positions[j] - offset) != japanese)
        break;
      char32_t ch = points[j];
      if (!han(ch) && !(japanese && (kana(ch) || ch == U'ー')))
        break;
      if (ch >= U'ァ' && ch <= U'ヶ')
        ch -= U'ァ' - U'ぁ';
      word += QString::fromUcs4(&ch, 1).toUtf8();
      const auto candidate = dict.lookup(word);
      if (!candidate.isEmpty()) {
        found = candidate;
        consumed = j - i + 1;
      }
    }
    if (!found.isEmpty()) {
      const auto parts = QString::fromUtf8(found).split(' ');
      for (int k = 0; k < consumed && k < parts.size(); ++k) {
        if (!han(points[i+k]) || parts[k] == "." || parts[k] == "-")
          continue;
        int end = k + 1;
        while (end < consumed && end < parts.size() && parts[end] == "-" && han(points[i+end]))
          ++end;
        result.append({positions[i+k], positions[i+end] - positions[i+k], parts[k]});
      }
    }
    i += consumed;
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
  const auto notes = categories & Han ? lookup(context, left, language) : QList<Reading>();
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
      const auto local = lookup(QStringView(text).mid(start, end - start), block + start, Language::Japanese);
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
    } else if (han(c.unicode()) || kana(c.unicode())) {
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
    categories = Han;
  const int start = selection.selectionStart(), end = selection.selectionEnd();
  QList<Reading> additions;
  QList<Markdown::FormatChange> removals;
  for (auto b = doc->findBlock(start); b.isValid() && b.position() < end; b = b.next()) {
    if (Markdown::code(b))
      continue;
    const auto text = b.text();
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
      const int from = revisit ? begin : qMax(start, begin);
      const int to = revisit ? last : qMin(end, last);
      if (from >= to || !Markdown::supportsScriptFont(f))
        continue;
      if (f.hasProperty(Ruby::Reading)) {
        if (!revisit && (typed || action == Action::Add ||
            (action == Action::Replace && !(category(frag.text().toUcs4().first()) & categories))))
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
