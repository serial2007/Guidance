#include "document/japanesereading.h"
#include "document/dictionary.h"
#include "storage/languagedata.h"
#include <QFile>
#include <QtEndian>
#include <algorithm>
#include <limits>

namespace JapaneseReading {
namespace {
int byte(const char *p) { return static_cast<uchar>(*p); }
int id(const char *p) { return qFromLittleEndian<quint16>(p); }

// Sorted UTF-8 keys followed by variable-length alternatives. The first
// part of the same file is the transition matrix, indexed [next][previous].
class Lexicon {
  QByteArray data;
  QList<int> offsets;
  int size = 0;
  int number = 0;

  QByteArrayView key(int offset) const {
    const auto p = data.constData() + offset;
    return {p + 2, byte(p)};
  }
  bool load() {
    const auto path = LanguageData::path("readings", "ja-morph.z");
    QFile file(path);
    if (path.isEmpty() || !file.open(QIODevice::ReadOnly))
      return false;
    data = qUncompress(file.readAll());
    if (data.size() < 8 || !data.startsWith("JRM5"))
      return false;
    const char *raw = data.constData();
    size = id(raw + 4);
    number = id(raw + 6);
    if (number >= size || size > 8192 || 8 + size * size >= data.size())
      return false;
    int pos = 8 + size * size;
    while (pos < data.size()) {
      if (pos + 2 > data.size() || !byte(raw + pos))
        return false;
      offsets.append(pos);
      const int count = byte(raw + pos + 1);
      pos += 2 + byte(raw + pos);
      for (int i = 0; i < count; ++i) {
        if (pos + 7 > data.size() || id(raw + pos) >= size)
          return false;
        pos += 7 + byte(raw + pos + 4) + byte(raw + pos + 5);
      }
    }
    return pos == data.size();
  }

public:
  Lexicon() {
    if (!load())
      offsets.clear();
  }
  bool empty() const { return offsets.isEmpty(); }
  // build_morphology.py rounds each connection to the nearest multiple
  // of this unit. Two incident edges can lose one unit of precision.
  static constexpr int connectionUnit = 128;
  int transition(int previous, int next) const {
    return connectionUnit * static_cast<qint8>(data.at(8 + next * size + previous));
  }
  template<class Visit>
  void prefixes(const QList<uint> &points, int at, int end, Visit visit) const {
    if (QChar::isDigit(points[at])) {
      int stop = at + 1;
      while (stop < end && QChar::isDigit(points[stop]))
        ++stop;
      visit(stop, number, 0, {}, {}, Role::Numeral);
      return;
    }
    QByteArray prefix;
    auto lo = offsets.cbegin(), hi = offsets.cend();
    for (int j = at; j < end && lo != hi; ++j) {
      const char32_t c = points[j];
      prefix += QString::fromUcs4(&c, 1).toUtf8();
      const QByteArrayView needle(prefix);
      lo = std::lower_bound(lo, hi, needle, [&](int o, auto s) { return key(o) < s; });
      if (lo == hi || !key(*lo).startsWith(needle))
        return;
      hi = std::partition_point(lo, hi, [&](int o) { return key(o).startsWith(needle); });
      if (key(*lo) != needle)
        continue;
      const auto row = data.constData() + *lo++;
      auto p = row + 2 + needle.size();
      for (int n = byte(row + 1); n; --n) {
        const int length = byte(p + 4);
        const int base = byte(p + 5);
        visit(j + 1, id(p), qFromLittleEndian<qint16>(p + 2),
              QByteArrayView(p + 7, length), QByteArrayView(p + 7 + length, base), Role(byte(p + 6)));
        p += 7 + length + base;
      }
    }
  }
};

// Readings sharing a connection class cannot be distinguished by Viterbi.
// Optional fields follow the standalone reading in the order emitted by
// build_morphology.py: noun, loanword, place name.
QByteArrayView contextualParts(QByteArrayView parts, Role left, uint preceding) {
  if (!parts.contains('\t'))
    return parts;
  const auto script = QChar::script(preceding);
  int field = 0;
  if (script == QChar::Script_Katakana || preceding == U'ー' || script == QChar::Script_Latin)
    field = 2;
  else if (left == Role::Place)
    field = 3;
  else if (script == QChar::Script_Han &&
           (left == Role::Noun || left == Role::VerbalNoun || left == Role::Prefix || left == Role::Suffix))
    field = 1;
  for (int i = 0; i < field; ++i)
    parts = parts.sliced(parts.indexOf('\t') + 1);
  const auto end = parts.indexOf('\t');
  return end < 0 ? parts : parts.first(end);
}

// A nearby compound can introduce a noun that is subsequently used on
// its own. Only reuse a separately aligned final reading, never a guessed
// suffix of a grouped or irregular pronunciation.
QByteArrayView earlierHead(const QList<uint> &points, int at) {
  const int first = qMax(0, at - HeadLookback);
  QByteArrayView answer;
  auto han = [&](int i) { return QChar::script(points.at(i)) == QChar::Script_Han; };
  for (int k = at - 1; k > first; --k) {
    if (points[k] == '\n' || points[k] == QChar::ParagraphSeparator)
      break;
    if (points[k] != points[at] || han(k + 1) || !han(k - 1))
      continue;
    int start = k - 1;
    while (start > first && han(start - 1))
      --start;
    if (k + 1 - start > Dictionary::readingLimit(true))
      continue;
    const auto key = QString::fromUcs4(points.constData() + start, k + 1 - start).toUtf8();
    const auto fields = Dictionary::readingParts(key, true);
    if (fields.isEmpty())
      continue;
    const auto head = fields.sliced(fields.lastIndexOf(' ') + 1);
    if (head == "-" || (!answer.isEmpty() && head != answer))
      return {};
    answer = head;
  }
  return answer;
}

// A complete dictionary expression supplies a stronger constraint than
// the generic connection costs of a verb followed by an ambiguous noun.
QByteArrayView expression(const QList<uint> &points, int at, const Token &previous,
                          const QList<Token> &tokens, int pos) {
  if (previous.lemma.isEmpty() || previous.length > pos)
    return {};
  // Kana spellings can have a kanji dictionary form. Keep the position in
  // the aligned table relative to that key, independently of surface length.
  const auto prefix = previous.parts.isEmpty()
      ? QString::fromUtf8(previous.lemma)
      : QString::fromUcs4(points.constData() + at - previous.length, previous.length);
  const int prefixLength = prefix.toUcs4().size();
  const auto key = prefix.toUtf8();
  QByteArrayView answer;
  for (int i = pos + 1; i <= tokens.size() && prefixLength + i - pos <= Dictionary::readingLimit(true);) {
    const auto suffix = QString::fromUcs4(points.constData() + at, i - pos);
    auto fields = Dictionary::readingParts(key + suffix.toUtf8(), true);
    if (!fields.isEmpty()) {
      for (int k = 0; k < prefixLength; ++k) {
        const auto space = fields.indexOf(' ');
        if (space < 0)
          return {};
        fields = fields.sliced(space + 1);
      }
      const auto space = fields.indexOf(' ');
      answer = space < 0 ? fields : fields.first(space);
    }
    if (i == tokens.size() || !tokens[i].length)
      break;
    i += tokens[i].length;
  }
  return answer;
}
} // namespace

QList<Token> segment(const QList<uint> &points, int begin, int end, int quantityStart) {
  static const Lexicon lexicon;
  if (lexicon.empty() || begin >= end)
    return {};
  struct Node {
    int context, previous;
    qint64 cost;
    Token token;
  };
  const int start = quantityStart < 0 ? begin : quantityStart;
  const int count = end - start;
  QList<Node> nodes{{0, -1, 0, {}}};
  QList<QList<int>> ending(count + 1);
  ending[0].append(0);
  // Viterbi: keep the best predecessor for each possible inflected form.
  // A following auxiliary can change the reading of the preceding kanji.
  for (int i = 0; i <= count; ++i) {
    if (ending.at(i).isEmpty())
      continue;
    auto extend = [&](int stop, int ctx, int cost, QByteArrayView parts, QByteArrayView lemma, Role role) {
      qint64 best = std::numeric_limits<qint64>::max();
      int previous = -1;
      for (int index : std::as_const(ending[i])) {
        const auto &prev = nodes.at(index);
        const auto total = prev.cost + lexicon.transition(prev.context, ctx);
        if (total < best) {
          best = total;
          previous = index;
        }
      }
      if (i < count)
        ending[stop - start].append(nodes.size());
      nodes.append({ctx, previous, best + cost, {stop - start - i, parts, lemma, role}});
    };
    if (i == count) {
      extend(end, 0, 0, {}, {}, Role::Independent);
      break;
    }
    const int at = start + i;
    lexicon.prefixes(points, at, at < begin ? begin : end, extend);
    // Unknown characters must not force a neighbouring word to be split.
    if (!QChar::isDigit(points[at]))
      extend(at + 1, 0, 16000, {}, {}, Role::Independent);
  }
  QList<Token> result(end - begin);
  int pos = end - begin;
  int following = 0;
  for (int n = nodes.last().previous; n > 0 && pos > 0; n = nodes[n].previous) {
    const int right = following;
    following = nodes.at(n).context;
    const auto &token = nodes.at(n).token;
    pos -= token.length;
    if (nodes.at(n).context) {
      result[pos] = token;
      const auto &prev = nodes.at(nodes.at(n).previous);
      auto parts = token.parts;
      const auto split = parts.indexOf('|');
      if (split >= 0) {
        result[pos].forms = parts.sliced(split + 1);
        parts = parts.first(split);
      }
      auto &word = result[pos];
      const int at = begin + pos;
      word.parts = contextualParts(parts, prev.token.role, points.value(at - 1));
      // Keep explicitly conditioned noun and suffix forms on their own
      // lexical path. Compound evidence is for plain alternatives only.
      if (word.length != 1 || word.role != Role::Noun || word.parts.isEmpty() || parts.contains('\t') ||
          QChar::script(points.at(at)) != QChar::Script_Han ||
          QChar::script(points.value(at - 1)) == QChar::Script_Han ||
          QChar::script(points.value(at + 1)) == QChar::Script_Han)
        continue;
      // Change only the reading. Both analyses must cover exactly this
      // morpheme with the same part of speech and the same left path.
      const auto &chosen = nodes.at(n);
      // A lexical neighbour (including a kana prefix or a loanword)
      // carries evidence of its own. Only use the isolated headword at
      // run boundaries or beside uninflected, single-kana particles.
      const auto particle = [](const Token &t, uint ch) {
        return t.length == 1 && t.role == Role::Independent && t.parts.isEmpty() &&
               t.lemma.isEmpty() && QChar::script(ch) == QChar::Script_Hiragana;
      };
      const bool standalone = (at == start || particle(prev.token, points.at(at-1))) &&
                              (at+1 == end || particle(result.at(pos+1), points.at(at+1)));
      for (int alt : std::as_const(ending[at - start + 1])) {
        const auto &other = nodes.at(alt);
        if (other.previous != chosen.previous || other.token.role != Role::Noun ||
            other.token.parts.isEmpty() || other.token.parts.contains('\t') ||
            other.token.parts == word.parts)
          continue;
        auto evidence = expression(points, at, prev.token, result, pos);
        if (evidence.isEmpty() && other.cost - lexicon.transition(prev.context, other.context) <
                                  chosen.cost - lexicon.transition(prev.context, chosen.context))
          evidence = earlierHead(points, at);
        // Compare complete paths, including the successor already chosen
        // during backtracking. Break unresolved ties with the standalone
        // headword, without splitting a compound or changing segmentation.
        if (evidence.isEmpty() && standalone &&
            other.cost + lexicon.transition(other.context, right) <=
                chosen.cost + lexicon.transition(chosen.context, right) + Lexicon::connectionUnit) {
          const char32_t ch = points.at(at);
          evidence = Dictionary::readingParts(QString::fromUcs4(&ch,1).toUtf8(), true);
        }
        if (evidence == other.token.parts) {
          word.parts = evidence;
          break;
        }
      }
    }
  }
  return result;
}
} // namespace JapaneseReading
