#include "document/japanesereading.h"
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
    if (data.size() < 8 || !data.startsWith("JRM4"))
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
  int transition(int previous, int next) const {
    return 128 * static_cast<qint8>(data.at(8 + next * size + previous));
  }
  template<class Visit>
  void prefixes(const QList<uint> &points, int at, int end, Visit visit) const {
    if (QChar::isDigit(points[at])) {
      int stop = at + 1;
      while (stop < end && QChar::isDigit(points[stop]))
        ++stop;
      visit(stop, number, 0, {}, {}, Role::Independent);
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
} // namespace

QList<Token> segment(const QList<uint> &points, int begin, int end) {
  static const Lexicon lexicon;
  if (lexicon.empty() || begin >= end)
    return {};
  struct Node {
    int context, previous;
    qint64 cost;
    Token token;
  };
  const int count = end - begin;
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
        ending[stop - begin].append(nodes.size());
      nodes.append({ctx, previous, best + cost, {stop - begin - i, parts, lemma, role}});
    };
    if (i == count) {
      extend(end, 0, 0, {}, {}, Role::Independent);
      break;
    }
    lexicon.prefixes(points, begin + i, end, extend);
    // Unknown characters must not force a neighbouring word to be split.
    if (!QChar::isDigit(points[begin+i]))
      extend(begin + i + 1, 0, 16000, {}, {}, Role::Independent);
  }
  QList<Token> result(count);
  int pos = count;
  for (int n = nodes.last().previous; n > 0; n = nodes[n].previous) {
    const auto &token = nodes.at(n).token;
    pos -= token.length;
    if (nodes.at(n).context)
      result[pos] = token;
  }
  return result;
}
} // namespace JapaneseReading
