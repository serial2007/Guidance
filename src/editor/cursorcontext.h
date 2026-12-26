#pragma once
#include <QString>
#include <QVector>
#include <algorithm>

namespace Logical {
// Immutable navigation data, never an edit map. Match the 18 characters
// on either side of a caret, preferring the nearest occurrence to its
// proportional position. Equal contexts share a sorted list of offsets.
class CursorContext {
  static constexpr int radius = 18, length = 2*radius;
  QString text;
  // One switch needs at most the caret, selection anchor and viewport edge.
  // Indexing every overlapping 36-unit substring can cost gigabytes for a
  // handful of lookups. Keep only line starts above the dense-index budget.
  bool sparse = false;
  QVector<int> lines, slotsByHash;
  QVector<QVector<int>> repeats;
  int first(int slot) const {
    return slot > 0 ? slot-1 : repeats.at(-slot-1).first();
  }
  int bucket(QStringView context) const {
    const auto mask = slotsByHash.size()-1;
    auto i = qHash(context) & size_t(mask);
    while (const int entry = slotsByHash.at(i)) {
      if (QStringView(text).sliced(first(entry), length) == context)
        break;
      i = (i+1) & mask;
    }
    return int(i);
  }
  int nearest(QStringView context, int guess) const {
    if (context.isEmpty()) return -1;
    if (sparse || context.size() != length) {
      // Only the ends of a document have a partial context. Cache the
      // answers when building the pair (including unequal Markdown ends).
      const auto before = text.lastIndexOf(context, qBound(0, guess, int(text.size())));
      const auto after = text.indexOf(context, qMax(0, guess));
      return before < 0 || (after >= 0 && after-guess < guess-before) ? after : before;
    }
    if (slotsByHash.isEmpty()) return -1;
    const int match = slotsByHash.at(bucket(context));
    if (match >= 0) return match-1;
    const auto &positions = repeats.at(-match-1);
    const auto it = std::lower_bound(positions.cbegin(), positions.cend(), guess);
    if (it == positions.cbegin()) return *it;
    return it == positions.cend() || guess-it[-1] <= *it-guess ? it[-1] : *it;
  }
  int lookup(const QString &from, int pos) const {
    if (text.isEmpty() || from.isEmpty()) return 0;
    const int start = qMax(0, pos-radius);
    const int guess = qRound(double(pos)*text.size()/from.size());
    const auto context = QStringView(from).sliced(start, qMin(int(from.size()), pos+radius)-start);
    const int found = nearest(context, guess-(pos-start));
    return found < 0 ? -1 : found+(pos-start);
  }
  QVector<int> edges;
public:
  // A matching context within the bounded neighbourhood wins over every
  // unexamined position. Resolve ties towards the earlier occurrence, just
  // like nearest(). A miss grants no authority to move or edit the source.
  static int nearby(QStringView target, QStringView from, int pos) {
    if (target.isEmpty() || from.isEmpty()) return 0;
    pos = qBound(0, pos, int(from.size()));
    const int start = qMax(0, pos-radius);
    const auto context = from.sliced(start, qMin(int(from.size()), pos+radius)-start);
    const int guess = qRound(double(pos)*target.size()/from.size()) - (pos - start);
    const int lo = qMax(0, guess - 2*length);
    const int hi = qMin(int(target.size()-context.size()), guess + 2*length);
    if (lo > hi) return -1;
    const auto band = target.sliced(lo, hi-lo + context.size());
    int best = -1, distance = 2*length+1;
    for (int at = 0; (at = int(band.indexOf(context, at))) >= 0; ++at) {
      const int delta = qAbs(lo+at-guess);
      if (delta < distance) {
        distance = delta;
        best = lo + at + pos - start;
      }
      if (lo+at >= guess) break;
    }
    return best;
  }
  void build(const QString &target, const QString &from) {
    *this = {};
    text = target;
    lines.append(0);
    sparse = text.size() > 1024*1024;
    if (sparse) {
      for (qsizetype pos = 0; (pos = text.indexOf(u'\n', pos)) >= 0;)
        lines.append(int(++pos));
      return;
    }
    const int n = int(text.size()) - length + 1;
    if (n > 0) {
      qsizetype capacity = 2;
      while (capacity < n+n/2) capacity *= 2;
      slotsByHash.resize(capacity);
    }
    for (int i = 0; i < text.size(); ++i) {
      if (text.at(i) == '\n') lines.append(i+1);
      if (i >= n) continue;
      auto &entry = slotsByHash[bucket(QStringView(text).sliced(i, length))];
      if (!entry) {
        entry = i+1;
      } else if (entry > 0) {
        repeats.append(QVector<int>{entry-1,i});
        entry = -int(repeats.size());
      } else {
        repeats[-entry-1].append(i);
      }
    }
    for (int i = 0; i < radius; ++i) {
      edges.append(lookup(from, qMin(int(from.size()), i)));
      edges.append(lookup(from, qMax(0, int(from.size())-i)));
    }
  }
  int mapFrom(const CursorContext &from, int pos) const {
    const int end = int(from.text.size());
    pos = qBound(0, pos, end);
    const int match = sparse ? lookup(from.text, pos) : pos < radius ? edges.at(2*pos)
        : end-pos < radius ? edges.at(2*(end-pos)+1) : lookup(from.text, pos);
    if (match >= 0) return match;
    const int row = int(std::upper_bound(from.lines.cbegin(), from.lines.cend(), pos)-from.lines.cbegin())-1;
    if (row >= lines.size()) return text.size();
    const int limit = row+1 < lines.size() ? lines.at(row+1)-1 : int(text.size());
    return qMin(limit, lines.at(row) + (pos-from.lines.at(row)));
  }
};
} // namespace Logical
