#pragma once
#include <QHash>
#include <QList>
#include <QStringView>
#include <algorithm>
#include <limits>
#include <utility>

namespace TextDiff {
// All positions and lengths refer to the original UTF-16 strings.
struct Change {
  int before, removed, after, added;
};

namespace detail {
// A splice must be ordered in both snapshots and leave the same number
// of untouched units on either side. Subtract lengths before adding offsets.
inline constexpr bool validSplice(Change c, int oldAt, int newAt, int before, int after) {
  return c.before >= oldAt && c.after >= newAt && c.removed >= 0 && c.added >= 0 &&
         c.before <= before-c.removed && c.after <= after-c.added &&
         c.before-oldAt == c.after-newAt;
}
static_assert(validSplice({3, 0, 4, 1}, 2, 3, 3, 5) &&
              !validSplice({1, 0, 4, 1}, 2, 3, 3, 5) &&
              !validSplice({3, 0, 3, 1}, 2, 3, 3, 5) &&
              !validSplice({3, 1, 4, 1}, 2, 3, 3, 5));

} // namespace detail

// The caller supplies a PRIVATE builder. Matching the characters alone
// cannot prove the proposed offsets cover the entire target, especially
// when retained runs are identical. Both frontiers start at zero.
template<class Consume>
[[nodiscard]] bool visitChanges(QStringView before, QStringView after,
                                const QList<Change> &changes, Consume consume) {
  constexpr int limit = (std::numeric_limits<int>::max)();
  if (before.size() > limit || after.size() > limit) return false;
  int oldAt = 0, newAt = 0;
  for (const auto &c : changes) {
    if (!detail::validSplice(c,oldAt,newAt,int(before.size()),int(after.size())) ||
        before.sliced(oldAt,c.before-oldAt) != after.sliced(newAt,c.after-newAt))
      return false;
    if (!consume(c,after.sliced(c.after,c.added))) return false;
    oldAt = c.before+c.removed;
    newAt = c.after+c.added;
  }
  return before.sliced(oldAt) == after.sliced(newAt);
}

namespace detail {
struct Diff {
  QStringView a, b;
  QList<Change> result;
  // Keep the furthest end of each Myers diagonal. Diagonals count Unicode
  // scalars, but storing both UTF-16 positions avoids building offset maps.
  struct Point {
    int x, y;
    bool erase;
  };
  QList<Point> trace;
  qint64 budget;
  static constexpr int maxChanges = 262144; // ~4 MiB of fine-grained edits

  static int step(QStringView s, int i) {
    return s[i].isHighSurrogate() && i + 1 < s.size() && s[i + 1].isLowSurrogate() ? 2 : 1;
  }
  static bool split(QStringView s, int i) {
    return i > 0 && i < s.size() && s[i - 1].isHighSurrogate() && s[i].isLowSurrogate();
  }
  void append(Change c) {
    if (!result.isEmpty()) {
      auto &last = result.last();
      if (last.before + last.removed == c.before && last.after + last.added == c.after) {
        last.removed += c.removed;
        last.added += c.added;
        return;
      }
    }
    result.append(c);
  }

  // Row d has d+1 entries, indexed by the number of deletions. Bound
  // trace memory (~14 MiB) and share a work budget across all subranges.
  static int row(int d) { return d * (d + 1) / 2; }
  bool myers(int x, int endX, int y, int endY) {
    constexpr int limit = 1536;
    if (budget <= 0 || qAbs((endX - x) - (endY - y)) > 2 * limit)
      return false;
    trace.clear();
    trace.append({x, y, false});
    for (int d = 1; d <= limit; ++d) {
      for (int i = 0; i <= d; ++i) {
        if (--budget < 0)
          return false;
        const int prev = row(d - 1) + i;
        const bool erase = i && trace[prev - 1].x >= 0 && trace[prev - 1].x < endX;
        const bool insert = i < d && trace[prev].x >= 0 && trace[prev].y < endY;
        if (!erase && !insert) {
          trace.append({-1, -1, false});
          continue;
        }
        const bool del = erase && (!insert || trace[prev - 1].x >= trace[prev].x);
        Point p = trace[prev - int(del)];
        p.erase = del;
        if (del)
          p.x += step(a, p.x);
        else
          p.y += step(b, p.y);
        while (p.x < endX && p.y < endY && a[p.x] == b[p.y]) {
          if (--budget < 0)
            return false;
          const int length = step(a, p.x);
          if (length != step(b, p.y) || (length == 2 && a[p.x + 1] != b[p.y + 1]))
            break;
          p.x += length;
          p.y += length;
        }
        trace.append(p);
        if (p.x == endX && p.y == endY) {
          Change reverse[limit];
          for (int j = d; j > 0; --j) {
            const bool remove = trace[row(j) + i].erase;
            i -= int(remove);
            const auto from = trace[row(j - 1) + i];
            reverse[j - 1] = {from.x, remove ? step(a, from.x) : 0,
                              from.y, remove ? 0 : step(b, from.y)};
          }
          for (int j = 0; j < d; ++j)
            append(reverse[j]);
          return true;
        }
      }
    }
    return false;
  }

  // For large changes use a longest ordered subsequence of matching
  // complete lines as anchors. Only keep a bounded number of candidates.
  struct Anchor { int x, y, length, previous; };
  QList<Anchor> lines(int x, int endX, int y, int endY) {
    constexpr int limit = 32768;
    QHash<QStringView, int> starts;
    auto next = [](QStringView s, int i, int end) {
      const auto n = s.sliced(i, end - i).indexOf(u'\n');
      return n < 0 ? end : i + int(n) + 1;
    };
    // Sample by content when the file is huge, so matches near EOF
    // still get a chance even when the first lines are all distinct.
    const auto count = a.sliced(x, endX - x).count(u'\n');
    const auto stride = count < limit ? 1 : 1 + count / (limit * 3 / 4);
    while (x < endX && starts.size() < limit) {
      const int stop = next(a, x, endX);
      if (stop > x + 1) {
        const auto key = a.sliced(x, stop - x);
        if (stride == 1 || qHash(key) % stride == 0) {
          auto it = starts.find(key);
          if (it == starts.end())
            starts.insert(key, x);
          else
            it.value() = -1;
        }
      }
      x = stop;
    }
    QList<Anchor> candidates;
    QList<int> tails;
    while (y < endY && !starts.isEmpty()) {
      const int stop = next(b, y, endY);
      const auto it = starts.find(b.sliced(y, stop - y));
      if (it != starts.end() && it.value() >= 0) {
        const int offset = it.value();
        starts.erase(it);
        auto pos = std::lower_bound(tails.begin(), tails.end(), offset,
                                    [&](int i, int value) { return candidates[i].x < value; });
        const int index = int(candidates.size());
        candidates.append({offset, y, stop - y, pos == tails.begin() ? -1 : *(pos - 1)});
        if (pos == tails.end())
          tails.append(index);
        else
          *pos = index;
      }
      y = stop;
    }
    QList<Anchor> chain;
    for (int i = tails.isEmpty() ? -1 : tails.last(); i >= 0; i = candidates[i].previous)
      chain.append(candidates[i]);
    std::reverse(chain.begin(), chain.end());
    return chain;
  }

  void range(int x, int endX, int y, int endY, bool anchor) {
    while (x < endX && y < endY && a[x] == b[y]) {
      ++x;
      ++y;
    }
    if (split(a, x) || split(b, y)) {
      --x;
      --y;
    }
    while (x < endX && y < endY && a[endX - 1] == b[endY - 1]) {
      --endX;
      --endY;
    }
    if (split(a, endX) || split(b, endY)) {
      ++endX;
      ++endY;
    }
    if (x == endX && y == endY)
      return;
    if (x < endX && y < endY && result.size() < maxChanges) {
      if (myers(x, endX, y, endY))
        return;
      if (anchor) {
        const auto anchors = lines(x, endX, y, endY);
        if (!anchors.isEmpty()) {
          for (const auto &line : anchors) {
            range(x, line.x, y, line.y, false);
            x = line.x + line.length;
            y = line.y + line.length;
          }
          range(x, endX, y, endY, false);
          return;
        }
      }
      // Repeated paragraphs, and lines that each acquired an escape or
      // space, have no unique matching line. Pair the remaining line
      // breaks in order when the line counts agree. Each child then has
      // no newline, so recursion stops after this pass.
      const auto breaks = a.sliced(x, endX - x).count(u'\n');
      if (breaks && breaks == b.sliced(y, endY - y).count(u'\n')) {
        for (int i = 0; i < breaks && result.size() < maxChanges; ++i) {
          const int nextX = int(a.indexOf(u'\n', x));
          const int nextY = int(b.indexOf(u'\n', y));
          range(x, nextX, y, nextY, false);
          x = nextX + 1;
          y = nextY + 1;
        }
        range(x, endX, y, endY, false);
        return;
      }
    }
    append({x, endX - x, y, endY - y});
  }
};
} // namespace detail

inline QList<Change> changes(QStringView before, QStringView after) {
  detail::Diff diff{before, after, {}, {}, 4000000LL + 2 * (before.size() + after.size())};
  diff.range(0, int(before.size()), 0, int(after.size()), true);
  return std::move(diff.result);
}
} // namespace TextDiff
