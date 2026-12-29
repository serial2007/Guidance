#pragma once
#include "document/textdiff.h"
#include <QString>
#include <limits>
#include <optional>

namespace Logical::ExternalRows {
// Zero-based physical rows in LF-normalized text. The final empty row counts.
struct Change {
  int before, removed, after, added;
};

inline constexpr int limit = 128; // Sum of removed and added rows in a sparse update.
using Rows = QList<QStringView>;

inline std::optional<QList<Change>> changes(const Rows &a, const Rows &b,
                                             bool encloseAmbiguity = false) {
  if (qMax(a.size(), b.size()) > std::numeric_limits<int>::max())
    return std::nullopt;
  int first = 0, x = int(a.size()), y = int(b.size());
  if (qAbs(x - y) > limit)
    return std::nullopt;
  while (first < qMin(x, y) && a[first] == b[first])
    ++first;
  if (first == x && first == y)
    return QList<Change>{};
  while (x > first && y > first && a[x - 1] == b[y - 1]) {
    --x;
    --y;
  }
  if (x == first || y == first)
    return QList<Change>{{first, x - first, first, y - first}};

  // Preserve row identity for ordinary in-place edits, including repeated lines.
  if (x == y) {
    QList<Change> result;
    int cost = 0;
    for (int i = first; i < x && cost <= limit; ++i) {
      if (a[i] == b[i])
        continue;
      if (result.isEmpty() || result.last().before + result.last().removed != i)
        result.append({i, 0, i, 0});
      ++result.last().removed;
      ++result.last().added;
      cost += 2;
    }
    if (cost <= limit)
      return result;
  }

  // Reuse the bounded character diff with one non-surrogate code unit per
  // whole row. Hashes only propose matches. Check every unchanged gap below.
  auto keys = [first](const Rows &rows, int end) {
    QString s;
    s.reserve(end - first);
    for (int i = first; i < end; ++i)
      s += QChar(ushort(32 + qHash(rows[i]) % (0xd800 - 32)));
    return s;
  };
  QString left = keys(a, x), right = keys(b, y);
  const auto edits = TextDiff::changes(left, right);
  QList<Change> result;
  int i = first, j = first, remaining = limit;
  auto matches = [&](int stop, int target) {
    return stop - i == target - j && std::equal(a.cbegin() + i, a.cbegin() + stop, b.cbegin() + j);
  };
  for (const auto &edit : edits) {
    const int oldRow = first + edit.before, newRow = first + edit.after;
    if (edit.removed > remaining || edit.added > remaining - edit.removed || !matches(oldRow, newRow))
      return std::nullopt;
    remaining -= edit.removed + edit.added;
    result.append({oldRow, edit.removed, newRow, edit.added});
    i = oldRow + edit.removed;
    j = newRow + edit.added;
  }
  if (!matches(x, y))
    return std::nullopt;

  // Don't guess which copy of an interior repeated row kept its identity.
  std::reverse(left.begin(), left.end());
  std::reverse(right.begin(), right.end());
  const auto reverse = TextDiff::changes(left, right);
  // Empty separator lines often match different neighbours in each
  // direction. Only keep unchanged runs whose *positions* agree in both
  // alignments. A caller replacing closed paragraphs can re-interpret the
  // bounded uncertainty between them without guessing any row identity.
  QList<Change> stable;
  int oldAt = first, newAt = first, budget = limit;
  auto cover = [&](int oldEnd, int newEnd) {
    if (oldEnd == oldAt && newEnd == newAt) return true;
    const int removed = oldEnd-oldAt, added = newEnd-newAt;
    if (removed < 0 || added < 0 || removed > budget || added > budget-removed) return false;
    stable.append({oldAt, removed, newAt, added});
    budget -= removed+added;
    return true;
  };
  int f = 0, r = int(reverse.size())-1;
  int nextOld = first, nextNew = first, backOld = first, backNew = first;
  while (true) {
    const int stop = f < result.size() ? result[f].before : x;
    const int backStop = r >= 0 ? x-reverse[r].before-reverse[r].removed : x;
    const int start = qMax(nextOld, backOld), end = qMin(stop, backStop);
    if (start < end && nextNew-nextOld == backNew-backOld) {
      if (!cover(start, nextNew+(start-nextOld))) return std::nullopt;
      oldAt = end;
      newAt = nextNew+(end-nextOld);
    }
    if (stop == x && backStop == x) break;
    if (stop <= backStop && f < result.size()) {
      const auto &c = result[f++];
      nextOld = c.before+c.removed;
      nextNew = c.after+c.added;
    }
    if (backStop <= stop && r >= 0) {
      const auto &c = reverse[r--];
      backOld = x-c.before;
      backNew = y-c.after;
    }
  }
  if (!cover(x,y)) return std::nullopt;
  if (!encloseAmbiguity && budget != remaining) return std::nullopt;
  return stable;
}

inline std::optional<QList<Change>> changes(const QString &before, const QString &after) {
  return changes(QStringView(before).split(u'\n'), QStringView(after).split(u'\n'));
}

// Keep only shared empty lines outside each range. Absorb any further edit
// in the same paragraph and give a pure insertion/deletion a surviving row.
// A semantic owner can prove a physical row is a complete replacement
// in its current context. Never grow a literal code edit to the enclosing
// blank lines merely because an ordinary paragraph would require them.
template<class Independent>
inline std::optional<QList<Change>> closedChanges(const Rows &a, const Rows &b, Independent independent) {
  const auto edits = changes(a, b, true);
  if (!edits)
    return std::nullopt;
  QList<Change> result;
  int remaining = limit, previous = 0;
  for (int k = 0; k < edits->size(); ++k) {
    const auto &edit = edits->at(k);
    int start = edit.before, after = edit.after;
    const int removed = edit.removed, added = edit.added;
    int x = start + removed, y = after + added;
    if (removed == added && removed <= remaining/2) {
      int n = 0;
      while (n < removed && independent(start+n,after+n)) ++n;
      if (n == removed) {
        for (int i = 0; i < n; ++i) result.append({start+i,1,after+i,1});
        remaining -= n*2;
        previous = x;
        continue;
      }
    }
    auto fits = [&] { return x - start <= remaining - (y - after); };
    auto content = [](const Rows &rows, int first, int end) {
      return std::any_of(rows.cbegin() + first, rows.cbegin() + end,
                         [](QStringView row) { return !row.isEmpty(); });
    };
    auto populated = [&] { return content(a, start, x) && content(b, after, y); };
    while (x < a.size() || y < b.size()) {
      if (!fits())
        return std::nullopt;
      if (k + 1 < edits->size() && x == edits->at(k + 1).before) {
        const auto &next = edits->at(++k);
        x += next.removed;
        y += next.added;
      } else {
        if (a[x].isEmpty() && populated())
          break;
        ++x;
        ++y;
      }
    }
    while (start > previous && fits() && (!a[start - 1].isEmpty() || !populated())) {
      --start;
      --after;
    }
    if (!fits() || !populated() || (previous && start == previous))
      return std::nullopt;
    result.append({start, x - start, after, y - after});
    remaining -= x - start + y - after;
    previous = x;
  }
  return result;
}
inline std::optional<QList<Change>> closedChanges(const Rows &a, const Rows &b) {
  return closedChanges(a,b,[](int,int) { return false; });
}
} // namespace Logical::ExternalRows
