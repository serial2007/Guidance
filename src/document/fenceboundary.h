#pragma once
#include <QStringView>

namespace RawCode {
// A top-level line has at most one delimiter. Positive widths are
// backticks and negative widths are tildes, as in the prefix index.
// A bare marker is an opener OR a closer, never both at the same time.
struct FenceBoundary {
  int marker = 0;
  bool bare = false;
  constexpr bool closes(int active) const {
    return bare && (active > 0 ? marker >= active : active < 0 && marker <= active);
  }
  static FenceBoundary read(QStringView line) {
    if (line.endsWith(u'\r')) line.chop(1);
    int first = 0;
    while (first < line.size() && first < 4 && line[first] == u' ') ++first;
    if (first > 3 || first+3 > line.size() || (line[first] != u'`' && line[first] != u'~'))
      return {};
    int end = first+1;
    while (end < line.size() && line[end] == line[first]) ++end;
    const int width = end-first;
    const bool tick = line[first] == u'`';
    if (width < 3 || (tick && line.mid(end).contains(u'`'))) return {};
    while (end < line.size() && (line[end] == u' ' || line[end] == u'\t')) ++end;
    return {tick ? width : -width, end == line.size()};
  }
};
static_assert(FenceBoundary{4, true}.closes(3) && !FenceBoundary{3, true}.closes(4) &&
              !FenceBoundary{-3, true}.closes(3) && !FenceBoundary{3, false}.closes(3));
} // namespace RawCode
