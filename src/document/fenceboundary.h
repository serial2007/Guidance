#pragma once
#include "document/editkernel.h"
#include <QStringView>

namespace RawCode {
// A half-open range of source rows. A missing close reaches EOF without
// treating the last payload line as a delimiter. No text or Qt handles.
struct FenceRange {
  int first = -1, end = -1;
  bool closed = false;
  quint64 owner = 0;
  bool contains(int row) const { return first >= 0 && first <= row && row < end; }
  bool closer(int row) const { return closed && row == end-1; }
};
// A top-level line has at most one delimiter. Positive widths are
// backticks and negative widths are tildes, as in the prefix index.
// A bare marker is an opener OR a closer, never both at the same time.
struct FenceBoundary {
  int marker = 0;
  bool bare = false;
  constexpr bool closes(int active) const {
    const auto width = [](long long n) { return n < 0 ? -n : n; };
    return active && EditKernel::closes(bare,(active<0)==(marker<0),width(active),width(marker));
  }
  // Every source consumer advances once per physical line. Delimiters
  // themselves and all payload rows are opaque to inline syntax.
  constexpr bool consume(int &active) const {
    if (active) {
      if (closes(active)) active = 0;
      return true;
    }
    active = marker;
    return active != 0;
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
