#pragma once
#include "document/editkernel.h"
#include <QStringView>
#include <array>
#include <limits>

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
  // Advance only for a physical row that could close this particular
  // fence. The signed marker comes from an int-sized document. Use wide
  // arithmetic for its magnitude and the one extra unit of separation.
  constexpr qint64 enclosingWidth(bool tilde, qint64 current) const {
    const qint64 width = marker < 0 ? -qint64(marker) : marker;
    return EditKernel::closes(bare,(marker<0)==tilde,current,width) ? width+1 : current;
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
    // A Qt paragraph includes one mandatory terminator. A larger view
    // cannot name an editor row or be represented by a signed marker.
    if (line.size() >= (std::numeric_limits<int>::max)()) return {};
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

// A newly inserted *bare* row can satisfy the lookahead of an earlier
// unpaired opener. Each kind has its own width threshold. Hidden closing
// delimiters take part in exactly the same reduction as visible rows.
struct Closers {
  std::array<int,2> widest{};
  constexpr void include(FenceBoundary b) {
    if (!b.bare || b.marker == (std::numeric_limits<int>::min)()) return;
    auto &width = widest[b.marker < 0];
    width = int(EditKernel::longestCloser(width,b.marker < 0 ? -b.marker : b.marker));
  }
};
static_assert([] {
  Closers r;
  r.include({-5,true});
  r.include({4,true});
  r.include({-6,false});
  r.include({3,true});
  return r.widest[0]==4 && r.widest[1]==5;
}(), "Language headers cannot close an orphan and marker families cannot cross");
static_assert(FenceBoundary{4, true}.closes(3) && !FenceBoundary{3, true}.closes(4) &&
              !FenceBoundary{-3, true}.closes(3) && !FenceBoundary{3, false}.closes(3));
static_assert([] {
  for (const bool tilde : {false,true})
    for (const bool bare : {false,true})
      for (int width = 3; width <= 10; ++width)
        for (int n = 3; n <= 10; ++n) {
          const FenceBoundary line{tilde ? -n : n,bare};
          const auto next = line.enclosingWidth(tilde,width);
          if (next < width || line.closes(tilde ? -int(next) : int(next)) ||
              (next > width && !line.closes(tilde ? 1-int(next) : int(next)-1)) ||
              line.enclosingWidth(!tilde,width)!=width) return false;
        }
  return true;
}(), "A code payload must fit its narrowest non-closing outer fence");
} // namespace RawCode
