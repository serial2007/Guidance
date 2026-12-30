#pragma once
#include "document/editkernel.h"
#include <cstdint>
#include <limits>
#include <optional>

namespace InputMethod {
// The two cuts are ordered. First erase the selection in the original
// string, then apply the IME's relative replacement in the remaining
// string. The bounding range is for a single notification and undo only.
// It is not permission to write the characters between disjoint cuts.
class Plan final {
  int origin, selected, at, length;
  constexpr Plan(int a, int n, int p, int k) : origin(a), selected(n), at(p), length(k) {}
public:
  static constexpr int limit = (std::numeric_limits<int>::max)()-1;
  static constexpr std::optional<Plan> resolve(int size, int anchor, int focus, int offset,
                                               int removed, std::int64_t put, std::int64_t preedit) {
    if (size<0 || size>limit || anchor<0 || focus<0 || removed<0 || put<0 || preedit<0) return {};
    const int first = int(EditKernel::lowerEdge(anchor,focus));
    const int last = int(EditKernel::upperEdge(anchor,focus));
    if (last>size) return {};
    const int rest = size-(last-first);
    const auto point = std::int64_t(first)+offset;
    if (point<0 || !EditKernel::spliceable(rest,point,removed,put,limit)) return {};
    if (preedit>limit-(rest-removed+put)) return {};
    return Plan(first,last-first,int(point),removed);
  }
  constexpr int start() const { return origin; }
  constexpr int deleted() const { return selected; }
  constexpr int target() const { return at; }
  constexpr int erased() const { return length; }
  constexpr int firstCut() const {
    return selected==0 ? at : int(EditKernel::lowerEdge(origin,at));
  }
  constexpr int endCut() const {
    return selected==0 ? at+length : int(EditKernel::upperEdge(origin,at+length))+selected;
  }
  constexpr bool separate() const {
    return selected!=0 && (origin<at || at+length<origin);
  }
};
static_assert([] {
  constexpr auto top = (std::numeric_limits<int>::max)();
  constexpr auto low = (std::numeric_limits<int>::min)();
  return !Plan::resolve(top-1,top-1,top-1,top,0,0,0) &&
         !Plan::resolve(top-1,top-1,top-1,low,0,0,0) &&
         Plan::resolve(top-1,top-1,0,0,0,top-1,0).has_value() &&
         !Plan::resolve(top-1,top-1,0,0,0,top-1,1);
}(), "All signed input coordinates are checked before narrowing");
} // namespace InputMethod
