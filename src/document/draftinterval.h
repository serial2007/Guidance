#pragma once
#include "document/draftkernel.h"
#include <optional>

namespace DraftKernel {
// Only previously checked notifications reach follow. A left edit
// implies removed<=first, and the resulting document bounds both sums.
struct Interval {
  int first, limit;
  constexpr std::optional<Interval> follow(int pos, int removed, int added) const {
    if (earlier(first,limit,pos,pos+removed))
      return Interval{first-removed+added,limit-removed+added};
    if (later(first,limit,pos)) return *this;
    return {};
  }
};
static_assert(!Interval{1,1}.follow(1,0,1) && !Interval{0,2}.follow(1,1,1) &&
              Interval{2,4}.follow(0,2,1)->first==1 &&
              Interval{2,4}.follow(4,1,0)->limit==4);
} // namespace DraftKernel
