#pragma once
namespace HighlightKernel {
using Size=unsigned long long;
// Extents are nonnegative pixel counts. Allocate only missing height.
// Spare space on the other side can absorb a clipped baseline.
constexpr Size minimum(Size a,Size b) { return a<b ? a : b; }
constexpr Size difference(Size a,Size b) { return b<=a ? a-b : 0ULL; }
constexpr Size above(Size room,Size below,Size need,Size preferred) {
  return minimum(room,preferred<difference(need,below) ? difference(need,below) : minimum(need,preferred));
}
constexpr Size below(Size room,Size need,Size aboveUsed) {
  return minimum(room,difference(need,aboveUsed));
}
constexpr bool adjacent(Size last,Size first,bool same) { return last==first && same; }
constexpr bool ordinary(bool intrinsic,bool covered) { return !intrinsic && covered; }
} // namespace HighlightKernel
