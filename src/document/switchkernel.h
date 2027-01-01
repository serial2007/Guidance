#pragma once
// Navigation only. Positions recovered across views never authorize edits.
namespace SwitchKernel {
using Size = unsigned long long;
constexpr bool returning(bool reverse, bool sameBody, bool sameSource,
                         bool bodyRevision, bool sourceRevision) {
  return reverse && sameBody && sameSource && bodyRevision && sourceRevision;
}
constexpr bool contains(Size first, Size last, Size pos) {
  return first<=pos && pos<=last;
}
constexpr Size bound(Size pos, Size last) {
  return pos<last ? pos : last;
}
constexpr bool translated(bool same, bool softBreak, bool space) {
  return same || (softBreak && space);
}
constexpr bool reuseEdge(bool current, bool sameFirst, bool sameTrack, bool samePan, bool sameY) {
  return current && sameFirst && sameTrack && samePan && sameY;
}
constexpr bool atOrigin(bool top, bool left) {
  return top && left;
}

constexpr bool snapshot(bool editing, bool pending, bool current, bool sameText,
                        bool sameBodySize, bool sameSourceSize) {
  return !editing && !pending && current && sameText && sameBodySize && sameSourceSize;
}
// Empty runs align at the following occupied row. Structural padding
// present on only one side cannot send the cursor past that row.
constexpr Size blank(Size stop, Size available, Size distance) {
  return bound(distance,available)<=stop ? stop-bound(distance,available) : stop;
}
constexpr bool flipped(bool forward, bool backward, Size anchor, Size focus) {
  return (forward && focus<anchor) || (backward && anchor<focus);
}
} // namespace SwitchKernel
static_assert(SwitchKernel::blank(5,2,4)==3 && SwitchKernel::blank(5,2,1)==4 &&
              !SwitchKernel::returning(true,true,true,true,false));
