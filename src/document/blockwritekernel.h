#pragma once

// All positions are half-open document offsets. Validating both spaces
// prevents a Qt notification for an adjacent row from selecting its owner.
namespace BlockWriteKernel {
using Size = unsigned long long;
constexpr bool inside(Size first, Size stop, Size lower, Size upper) {
  return lower<=first && first<=stop && stop<=upper;
}
constexpr bool edited(Size original, Size oldEnd, Size start, Size newEnd) {
  return original<oldEnd || start<newEnd;
}
constexpr bool ordered(Size prior, Size first, Size stop, Size size) {
  return prior<=first && first<stop && stop<=size;
}
constexpr bool room(Size limit, Size emitted, Size keep, Size value) {
  return emitted<=limit && keep<=limit-emitted && value<=limit-emitted-keep;
}
static_assert(inside(2,2,1,2) && !inside(1,3,0,2) && !inside(2,1,0,3) &&
              !edited(3,3,4,4) && edited(3,3,4,5) && !ordered(9,8,10,20) &&
              room(9,2,3,4) && !room(9,2,3,5));
}
