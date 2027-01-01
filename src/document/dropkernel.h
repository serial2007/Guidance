#pragma once
namespace DropKernel {
using Size = unsigned long long;
constexpr bool outside(Size first, Size past, Size target) {
  return first<past && (target<first || past<target);
}
// Publish the move only after a nonempty insertion has been observed.
// The origin is still intact at this point, including for rightward moves.
constexpr bool inserted(Size oldSize, Size newSize, Size target, Size cursor) {
  return oldSize<=newSize && target<=cursor && oldSize<newSize && cursor-target==newSize-oldSize;
}
constexpr bool follows(Size first,Size past,Size target,Size cursor,Size startNow,Size stopNow) {
  return target<=cursor && (target<first
      ? (first<=startNow && past<=stopNow && startNow-first==cursor-target && stopNow-past==cursor-target)
      : (past<target && startNow==first && stopNow==past));
}
constexpr bool receipt(Size point, Size position, Size removed, Size added) {
  return position<=point && point-position<=removed && removed<added;
}
constexpr bool acknowledge(bool live, bool sameDocument, bool issued, bool grew) {
  return live && sameDocument && issued && grew;
}
}
