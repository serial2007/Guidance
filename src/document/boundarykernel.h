#pragma once
namespace BoundaryKernel {
using Size=unsigned long long;
constexpr bool accepts(Size unit,Size width) {
  return 0ULL<width && width<=3ULL &&
         (unit==42ULL || unit==95ULL || (unit==126ULL && width<=2ULL));
}
constexpr bool fits(Size start,Size width,Size size) {
  return start<=size && width<=size-start;
}
constexpr bool numeric(Size unit,Size width,bool leftDigit,bool rightDigit) {
  return width==1ULL && unit==126ULL && leftDigit && rightDigit;
}
constexpr bool opening(bool nextSpace,bool wordBoundary,bool strike,bool prevWord,bool han) {
  return !nextSpace && (!wordBoundary || strike || !prevWord || han);
}
constexpr bool closing(bool open,bool prevSpace,bool afterFirst) {
  return open && !prevSpace && afterFirst;
}
constexpr bool edge(bool adjacent,bool punctuation,bool symbol,bool wordBoundary,
                    bool entity,bool space,bool outerPunctuation,bool valid) {
  return (adjacent && (punctuation || symbol || wordBoundary)) ||
         (entity && !space && !outerPunctuation && valid);
}
} // namespace BoundaryKernel
