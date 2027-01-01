#pragma once

namespace ImageLabelKernel {
using Size = unsigned long long;
constexpr bool delimiter(Size unit) { return unit==124ULL || unit==59ULL; }
constexpr bool digit(Size unit) { return 48ULL<=unit && unit<=57ULL; }
constexpr bool validWidth(Size digits) { return 1ULL<=digits && digits<=5ULL; }
constexpr Size bounded(Size value) {
  return value==0ULL ? 1ULL : 8192ULL<value ? 8192ULL : value;
}
// The caller has already classified nonfinite/nonpositive values and
// saturated the upper end. Every threshold here is an exact half-pixel.
constexpr Size rounded(Size integral,bool upperHalf) {
  return integral<8192ULL ? bounded(upperHalf ? integral+1ULL : integral) : 8192ULL;
}
// Zero denotes an absent property, unlike an explicit zero in source.
constexpr Size widthFor(bool keepImplicit, Size axes, Size width) {
  return (keepImplicit || !(axes==0ULL)) && !(width==0ULL) ? bounded(width) : 0ULL;
}
constexpr Size heightFor(Size axes, Size width, Size height) {
  return width==0ULL || axes==1ULL || height==0ULL ? 0ULL : bounded(height);
}
static_assert(!validWidth(0) && !validWidth(6) && bounded(0)==1 && bounded(8193)==8192);
}
