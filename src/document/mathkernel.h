#pragma once
// A candidate is examined before escaping: the backslash at the head
// of \) or \] belongs to the closer. A quoted backslash cannot close it.
namespace MathKernel {
using Size = unsigned long long;
constexpr bool closesMath(bool dollar, bool display, Size unit, Size next) {
  return dollar ? unit == 36ULL && (!display || next == 36ULL)
                : unit == 92ULL && next == (display ? 93ULL : 41ULL);
}
constexpr bool quotesNext(Size unit, Size next) {
  // LF must be visited even when preceded by an odd number of slashes.
  return unit == 92ULL && !(next == 10ULL) && !(next == 13ULL);
}
constexpr bool stopsInline(bool display, Size unit) {
  return !display && (unit == 10ULL || unit == 13ULL);
}
constexpr bool openMath(Size unit, Size next) {
  return unit == 36ULL || (unit == 92ULL && (next == 40ULL || next == 91ULL));
}
constexpr bool displayMath(Size unit, Size next) {
  return unit == 36ULL ? next == 36ULL : next == 91ULL;
}
constexpr Size mathWidth(bool dollar, bool display) {
  return dollar && !display ? 1ULL : 2ULL;
}
static_assert(!quotesNext('\\','\n') && !quotesNext('\\','\r') && quotesNext('\\','\\'));
static_assert(closesMath(false,true,'\\',']') && !closesMath(false,true,'\\',')') &&
              closesMath(true,true,'$','$') && !closesMath(true,true,'$',0));
} // namespace MathKernel
