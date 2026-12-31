#pragma once
namespace LiteralKernel {
using Size = unsigned long long;
// A missing neighbour is distinct from a literal NUL.
constexpr bool gap(bool missing, Size ch) {
  return missing || ch==32ULL || ch==9ULL;
}
constexpr bool ordinal(Size digits, Size mark, bool missing, Size next) {
  return 0ULL<digits && digits<=9ULL && (mark==46ULL || mark==41ULL) && gap(missing,next);
}
constexpr bool underline(Size mark, bool uniform) {
  return uniform && (mark==45ULL || mark==61ULL);
}
constexpr bool checkbox(bool unmarkedItem, Size first, Size flag, Size last, bool missing, Size next) {
  return unmarkedItem && first==91ULL && (flag==32ULL || flag==88ULL || flag==120ULL) &&
         last==93ULL && gap(missing,next);
}
constexpr bool closingHashes(bool heading, bool missing, Size prior) {
  return heading && gap(missing,prior);
}
} // namespace LiteralKernel
