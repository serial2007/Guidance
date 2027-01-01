#pragma once

namespace FormulaGuard {
using Size = unsigned long long;
constexpr bool unitRisk(Size c, bool label) {
  return (label && (c==91ULL || c==93ULL || c==92ULL || c==36ULL)) ||
         (c==10ULL || c==13ULL || c==96ULL);
}
// The raw spelling is also read by the HTML, reference and block passes.
// A bare inequality such as x < y stays readable.
constexpr bool edgeRisk(Size c, Size next, bool nextLetter, bool cell) {
  return (c==93ULL && (next==40ULL || next==58ULL || next==91ULL)) ||
         (c==60ULL && (nextLetter || next==33ULL || next==63ULL)) ||
         (c==126ULL && next==126ULL) || (cell && c==124ULL);
}
constexpr bool conflict(Size c, Size next, bool nextLetter, bool cell, bool label) {
  return unitRisk(c,label) || edgeRisk(c,next,nextLetter,cell);
}
} // namespace FormulaGuard
