#pragma once
namespace EscapeKernel {
using Size=unsigned long long;
enum class Step { Ignore, Push, Drop, Clear };
constexpr bool opener(Size c) { return c==40ULL || c==91ULL; }
constexpr bool label(bool literal, Size c) { return literal && c==91ULL; }
constexpr bool owes(bool literal, bool escaped, Size c) {
  return label(literal,c) || (escaped && opener(c));
}
// One closer can discharge at most one opener. Ordinary [ requires
// a literal ], whereas a quoted opener may also match a decoded entity.
// In an unresolved quoted group every nested pair has its own depth.
constexpr Step step(bool pending, bool inLabel, bool literal, bool escaped, Size top, Size c) {
  return opener(c) ? (owes(literal,escaped,c) || (pending && !inLabel) ? Step::Push : Step::Ignore) :
         !pending ? Step::Ignore :
         inLabel ? (literal && c==93ULL ? Step::Drop : Step::Ignore) :
         !(c==41ULL || c==93ULL) ? Step::Ignore :
         top==(c==41ULL ? 40ULL : 91ULL) ? Step::Drop : Step::Clear;
}
} // namespace EscapeKernel
