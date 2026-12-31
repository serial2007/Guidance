#pragma once

// One transition per UTF-16 unit. Opaque content is consumed by its owner.
// The outer delimiter is at depth zero, never at a guessed text offset.
namespace LocationKernel {
using Size = unsigned long long;
enum class Step { Skip, Push, Pop, Finish, Escape, Quote, Unquote };
constexpr Step step(Size unit, Size opening, Size closing, Size depth, Size quote,
                    bool escaped, bool escapes, bool startsQuote, bool nested) {
  return escaped ? Step::Skip :
         escapes && unit == 92ULL ? Step::Escape :
         !(quote == 0ULL) ? (unit == quote ? Step::Unquote : Step::Skip) :
         startsQuote ? Step::Quote :
         unit == closing ? (depth == 0ULL ? Step::Finish : Step::Pop) :
         nested && unit == opening ? Step::Push : Step::Skip;
}
constexpr Size lastUnit(Size past) { return past == 0ULL ? 0ULL : past - 1ULL; }
static_assert(step(')', '(', ')', 1, 0, false, true, false, true)==Step::Pop &&
              step(')', '(', ')', 0, 0, true, true, false, true)==Step::Skip &&
              step('>', '<', '>', 0, '"', false, false, false, false)==Step::Skip);
}
