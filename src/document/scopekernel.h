#pragma once
// Scope of a parser decision. All coordinates refer to the input, never
// the shorter string fed to the block parser. See formal/Scopes.v.
namespace ScopeKernel {
using Size = unsigned long long;
// An unterminated row has priority over the ordinary inline parser.
// A completed code block, math payload or stylesheet owns its spelling.
constexpr bool literal(bool opaque, bool broken, bool unmatched) {
  return !opaque && (broken || unmatched);
}
// Cells own fields, not their pipes or a newline. A parser-only blank
// line would terminate the frame and reclassify all subsequent rows.
constexpr bool separate(bool cell, bool adjacent) {
  return !cell && adjacent;
}
constexpr bool continuous(bool empty, bool opaque, bool broken, bool cell, bool stylesheet) {
  return !empty && !opaque && !broken && !cell && !stylesheet;
}
constexpr bool crossMath(bool display, bool blank, bool fence, bool grid) {
  return display && !blank && !fence && !grid;
}
constexpr bool fieldCount(Size expected, Size actual, bool trailing) {
  return 0ULL < actual &&
         (expected == actual || (trailing && 1ULL <= expected && actual == expected - 1ULL));
}
// A damaged row retains its parent grid. A lone bar in prose or
// a protected span does not establish a row without an outer pipe.
constexpr bool repairRow(Size actual, bool leading) {
  return leading || 1ULL < actual;
}
static_assert(repairRow(3,false) && repairRow(1,true) && !repairRow(1,false));
constexpr bool spanning(Size rows, Size columns) {
  return 1ULL < rows || 1ULL < columns;
}
static_assert(!spanning(1,1) && spanning(1,2) && spanning(2,1));
constexpr bool inside(Size first, Size stop, Size left, Size right) {
  return left <= first && first <= stop && stop <= right;
}
constexpr Size cssCloser(Size unit) {
  return unit == 40ULL ? 41ULL : unit == 91ULL ? 93ULL : unit == 123ULL ? 125ULL : 0ULL;
}
constexpr bool cssEnd(Size unit) {
  return unit == 41ULL || unit == 93ULL || unit == 125ULL;
}
constexpr bool quoted(Size unit) {
  return unit == 39ULL || unit == 34ULL;
}
// A new owner cuts an incomplete stylesheet. Only the next structural
// token may close it, so an opener can never borrow a later pair.
constexpr bool ownsStyle(bool hasEnd, bool crossesOwner) {
  return hasEnd && !crossesOwner;
}
static_assert(ownsStyle(true,false) && !ownsStyle(true,true) && !ownsStyle(false,false));
constexpr bool closesTag(bool open, bool same, bool ending) {
  return ending && open && same;
}
constexpr bool canRestore(bool inGrid, bool multi, bool crossesFrame) {
  return !crossesFrame && !(inGrid && multi);
}
// rightmost is inclusive. A cut immediately AFTER the last covered
// unit is legal. A table field has its own entry and exit state.
constexpr Size reach(Size previous, Size stop) {
  return previous < stop ? stop : previous;
}
constexpr bool cut(bool isolated, Size point, Size rightmost) {
  return isolated || rightmost <= point;
}
constexpr bool report(bool fault, bool opaque, bool empty) {
  return fault && !opaque && !empty;
}
static_assert(!separate(true,true) && !continuous(false,false,false,true,false) &&
              !crossMath(true,false,false,true) && literal(false,true,false) &&
              !literal(true,true,true) && !fieldCount(2,3,false));
} // namespace ScopeKernel
