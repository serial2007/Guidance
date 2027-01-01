#pragma once
namespace RuleKernel {
using Size = unsigned long long;
// Rules are structural rows, never the paragraph the caret skips to.
// The editable unit is the rule's own separator in either direction.
constexpr bool reaches(bool back, bool start, bool end, bool before, bool after) {
  return back ? start && before : end && after;
}
constexpr bool owned(Size pos, Size limit, Size next, bool empty, bool separator) {
  return pos<limit && next==pos+1ULL && empty && separator;
}
constexpr bool padding(Size c, bool leading) {
  return c==32ULL || c==9ULL || (leading && c==62ULL);
}
constexpr bool mark(Size c) {
  return c==45ULL || c==42ULL || c==95ULL;
}
constexpr bool enough(Size count) { return 3ULL<=count; }
constexpr bool aligned(Size sourceRows, Size bodyRows) {
  return 0ULL<sourceRows && sourceRows==bodyRows;
}
constexpr bool deletion(Size removed, Size added, Size cursor, Size rowStart, bool table) {
  return 0ULL<removed && added==0ULL && cursor==rowStart && !table;
}
constexpr Size extra(Size feeds) {
  return 2ULL<=feeds ? feeds-2ULL : 0ULL;
}
// Interior joins keep the left and right block apart. At EOF the
// previous owner determines how to spell the surviving caret paragraph.
constexpr Size separation(bool prior) {
  return prior ? 2ULL : 0ULL;
}
}
