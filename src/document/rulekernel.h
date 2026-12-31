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
}
