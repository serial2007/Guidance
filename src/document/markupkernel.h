#pragma once

// Shared by the literal writer, cursor mapping and automatic input.
// Symbols such as backtick and dollar are not QChar::isPunct(). The
// grammar uses printable, non-alphanumeric ASCII, independent of locale.
namespace MarkupKernel {
using Size = unsigned long long;
constexpr bool punctuation(Size ch) {
  return (33ULL <= ch && ch <= 47ULL) || (58ULL <= ch && ch <= 64ULL) ||
         (91ULL <= ch && ch <= 96ULL) || (123ULL <= ch && ch <= 126ULL);
}
// The block action moves to EndOfBlock. A prefix before existing text
// belongs to the separate, explicit space-terminated prefix operation.
constexpr bool fenceAtCaret(bool block, bool table, bool last, bool finalRow) {
  return last && (block ? finalRow : !table);
}
constexpr bool consecutive(Size position, Size previous, Size width, Size column,
                           bool sameOwner, bool untouched, bool suffix) {
  return sameOwner && untouched && suffix && position == previous && 0ULL < width && width <= column;
}
// A frame owns an empty Qt boundary. Two adjacent frames share it.
constexpr Size reserved(bool start, bool tableBefore, bool tableAfter) {
  return start ? (tableAfter ? 1ULL : 0ULL) : (tableBefore && !tableAfter ? 2ULL : 1ULL);
}
constexpr Size additional(Size blank, Size structural) {
  return structural <= blank ? blank - structural : 0ULL;
}
// A frame exit owns one physical break before its continuation marker.
// A normal block reuses the left separators in order. Never move the
// insertion site past the right edge of the original gap.
constexpr Size gapPrefix(bool frame, Size left, Size available) {
  return frame ? (available == 0ULL ? 0ULL : 1ULL) :
                 (left <= available ? left : available);
}
static_assert(gapPrefix(true,2,3)==1 && gapPrefix(true,2,0)==0 &&
              gapPrefix(false,3,2)==2 && gapPrefix(false,2,4)==2);
// A structural insertion into the final empty paragraph has no
// text leaf. Its original and current boundaries must still agree.
constexpr bool emptyOwner(bool eligible, Size basis, Size origin, Size start, Size removed) {
  return eligible && basis == origin && basis == start && removed == 0ULL;
}
static_assert(emptyOwner(true, 2, 2, 2, 0) && !emptyOwner(true, 2, 1, 2, 0) &&
              !emptyOwner(true, 2, 2, 2, 1));
} // namespace MarkupKernel
