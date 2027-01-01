#pragma once

// Positions are half-open and have passed the editor's extent check.
// A collapsed insertion point is owned too. A new edit at that exact
// seam must not retarget a pending draft to either side of the change.
namespace DraftKernel {
using Size = unsigned long long;
constexpr bool earlier(Size a, Size z, Size pos, Size stop) {
  return stop<=a && (pos<a || a<z);
}
constexpr bool later(Size a, Size z, Size pos) {
  return z<=pos && (z<pos || a<z);
}
constexpr bool authorized(bool live, bool bound, bool exclusive, bool writable, bool active) {
  return live && bound && exclusive && writable && active;
}
constexpr bool sameObject(Size count, bool replacement, bool formula, bool source, bool mode) {
  return count==1ULL && replacement && formula && source && mode;
}
constexpr bool sameDraft(bool ticket, bool text, bool mode) {
  return ticket && text && mode;
}
constexpr bool submit(bool accepted, bool blank, bool creating, bool modeChanged, bool textChanged) {
  return accepted && !blank && (creating || modeChanged || textChanged);
}
constexpr bool allowNew(bool writable, bool body, bool available, bool protectedBlock,
                        bool inlineCode, bool complex) {
  return writable && body && available && !protectedBlock && !inlineCode && !complex;
}
constexpr bool closeDraft(bool matchingOpener, bool locked, bool selected, bool atEnd, bool paired,
                          bool tailDollar, bool escaped) {
  return matchingOpener && !locked && !selected && atEnd && (!paired || tailDollar) && !escaped;
}
} // namespace DraftKernel
