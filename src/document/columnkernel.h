#pragma once
namespace ColumnKernel {
using Size=unsigned long long;
// An unchanged island is flanked by a document edge or a glyph absent
// from every changed slice. Repeated glyphs bordering a changed slice
// cannot be assigned by the arbitrary tie-break of a text diff.
constexpr bool transfer(bool equal, bool object) {
  return equal && !object;
}
constexpr bool physicalBreak(bool available, Size body, Size raw, bool owned) {
  return available && body==10ULL && raw==10ULL && owned;
}
// A visible break may straddle a hidden closing row. When it survives,
// both neighbouring edits stop at the complete source spelling. A
// selected paragraph break can consume only the LF outside the closer.
constexpr Size edgeFirst(Size inner, Size outer, bool retained) {
  return retained ? inner : outer;
}
constexpr Size edgeLast(Size outer, bool physical) {
  return physical ? outer : outer==0ULL ? 0ULL : outer-1ULL;
}
constexpr bool edgeAvailable(bool retained, bool physical) {
  return retained || physical;
}
// The same half-open spans are used for paragraphs, groups and frames.
// A visible interval may be empty. A physical owner has a real spelling.
constexpr bool owner(Size start,Size stop,Size visible,Size first,Size past,Size source) {
  return start<=stop && stop<=visible && first<past && past<=source;
}
constexpr bool whole(Size start,Size stop,Size low,Size high,bool cutsLeft,bool cutsRight) {
  return start<=stop && start==low && stop==high && !cutsLeft && !cutsRight;
}
constexpr bool earlier(Size pos,Size first,Size past,bool backward) {
  return backward ? first<pos : pos<past;
}
} // namespace ColumnKernel
