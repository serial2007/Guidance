#pragma once

// Exact admission rules shared by layout, frame publication and the
// formal rendering model. Geometry is measured before viewport clipping.
namespace RenderKernel {
using Size = unsigned long long;
// An empty paragraph still has a measured layout band. An absent
// editing mirror cannot turn that band into zero physical rows.
constexpr Size displayedLines(Size shaped,bool empty,bool measured) {
  return shaped==0ULL && empty && measured ? 1ULL : shaped;
}
constexpr bool usePitch(bool fixed,Size rows) {
  return fixed && 0ULL<rows;
}
constexpr bool useGlyphBox(bool hasWidth,bool hasHeight) {
  return hasWidth && hasHeight;
}
// Inclusive dirty edges in the old block index. The caller maps them
// to leaves before splicing. The new upper edge shifts with the edit.
constexpr Size predecessor(Size first) {
  return first == 0ULL ? 0ULL : first - 1ULL;
}
constexpr Size successor(Size last, Size limit) {
  return last < limit ? last + 1ULL : limit;
}
constexpr bool contains(Size first, Size stop, Size index) {
  return first <= index && index < stop;
}
constexpr bool admit(bool owner, bool epoch, bool row) {
  return owner && epoch && row;
}
constexpr bool deliver(bool owner, bool generation, bool live, bool geometry) {
  return owner && generation && live && geometry;
}
// The local damage program can compare aligned resident rows only.
// A generation is the identity of immutable paint commands. A surviving
// generation can still occupy a different part of the screen.
constexpr bool comparable(bool local, bool span, bool scroll, bool blocks, bool rows) {
  return local && span && scroll && blocks && rows;
}
constexpr bool samePaint(bool generation, bool geometry) {
  return generation && geometry;
}
constexpr bool boundedChange(bool previous, bool next) {
  return previous && next;
}
constexpr bool localDamage(bool comparableRows, bool hasDamage, bool sameWidth) {
  return comparableRows && hasDamage && sameWidth;
}
constexpr bool showGutter(bool literal, bool numbered, bool fenced) {
  return literal || (numbered && fenced);
}
constexpr bool justify(bool prose, bool object, bool authored, bool preference) {
  return prose && !object && !authored && preference;
}
constexpr bool center(bool enabled, bool markdown, bool authored) {
  return enabled && (markdown || !authored);
}
constexpr bool grid(bool positive, bool validLeading) {
  return positive && validLeading;
}
constexpr bool intersects(bool row, bool clip, bool aboveEnd, bool belowStart) {
  return row && clip && aboveEnd && belowStart;
}
constexpr bool projected(bool current, bool updating, bool scroll, bool generation) {
  return current && !updating && scroll && generation;
}
constexpr bool sameView(bool selection, bool active, bool projection) {
  return selection && (!active || projection);
}
constexpr bool sameGeometry(bool metrics, bool page, bool size, bool scale, bool zoom) {
  return metrics && page && size && scale && zoom;
}
} // namespace RenderKernel
