#pragma once
#include "document/editkernel.h"
#include <cstdint>
#include <limits>
#include <optional>

// UTF-16 offsets, independent of layout, viewport bounds and Qt.
namespace Logical {
struct Span {
  int first = 0, end = 0;
  constexpr bool empty() const { return first >= end; }
  constexpr int length() const { return empty() ? 0 : end-first; }
  constexpr bool contains(int pos) const { return first <= pos && pos < end; }
  constexpr Span intersect(Span other) const {
    const int a = first > other.first ? first : other.first;
    const int b = end < other.end ? end : other.end;
    return a < b ? Span{a, b} : Span{};
  }
};

struct Endpoints {
  int anchor, focus;
  constexpr Span ordered() const {
    if (anchor<0 || focus<0) return {-1,-1};
    return {int(EditKernel::lowerEdge(anchor,focus)),int(EditKernel::upperEdge(anchor,focus))};
  }
  constexpr bool valid(int units) const {
    return ordered().first >= 0 && ordered().end <= units;
  }
  // The document terminator is not editable. Interior paragraph separators
  // belong to the preceding block, including an otherwise empty paragraph.
  static constexpr Endpoints all(int characters) { return {0, characters-1}; }
};

struct BlockSlice {
  Span text; // absolute positions, without the block separator
  bool separator = false;
  constexpr bool empty() const { return text.empty() && !separator; }
  static constexpr BlockSlice of(Span selection, int position, int length) {
    const int stop = position + length - 1;
    return {selection.intersect({position, stop}), selection.contains(stop)};
  }
};
static_assert([] {
  for (int a = 0; a <= 9; ++a)
    for (int b = 0; b <= 9; ++b) {
      const Endpoints endpoints{a, b};
      const auto span = endpoints.ordered();
      if (!endpoints.valid(9) || span.length() != (a > b ? a-b : b-a))
        return false;
      int count = 0;
      for (int n = 0; n < 3; ++n) {
        const auto part = BlockSlice::of(span, n*3, 3);
        count += part.text.length() + int(part.separator);
      }
      if (count != span.length())
        return false;
    }
  return Endpoints::all(1).ordered().empty() && Endpoints::all(10).focus == 9 &&
         !Endpoints{-1, 0}.valid(9) && !Endpoints{10, 0}.valid(9) &&
         BlockSlice::of({3, 4}, 3, 1).separator && BlockSlice::of({0, 3}, 3, 4).empty();
}(), "Every selected unit belongs to one and only one block in either direction");

// A model allocates a nonzero identity for each new document, even if its
// text or revision matches an earlier one. Window requests have their own lifetime.
struct VersionStamp {
  std::uint64_t document = 0, revision = 0;
  constexpr bool valid() const { return document != 0; }
  constexpr bool current(VersionStamp other) const {
    return valid() && document == other.document && revision == other.revision;
  }
};

// Coordinates refer to the text immediately before this replacement.
// Apply disjoint edits in descending order to use their original offsets.
struct Replacement {
  Span removed;
  int inserted = 0;
  constexpr bool valid(int units) const {
    return removed.first >= 0 && removed.first <= removed.end && removed.end <= units &&
           inserted >= 0 && inserted <= (std::numeric_limits<int>::max)() - (units-removed.length());
  }
};

enum class Affinity { Left, Right };
struct Anchor {
  int offset = 0;
  Affinity affinity = Affinity::Right;
  constexpr bool valid(int units) const { return offset >= 0 && offset <= units; }
  // A replacement deletes first, then inserts at the seam. The same rule
  // applies to both former boundaries and to a zero-width insertion.
  [[nodiscard]] constexpr bool apply(Replacement change, int units) {
    if (!valid(units) || !change.valid(units)) return false;
    if (offset > change.removed.end)
      offset = offset - change.removed.length() + change.inserted;
    else if (offset >= change.removed.first)
      offset = change.removed.first + (affinity == Affinity::Right ? change.inserted : 0);
    return true;
  }
  // Structural display replacement can keep an interior source point.
  // Only accept a local image within its owner. Outside points and
  // missing images use the ordinary shift and edge-affinity rules.
  [[nodiscard]] constexpr bool project(Replacement change, int units, int local) {
    const int prior=offset;
    if (!apply(change,units)) return false;
    if (prior>=change.removed.first && prior<=change.removed.end &&
        local>=0 && local<=change.inserted)
      offset=change.removed.first+local;
    return true;
  }
};

struct AnchoredSelection {
  Anchor anchor, focus;
  constexpr Endpoints endpoints() const { return {anchor.offset, focus.offset}; }
  // Keep adjacent insertions outside an ordinary selection, in either direction.
  static constexpr AnchoredSelection from(Endpoints p, Affinity caret = Affinity::Right) {
    if (p.anchor == p.focus) return {{p.anchor, caret}, {p.focus, caret}};
    return p.anchor < p.focus
        ? AnchoredSelection{{p.anchor, Affinity::Right}, {p.focus, Affinity::Left}}
        : AnchoredSelection{{p.anchor, Affinity::Left}, {p.focus, Affinity::Right}};
  }
  // Source lengths exclude the Qt document terminator. Select All expands
  // at both edges, even when the whole document was temporarily deleted.
  static constexpr AnchoredSelection wholeText(int units, bool reverse = false) {
    const Anchor first{0, Affinity::Left}, last{units, Affinity::Right};
    return reverse ? AnchoredSelection{last, first} : AnchoredSelection{first, last};
  }
  [[nodiscard]] constexpr bool apply(Replacement change, int units, Endpoints inside={-1,-1}) {
    auto next = *this;
    if (!next.anchor.project(change, units, inside.anchor) ||
        !next.focus.project(change, units, inside.focus)) return false;
    // When the entire original selection was consumed, the inward anchors
    // meet or cross. Collapse at the insertion end, never invert the range.
    const bool forward = anchor.offset < focus.offset;
    auto &low = forward ? next.anchor : next.focus;
    auto &high = forward ? next.focus : next.anchor;
    if (anchor.offset != focus.offset && low.affinity == Affinity::Right && low.offset >= high.offset)
      high = low;
    *this = next;
    return true;
  }
};
static_assert([] {
  auto reverse=AnchoredSelection::from({16,11});
  auto across=AnchoredSelection::from({3,19});
  return reverse.apply({{8,17},12},25,{11,4}) &&
         reverse.anchor.offset==19 && reverse.focus.offset==12 &&
         across.apply({{8,17},12},25,{5,7}) &&
         across.anchor.offset==3 && across.focus.offset==22;
}(), "Projection retains both directed endpoints without moving outside points into the owner");

class AnchorSnapshot final {
  VersionStamp stamp;
  AnchoredSelection selection;
public:
  constexpr AnchorSnapshot(VersionStamp version, AnchoredSelection points)
      : stamp(version), selection(points) {}
  constexpr bool valid(VersionStamp current, int units) const {
    return stamp.current(current) && selection.endpoints().valid(units);
  }
  constexpr std::optional<AnchoredSelection> resolve(VersionStamp current, int units) const {
    if (!valid(current, units)) return {};
    return selection;
  }
};

static_assert([] {
  constexpr VersionStamp version{1, 0};
  auto backwards = AnchoredSelection::from({7, 2});
  const AnchorSnapshot saved{version, backwards};
  if (!saved.valid(version, 7) || saved.valid({2, 0}, 7) || saved.valid({1, 1}, 7) ||
      saved.valid(version, 6) || VersionStamp{}.current({})) return false;
  if (!backwards.apply({{1, 4}, 1}, 7) || backwards.anchor.offset != 5 || backwards.focus.offset != 2 ||
      !backwards.apply({{2, 5}, 2}, 5) || backwards.anchor.offset != 4 || backwards.focus.offset != 4)
    return false;
  auto all = AnchoredSelection::wholeText(3, true);
  return all.apply({{0, 3}, 0}, 3) && all.apply({{0, 0}, 4}, 0) &&
         all.anchor.offset == 4 && all.focus.offset == 0;
}(), "Async positions require the exact version and edits preserve selection direction");
} // namespace Logical
