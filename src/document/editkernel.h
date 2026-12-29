#pragma once

// Keep these decisions free of Qt and side effects. formal/check.py translates
// their Clang ASTs, not a list of sample inputs, into Rocq terms. Subtraction
// is evaluated only after the order check. Do not replace it by pos + size.
namespace EditKernel {
using Size = unsigned long long;

constexpr bool permits(Size first, Size last, Size pos, Size count) {
  return first <= pos && pos <= last && count <= last - pos;
}
// Negative signed arguments become large unsigned values and fail the
// upper bound. Check each difference before forming any signed sum.
constexpr bool spliceable(Size size, Size pos, Size removed, Size added, Size limit) {
  return size <= limit && pos <= size && removed <= size - pos &&
         removed <= size && size - removed <= limit && added <= limit - (size - removed);
}
// Observed Qt notification lengths may include the terminal paragraph
// marker on either side. User positions never go through this conversion.
constexpr bool noticeFits(Size available, Size reported) {
  return reported == 0ULL ? true : reported - 1ULL <= available;
}
constexpr Size noticeUnits(Size available, Size reported) {
  return reported <= available ? reported : available;
}
constexpr Size lowerEdge(Size anchor, Size focus) {
  return anchor <= focus ? anchor : focus;
}
constexpr Size upperEdge(Size anchor, Size focus) {
  return anchor <= focus ? focus : anchor;
}
constexpr bool insertionPoint(bool body, bool recovering, bool noSource, bool noBefore, bool noAfter) {
  return body && !recovering && noSource && noBefore && noAfter;
}
constexpr bool intactBoundary(bool pair, bool crlf) {
  return !pair && !crlf;
}
constexpr bool closes(bool bare, bool sameKind, Size opening, Size ending) {
  return bare && sameKind && opening <= ending;
}
// Per-marker subtree summaries. A hit exists iff a child or this node
// has an eligible boundary, regardless of adjacent non-fence errors.
constexpr Size shortestOpener(Size a, Size b) { return a <= b ? a : b; }
constexpr Size longestCloser(Size a, Size b) { return a <= b ? b : a; }
constexpr bool openerHere(Size shortest, Size width) { return shortest <= width; }
constexpr bool closerHere(Size longest, Size width) { return width <= longest; }
constexpr bool supplyLF(bool implicitRow, bool nonempty) {
  return implicitRow && nonempty;
}
constexpr bool copySource(bool someLiteral, bool allLiteral) {
  return someLiteral && allLiteral;
}
constexpr bool mirror(bool displayOnly, bool automatic, bool sameLength) {
  return !displayOnly || !automatic || !sameLength;
}
constexpr bool author(bool restoring, bool projecting, bool automatic) {
  return !restoring && !projecting && !automatic;
}
constexpr bool historyStep(bool empty, bool alias) {
  return !empty && !alias;
}
constexpr bool publishable(bool valid, bool staged, Size issued, Size current) {
  return valid && staged && issued == current;
}
} // namespace EditKernel
