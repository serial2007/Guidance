#pragma once
namespace ParagraphKernel {
using Size=unsigned long long;
constexpr bool letter(Size c) {
  return (65ULL<=c && c<=90ULL) || (97ULL<=c && c<=122ULL);
}
constexpr bool digit(Size c) { return 48ULL<=c && c<=57ULL; }
constexpr bool pad(Size c) { return c==32ULL || c==9ULL; }
constexpr bool opening(Size c) { return c==40ULL || c==65288ULL; }
constexpr bool extended(Size first,Size stop,Size digits) {
  return letter(first) ? (stop==46ULL || stop==41ULL) :
      0ULL<digits && digits<=9ULL &&
      (first==40ULL ? stop==41ULL : first==65288ULL ? stop==65289ULL :
       digit(first) && (stop==12289ULL || stop==65294ULL || stop==65289ULL));
}
constexpr bool protectEdge(bool cell,Size c) {
  return !cell && pad(c);
}
constexpr bool structural(bool hard,bool body,bool nextBody,bool previousItem,bool item,bool sameQuote) {
  return (hard && body && nextBody) || (previousItem && item && sameQuote);
}
// A blank contributing to the separator count has no inline delimiter
// of its own. The next emitted block decides the actual separator.
constexpr bool countedBlank(bool body,bool explicitParagraph,bool emptyPayload,bool emptyRow) {
  return body && !explicitParagraph && emptyPayload && emptyRow;
}
constexpr bool ownedBreak(bool counted,bool marked) {
  return !counted && marked;
}
constexpr bool syntheticBreak(bool table,bool oddEscape) {
  return !table && !oddEscape;
}
} // namespace ParagraphKernel
