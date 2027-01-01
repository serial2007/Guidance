#pragma once
namespace SemanticKernel {
using Size=unsigned long long;
// A text delta is neither necessary nor sufficient for a semantic edit.
constexpr bool list(bool sameStyle,bool samePrefix) {
  return sameStyle && samePrefix;
}
constexpr bool grant(Size start,Size past,Size limit,bool blank) {
  return start<=past && past<=limit && (blank || start<past);
}
constexpr bool attached(bool document,bool basis,bool first,bool last,bool sameStart,bool sameTail) {
  return document && basis && first && last && sameStart && sameTail;
}
constexpr bool separate(bool leftItem,bool rightItem,bool sameQuote,bool single) {
  return single && !(leftItem && rightItem && sameQuote);
}
} // namespace SemanticKernel
