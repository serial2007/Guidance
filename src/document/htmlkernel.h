#pragma once

namespace HtmlKernel {
using Size = unsigned long long;
// Use ASCII for names and the document grammar's whitespace for edges.
// Neither locale nor a multi-unit case fold can change a source offset.
constexpr bool alpha(Size c) {
  return (65ULL<=c && c<=90ULL) || (97ULL<=c && c<=122ULL);
}
constexpr bool nameUnit(Size c) {
  return alpha(c) || (48ULL<=c && c<=57ULL) || c==45ULL || c==58ULL || c==95ULL;
}
constexpr bool white(Size c) {
  return c==32ULL || c==9ULL || (10ULL<=c && c<=13ULL) ||
         c==133ULL || c==160ULL || c==5760ULL || (8192ULL<=c && c<=8202ULL) ||
         (8232ULL<=c && c<=8233ULL) || c==8239ULL || c==8287ULL || c==12288ULL;
}
constexpr bool tagEdge(bool empty, Size c) {
  return empty || white(c) || c==62ULL || c==47ULL;
}
constexpr bool lineBarrier(Size a, Size b, Size c) {
  return a==124ULL || ((a==96ULL || a==126ULL) && a==b && a==c);
}
constexpr bool ink(Size c) {
  return c==36ULL || c==92ULL;
}
constexpr bool eligible(bool failed, bool plain, bool slash, bool string) {
  return failed || slash || (plain && !string);
}
constexpr bool closed(bool plain, bool slash, bool string, bool empty) {
  return (plain || slash) && !string && empty;
}
} // namespace HtmlKernel
