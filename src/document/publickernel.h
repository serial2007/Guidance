#pragma once
namespace PublicKernel {
using Size=unsigned long long;
enum class Kind { Text, Code, TeX, Picture };
constexpr Kind classify(bool image,bool formula,bool mono) {
  return image ? (formula ? Kind::TeX : Kind::Picture) : mono ? Kind::Code : Kind::Text;
}
enum class Wrap { Dollars, Slashes, Bare };
constexpr Wrap formula(bool display,bool leadingDollar,bool exactDollar,bool exactSlash) {
  return exactDollar && (display || !leadingDollar) ? Wrap::Dollars :
         exactSlash ? Wrap::Slashes : Wrap::Bare;
}
constexpr bool escape(Size c) {
  return c==92ULL || c==96ULL || c==42ULL || c==95ULL || c==126ULL ||
         c==91ULL || c==93ULL || c==36ULL || c==60ULL;
}
constexpr bool pad(bool first,bool last,bool bordered,bool allSpaces) {
  return first || last || (bordered && !allSpaces);
}
} // namespace PublicKernel
