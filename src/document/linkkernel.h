#pragma once

namespace LinkKernel {
using Size = unsigned long long;
// These separators matter before the attribute has been decoded. Spaces
// within a quoted title can stay readable. Its equals signs are data,
// whereas a generated metadata record uses literal field separators.
constexpr bool quoteAttribute(Size c, bool title, bool metadata) {
  return (9ULL<=c && c<=13ULL) || (!title && c==32ULL) ||
         c==133ULL || c==160ULL || c==5760ULL || (8192ULL<=c && c<=8202ULL) ||
         c==8232ULL || c==8233ULL || c==8239ULL || c==8287ULL || c==12288ULL ||
         c==34ULL || c==36ULL || c==38ULL || c==39ULL || c==40ULL || c==41ULL ||
         c==60ULL || c==62ULL || c==91ULL || c==92ULL || c==93ULL || c==96ULL ||
         c==124ULL || (title && !metadata && c==61ULL);
}
} // namespace LinkKernel
