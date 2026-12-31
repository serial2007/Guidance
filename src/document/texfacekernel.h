#pragma once

namespace TexFaceKernel {
using Size = unsigned long long;
// Resolve a default only at the glyph. A surrounding text box must
// never replace an automatic mathematical alphabet with a fixed one.
constexpr Size resolve(bool explicitFace, Size face, bool variable, Size roman, Size italic) {
  return explicitFace ? face : variable ? italic : roman;
}
} // namespace TexFaceKernel
