#pragma once

// Decisions over the logical format. A projected family, measured
// advance or stale font cache is never evidence for an authored role.
namespace TypographyKernel {
using Size = unsigned long long;
enum class Face { Formula, Picture, Code, Prose };
constexpr Face face(bool image, bool formula, bool verbatim, bool fixed) {
  return image ? (formula ? Face::Formula : Face::Picture)
               : (verbatim || fixed ? Face::Code : Face::Prose);
}
constexpr bool inherited(bool automatic, bool validSize) {
  return automatic || !validSize;
}
constexpr bool directMetrics(bool image, bool fixed) {
  return image || fixed;
}
// The unchanged path is valid only after resolution. A fixed-pitch
// flag does not guarantee a matching family, size, or hinting mode.
constexpr bool reuseAscii(bool resolved, bool fitted, bool styled, bool ascii) {
  return resolved && !fitted && !styled && ascii;
}
constexpr bool textGrid(bool code, bool rule, bool proportional, bool valid) {
  return !code && !rule && proportional && valid;
}
constexpr Size earlier(Size first, Size dirty) {
  return first < dirty ? first : dirty;
}
constexpr Size later(Size past, Size dirtyEnd) {
  return dirtyEnd < past ? past : dirtyEnd;
}
static_assert(face(true,true,true,true)==Face::Formula &&
              face(true,false,true,true)==Face::Picture &&
              face(false,false,true,false)==Face::Code &&
              face(false,false,false,true)==Face::Code &&
              !reuseAscii(false,false,false,true));
} // namespace TypographyKernel
