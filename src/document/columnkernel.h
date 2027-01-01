#pragma once
namespace ColumnKernel {
using Size=unsigned long long;
// An unchanged island is flanked by a document edge or a glyph absent
// from every changed slice. Repeated glyphs bordering a changed slice
// cannot be assigned by the arbitrary tie-break of a text diff.
constexpr bool transfer(bool equal, bool object) {
  return equal && !object;
}
constexpr bool physicalBreak(bool available, Size body, Size raw, bool owned) {
  return available && body==10ULL && raw==10ULL && owned;
}
constexpr bool earlier(Size pos,Size first,Size past,bool backward) {
  return backward ? first<pos : pos<past;
}
} // namespace ColumnKernel
