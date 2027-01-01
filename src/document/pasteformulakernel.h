#pragma once
namespace PasteFormulaKernel {
using Size=unsigned long long;
constexpr bool lane(bool code,bool fixed,bool image,bool literal,bool sameLink) {
  return !code && !fixed && !image && !literal && sameLink;
}
constexpr bool inside(Size previous,Size first,Size past,Size size) {
  return previous<=first && first<past && past<=size;
}
constexpr bool replace(bool scoped,bool known,Size descendants,bool renderer) {
  return scoped && ((known && descendants<=1ULL) || (renderer && descendants==1ULL));
}
constexpr bool prefer(bool formatted,bool provided,bool image,bool onlyImage,bool grid,bool mdGrid) {
  return formatted && provided && !(image && onlyImage) && (!grid || mdGrid);
}
constexpr bool pixels(bool grid,bool onlyImage) {
  return !grid && onlyImage;
}
} // namespace PasteFormulaKernel
