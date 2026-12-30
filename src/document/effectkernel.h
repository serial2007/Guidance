#pragma once

// These decisions are extracted from the production AST into EffectProgram.v.
namespace EffectKernel {
using Size = unsigned long long;
constexpr bool acceptsCode(bool repair, bool fence, bool family, bool color) {
  return !repair && !family && !(fence && color);
}
constexpr bool checked(bool eligible, bool unanimous) {
  return eligible && unanimous;
}
constexpr bool heavy(Size weight, Size threshold) {
  return threshold <= weight;
}
static_assert(!checked(false,true) && checked(true,heavy(700,700)) && !checked(true,heavy(400,700)));
// [first,end) is a code unit. A collapsed caret is admitted only when
// its input mode still belongs to code (the right edge has two modes).
constexpr bool touchesCode(Size first, Size stop, Size left, Size right, bool inside) {
  return left < right ? first < right && left < stop : inside && first <= left && left <= stop;
}
static_assert(!acceptsCode(true,false,false,false) && !acceptsCode(false,false,true,false) &&
              !acceptsCode(false,true,false,true) && acceptsCode(false,false,false,true) &&
              acceptsCode(false,true,false,false));
static_assert(touchesCode(4,10,5,6,false) && !touchesCode(4,10,1,4,false) &&
              touchesCode(4,10,10,10,true) && !touchesCode(4,10,10,10,false));
} // namespace EffectKernel
