#pragma once
namespace WebKernel {
using Size=unsigned long long;
enum class Edit { Copy, Independent, Strip, Scale };
constexpr Edit choose(bool cells, bool removing, bool scaling, bool tableCell, bool span, bool style) {
  return cells && tableCell && span ? Edit::Independent :
         removing && style ? Edit::Strip :
         scaling && style ? Edit::Scale : Edit::Copy;
}
constexpr bool content(Size first, Size from, Size past, Size finish, Size stop) {
  return first<from && from<=past && past<=finish && finish<=stop;
}
constexpr bool rawEnd(Size unit, bool space) {
  return space || unit==62ULL;
}
constexpr bool quoted(Size unit) { return unit==34ULL || unit==39ULL; }
} // namespace WebKernel
