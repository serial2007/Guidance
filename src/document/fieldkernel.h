#pragma once
// Outside source mode a broken field owns text, never a physical pipe
// or the delimiter after the field. All other syntax remains editable.
namespace FieldKernel {
using Size = unsigned long long;
constexpr bool reserved(Size c) {
  return c==92ULL || c==124ULL || c==38ULL;
}
constexpr bool quote(Size c, bool more, Size next) {
  return c==124ULL || c==38ULL || (c==92ULL && (!more || reserved(next) || next==10ULL));
}
constexpr bool unquote(Size c, bool more, Size next) {
  return c==92ULL && more && reserved(next);
}
static_assert(quote('|',true,'a') && quote(92,false,0) && quote(92,true,124) &&
              !quote(92,true,'(') && !unquote(92,true,'['));
} // namespace FieldKernel
