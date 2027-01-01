#pragma once
namespace ReadingKernel {
using Size=unsigned long long;
constexpr bool continues(bool tracked,bool sameGroup,bool reading,bool sameText,bool sameStyle) {
  return tracked && sameGroup && reading && sameText && sameStyle;
}
constexpr bool attach(bool valid,bool found,bool sameBlock,Size left,Size right) {
  return valid && found && sameBlock && left<right;
}
constexpr bool markup(bool html,bool addressed,bool startsTag) {
  return html && addressed && startsTag;
}
} // namespace ReadingKernel
