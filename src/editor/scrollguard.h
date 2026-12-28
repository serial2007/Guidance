#pragma once
#include <cstdint>

namespace Rendering {
struct ScrollGuard final {
  ScrollGuard()=delete;
  static constexpr bool relative(bool wheel,bool dragging,int delta,int height) {
    const auto distance=std::int64_t(delta);
    return wheel && !dragging && height>0 && distance>=-height && distance<=height;
  }
};
static_assert([] {
  for (int h=1;h<=80;++h) for (int d=-h;d<=h;++d)
    if (!ScrollGuard::relative(true,false,d,h) ||
        ScrollGuard::relative(false,false,d,h) ||
        ScrollGuard::relative(true,true,d,h)) return false;
  return true;
}(),"A wheel displacement is relative. Explicit positioning and dragging are absolute.");
} // namespace Rendering
