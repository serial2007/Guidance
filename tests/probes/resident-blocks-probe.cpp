#include "editor/residentblocks.h"
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <type_traits>

namespace resident_blocks_probe {
using namespace Rendering;
using Cache = ResidentBlocks<int>;
static_assert(!std::is_copy_constructible_v<Cache> && !std::is_default_constructible_v<Cache::Request>);

static void check(bool ok, const char *reason) {
  if (!ok) {
    std::fprintf(stderr, "Resident blocks: %s\n", reason);
    std::abort();
  }
}

int run(int, char **) {
  constexpr int tail = (std::numeric_limits<int>::max)();
  Cache cache, other;
  check(!cache.ready({-1, 2}) && !cache.ready({3, 2}) && !cache.ready({0, tail}) &&
        cache.ready({0, 0}) && !cache.size(), "cold interval is implicit");
  check(!cache.publish(cache.request(-1), 3) && !cache.publish(cache.request(tail), 5) &&
        !cache.publish(other.request(0), 9) && !cache.size(), "invalid row or foreign window");

  // There may be no slot when an asynchronous request becomes obsolete.
  const auto cold = cache.request(tail-1);
  check(!cache.mark({1, tail}, Dirty::Content) && !cache.publish(cold, 8) && !cache.size(),
        "a late result revived a cold suffix");
  const auto untouched = cache.request(0);
  check(!cache.mark({-1, 2}, Dirty::Layout) && !cache.mark({3, 2}, Dirty::Content) &&
        !cache.mark({0, 0}, Dirty::Content) && !cache.mark({0, tail}, Dirty::Clean) &&
        cache.publish(untouched, 1), "invalid damage cancelled a valid request");
  for (int i : {1, 2, tail-1})
    check(cache.publish(cache.request(i), i+1), "initial publication");
  check(cache.ready({0, 3}) && cache.ready({tail-1, tail}) && !cache.ready({0, tail}),
        "only published blocks are ready");
  const auto late = cache.request(2);
  check(cache.mark({1, tail}, Dirty::Layout) && cache.mark({2, tail}, Dirty::Content) &&
        !cache.mark({1, tail}, Dirty::Layout), "layout work cannot weaken content damage");
  int visits = 0;
  cache.eachReady([&](int i, int value) {
    check(i == 0 && value == 1, "a dirty block appeared in the visible set");
    ++visits;
  });
  check(visits == 1 && cache.size() == 4 && cache.pending(1) == Dirty::Layout &&
        cache.pending(2) == Dirty::Content && cache.pending(tail-1) == Dirty::Content &&
        !cache.value(1) && !cache.value(2) && !cache.takeForLayout(2),
        "marking a large suffix must touch only resident blocks");
  check(cache.takeForLayout(1) == 2 && !cache.takeForLayout(1) && cache.pending(1) == Dirty::Content,
        "a layout lease is consumed once");
  check(!cache.publish(late, 9) && cache.publish(cache.request(2), 7) &&
        cache.ready({2, 3}) && !cache.ready({1, 3}) && cache.value(2) == 7 &&
        cache.pending(tail-1) == Dirty::Content, "a refresh affected an unrelated interval");
  const auto evicted = cache.request(0);
  cache.retain({2, 3});
  check(!cache.publish(evicted, 9) && cache.size() == 1 && cache.pending(0) == Dirty::Content &&
        cache.value(2) == 7, "an evicted request repopulated the old frame");
  const auto old = cache.request(2);
  cache.clear();
  check(!cache.publish(old, 6) && !cache.size(), "clear retained a stale request");
  return 0;
}
} // namespace resident_blocks_probe
