#include "document/logicalanchors.h"
#include <cstdio>
#include <cstdlib>
#include <string_view>

namespace logical_anchors_probe {
using namespace Logical;

static void check(bool ok, const char *reason) {
  if (!ok) {
    std::fprintf(stderr, "Logical anchors: %s\n", reason);
    std::abort();
  }
}

// Locate the first and last surviving selected units independently of
// anchor affinity. A replacement belongs between survivors, never outside.
static void checkEdit(int units, Endpoints p, Replacement change) {
  auto selected = AnchoredSelection::from(p);
  const auto old = p.ordered();
  const auto [first, end] = change.removed;
  const int shift = change.inserted - (end-first);
  int left = -1, right = -1;
  for (int i = old.first; i < old.end; ++i) {
    if (change.removed.contains(i)) continue;
    const int kept = i < first ? i : i+shift;
    if (left < 0) left = kept;
    right = kept+1;
  }
  if (left < 0)
    left = right = p.focus < first ? p.focus : p.focus > end ? p.focus+shift : first+change.inserted;
  check(selected.apply(change, units), "valid replacement rejected");
  const auto next = selected.endpoints();
  check(next.valid(units+shift) && next.ordered().first == left && next.ordered().end == right &&
        (left == right || (next.anchor < next.focus) == (p.anchor < p.focus)),
        "selection lost surviving units or reversed direction");
  if (left == right)
    check(selected.apply({{left, left}, 1}, units+shift) && selected.endpoints().ordered().empty(),
          "a collapsed range reopened after typing");
}

int run(int, char **) {
  for (int n = 0; n <= 10; ++n)
    for (int first = 0; first <= n; ++first)
      for (int end = first; end <= n; ++end)
        for (int count = 0; count <= 4; ++count) {
          const Replacement change{{first, end}, count};
          for (int a = 0; a <= n; ++a)
            for (int b = 0; b <= n; ++b)
              checkEdit(n, {a, b}, change);
          for (bool reverse : {false, true}) {
            auto all = AnchoredSelection::wholeText(n, reverse);
            const int size = n-(end-first)+count;
            check(all.apply(change, n) && all.anchor.offset == (reverse ? size : 0) &&
                  all.focus.offset == (reverse ? 0 : size), "select all lost an edge");
          }
        }

  constexpr std::u16string_view text = u"A\U0001f331\nBC\nDE";
  static_assert(text.size() == 9);
  auto across = AnchoredSelection::from({8, 4});
  const VersionStamp stamp{42, 7};
  const AnchorSnapshot saved{stamp, across};
  check(across.apply({{7, 9}, 1}, int(text.size())) && across.apply({{1, 3}, 0}, 8) &&
        across.apply({{2, 2}, 3}, 6) && across.anchor.offset == 8 && across.focus.offset == 5,
        "multi-paragraph UTF-16 relocation");
  const auto original = saved.resolve(stamp, int(text.size()));
  check(original && original->anchor.offset == 8 && original->focus.offset == 4 &&
        !saved.resolve({43, 7}, 9) && !saved.resolve({42, 8}, 9) && !saved.resolve(stamp, 7) &&
        !AnchorSnapshot{{}, across}.resolve({}, 9), "stale async coordinates accepted");

  auto caret = AnchoredSelection::from({2, 2}, Affinity::Left);
  check(caret.apply({{2, 2}, 2}, 4) && caret.anchor.offset == 2 && caret.focus.offset == 2,
        "left-affine caret moved past insertion");
  const int limit = (std::numeric_limits<int>::max)();
  check(!Replacement{{0, 0}, 1}.valid(limit) && Replacement{{0, limit}, limit}.valid(limit),
        "replacement length overflow");
  auto invalid = AnchoredSelection::from({2, 7});
  check(!invalid.apply({{0, 1}, 2}, 6) && !invalid.apply({{4, 3}, 0}, 7) &&
        !invalid.apply({{-1, 2}, 1}, 7) && !invalid.apply({{3, 8}, 1}, 7) &&
        !invalid.apply({{2, 4}, -1}, 7) && invalid.anchor.offset == 2 && invalid.focus.offset == 7,
        "invalid replacement partially moved the selection");
  return 0;
}
} // namespace logical_anchors_probe
