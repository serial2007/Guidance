#pragma once
#include "editor/ranktree.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>

// A view owns this index. It knows neither a document nor a way to edit it.
// Ranges use text block numbers, not UTF-16 offsets or visual line numbers.
namespace Rendering {
struct BlockRange {
  int first, end;
  constexpr bool contains(int n) const { return first <= n && n < end; }
};
struct Band {
  double top, bottom;
  constexpr bool intersects(Band b) const {
    return top < bottom && b.top < b.bottom && top < b.bottom && b.top < bottom;
  }
};
constexpr double anchored(double prefix, double within, double screen) {
  return prefix + within - screen;
}
static_assert(!Band{0, 30}.intersects({30, 60}) && Band{15, 31}.intersects({30, 60}) &&
              !Band{1, 1}.intersects({0, 3}) && !BlockRange{1, 2}.contains(2));
static_assert(anchored(690, 15, 5) - anchored(600, 15, 5) == 90);

// Sum height in a fixed number of logical-width classes. Each term is
// linear in the stored coefficient, so a parent and its children agree
// exactly at every viewport width, including after an epoch change.
struct ImageBands {
  static constexpr std::array<double, 6> widths{128,256,512,1024,2048,4096};
  std::array<double, widths.size()> heights{};
  void add(double width, double height) {
    size_t i = 0;
    while (i+1 < widths.size() && width > (widths[i]+widths[i+1])/2) ++i;
    heights[i] += height;
  }
  constexpr ImageBands operator+(const ImageBands &b) const {
    auto result = *this;
    for (size_t i = 0; i < heights.size(); ++i)
      result.heights[i] += b.heights[i];
    return result;
  }
  double scaled(double column, double zoom) const {
    double value = 0;
    for (size_t i = 0; i < heights.size(); ++i)
      if (heights[i]) value += heights[i] * std::min(zoom, column/widths[i]);
    return value;
  }
};

// One aggregate per subtree, independent of the absolute block number.
// A width change invalidates all previous corrections with one epoch bump.
struct FlowExtent {
  int paragraphs = 0;
  double minimum = 0, flow = 0, correction = 0;
  quint64 epoch = 0;
  double exact = 0;
  ImageBands images;
  constexpr FlowExtent operator+(FlowExtent b) const {
    if (!paragraphs) return b;
    if (!b.paragraphs) return *this;
    return {paragraphs+b.paragraphs, minimum+b.minimum, flow+b.flow,
            (epoch >= b.epoch ? correction : 0.) + (b.epoch >= epoch ? b.correction : 0.),
            epoch > b.epoch ? epoch : b.epoch,
            epoch == b.epoch && exact && b.exact ? exact + b.exact : 0., images+b.images};
  }
};
static_assert((FlowExtent{1,12,8,7,2} + FlowExtent{2,16,4,9,3}).correction == 9);
class ViewportIndex : private Logical::RankTree<FlowExtent> {
public:
  struct Leaf {
    BlockRange blocks;
    double minimum, flow; // logical px and unwrapped advance times row height
    ImageBands images;
  };
  using Epoch = quint64;
  static constexpr bool current(Epoch measured, Epoch requested) {
    return requested && measured == requested;
  }
private:
  // A splice can change a numeric rank without changing the width of
  // retained paragraphs. Reject late answers, keep their measured heights.
  Epoch epoch = 1, request = 1;
  double scale = 1, width = 1;
  double estimate(FlowExtent n) const {
    return scale * (n.minimum + n.flow * scale / width) + n.images.scaled(width, scale);
  }
  double height(FlowExtent n) const {
    if (!current(n.epoch, epoch)) return estimate(n);
    return n.exact ? n.exact : estimate(n) + n.correction;
  }
  FlowExtent leaf(int i) const { return query(tree, i, i+1); }
public:
  int size() const { return count(tree); }
  int blockCount() const { return sum(tree).paragraphs; }
  Epoch generation() const { return request; }
  void invalidate(double available, double zoom) {
    ++epoch;
    ++request;
    width = std::max(1., available);
    scale = zoom;
  }
  bool splice(int start, int removed, const QVector<Leaf> &added) {
    if (start < 0 || removed < 0 || start > size() || removed > size()-start)
      return false;
    int next = query(tree, 0, start).paragraphs;
    for (const auto &v : added) {
      if (v.blocks.first != next || v.blocks.end <= next || !(v.minimum > 0) ||
          !(v.flow >= 0) || !std::isfinite(v.minimum + v.flow))
        return false;
      next = v.blocks.end;
    }
    int i = 0;
    auto incoming = buildRange(added.size(), [&] {
      const auto &v = added[i++];
      return FlowExtent{v.blocks.end-v.blocks.first, v.minimum, v.flow, 0, 0, 0, v.images};
    });
    auto a = split(std::move(tree), start);
    auto b = split(std::move(a.second), removed);
    tree = join(join(std::move(a.first), std::move(incoming)), std::move(b.second));
    ++request;
    return true;
  }
  void reset(const QVector<Leaf> &partition, double available, double zoom) {
    invalidate(available, zoom);
    tree.reset();
    const bool ok = splice(0, 0, partition);
    Q_ASSERT(ok);
    Q_UNUSED(ok);
  }
  BlockRange blocks(int i) const {
    const int first = query(tree, 0, i).paragraphs;
    return {first, first+leaf(i).paragraphs};
  }
  int forBlock(int block) const {
    if (block < 0 || block >= blockCount()) return -1;
    return lowerBound([&](FlowExtent n) { return n.paragraphs > block; });
  }
  bool measured(int i) const {
    return i >= 0 && i < size() && current(leaf(i).epoch, epoch);
  }
  void forget(int i) {
    if (!measured(i)) return;
    auto n = leaf(i);
    n.epoch = 0;
    n.correction = n.exact = 0;
    modify(tree, i, n);
    ++request;
  }
  bool correct(int i, double exact, Epoch generation) {
    if (!current(generation, request) || i < 0 || i >= size() || !(exact > 0) || !std::isfinite(exact))
      return false;
    auto n = leaf(i);
    n.correction = exact - estimate(n);
    n.epoch = epoch;
    n.exact = exact;
    return modify(tree, i, n);
  }
  double total() const { return height(sum(tree)); }
  double prefix(int stop) const {
    Q_ASSERT(stop >= 0 && stop <= size());
    return height(query(tree, 0, stop));
  }
  int locate(double y) const {
    if (!(y >= 0 && y < total())) return -1;
    return lowerBound([&](FlowExtent n) { return height(n) > y; });
  }
  // A passive cursor query is a cache lookup. Only an explicit frame request
  // can call the measurer. Work outwards from the pinned character, never
  // from an estimate of the number of rows which fit on a screen.
  template<class Measure>
  BlockRange cover(int anchor, double anchorTop, Band viewport, Measure measure) {
    const auto revision = generation();
    auto ensure = [&](int i) {
      if (!measured(i)) {
        const double h = measure(i, blocks(i));
        if (!correct(i, h, revision))
          return false;
      }
      return true;
    };
    if (anchor < 0 || anchor >= size() || !ensure(anchor))
      return {};
    int first = anchor, end = anchor + 1;
    double top = anchorTop, bottom = top + height(leaf(anchor));
    while (first && top > viewport.top) {
      if (!ensure(--first))
        return {};
      top -= height(leaf(first));
    }
    while (end < size() && bottom < viewport.bottom) {
      if (!ensure(end))
        return {};
      bottom += height(leaf(end++));
    }
    return {first, end};
  }
};
static_assert(!ViewportIndex::current(0, 0) && !ViewportIndex::current(2, 3) &&
              ViewportIndex::current(3, 3));
} // namespace Rendering
