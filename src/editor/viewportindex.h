#pragma once
#include <QtCore/QVector>
#include <algorithm>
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

// Fixed structural leaves. Aggregate linear coefficients rather than rounding
// individual row counts: parent and child coordinates agree on every descent.
// A topology change rebuilds the partition; a height correction is logarithmic.
class ViewportIndex {
public:
  struct Leaf {
    BlockRange blocks;
    double minimum, flow; // logical px and unwrapped advance times row height
  };
  using Epoch = quint64;
  static constexpr bool current(Epoch measured, Epoch requested) {
    return requested && measured == requested;
  }
private:
  struct Node {
    double minimum = 0, flow = 0, height = 0;
    Epoch measured = 0;
  };
  QVector<Leaf> leaves;
  QVector<Node> tree;
  int base = 1;
  Epoch epoch = 1;
  double scale = 1, width = 1;
  double height(int i) const {
    const auto &n = tree[i];
    return current(n.measured, epoch) ? n.height : scale * (n.minimum + n.flow * scale / width);
  }
public:
  int size() const { return int(leaves.size()); }
  Epoch generation() const { return epoch; }
  void invalidate(double available, double zoom) {
    ++epoch;
    width = std::max(1., available);
    scale = zoom;
  }
  void reset(QVector<Leaf> partition, double available, double zoom) {
    invalidate(available, zoom);
    leaves = std::move(partition);
    base = 1;
    while (base < size())
      base *= 2;
    tree.fill({}, 2 * base);
    for (int i = 0; i < size(); ++i) {
      const auto &leaf = leaves.at(i);
      Q_ASSERT(leaf.blocks.first == (i ? leaves.at(i-1).blocks.end : 0));
      Q_ASSERT(leaf.blocks.end > leaf.blocks.first && leaf.minimum > 0 && leaf.flow >= 0);
      tree[base+i] = {leaf.minimum, leaf.flow};
    }
    for (int i = base-1; i; --i) {
      const auto &a = tree.at(2*i), &b = tree.at(2*i+1);
      tree[i] = {a.minimum + b.minimum, a.flow + b.flow};
    }
  }
  BlockRange blocks(int i) const { return leaves.at(i).blocks; }
  int forBlock(int block) const {
    const auto it = std::lower_bound(leaves.cbegin(), leaves.cend(), block,
        [](const Leaf &leaf, int n) { return leaf.blocks.end <= n; });
    return it != leaves.cend() && it->blocks.contains(block) ? int(it - leaves.cbegin()) : -1;
  }
  bool measured(int i) const {
    return i >= 0 && i < size() && current(tree.at(base+i).measured, epoch);
  }
  bool correct(int i, double exact, Epoch revision) {
    if (!current(revision, epoch) || i < 0 || i >= size() || !(exact > 0) || !std::isfinite(exact))
      return false;
    int node = base+i;
    tree[node].height = exact;
    tree[node].measured = epoch;
    while ((node /= 2)) {
      tree[node].height = height(2*node) + height(2*node+1);
      tree[node].measured = epoch;
    }
    return true;
  }
  double total() const { return size() ? height(1) : 0.; }
  double prefix(int stop) const {
    Q_ASSERT(stop >= 0 && stop <= size());
    if (stop == size())
      return total();
    double top = 0;
    for (int i = base + stop; i > 1; i /= 2)
      if (i & 1)
        top += height(i-1);
    return top;
  }
  int locate(double y) const {
    if (!(y >= 0 && y < total()))
      return -1;
    int node = 1;
    while (node < base) {
      node *= 2;
      const auto left = height(node);
      if (y >= left) {
        y -= left;
        ++node;
      }
    }
    return node - base;
  }
  // A passive cursor query is a cache lookup. Only an explicit frame request
  // can call the measurer. Work outwards from the pinned character, never
  // from an estimate of the number of rows which fit on a screen.
  template<class Measure>
  BlockRange cover(int anchor, double anchorTop, Band viewport, Measure measure) {
    const auto revision = epoch;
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
    double top = anchorTop, bottom = top + height(base + anchor);
    while (first && top > viewport.top) {
      if (!ensure(--first))
        return {};
      top -= height(base + first);
    }
    while (end < size() && bottom < viewport.bottom) {
      if (!ensure(end))
        return {};
      bottom += height(base + end++);
    }
    return {first, end};
  }
};
static_assert(!ViewportIndex::current(0, 0) && !ViewportIndex::current(2, 3) &&
              ViewportIndex::current(3, 3));
} // namespace Rendering
