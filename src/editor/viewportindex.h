#pragma once
#include "document/renderkernel.h"
#include "editor/ranktree.h"
#include <QVector>
#include "editor/residentblocks.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>

// A view owns this index. It knows neither a document nor a way to edit it.
// Ranges use text block numbers, not UTF-16 offsets or visual line numbers.
namespace Rendering {
struct Band {
  double top, bottom;
  constexpr bool intersects(Band b) const {
    return RenderKernel::intersects(top < bottom,b.top < b.bottom,top < b.bottom,b.top < bottom);
  }
};
constexpr double anchored(double prefix, double within, double screen) {
  return prefix + within - screen;
}
static_assert(!Band{0, 30}.intersects({30, 60}) && Band{15, 31}.intersects({30, 60}) &&
              !Band{1, 1}.intersects({0, 3}) && !BlockRange{1, 2}.contains(2));
static_assert(anchored(690, 15, 5) - anchored(600, 15, 5) == 90);
static_assert(anchored(0., 30.625, 0.25) + 0.25 == 30.625 &&
              anchored(0., -0.5, 0.375) + 0.375 == -0.5,
              "Pinning must preserve both fractional screen and line coordinates");

// Keep the actual width of each picture. Rounding it to a width class
// changes the scrollbar when an unvisited picture becomes visible. Sums
// share their immutable terms with the rank tree and memoize the last
// column/zoom only. Text-only subtrees need no allocation or traversal.
class ImageBands {
  struct Term {
    double width = 0, height = 0, step = 0, inset = 0;
    std::shared_ptr<const Term> left, right;
    mutable double column = -1, zoom = 0, extra = 0;
    double scaled(double available, double factor) const {
      if (available != column || factor != zoom) {
        column = available;
        zoom = factor;
        if (left)
          extra = left->scaled(available, factor) + right->scaled(available, factor);
        else {
          const double fitted = std::min(factor, std::max(40., available-inset)/width);
          extra = std::max(0., height*fitted-step*factor);
        }
      }
      return extra;
    }
  };
  std::shared_ptr<const Term> term;
public:
  void add(double width, double height, double step, double inset) {
    term = std::make_shared<Term>(Term{width,height,step,inset});
  }
  ImageBands operator+(const ImageBands &b) const {
    if (!term) return b;
    if (!b.term) return *this;
    ImageBands sum;
    sum.term = std::make_shared<Term>(Term{0,0,0,0,term,b.term});
    return sum;
  }
  double scaled(double column, double zoom) const {
    return term ? term->scaled(column,zoom) : 0.;
  }
};

// Each width keeps only scalar corrections, never lines or a second tree.
// When an epoch changes, older subtrees contribute their estimates alone.
struct FlowMeasure {
  quint64 epoch = 0;
  double correction = 0, exact = 0;
  constexpr FlowMeasure operator+(FlowMeasure b) const {
    return {std::max(epoch, b.epoch),
            (epoch >= b.epoch ? correction : 0.) + (b.epoch >= epoch ? b.correction : 0.),
            epoch == b.epoch && exact && b.exact ? exact + b.exact : 0.};
  }
};
static_assert((FlowMeasure{2,7,15} + FlowMeasure{3,9,16}).correction == 9 &&
              (FlowMeasure{2,7,15} + FlowMeasure{2,9,16}).exact == 31 &&
              (FlowMeasure{2,7,15} + FlowMeasure{}).exact == 0);

struct FlowExtent {
  int paragraphs = 0;
  double minimum = 0, flow = 0;
  ImageBands images;
  std::array<FlowMeasure, 2> heights{};
  FlowExtent operator+(const FlowExtent &b) const {
    if (!paragraphs) return b;
    if (!b.paragraphs) return *this;
    return {paragraphs+b.paragraphs, minimum+b.minimum, flow+b.flow, images+b.images,
            {heights[0]+b.heights[0], heights[1]+b.heights[1]}};
  }
};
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
  struct Column { double width = 1; Epoch epoch = 0; };
  std::array<Column, 2> columns{};
  int slot = 0;
  Epoch request = 1;
  double scale = 1;
  bool fitImages = true;
  double estimate(const FlowExtent &n) const {
    const double width = columns[slot].width;
    return scale * (n.minimum + n.flow * scale / width) + n.images.scaled(fitImages ? width : std::numeric_limits<double>::infinity(), scale);
  }
  double height(const FlowExtent &n) const {
    const auto &m = n.heights[slot];
    if (!current(m.epoch, columns[slot].epoch)) return estimate(n);
    return m.exact ? m.exact : estimate(n) + m.correction;
  }
  FlowExtent leaf(int i) const { return query(tree, i, i+1); }
public:
  int size() const { return count(tree); }
  int blockCount() const { return sum(tree).paragraphs; }
  Epoch generation() const { return request; }
  void invalidate(double available, double zoom, bool fit = true) {
    fitImages = fit;
    columns = {};
    slot = 0;
    columns[slot] = {std::max(1., available), ++request};
    scale = zoom;
  }
  // A transient narrower view (e.g. opening a panel) must not discard the
  // measurements driving the original scrollbar. Only horizontal resizes
  // may reuse a column. Font, zoom and device changes invalidate both.
  void resize(double available) {
    const double width = std::max(1., available);
    ++request;
    if (columns[slot].epoch && columns[slot].width == width) return;
    slot = 1-slot;
    if (!columns[slot].epoch || columns[slot].width != width) columns[slot] = {width, request};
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
      return FlowExtent{v.blocks.end-v.blocks.first, v.minimum, v.flow, v.images};
    });
    auto a = split(std::move(tree), start);
    auto b = split(std::move(a.second), removed);
    tree = join(join(std::move(a.first), std::move(incoming)), std::move(b.second));
    ++request;
    return true;
  }
  void reset(const QVector<Leaf> &partition, double available, double zoom, bool fit = true) {
    invalidate(available, zoom, fit);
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
    return i >= 0 && i < size() && current(leaf(i).heights[slot].epoch, columns[slot].epoch);
  }
  void forget(int i) {
    if (i < 0 || i >= size()) return;
    auto n = leaf(i);
    n.heights = {};
    modify(tree, i, n);
    ++request;
  }
  bool correct(int i, double exact, Epoch generation) {
    if (!current(generation, request) || i < 0 || i >= size() || !(exact > 0) || !std::isfinite(exact))
      return false;
    auto n = leaf(i);
    n.heights[slot] = {columns[slot].epoch, exact - estimate(n), exact};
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
