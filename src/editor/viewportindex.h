#pragma once
#include "editor/ranktree.h"
#include <QHash>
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
// A missing projection must be interpreted from the current logical state.
// Only residents can be stale. Even invalidating an unclosed fence costs
// at most one visit per resident, with no flags or work list for its tail.
enum class Dirty { Clean, Layout, Content };
constexpr Dirty required(Dirty current, Dirty incoming) {
  return std::max(current, incoming);
}
static_assert(required(Dirty::Content, Dirty::Layout) == Dirty::Content &&
              required(Dirty::Clean, Dirty::Layout) == Dirty::Layout &&
              required(Dirty::Layout, Dirty::Content) == Dirty::Content);
template<class Value = bool> class ResidentBlocks final {
  struct Slot { Value value; Dirty work; };
  QHash<int, Slot> rows;
public:
  int size() const { return int(rows.size()); }
  void clear() { rows.clear(); }
  Dirty pending(int row) const {
    const auto it = rows.constFind(row);
    return it == rows.cend() ? Dirty::Content : it->work;
  }
  bool ready(BlockRange range) const {
    if (range.first < 0 || range.end < range.first || range.end-range.first > rows.size()) return false;
    for (int i = range.first; i < range.end; ++i)
      if (pending(i) != Dirty::Clean) return false;
    return true;
  }
  bool mark(BlockRange range, Dirty work) {
    if (work == Dirty::Clean || range.first >= range.end) return false;
    bool changed = false;
    for (auto it = rows.begin(); it != rows.end(); ++it)
      if (range.contains(it.key()) && required(it->work, work) != it->work) {
        it->work = work;
        changed = true;
      }
    return changed;
  }
  void publish(int row, Value value = {}) {
    rows.insert(row, Slot{std::move(value), Dirty::Clean});
  }
  Value value(int row) const {
    const auto it = rows.constFind(row);
    return it == rows.cend() || it->work != Dirty::Clean ? Value{} : it->value;
  }
  Value takeForLayout(int row) {
    auto it = rows.find(row);
    if (it == rows.end() || it->work != Dirty::Layout) return {};
    auto value = std::move(it->value);
    rows.erase(it);
    return value;
  }
  template<class Visit> void eachReady(Visit visit) const {
    for (auto it = rows.cbegin(); it != rows.cend(); ++it)
      if (it->work == Dirty::Clean) visit(it.key(), it->value);
  }
  void retain(BlockRange range) {
    rows.removeIf([&](auto it) { return !range.contains(it.key()); });
  }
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
  constexpr FlowExtent operator+(const FlowExtent &b) const {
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
  double estimate(const FlowExtent &n) const {
    const double width = columns[slot].width;
    return scale * (n.minimum + n.flow * scale / width) + n.images.scaled(width, scale);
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
  void invalidate(double available, double zoom) {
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
