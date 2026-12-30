#pragma once
#include "document/renderkernel.h"
#include <algorithm>
#include <cstdint>
#include <memory>
#include <limits>
#include <unordered_map>
#include <utility>

namespace Rendering {
struct BlockRange {
  int first, end;
  constexpr bool contains(int n) const { return first <= n && n < end; }
  static constexpr int pastAll = (std::numeric_limits<int>::max)();

  // The splice owns [at,at+inserted) in the new sequence. Changed
  // neighbours affect Setext decoration. A shifted suffix invalidates
  // even slots beyond the new EOF, before any nested reader can run.
  static constexpr BlockRange afterSplice(int count, int at, int removed, int inserted,
                                          bool dependencies) {
    if (dependencies) return {0,pastAll};
    return {int(RenderKernel::predecessor(at)),
            removed == inserted ? int(RenderKernel::successor(at+inserted,count)) : pastAll};
  }
};
// Missing projections must be interpreted from the current logical state.
// Even invalidating an unclosed fence visits only residents, never its tail.
enum class Dirty { Clean, Layout, Content };
constexpr Dirty required(Dirty current, Dirty incoming) {
  return std::max(current, incoming);
}
static_assert(required(Dirty::Content, Dirty::Layout) == Dirty::Content &&
              required(Dirty::Clean, Dirty::Layout) == Dirty::Layout &&
              required(Dirty::Layout, Dirty::Content) == Dirty::Content);

template<class Value = bool> class ResidentBlocks final {
  struct Identity {};
  struct Slot { Value value; Dirty work; };
  std::unordered_map<int, Slot> rows;
  std::shared_ptr<const Identity> owner = std::make_shared<const Identity>();
  std::uint64_t epoch = 1;
  // Stale tickets keep the old owner alive. Reusing a machine counter
  // must never let an earlier result overwrite the new projection.
  void revoke() {
    if (epoch == (std::numeric_limits<std::uint64_t>::max)()) {
      owner = std::make_shared<const Identity>();
      epoch = 0;
    } else ++epoch;
  }
public:
  class Request {
    friend class ResidentBlocks;
    std::shared_ptr<const Identity> owner;
    std::uint64_t epoch;
    int row;
    Request(const ResidentBlocks &cache, int i) : owner(cache.owner), epoch(cache.epoch), row(i) {}
  };
  ResidentBlocks() = default;
  ResidentBlocks(const ResidentBlocks &) = delete;
  ResidentBlocks &operator=(const ResidentBlocks &) = delete;
  ResidentBlocks(ResidentBlocks &&) = default;
  ResidentBlocks &operator=(ResidentBlocks &&) = default;
  int size() const { return int(rows.size()); }
  void clear() { revoke(); rows.clear(); }
  Dirty pending(int row) const {
    const auto it = rows.find(row);
    return it == rows.end() ? Dirty::Content : it->second.work;
  }
  bool ready(BlockRange range) const {
    if (range.first < 0 || range.end < range.first || range.end-range.first > size()) return false;
    for (int i = range.first; i < range.end; ++i)
      if (pending(i) != Dirty::Clean) return false;
    return true;
  }
  bool mark(BlockRange range, Dirty work) {
    if (range.first < 0 || work == Dirty::Clean || range.first >= range.end) return false;
    revoke(); // In-flight work may not have a slot yet.
    bool changed = false;
    for (auto &[index, slot] : rows)
      if (RenderKernel::contains(range.first,range.end,index) && required(slot.work, work) != slot.work) {
        slot.work = work;
        changed = true;
      }
    return changed;
  }
  Request request(int row) const { return Request(*this, row); }
  bool publish(const Request &ticket, Value value = {}) {
    if (!RenderKernel::admit(owner && ticket.owner == owner, ticket.epoch == epoch,
                             ticket.row >= 0 && ticket.row != std::numeric_limits<int>::max()))
      return false;
    rows.insert_or_assign(ticket.row, Slot{std::move(value), Dirty::Clean});
    return true;
  }
  Value value(int row) const {
    const auto it = rows.find(row);
    return it == rows.end() || it->second.work != Dirty::Clean ? Value{} : it->second.value;
  }
  Value takeForLayout(int row) {
    auto it = rows.find(row);
    if (it == rows.end() || it->second.work != Dirty::Layout) return {};
    auto value = std::move(it->second.value);
    rows.erase(it);
    return value;
  }
  template<class Visit> void eachReady(Visit visit) const {
    for (const auto &[index, slot] : rows)
      if (slot.work == Dirty::Clean) visit(index, slot.value);
  }
  void retain(BlockRange range) {
    revoke();
    for (auto it = rows.begin(); it != rows.end();)
      if (!range.contains(it->first)) it = rows.erase(it);
      else ++it;
  }
};
} // namespace Rendering
