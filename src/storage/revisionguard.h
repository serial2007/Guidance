#pragma once
#include "document/readonlysource.h"

namespace MdStore {
// Storage revision check. Commit checks the baseline and consumes even failed attempts.
template<class Value>
class RevisionGuard final : private SourceAccess::ReadOnly<Value> {
  bool consumed = false;
public:
  constexpr explicit RevisionGuard(const Value &source) : SourceAccess::ReadOnly<Value>(source) {}
  RevisionGuard(const RevisionGuard &) = delete;
  RevisionGuard &operator=(const RevisionGuard &) = delete;
  using SourceAccess::ReadOnly<Value>::read;

  template<class Publish>
  [[nodiscard]] constexpr bool commit(const Value &current, const Value &next, Publish publish) && {
    if (consumed)
      return false;
    consumed = true;
    if (current != read())
      return false;
    return read() == next || publish(next);
  }
};

namespace revision_detail {
struct Publish {
  constexpr bool operator()(int) const { return true; }
};
using Probe = RevisionGuard<int>;
using Commit = decltype(&Probe::commit<Publish>);
static_assert(SourceAccess::isolatedReader<Probe, int> && SourceAccess::canCommit<Probe, int> &&
              !std::is_copy_constructible_v<Probe> && !std::is_move_constructible_v<Probe> &&
              std::is_same_v<decltype(std::declval<const Probe &>().read()), const int &> &&
              !std::is_invocable_v<Commit, const Probe &&, int, int, Publish> &&
              !std::is_invocable_v<Commit, Probe &, int, int, Publish>,
              "Only an owned edit can commit");
static_assert([] {
  for (int current = 0; current < 2; ++current) {
    for (int next = 0; next < 2; ++next) {
      Probe tx(0);
      int calls = 0;
      auto publish = [&](int value) { ++calls; return value == next; };
      if (tx.read() != 0 || std::move(tx).commit(current, next, publish) != (current == 0) ||
          std::move(tx).commit(0, 1, publish) || calls != (current == 0 && next != 0))
        return false;
    }
  }
  Probe failed(0);
  return !std::move(failed).commit(0, 1, [](int) { return false; }) &&
         !std::move(failed).commit(0, 1, Publish{});
}(), "Reject stale or repeated commits, never publish an unchanged snapshot");
} // namespace revision_detail
} // namespace MdStore
