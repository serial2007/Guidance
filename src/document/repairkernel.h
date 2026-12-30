#pragma once
// Pure decisions used before scheduling and after the deferred callback.
// The presence of a caret on this row freezes only a single-row draft.
namespace RepairKernel {
using Size = unsigned long long;
constexpr bool hold(bool one, bool active) { return one && active; }
constexpr bool adjacent(bool joined, bool inTable, bool barrier) {
  return joined && !inTable && !barrier;
}
// Table cells must be interpreted in a table. A raw pipe in an edited
// cell, for example, would be an orphan row in top-level Markdown.
constexpr bool inspectAlone(bool table, bool multiple) { return !table && !multiple; }
constexpr bool cellReady(Size tables, Size rows, Size columns) {
  return tables==1ULL && rows==2ULL && columns==1ULL;
}
constexpr bool cellResolved(bool singleton, bool literal) { return singleton && !literal; }
constexpr bool replace(bool wasLiteral, bool nowLiteral, bool one, Size blocks) {
  return !one || (blocks==1ULL && (wasLiteral ? !nowLiteral : nowLiteral));
}
constexpr bool current(bool sameDocument, bool sameOwner, bool sameSpelling, bool active) {
  return sameDocument && sameOwner && sameSpelling && !active;
}
static_assert(!inspectAlone(true,false) && !replace(true,true,true,1) &&
              replace(true,false,true,1) && !current(true,true,false,false));
} // namespace RepairKernel
