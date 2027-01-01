#pragma once
namespace CellSelectionKernel {
using Size=unsigned long long;
constexpr bool axis(Size start,Size count,Size extent) {
  return 0ULL<count && start<=extent && count<=extent-start;
}
constexpr bool owns(Size row,Size col,Size top,Size bottom,Size first,Size endCol) {
  return top<=row && row<bottom && first<=col && col<endCol;
}
constexpr bool interval(Size prior,Size first,Size past,Size stop) {
  return prior<=first && first<past && past<=stop;
}
} // namespace CellSelectionKernel
