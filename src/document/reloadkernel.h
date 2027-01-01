#pragma once

namespace ReloadKernel {
using Size=unsigned long long;
constexpr bool reuse(bool sameOwner,bool clean,bool sameMode,bool sameEnding,
                     bool sameRich,bool sameWire) {
  return sameOwner && clean && sameMode && sameEnding && sameRich && sameWire;
}
constexpr bool left(Size point,Size start,bool insertion,bool follow,bool atEnd) {
  return point<start || (point==start && insertion && (!follow || atEnd));
}
constexpr Size local(Size offset,Size added) {
  return offset<added ? offset : added;
}
constexpr bool beforeCursor(Size point,Size base) { return point<base; }
constexpr bool follow(Size point,Size other) { return point<=other; }
} // namespace ReloadKernel
