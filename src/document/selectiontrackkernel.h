#pragma once

// A passive selection publishes endpoints only. Navigation owns a
// separate reveal, and native edge dragging may scroll once outside.
namespace SelectionTrackKernel {
constexpr bool preserve(bool selected, bool reveal) {
  return selected && !reveal;
}
constexpr bool holdPointer(bool left, bool inside) {
  return left && inside;
}
constexpr bool panelScroll(bool selected, bool dragging, bool held, bool busy, bool pending) {
  return !selected && !dragging && !held && !busy && !pending;
}
} // namespace SelectionTrackKernel

static_assert(SelectionTrackKernel::preserve(true,false) &&
              !SelectionTrackKernel::preserve(true,true) &&
              SelectionTrackKernel::holdPointer(true,true) &&
              !SelectionTrackKernel::holdPointer(true,false) &&
              !SelectionTrackKernel::panelScroll(true,false,false,false,false));
