#pragma once

namespace TypingKernel {
using Size = unsigned long long;

// Characters with an action in Editor::typePunctuation or typeDelimiter.
// Both keyboard dispatch and input-method segmentation consume this set.
constexpr bool typed(Size ch) {
  return ch==92ULL || ch==96ULL || ch==36ULL || ch==42ULL || ch==126ULL ||
         ch==95ULL || ch==91ULL || ch==93ULL || ch==45ULL || ch==43ULL ||
         ch==35ULL || ch==46ULL || ch==62ULL || ch==41ULL;
}
// A delimiter in an opaque destination can only terminate that mode.
// An ordinary space has no effect unless the cursor has a valid prefix.
constexpr bool splitUnit(Size ch, bool math, bool code, bool key, bool space, bool line) {
  return math ? ch==36ULL : (code ? ch==96ULL : key || space || line);
}
constexpr bool eligible(bool selected, bool locked, bool provisional, bool replacement, bool source) {
  return !selected && !locked && !provisional && !replacement && !source;
}
constexpr bool suspendSelection(bool selected, bool writing, bool preview) {
  return selected && !writing && preview;
}
constexpr bool restoreSelection(bool current, bool writing, bool preview) {
  return current && (writing || !preview);
}
constexpr bool activeSelection(bool holding, bool attached, bool empty, bool same) {
  return holding && attached && empty && same;
}
// Only an active preview dispatch can report layout-only replacement.
// Equal length by itself never identifies a provisional change.
constexpr bool expireComposition(Size removed, Size added, bool preview) {
  return (0ULL<removed || 0ULL<added) && !(preview && removed==added);
}
constexpr bool settle(bool nested, bool pending) {
  return !nested && pending;
}
constexpr bool resetOwner(bool pending, bool sameOwner) {
  return pending && sameOwner;
}
// The native terminal paragraph is not a surviving character. A repair
// row also has no formatting owner once its entire spelling is erased.
constexpr bool clearsOwner(Size first, Size stop, Size count, Size rowStart, Size rowEnd,
                           bool repair, bool complex) {
  return !complex && first<stop && stop<=count &&
         ((first==0ULL && stop==count) || (repair && first==rowStart && stop==rowEnd));
}
constexpr bool canLand(Size last, Size documentEnd) {
  return last<documentEnd;
}
constexpr Size afterFrame(Size last, Size documentEnd) {
  return last<documentEnd ? last+1ULL : last;
}
constexpr bool needsStop(bool valid, bool verbatim, bool rule) {
  return !valid || verbatim || rule;
}
} // namespace TypingKernel
static_assert(TypingKernel::canLand(9,10) && TypingKernel::afterFrame(9,10)==10 &&
              !TypingKernel::canLand(10,10));
static_assert(TypingKernel::needsStop(false,false,false) && TypingKernel::needsStop(true,true,false) &&
              TypingKernel::needsStop(true,false,true) && !TypingKernel::needsStop(true,false,false));
static_assert(TypingKernel::clearsOwner(0,4,4,0,2,false,false) &&
              TypingKernel::clearsOwner(2,4,6,2,4,true,false) &&
              !TypingKernel::clearsOwner(0,0,0,0,0,true,false) &&
              !TypingKernel::clearsOwner(0,1,2,0,2,true,false));
