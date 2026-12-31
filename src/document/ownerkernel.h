#pragma once

// Old and live coordinates are intentionally distinct. All signed
// sentinels have been eliminated before entering these expressions.
namespace OwnerKernel {
using Size = unsigned long long;
constexpr bool receives(Size start, Size count, Size pos, Size added) {
  return start <= pos && pos - start <= count && added <= count - (pos - start);
}
constexpr bool bounds(Size start, Size stop, Size pos, Size left, Size right, Size limit) {
  return start <= pos && pos <= stop && left <= right && right <= limit;
}
constexpr bool completeCut(Size low, Size first, Size past, Size high, Size size, bool removed) {
  return low <= first && first <= past && past <= high && high <= size &&
         (removed ? first < past : first == past);
}
constexpr bool agrees(bool text, bool owner, bool inlineData) {
  return text && owner && inlineData;
}
// A replay miss always consumes live content. Absence of a compact
// spelling cannot resurrect the rejected candidate.
enum class Spelling { Retain, Export };
constexpr Spelling spelling(bool present, bool replayed) {
  return present && replayed ? Spelling::Retain : Spelling::Export;
}
constexpr bool occupied(bool sourceObject, bool observedObject, bool sameKind,
                        bool samePayload, bool sameMode) {
  return sourceObject == observedObject &&
         (!sourceObject || (sameKind && samePayload && sameMode));
}
static_assert(spelling(true,false)==Spelling::Export && spelling(false,true)==Spelling::Export &&
              !occupied(true,true,true,false,true) && !occupied(false,true,true,true,true));
static_assert(!receives(1,2,2,2) && receives(1,2,3,0) &&
              !bounds(2,4,3,1,5,4) && !completeCut(0,1,1,2,2,true) &&
              !agrees(true,true,false));
} // namespace OwnerKernel
