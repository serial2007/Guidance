#pragma once

// Render's decisions operate on facts about the authored face. The
// numerical measurements and pixels are provided by the drawing backend.
namespace RenderPolicy {
using Size = unsigned long long;
constexpr bool objectRun(bool paragraph, bool image) {
  return image && !paragraph;
}
constexpr bool inheritedSize(bool automatic, bool paragraph, bool image, bool fitted) {
  return automatic && (paragraph || (!image && !fitted));
}
constexpr bool canReduce(bool width, bool height, bool narrower, bool shorter) {
  return width && height && narrower && shorter;
}
constexpr bool dimensions(bool width, bool height, bool boundedWidth, bool boundedHeight) {
  return width && height && boundedWidth && boundedHeight;
}
// Blank paragraphs synthesized at a viewport cut carry no authority
// over the alignment of the source frame.
// Only ordinary body text can share the logical line of a frame.
// A heading or another block owner already supplies its own boundary.
constexpr bool standaloneTable(bool paragraphBefore, bool bodyBefore, bool emptyBefore,
                               bool bodyAfter, bool emptyAfter) {
  return (paragraphBefore || !bodyBefore || emptyBefore) && (!bodyAfter || emptyAfter);
}
constexpr bool tableCenter(bool inFlow, bool automatic, bool standalone) {
  return inFlow && automatic && standalone;
}
constexpr bool reuseTable(bool present, bool prior, bool current) {
  return present && prior == current;
}
static_assert(standaloneTable(false,false,false,true,true) && standaloneTable(true,true,false,true,true) &&
              !standaloneTable(false,true,false,true,true) && !standaloneTable(true,true,true,true,false) &&
              !tableCenter(false,true,true) &&
              !reuseTable(false,true,true) && !reuseTable(true,true,false));
enum class Alignment { Keep, Justify, Left };
constexpr Alignment alignment(bool justify, bool left, bool alreadyLeft) {
  return justify ? Alignment::Justify : left && !alreadyLeft ? Alignment::Left : Alignment::Keep;
}
static_assert(!objectRun(true,true) && inheritedSize(true,true,true,true) &&
              !inheritedSize(true,false,true,false) && !inheritedSize(true,false,false,true) &&
              !canReduce(true,true,false,true) && !dimensions(true,true,true,false) &&
              alignment(true,true,false)==Alignment::Justify);
} // namespace RenderPolicy
