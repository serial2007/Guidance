#pragma once
namespace InlineKernel {
using Size = unsigned long long;

// Callback bytes belong to the actual UTF-8 buffer or to parser-owned
// synthetic storage. Never use the latter as a source coordinate.
constexpr bool addressed(Size offset, Size count, Size extent) {
  return 0ULL < count && offset <= extent && count <= extent - offset;
}
constexpr bool inRow(Size first, Size stop, Size point) {
  return first <= point && point < stop;
}
constexpr bool punctuation(Size symbol) {
  return symbol == 42ULL || symbol == 95ULL || symbol == 126ULL;
}
// Only the first unclaimed unit is classified. A region already owned
// by a fence, cell, formula, link target or code span is never rescanned.
enum class Lead {
  LineStart, HtmlStart, CodeStart, ImageStart, LabelStart, DestinationStart,
  MathStart, EscapeStart, EmphasisStart, FieldEdge, PlainUnit
};
constexpr Lead leading(Size symbol, Size following, bool formula) {
  return symbol==10ULL ? Lead::LineStart :
         symbol==60ULL ? Lead::HtmlStart :
         symbol==96ULL ? Lead::CodeStart :
         symbol==33ULL && following==91ULL ? Lead::ImageStart :
         symbol==91ULL ? Lead::LabelStart :
         symbol==93ULL && following==40ULL ? Lead::DestinationStart :
         formula ? Lead::MathStart :
         symbol==92ULL ? Lead::EscapeStart :
         punctuation(symbol) ? Lead::EmphasisStart :
         symbol==124ULL ? Lead::FieldEdge : Lead::PlainUnit;
}
static_assert(leading(92,91,true)==Lead::MathStart && leading(92,124,false)==Lead::EscapeStart &&
              leading(96,36,false)==Lead::CodeStart && leading(124,36,false)==Lead::FieldEdge);
constexpr bool unfinished(Size symbol, Size width, Size underscores, bool left, bool right) {
  return !(symbol == 126ULL && width == 1ULL) &&
         !(symbol == 95ULL && width < underscores) &&
         ((left && !right) || (!left && right) ||
          (2ULL <= width && !(symbol == 95ULL && left && right)));
}
constexpr bool unfinishedLabel(Size brackets, bool fault) {
  return fault || 0ULL < brackets;
}
// Synthetic paragraph breaks must never become bytes of a URL, an
// image label, a code span or an invisible reference definition.
constexpr bool claimed(bool code, bool nested) {
  return !code || !nested;
}
constexpr bool targetContinuation(bool lineBreak, bool destination, bool reference) {
  return !lineBreak && (destination || reference);
}
constexpr bool hiddenMarker(Size ch) {
  return ch==60ULL || ch==96ULL || ch==36ULL || ch==92ULL;
}
constexpr bool mayDamage(Size ch) {
  return hiddenMarker(ch) || punctuation(ch) || ch==91ULL || ch==93ULL || ch==124ULL;
}
constexpr bool hiddenDefinition(bool visible, bool blank, bool definition) {
  return !visible && !blank && definition;
}
constexpr bool syntaxBreak(bool sameBlock, bool emitted, bool literal) {
  return sameBlock && (!emitted || literal);
}
// MD4C reports a fenced payload and a code span with the same text
// token. Only an inline span can consume the LF of the next payload.
constexpr bool joinedBreak(bool code, bool nested, bool syntax) {
  return syntax && (!code || nested);
}
static_assert(!joinedBreak(true,false,true) && joinedBreak(true,true,true) &&
              joinedBreak(false,false,true) && !joinedBreak(false,true,false));
static_assert(unfinished(42,2,0,false,false) &&
              !unfinished(95,1,1,true,true) && !unfinished(126,1,0,true,false));
static_assert(!addressed(10,1,10) && !addressed(12,1,10) &&
              addressed(8,2,10) && !inRow(2,5,5) && inRow(5,8,5));
} // namespace InlineKernel
