#pragma once

namespace DelimiterKernel {
// A stage describes this input stream only. It never comes from a
// search for similar punctuation elsewhere in the document.
enum class Stage { Idle, Single, Double, Money };
enum class Key { Backtick, Dollar, TextKey };
enum class Action { Literal, Begin, Extend, Inline, Math, Fence };

constexpr Action decide(Stage pending, Key key, bool block, bool edge,
                        bool protectedText, bool escaped, bool available) {
  if (protectedText || escaped) return Action::Literal;
  if (block && (!edge || key != Key::Backtick)) return Action::Literal;
  if (pending == Stage::Money) return !block && available ? Action::Math : Action::Literal;
  if (pending == Stage::Single) return key == Key::Backtick ? Action::Extend : Action::Inline;
  if (pending == Stage::Double && key == Key::Backtick) return edge ? Action::Fence : Action::Literal;
  return key == Key::TextKey ? Action::Literal : Action::Begin;
}
// The recognizer can only nominate a fence command. In a code group
// the complete run must close that group's signed opening marker.
constexpr Action authorize(Action requested, bool block, bool matched) {
  if (requested == Action::Fence && block)
    return matched ? Action::Fence : Action::Extend;
  return requested;
}
static_assert(authorize(Action::Fence, true, false)==Action::Extend &&
              authorize(Action::Fence, true, true)==Action::Fence);
static_assert(decide(Stage::Double, Key::Backtick, false, false, false, false, false)==Action::Literal &&
              decide(Stage::Double, Key::Backtick, true, true, false, false, false)==Action::Fence &&
              decide(Stage::Money, Key::TextKey, false, true, false, false, false)==Action::Literal);
} // namespace DelimiterKernel
