#pragma once
#include <type_traits>
#include <utility>

namespace SourceAccess {
// No editor, storage handle or commit operation is available to subclasses.
template<class Value>
class ReadOnly {
  const Value snapshot;
protected:
  constexpr explicit ReadOnly(const Value &source) : snapshot(source) {}
  ~ReadOnly() = default;
public:
  constexpr const Value &read() const & { return snapshot; }
  const Value &read() const && = delete;
};

template<class T, class Value>
constexpr bool readOnlyAccess =
    std::is_base_of_v<ReadOnly<Value>, T> &&
    !std::is_convertible_v<T *, ReadOnly<Value> *> &&
    std::is_same_v<decltype(std::declval<T &>().read()), const Value &> &&
    std::is_same_v<decltype(std::declval<const T &>().read()), const Value &>;

template<class T, class Value>
constexpr bool isolatedReader = std::is_final_v<T> && readOnlyAccess<T, Value>;

template<class T, class Value, class = void>
inline constexpr bool canCommit = false;
template<class T, class Value>
inline constexpr bool canCommit<T, Value, std::void_t<decltype(std::declval<T &&>().commit(
    std::declval<const Value &>(), std::declval<const Value &>(),
    std::declval<bool (*)(const Value &)>()))>> = true;

static_assert(!std::is_constructible_v<ReadOnly<int>, int> &&
              !std::is_assignable_v<ReadOnly<int> &, ReadOnly<int>> &&
              !canCommit<ReadOnly<int>, int>, "The parent grants read access only");
} // namespace SourceAccess
