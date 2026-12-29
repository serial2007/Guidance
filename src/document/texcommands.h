#pragma once
#include <QString>
#include <algorithm>
#include <string_view>
#include <utility>

namespace Formula::TeX::Rules {
#include "../../third_party/mathjax/texcommands.inc"

template <size_t N> constexpr bool sorted(const Definition (&table)[N]) {
  for (size_t i = 1; i < N; ++i)
    if (table[i - 1].name >= table[i].name) return false;
  return true;
}
static_assert(sorted(commands) && sorted(textCommands) && sorted(environments),
              "Every TeX control sequence must have a unique lookup in its mode");

template <size_t N> inline const Definition &find(const Definition (&table)[N], QStringView name) {
  static constexpr Definition unknown{{}, OpCode::Unknown, {}};
  const std::u16string_view key(name.utf16(), name.size());
  const auto it =
      std::lower_bound(std::begin(table), std::end(table), key,
                       [](const Definition &entry, std::u16string_view value) { return entry.name < value; });
  return it != std::end(table) && it->name == key ? *it : unknown;
}
inline QString value(const Definition &d, int index = 0) {
  const auto arg = d.args[index];
  return QString::fromUtf8(arg.data(), arg.size());
}
} // namespace Formula::TeX::Rules
