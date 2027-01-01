#pragma once
#include "document/sourceformat.h"
#include <array>

namespace Markdown {
// A literal substring search in the Markdown is insufficient. Removing
// markup, joining styled text or decoding an entity may create that same
// substring in the rendered document. Reserve more copies of one private
// unit than occur in the input. A distinct final unit prevents overlaps at
// either seam. Different passes never emit one another's reserved units.
class MarkupToken final {
  static constexpr int width=512;
  std::array<qsizetype,width> counts{};
  int base;
  void include(QStringView text) {
    for (const auto c:text) {
      const int slot=c.unicode()-base;
      if (slot>=0 && slot<width) ++counts[slot];
    }
  }
  QString finish() const {
    int chosen=0;
    for (int i=1;i<width;++i)
      if (counts[i]<counts[chosen]) chosen=i;
    return QString(counts[chosen]+1,QChar(base+chosen))+QChar(base+width);
  }
public:
  enum class Role { Repair=0xe000, Inline=0xe400, Math=0xe800, RubyHtml=0xec00, Cell=0xf000, Clipboard=0xf400 };
  explicit MarkupToken(Role role):base(int(role)) {}
  void observe(QStringView source) {
    include(source);
    if (source.contains(u'&')) include(SourceFormat::decodeEntities(source));
  }
  QString token() const { return finish(); }
  static QString reserve(Role role,QStringView source) {
    const int first=int(role);
    if (!source.contains(QChar(first)) && !source.contains(u'&'))
      return QString(1,QChar(first))+QChar(first+width);
    MarkupToken result(role);
    result.observe(source);
    return result.token();
  }
};
} // namespace Markdown
