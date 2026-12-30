#pragma once
#include "document/fieldkernel.h"
#include <QString>

namespace Markdown {
class RepairField final {
public:
  static QString encode(QStringView value) {
    QString result;
    result.reserve(value.size());
    for (qsizetype i=0; i<value.size(); ++i) {
      const auto c=value.at(i);
      const bool more=i+1<value.size();
      const auto next=more ? value.at(i+1).unicode() : 0;
      if (FieldKernel::quote(c.unicode(),more,next)) result+=u'\\';
      if (c==u'\n') result+=u"&#x2029;";
      else result+=c;
    }
    return result;
  }
  static QString decode(QStringView value) {
    QString result;
    result.reserve(value.size());
    for (qsizetype i=0; i<value.size(); ++i) {
      const auto c=value.at(i);
      const bool more=i+1<value.size();
      const auto next=more ? value.at(i+1).unicode() : 0;
      if (FieldKernel::unquote(c.unicode(),more,next)) ++i;
      result+=value.at(i);
    }
    return result;
  }
};
} // namespace Markdown
