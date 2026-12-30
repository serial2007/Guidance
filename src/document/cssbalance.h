#pragma once
#include "document/scopekernel.h"
#include <QString>

namespace Markdown {
// CSS escapes, strings and comments make their contents opaque to bracket
// matching. Check the physical spelling only, without resolving properties.
inline bool closedCss(QStringView value) {
  QString expected;
  QChar quote;
  for (qsizetype i = 0; i < value.size(); ++i) {
    const auto c = value[i];
    if (c == u'\\') {
      if (++i == value.size()) return false;
    } else if (!quote.isNull()) {
      if (c == quote) quote = {};
      else if (c == u'\n') return false;
    } else if (ScopeKernel::quoted(c.unicode())) quote = c;
    else if (c == u'/' && i+1 < value.size() && value[i+1] == u'*') {
      const auto end = value.indexOf(u"*/",i+2);
      if (end < 0) return false;
      i = end+1;
    } else if (auto close = ScopeKernel::cssCloser(c.unicode())) expected += QChar(char16_t(close));
    else if (ScopeKernel::cssEnd(c.unicode())) {
      if (expected.isEmpty() || expected.back()!=c) return false;
      expected.chop(1);
    }
  }
  return expected.isEmpty() && quote.isNull();
}
} // namespace Markdown
