#pragma once
#include "document/scopekernel.h"
#include <QRegularExpression>
#include <QString>
#include <QStringList>

namespace Markdown {
// Never search past a second stylesheet opener for a matching end.
// All readers use offsets in the unmodified input. The caller can also
// impose a stricter bound, e.g. the end of an individual cell.
class StyleBoundary final {
  QStringView source;
public:
  explicit StyleBoundary(QStringView text) : source(text) {}

  QRegularExpressionMatch close(qsizetype body) const {
    // Strings and comments can contain examples of a literal start tag.
    // A line with a fence or grid cannot be part of the stylesheet.
    static const QRegularExpression edge(
        R"rx((</style\s*>)|<style(?=[\s/>]|$)|^[ \t]*(?:\x60{3,}|~{3,}|\|)|(?:/\*(?s:.*?)\*/|"(?:\\.|[^\n"\\])*"|'(?:\\.|[^\n'\\])*')(*SKIP)(*F))rx",
        QRegularExpression::CaseInsensitiveOption | QRegularExpression::MultilineOption);
    const auto token=edge.matchView(source,body);
    return ScopeKernel::ownsStyle(token.hasCaptured(1),false) ? token : QRegularExpressionMatch{};
  }
};

// CSS escapes, strings and comments make their contents opaque to bracket
// matching. Check the physical spelling only, without resolving properties.
inline bool scanCss(QStringView value, QChar separator, QList<qsizetype> *cuts) {
  QString expected;
  QChar quote;
  for (qsizetype i = 0; i < value.size(); ++i) {
    const auto c = value[i];
    if (cuts && quote.isNull() && expected.isEmpty() && c==separator)
      cuts->append(i);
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
inline bool closedCss(QStringView value) {
  return scanCss(value,{},nullptr);
}

// Attribute entities have already been decoded at this boundary. A
// separator inside a CSS string, escape, comment or group is data.
inline QStringList cssFields(QStringView value, QChar separator) {
  QList<qsizetype> cuts;
  scanCss(value,separator,&cuts);
  cuts.append(value.size());
  QStringList fields;
  qsizetype start=0;
  for (const auto stop:cuts) {
    const auto field=value.sliced(start,stop-start).trimmed();
    if (!field.isEmpty()) fields.append(field.toString());
    start=stop+1;
  }
  return fields;
}
} // namespace Markdown
