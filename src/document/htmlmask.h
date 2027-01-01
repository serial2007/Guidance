#pragma once
#include "document/cssbalance.h"
#include "document/mathkernel.h"

namespace Markdown {
// Find complete owners on the unmodified parser copy. A failed opener
// owns nothing. No replacement ever shifts a subsequent UTF-16 offset.
class HtmlMask final {
public:
  static qsizetype attributes(QStringView text, qsizetype from) {
    QChar quote;
    for (auto i=from; i<text.size(); ++i) {
      const auto c=text[i];
      if (c==u'\n' && i>from && text[i-1]==u'\n') return -1;
      if (!quote.isNull()) {
        if (c==quote) quote={};
      } else if (c==u'>') return i+1;
      else if (c==u'<') return -1;
      else if (ScopeKernel::quoted(c.unicode())) quote=c;
    }
    return -1;
  }
private:
  static qsizetype literal(QStringView text, QStringView opening, QStringView closing) {
    for (auto i=opening.size(); i<text.size(); ++i) {
      const auto tail=text.sliced(i);
      if (MarkupName::prefix(tail,closing)) return i+closing.size();
      if (MarkupName::prefix(tail,opening)) return -1;
    }
    return -1;
  }
  static qsizetype extent(QStringView text) {
    if (MarkupName::prefix(text,u"<!--")) return literal(text,u"<!--",u"-->");
    if (MarkupName::prefix(text,u"<![cdata[")) return literal(text,u"<![cdata[",u"]]>");
    if (MarkupName::prefix(text,u"<?")) return literal(text,u"<?",u"?>");
    if (text.size()<2 || !HtmlKernel::alpha(text[1].unicode())) return -1;
    qsizetype i=2;
    while (i<text.size() && HtmlKernel::nameUnit(text[i].unicode())) ++i;
    if (i==text.size() || !HtmlKernel::tagEdge(false,text[i].unicode())) return -1;
    const auto stop=attributes(text,i);
    if (stop<0) return -1;
    if (i==6 && MarkupName::prefix(text,u"<style")) {
      const auto close=StyleBoundary(text).close(stop);
      if (close.hasMatch()) return close.past;
    }
    return stop;
  }
public:
  static QString apply(QString text) {
    if (!text.contains(u'<') || (!text.contains(u'$') && !text.contains(u'\\'))) return text;
    const auto original=text;
    for (qsizetype i=0; i<original.size();) {
      const auto c=original[i];
      if (c==u'<') {
        const auto n=extent(QStringView(original).sliced(i));
        if (n>0) {
          const auto stop=i+n;
          for (; i<stop; ++i)
            if (HtmlKernel::ink(original[i].unicode())) text[i]=u'x';
          continue;
        }
      }
      if (i+1<original.size() && MathKernel::quotesNext(c.unicode(),original[i+1].unicode())) ++i;
      ++i;
    }
    return text;
  }
};
} // namespace Markdown
