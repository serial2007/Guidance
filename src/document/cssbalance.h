#pragma once
#include "document/scopekernel.h"
#include "document/htmlkernel.h"
#include <QString>
#include <QStringList>

namespace Markdown {
// The structural validator, field splitter and stylesheet search advance
// the same machine. Slash is pending until we know whether it opens /*.
class CssCursor final {
  enum class Mode { Plain, Escape, Slash, Comment, Failed };
  Mode mode=Mode::Plain;
  QString expected;
  QChar quote;
  bool star=false;
public:
  bool eligible() const {
    return HtmlKernel::eligible(mode==Mode::Failed,mode==Mode::Plain,mode==Mode::Slash,!quote.isNull());
  }
  bool closed() const {
    return HtmlKernel::closed(mode==Mode::Plain,mode==Mode::Slash,!quote.isNull(),expected.isEmpty());
  }
  void advance(QChar c) {
    if (mode==Mode::Failed) return;
    if (mode==Mode::Escape) { mode=Mode::Plain; return; }
    if (mode==Mode::Comment) {
      if (star && c==u'/') mode=Mode::Plain;
      star=c==u'*';
      return;
    }
    if (mode==Mode::Slash) {
      if (c==u'*') { mode=Mode::Comment; star=false; return; }
      mode=Mode::Plain;
    }
    if (c==u'\\') mode=Mode::Escape;
    else if (!quote.isNull()) {
      if (c==quote) quote={};
      else if (c==u'\n') mode=Mode::Failed;
    } else if (ScopeKernel::quoted(c.unicode())) quote=c;
    else if (c==u'/') mode=Mode::Slash;
    else if (auto close=ScopeKernel::cssCloser(c.unicode())) expected+=QChar(char16_t(close));
    else if (ScopeKernel::cssEnd(c.unicode())) {
      if (expected.isEmpty() || expected.back()!=c) mode=Mode::Failed;
      else expected.chop(1);
    }
  }
};

inline bool scanCss(QStringView value, QChar separator, QList<qsizetype> *cuts) {
  CssCursor cursor;
  for (qsizetype i=0; i<value.size(); ++i) {
    const auto c=value[i];
    if (cuts && cursor.closed() && c==separator) cuts->append(i);
    cursor.advance(c);
  }
  return cursor.closed();
}

struct MarkupName {
  static bool prefix(QStringView text, QStringView lower) {
    if (text.size()<lower.size()) return false;
    for (qsizetype i=0; i<lower.size(); ++i) {
      const auto c=text[i].unicode();
      const auto folded=c>=65 && c<=90 ? c+32 : c;
      if (folded!=lower[i].unicode()) return false;
    }
    return true;
  }
  static bool starts(QStringView text, QStringView lower) {
    return prefix(text,lower) && HtmlKernel::tagEdge(text.size()==lower.size(),
        text.size()==lower.size() ? 0 : text[lower.size()].unicode());
  }
};

class StyleBoundary final {
  QStringView source;

  static bool barrier(QStringView line) {
    while (!line.isEmpty() && (line.front()==u' ' || line.front()==u'\t')) line=line.sliced(1);
    return !line.isEmpty() && HtmlKernel::lineBarrier(line[0].unicode(),
        line.size()>1 ? line[1].unicode() : 0,line.size()>2 ? line[2].unicode() : 0);
  }
public:
  explicit StyleBoundary(QStringView text) : source(text) {}
  struct End {
    qsizetype first=-1, past=-1;
    bool hasMatch() const { return first>=0; }
  };
  End close(qsizetype body) const {
    CssCursor cursor;
    for (auto i=body; i<source.size(); ++i) {
      const auto c=source[i];
      if (cursor.eligible()) {
        if (c==u'\n' && barrier(source.sliced(i+1))) return {};
        if (c==u'<') {
          const auto rest=source.sliced(i);
          if (MarkupName::prefix(rest,u"</style")) {
            auto j=i+7;
            while (j<source.size() && HtmlKernel::white(source[j].unicode())) ++j;
            if (j<source.size() && source[j]==u'>') return {i,j+1};
          }
          if (MarkupName::starts(rest,u"<style")) return {};
        }
      }
      cursor.advance(c);
    }
    return {};
  }
};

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
