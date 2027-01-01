#pragma once
#include "document/htmlmask.h"
#include "document/webkernel.h"
#include <QRegularExpression>
#include <functional>

namespace Markdown {
// Rewrites operate on disjoint spans of a detached clipboard string.
// Text, quoted attribute data and CSS are different lexical domains.
class WebMarkup final {
  friend class WebFormula;
  friend class WebCode;
public:
  static bool structured(const QString &html) {
    static const QRegularExpression re(
        QStringLiteral("<\\s*(?:ul|ol|li|table|tr|td|th|h[1-6]|hr|strong|b|em|i|u|s|strike|del|a|img|pre|code|tt|blockquote|figure|section|article|header|footer)\\b"),
        QRegularExpression::CaseInsensitiveOption);
    return re.match(html).hasMatch();
  }
  enum class Mode { Cells, Strip, Scale, Images };
  using Scale=std::function<QString(QStringView)>;
private:
  struct Attribute {
    qsizetype first,from,past,end;
    QStringView key;
  };
  static bool equal(QStringView name,QStringView literal) {
    return name.size()==literal.size() && MarkupName::prefix(name,literal);
  }
  static void space(QStringView s,qsizetype &i) {
    while (i<s.size() && HtmlKernel::white(s[i].unicode())) ++i;
  }
  static QList<Attribute> fields(QStringView s,qsizetype i) {
    QList<Attribute> result;
    while (i<s.size()) {
      space(s,i);
      if (i==s.size() || s[i]==u'>') break;
      const auto first=i;
      while (i<s.size() && HtmlKernel::nameUnit(s[i].unicode())) ++i;
      if (first==i) { ++i; continue; }
      const auto key=s.sliced(first,i-first);
      space(s,i);
      if (i==s.size() || s[i]!=u'=') continue;
      ++i;
      space(s,i);
      if (i==s.size()) break;
      const bool quoted=WebKernel::quoted(s[i].unicode());
      const auto quote=s[i];
      if (quoted) ++i;
      const auto from=i;
      if (quoted) {
        while (i<s.size() && s[i]!=quote) ++i;
        if (i==s.size()) break;
      } else {
        while (i<s.size() && !WebKernel::rawEnd(s[i].unicode(),HtmlKernel::white(s[i].unicode()))) ++i;
      }
      const auto past=i;
      if (quoted) ++i;
      result.append({first,from,past,i,key});
    }
    return result;
  }
  static QString image(QStringView tag,qsizetype start) {
    QString source,lazy,variants;
    qsizetype first=start,past=start;
    for (const auto &a:fields(tag,start)) {
      const auto value=tag.sliced(a.from,a.past-a.from).trimmed();
      if (equal(a.key,u"src")) {
        first=a.first;
        past=a.end;
        source=value.toString();
      } else if (equal(a.key,u"srcset") || equal(a.key,u"data-srcset")) {
        variants=value.toString();
      } else if ((equal(a.key,u"data-src") || equal(a.key,u"data-original")) && !value.isEmpty()) {
        lazy=value.toString();
      }
    }
    // A comma in a data URL belongs to the payload, not a second URL.
    if (lazy.isEmpty() && (source.isEmpty() || source.startsWith("data:image/"))) {
      const auto item=variants.simplified().section(' ',0,0);
      lazy=item.startsWith("data:",Qt::CaseInsensitive) ? item : item.section(',',0,0);
    }
    if (lazy.isEmpty()) return tag.toString();
    QString result=tag.toString();
    const auto attr=QStringLiteral("src=\"")+lazy.replace('"',"&quot;")+u'"';
    result.replace(first,past-first,first==past ? u' '+attr : attr);
    return result;
  }
  static QString rewrite(QStringView tag,qsizetype start,bool cell,Mode mode,const Scale &scale) {
    QString result;
    qsizetype copied=0;
    for (const auto &a:fields(tag,start)) {
      const auto action=WebKernel::choose(mode==Mode::Cells,mode==Mode::Strip,mode==Mode::Scale,cell,
           equal(a.key,u"colspan") || equal(a.key,u"rowspan"),equal(a.key,u"style"));
      if (action==WebKernel::Edit::Copy) continue;
      if (a.first<copied || !WebKernel::content(a.first,a.from,a.past,a.end,tag.size())) return tag.toString();
      if (action==WebKernel::Edit::Independent) {
        result+=tag.sliced(copied,a.first-copied);
        result+=u'x';
        copied=a.first+1;
      } else if (action==WebKernel::Edit::Strip) {
        result+=tag.sliced(copied,a.first-copied);
        copied=a.end;
      } else {
        result+=tag.sliced(copied,a.from-copied);
        result+=scale(tag.sliced(a.from,a.past-a.from));
        copied=a.past;
      }
    }
    result+=tag.sliced(copied);
    return result;
  }
public:
  static QString project(const QString &input,Mode mode,const Scale &scale={}) {
    const QStringView s(input);
    if (mode==Mode::Scale && !scale) return input;
    QString result;
    qsizetype copied=0;
    for (qsizetype i=0; i<s.size();) {
      if (s[i]!=u'<') { ++i; continue; }
      if (s.sliced(i).startsWith(u"<!--")) {
        const auto j=s.indexOf(u"-->",i+4);
        if (j<0) break;
        i=j+3;
        continue;
      }
      const auto first=i++;
      const bool closing=i<s.size() && s[i]==u'/';
      if (closing) ++i;
      const auto name=i;
      if (i==s.size() || !HtmlKernel::alpha(s[i].unicode())) continue;
      while (i<s.size() && HtmlKernel::nameUnit(s[i].unicode())) ++i;
      if (i==s.size() || !HtmlKernel::tagEdge(false,s[i].unicode())) continue;
      const auto key=s.sliced(name,i-name);
      const auto stop=HtmlMask::attributes(s,i);
      if (stop<0) continue;
      const auto tag=s.sliced(first,stop-first);
      const auto attributes=i-first;
      i=stop;
      if (!closing && (equal(key,u"script") || equal(key,u"textarea"))) {
        const auto end=QStringLiteral("</")+key.toString();
        auto at=stop;
        do {
          at=s.indexOf(end,at,Qt::CaseInsensitive);
          if (at<0) break;
          at+=end.size();
          space(s,at);
        } while (at<s.size() && s[at]!=u'>');
        if (at<0 || at==s.size()) break;
        i=at+1;
        continue;
      }
      if (!closing && equal(key,u"style")) {
        const auto end=StyleBoundary(s).close(stop);
        if (!end.hasMatch()) continue;
        i=end.past;
        if (mode==Mode::Strip || mode==Mode::Scale) {
          result+=s.sliced(copied,first-copied);
          if (mode==Mode::Scale) {
            result+=tag;
            result+=scale(s.sliced(stop,end.first-stop));
            result+=s.sliced(end.first,end.past-end.first);
          }
          copied=i;
        }
        continue;
      }
      const bool cell=equal(key,u"td") || equal(key,u"th");
      if (mode==Mode::Cells && !cell) continue;
      if (mode==Mode::Images) {
        if (equal(key,u"figure") || equal(key,u"figcaption")) {
          result+=s.sliced(copied,name-copied);
          result+=QStringLiteral("div");
          copied=name+key.size();
        } else if (!closing && equal(key,u"img")) {
          result+=s.sliced(copied,first-copied);
          result+=image(tag,attributes);
          copied=stop;
        }
      } else if (!closing) {
        result+=s.sliced(copied,first-copied);
        result+=rewrite(tag,attributes,cell,mode,scale);
        copied=stop;
      }
    }
    if (!copied) return input;
    result+=s.sliced(copied);
    return result;
  }
};
} // namespace Markdown
