#pragma once
#include "document/formula.h"
#include "document/pasteformulakernel.h"
#include "document/webmarkup.h"
#include <QUuid>

namespace Markdown {
// Keep external TeX separate from its browser rendering. Only an explicit
// source can replace rendered HTML. Never infer TeX from glyphs or an SVG.
class WebFormula final {
  struct Value { QString source; bool display=false; };
  struct Element {
    QString name;
    qsizetype first,body,base;
    bool renderer=false, literal=false, annotation=false;
    Value value;
  };
  struct Part { qsizetype first,past; Value value; };
  QHash<QString,Value> embedded;

  static bool barrier(QStringView name) {
    return name==u"table" || name==u"tr" || name==u"td" || name==u"th" ||
           name==u"thead" || name==u"tbody" || name==u"tfoot";
  }
  static bool single(QStringView name) {
    return name==u"br" || name==u"wbr" || name==u"img" || name==u"hr" || name==u"input" ||
           name==u"source" || name==u"link" || name==u"meta" || name==u"col" || name==u"area" ||
           name==u"base" || name==u"embed" || name==u"param" || name==u"track";
  }
  static void finish(Element e,qsizetype past,QList<Part> &parts) {
    if (!PasteFormulaKernel::replace(!e.literal,!e.value.source.isEmpty(),parts.size()-e.base,e.renderer))
      return;
    if (e.value.source.isEmpty()) e.value.source=parts.last().value.source;
    if (parts.size()>e.base) e.value.display |= parts.last().value.display;
    parts.resize(e.base);
    parts.append({e.first,past,std::move(e.value)});
  }
  static QList<Part> collect(QStringView s) {
    QList<Part> parts;
    QList<Element> stack;
    for (qsizetype i=0;i<s.size();) {
      if (s[i]!=u'<') { ++i; continue; }
      if (s.sliced(i).startsWith(u"<!--")) {
        const auto z=s.indexOf(u"-->",i+4);
        if (z<0) break;
        i=z+3;
        continue;
      }
      const auto first=i++;
      const bool closing=i<s.size() && s[i]==u'/';
      if (closing) ++i;
      const auto a=i;
      if (i==s.size() || !HtmlKernel::alpha(s[i].unicode())) continue;
      while (i<s.size() && HtmlKernel::nameUnit(s[i].unicode())) ++i;
      if (i==s.size() || !HtmlKernel::tagEdge(false,s[i].unicode())) continue;
      const auto stop=HtmlMask::attributes(s,i);
      if (stop<0) continue;
      const auto key=s.sliced(a,i-a).toString().toLower();
      const auto tag=s.sliced(first,stop-first);
      const auto fields=i-first;
      i=stop;
      // No parent, even malformed markup, may consume another cell.
      if (barrier(key)) { stack.clear(); continue; }
      if (closing) {
        if (stack.isEmpty()) continue;
        if (stack.last().name!=key) { stack.clear(); continue; }
        auto e=stack.takeLast();
        if (e.annotation && !e.literal && !stack.isEmpty()) {
          const auto source=s.sliced(e.body,first-e.body);
          if (!source.contains(u'<')) {
            for (auto it=stack.rbegin();it!=stack.rend();++it) {
              if (it->name!=u"math" && !it->renderer) continue;
              if (it->value.source.isEmpty())
                it->value.source=SourceFormat::decodeEntities(source).trimmed();
              break;
            }
          }
        }
        finish(std::move(e),stop,parts);
        continue;
      }
      Element e{key,first,stop,parts.size()};
      e.literal=key==u"code" || key==u"tt" || key==u"pre" || (!stack.isEmpty() && stack.last().literal);
      e.value.display=!stack.isEmpty() && stack.last().value.display;
      bool script=false;
      for (const auto &field:WebMarkup::fields(tag,fields)) {
        const auto name=field.key;
        const auto data=tag.sliced(field.from,field.past-field.from);
        if (WebMarkup::equal(name,u"class")) {
          const auto classes=data.toString().simplified().split(u' ');
          e.renderer |= classes.contains("katex") || classes.contains("MathJax");
          e.value.display |= classes.contains("katex-display") || classes.contains("MathJax_Display");
        } else if (WebMarkup::equal(name,u"display")) {
          e.value.display |= WebMarkup::equal(data,u"block") || WebMarkup::equal(data,u"true");
        } else if (WebMarkup::equal(name,u"data-tex") || WebMarkup::equal(name,u"data-latex")) {
          e.value.source=SourceFormat::decodeEntities(data).trimmed();
        } else if (key==u"annotation" && WebMarkup::equal(name,u"encoding")) {
          e.annotation=WebMarkup::equal(data,u"application/x-tex") || WebMarkup::equal(data,u"application/x-latex");
        } else if (key==u"script" && WebMarkup::equal(name,u"type")) {
          const auto type=data.toString().toLower().remove(u' ');
          script=type==u"math/tex" || type==u"math/tex;mode=display";
          e.value.display |= type.endsWith(u"mode=display");
        }
      }
      if (key==u"style" || key==u"script" || key==u"textarea") {
        const auto close="</"+key+">";
        const auto end=s.indexOf(close,i,Qt::CaseInsensitive);
        if (end<0) break;
        if (script) {
          e.value.source=s.sliced(i,end-i).trimmed().toString();
          finish(std::move(e),end+close.size(),parts);
        }
        i=end+close.size();
      } else if (single(key) || tag.endsWith(u"/>")) finish(std::move(e),stop,parts);
      else stack.append(std::move(e));
    }
    return parts;
  }

  struct Change { int start,end; QTextCharFormat inherited; Value value; };
  static void scan(const QTextBlock &b,QStringView row,int first,int stop,QList<Change> &changes) {
    if (first>=stop) return;
    const auto text=row.sliced(first-b.position(),stop-first).toString();
    if (!Formula::mayHaveFormula(text)) return;
    auto source=text;
    source.replace(QChar::LineSeparator,u'\n');
    QList<Formula::MarkdownSource> items;
    QString masked;
    if (!Formula::maskMarkdown(source,items,masked)) return;
    int previous=0;
    for (const auto &item:std::as_const(items)) {
      if (!PasteFormulaKernel::inside(previous,item.start,item.end,source.size())) return;
      QTextCursor at(b);
      at.setPosition(first+item.start+1);
      changes.append({first+item.start,first+item.end,at.charFormat(),{item.source,item.display}});
      previous=item.end;
    }
  }
  static bool fixed(const QTextCharFormat &face) {
    return face.fontFixedPitch() || face.font().styleHint()==QFont::Monospace ||
           face.fontFamilies().toStringList().contains("monospace",Qt::CaseInsensitive);
  }
  void plan(const QTextBlock &b,QList<Change> &changes) const {
    const bool code=Markdown::verbatim(b) || b.blockFormat().nonBreakableLines();
    const auto row=b.text();
    if (embedded.isEmpty() && !Formula::mayHaveFormula(row)) return;
    int start=b.position();
    QString link,title;
    for (auto it=b.begin();!it.atEnd();++it) {
      const auto frag=it.fragment();
      const auto face=frag.charFormat();
      const int at=frag.position();
      const bool image=face.isImageFormat();
      const bool opaque=face.hasProperty(Ruby::Reading) || face.boolProperty(InlineMeta::Escaped);
      const bool mono=fixed(face);
      const bool sameLink=link==face.anchorHref() && (link.isEmpty() || title==face.toolTip());
      if (!PasteFormulaKernel::lane(code,mono,image,opaque,sameLink)) {
        scan(b,row,start,at,changes);
        start=at;
      }
      link=face.anchorHref();
      title=face.toolTip();
      if (image) {
        const auto value=embedded.constFind(face.toImageFormat().name());
        if (value!=embedded.cend())
          for (int i=0;i<frag.length();++i) changes.append({at+i,at+i+1,face,*value});
      }
      if (code || mono || image || opaque) start=at+frag.length();
    }
    scan(b,row,start,b.position()+b.length()-1,changes);
  }
public:
  bool hasSources() const { return !embedded.isEmpty(); }
  QString prepare(const QString &html) {
    embedded.clear();
    if (!html.contains(u"data-tex",Qt::CaseInsensitive) && !html.contains(u"data-latex",Qt::CaseInsensitive) &&
        !html.contains(u"<annotation",Qt::CaseInsensitive) && !html.contains(u"math/tex",Qt::CaseInsensitive))
      return html;
    const auto parts=collect(html);
    if (parts.isEmpty()) return html;
    const auto prefix="guidance-clipboard:"+QUuid::createUuid().toString(QUuid::Id128)+"/";
    QString result;
    qsizetype copied=0;
    for (const auto &piece:parts) {
      if (!PasteFormulaKernel::inside(copied,piece.first,piece.past,html.size())) continue;
      const auto name=prefix+QString::number(embedded.size());
      embedded.insert(name,piece.value);
      result+=QStringView(html).sliced(copied,piece.first-copied);
      result+="<img src=\""+name+"\">";
      copied=piece.past;
    }
    return result+html.mid(copied);
  }

  // Run on the detached document, before *any* Markdown writer, asset
  // relocation or change to the live selection. Styling can split a TeX
  // run, but an object, code, hyperlink boundary or paragraph ends it.
  void restore(QTextDocument &fragment,const QTextDocument *target,bool serializing) const {
    QList<Change> changes;
    for (auto b=fragment.begin();b.isValid();b=b.next()) plan(b,changes);
    if (changes.isEmpty()) return;
    const double zoom=ZoomMeta::factor(target);
    const double fallback=target->defaultFont().pointSizeF()/qMax(0.01,zoom);
    QStringList authored;
    for (const auto &change:std::as_const(changes)) authored.append(change.value.source);
    const auto expanded=Formula::TeX::expand(authored);
    QTextCursor edit(&fragment);
    edit.beginEditBlock();
    int next=fragment.characterCount()-1;
    for (int i=int(changes.size());i-- > 0;) {
      const auto &change=changes.at(i);
      if (!PasteFormulaKernel::inside(0,change.start,change.end,next)) continue;
      const auto &v=change.value;
      const auto tex=expanded.at(i).trimmed().isEmpty() ? v.source : expanded.at(i).trimmed();
      const auto size=authoredPointSize(change.inherited);
      const auto mode=serializing ? Formula::ReadMode::Metadata : Formula::ReadMode::Render;
      auto format=Formula::makeFormat(tex,v.display,size>0.1 ? size : fallback,zoom,target,mode);
      if (format.name().isEmpty())
        format=Formula::makeFormat(tex,v.display,fallback,zoom,target,Formula::ReadMode::Metadata);
      Formula::retainSource(format,v.source,tex);
      if (size<=0.1) format.setProperty(FontMeta::AutoSize,true);
      format.merge(inlineDecorations(change.inherited,v.display));
      edit.setPosition(change.start);
      edit.setPosition(change.end,QTextCursor::KeepAnchor);
      if (format.name().isEmpty()) {
        if (change.inherited.isImageFormat())
          edit.insertText(v.source,Markdown::textFormat(change.inherited));
      } else edit.insertText(QString(QChar::ObjectReplacementCharacter),format);
      next=change.start;
    }
    edit.endEditBlock();
  }
};
} // namespace Markdown
