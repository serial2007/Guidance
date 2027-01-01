#pragma once
#include "document/markdown.h"
#include "document/markuptoken.h"
#include "document/rawcode.h"
#include "document/clipboardkernel.h"
#include "editor/codesyntax.h"
#include "editor/webformula.h"

namespace Markdown {
// Keep the text and owner of a preformatted block across the HTML
// importer. Neither a CSS font nor an inline <code> starts a block.
class WebCode final {
  // Structural addresses are assigned before parsing the detached HTML.
  // Matching text, even in two adjacent cells, is never an address.
  struct Field {
    int grid=0,row=-1,column=-1;
    bool operator==(const Field &other) const {
      return grid==other.grid && row==other.row && column==other.column;
    }
  };
  class Fields {
    QHash<QTextTable *,int> grids;
  public:
    Field locate(const QTextBlock &block) {
      auto *grid=QTextCursor(block).currentTable();
      if (!grid) return {};
      if (!grids.contains(grid)) grids.insert(grid,int(grids.size())+1);
      const auto cell=grid->cellAt(block.position());
      return {grids.value(grid),cell.row(),cell.column()};
    }
  };
  struct Block {
    qsizetype first, past;
    QString text, language;
    bool fenced;
    Field field;
  };
  static QString language(QStringView tag, qsizetype start) {
    QString fallback;
    for (const auto &field : WebMarkup::fields(tag,start)) {
      const auto data=tag.sliced(field.from,field.past-field.from);
      if (WebMarkup::equal(field.key,u"data-language") || WebMarkup::equal(field.key,u"data-lang")) {
        const auto value=SourceFormat::decodeEntities(data);
        if (!value.trimmed().isEmpty()) return value;
        continue;
      }
      if (!WebMarkup::equal(field.key,u"class")) continue;
      const auto classes=SourceFormat::decodeEntities(data).simplified().split(u' ',Qt::SkipEmptyParts);
      const bool highlighter=classes.contains("hljs",Qt::CaseInsensitive);
      for (const auto &part : classes) {
        for (const auto prefix : {QStringView(u"language-"),QStringView(u"lang-"),QStringView(u"highlight-source-")})
          if (part.size()>prefix.size() && part.startsWith(prefix,Qt::CaseInsensitive))
            fallback=part.mid(prefix.size());
        if (highlighter && fallback.isEmpty() && !CodeSyntax::languageKey(part).isEmpty()) fallback=part;
      }
    }
    return fallback;
  }
  // A header is outside the program. A language-looking first line
  // inside <code> or unstructured text is always an authored line.
  static bool header(const QString &name,const QString &explicitLabel,bool one,bool clean,bool separate) {
    const auto key=CodeSyntax::languageKey(name);
    const bool agrees=name.compare(explicitLabel,Qt::CaseInsensitive)==0 ||
                      (!key.isEmpty() && key==CodeSyntax::languageKey(explicitLabel));
    return ClipboardKernel::caption(one,clean,separate,!name.isEmpty() && !name.contains(u'\n'),
                                    !explicitLabel.isEmpty(),!key.isEmpty(),agrees);
  }
  static QList<Block> collect(QStringView html) {
    QList<Block> blocks;
    qsizetype begin=-1, copied=0;
    QString raw, label, owner;
    int codeCount=0, grid=0;
    bool separate=false,boundary=false;
    // Some highlighters wrap each source line in a block element.
    // Insert a boundary only between nonempty runs. An actual line
    // ending on either side already carries the separation.
    auto append=[&](QStringView part) {
      if (part.isEmpty()) return;
      auto text=SourceFormat::decodeEntities(part);
      if (ClipboardKernel::lineBefore(boundary,!raw.isEmpty(),
             raw.endsWith(u'\n') || raw.endsWith(u'\r'),
             text.startsWith(u'\n') || text.startsWith(u'\r'))) raw+=u'\n';
      raw+=text;
      boundary=false;
    };
    QList<Field> parents;
    Field field;
    qsizetype codeBegin=-1, codeEnd=-1;
    // Only a complete region is removed from the detached input.
    // Decode text once. Attribute contents and syntax colouring spans
    // never take part in the program text.
    for (qsizetype i=0;i<html.size();) {
      if (html[i]!=u'<') { ++i; continue; }
      const auto first=i++;
      if (html.sliced(first).startsWith(u"<!--")) {
        const auto stop=html.indexOf(u"-->",first+4);
        if (stop<0) break;
        if (begin>=0) append(html.sliced(copied,first-copied));
        i=copied=stop+3;
        continue;
      }
      const bool close=i<html.size() && html[i]==u'/';
      if (close) ++i;
      const auto name=i;
      if (i==html.size() || !HtmlKernel::alpha(html[i].unicode())) continue;
      while (i<html.size() && HtmlKernel::nameUnit(html[i].unicode())) ++i;
      if (i==html.size() || !HtmlKernel::tagEdge(false,html[i].unicode())) continue;
      const auto past=HtmlMask::attributes(html,i);
      if (past<0) continue;
      const auto key=html.sliced(name,i-name).toString().toLower();
      const auto tag=html.sliced(first,past-first);
      const auto attrs=i-first;
      if (begin>=0) append(html.sliced(copied,first-copied));
      i=copied=past;
      if (begin>=0 && owner==u"pre" && codeCount==0 &&
          (key==u"button" || (close && (key==u"header" || key==u"div" ||
                                         key==u"span" || key==u"figcaption")))) separate=true;
      if (!close && (key==u"script" || key==u"style" || key==u"textarea" ||
                     (begin>=0 && key==u"button"))) {
        const auto endTag="</"+key+">";
        const auto end=html.indexOf(endTag,i,Qt::CaseInsensitive);
        if (end<0) break;
        i=copied=end+endTag.size();
        continue;
      }
      if (key==u"td" || key==u"th" || key==u"tr" || key==u"table") {
        begin=-1;
        if (key==u"table") {
          if (close) field=parents.isEmpty() ? Field{} : parents.takeLast();
          else {
            parents.append(field);
            field=Field{++grid};
          }
        } else if (!close && field.grid) {
          if (key==u"tr") { ++field.row; field.column=-1; }
          else { if (field.row<0) field.row=0; ++field.column; }
        }
        continue;
      }
      if (ClipboardKernel::opensCode(close,key==u"pre",begin<0,key==u"code" || key==u"tt")) {
        owner=key;
        begin=first;
        raw.clear();
        label=language(tag,attrs);
        codeCount=0;
        separate=false;
        boundary=false;
        codeBegin=codeEnd=-1;
        continue;
      }
      if (begin<0) continue;
      if (key==u"div" || key==u"p" || key==u"li") {
        boundary=true;
      } else if (key==u"code" && owner==u"pre") {
        if (!close) {
          ++codeCount;
          if (boundary && !raw.isEmpty() && !raw.endsWith(u'\n')) raw+=u'\n';
          boundary=false;
          codeBegin=raw.size();
          const auto lang=language(tag,attrs);
          if (!lang.isEmpty()) label=lang;
        } else codeEnd=raw.size();
      } else if (key==u"br" && !close) {
        boundary=false;
        raw+=u'\n';
      } else if (close && key==owner) {
        if (codeCount==1 && codeBegin>=0 && codeEnd>=codeBegin) {
          const auto caption=raw.left(codeBegin).trimmed();
          const bool clean=QStringView(raw).sliced(codeEnd).trimmed().isEmpty();
          const bool title=header(caption,label,codeCount==1,clean,separate);
          if (title && label.isEmpty()) label=caption;
          if (title || (clean && caption.isEmpty())) raw=raw.mid(codeBegin,codeEnd-codeBegin);
        }
        raw=RawCode::normalized(std::move(raw));
        raw.replace(QChar::ParagraphSeparator,u'\n').replace(QChar::LineSeparator,u'\n');
        if (owner==u"pre" || !raw.isEmpty())
          blocks.append({begin,past,std::move(raw),std::move(label),owner==u"pre",field});
        begin=-1;
      }
    }
    return blocks;
  }
  struct Slot { int start,end; };
  static void install(QTextDocument &doc,Slot slot,const Block &part) {
    QTextCursor cursor(&doc);
    cursor.setPosition(slot.start);
    cursor.setPosition(slot.end,QTextCursor::KeepAnchor);
    if (!part.fenced) {
      auto face=textFormat(cursor.charFormat());
      codeFace(face);
      cursor.insertText(QString(part.text).replace(u'\n',QChar::LineSeparator),face);
      return;
    }
    auto style=openFence(QStringLiteral("`"),part.language);
    style.setNonBreakableLines(true);
    QTextCharFormat face;
    codeFace(face);
    cursor.removeSelectedText();
    cursor.setBlockFormat(style);
    cursor.setBlockCharFormat(face);
    bool first=true;
    for (auto line:QStringView(part.text).tokenize(u'\n')) {
      if (!first) cursor.insertBlock(style,face);
      cursor.insertText(line.toString(),face);
      first=false;
    }
  }
  // The marker plan alone is not a receipt. Re-read the actual
  // positions and scopes after *all* reverse replacements. Never search
  // for matching payload text, even for two equal neighbouring cells.
  static bool delivered(QTextDocument &doc,const QList<Slot> &sites,const QList<Block> &blocks) {
    qsizetype rank=0;
    qint64 shift=0;
    Fields fields;
    for (auto b=doc.begin();b.isValid() && rank<blocks.size();b=b.next()) {
      const auto field=fields.locate(b);
      const int first=b.position(),stop=first+b.length()-1;
      auto it=b.begin();
      QString row;
      while (rank<blocks.size()) {
        const auto &part=blocks.at(rank);
        const auto site=sites.at(rank);
        const qint64 start=site.start+shift;
        if (start>stop) break;
        if (start<first || !(part.field==field)) return false;
        shift+=part.text.size()-(site.end-site.start);
        ++rank;
        if (part.fenced) {
          if (start!=first || !code(b) || sameCodeBlock(b,b.previous()) ||
              b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)!=part.language ||
              takeCodeLines(b).join(u'\n')!=part.text) return false;
          break;
        }
        if (code(b) || part.text.size()>stop-start) return false;
        if (row.isNull()) row=b.text().replace(QChar::LineSeparator,u'\n');
        if (row.size()!=stop-first || QStringView(row).sliced(start-first,part.text.size())!=part.text)
          return false;
        const int end=int(start+part.text.size());
        int covered=int(start);
        while (!it.atEnd() && covered<end) {
          const auto run=it.fragment();
          const int past=run.position()+run.length();
          if (past<=covered) { ++it; continue; }
          if (run.position()>covered || run.charFormat().isImageFormat() ||
              !run.charFormat().fontFixedPitch()) return false;
          covered=qMin(past,end);
          if (past<=end) ++it;
        }
        if (covered!=end) return false;
      }
    }
    return rank==blocks.size();
  }
  static bool discard(QTextDocument &doc) {
    doc.clear();
    return false;
  }
  // An alternate MIME string must carry the same object occurrences.
  // U+FFFC by itself cannot identify an image or a formula. Keep the
  // offset within its row, including when Qt joins repeated objects.
  struct Object {
    int offset;
    bool formula, display;
    QString data, alt, title;
    bool operator==(const Object &other) const {
      return offset==other.offset && formula==other.formula && display==other.display &&
             data==other.data && alt==other.alt && title==other.title;
    }
  };
  static QList<Object> objects(const QTextBlock &block) {
    QList<Object> result;
    for (auto it=block.begin();!it.atEnd();++it) {
      const auto run=it.fragment();
      const auto face=run.charFormat();
      if (!face.isImageFormat()) continue;
      const bool formula=FormulaMeta::isFormula(face);
      const auto source=formula ? face.stringProperty(FormulaMeta::Source) : face.toImageFormat().name();
      for (int i=0;i<run.length();++i)
        result.append({run.position()-block.position()+i,formula,formula && face.boolProperty(FormulaMeta::Display),
                       source,face.stringProperty(QTextFormat::ImageAltText),face.stringProperty(QTextFormat::ImageTitle)});
    }
    return result;
  }
  static bool sameContent(QTextDocument &a,QTextDocument &b) {
    Fields x,y;
    auto l=a.begin(),r=b.begin();
    while (l.isValid() && r.isValid()) {
      if (!(x.locate(l)==y.locate(r)) || l.text()!=r.text() ||
          l.blockFormat().headingLevel()!=r.blockFormat().headingLevel() ||
          bool(l.textList())!=bool(r.textList()) || horizontalRule(l)!=horizontalRule(r) ||
          objects(l)!=objects(r)) return false;
      l=l.next();
      r=r.next();
    }
    return !l.isValid() && !r.isValid();
  }
public:
  static bool possible(const QString &html) {
    return html.contains(u"<pre",Qt::CaseInsensitive) || html.contains(u"<code",Qt::CaseInsensitive) ||
           html.contains(u"<tt",Qt::CaseInsensitive);
  }
  static bool present(const QString &html) {
    return possible(html) && !collect(html).isEmpty();
  }
  // Some browser selections also advertise a Markdown caption or
  // an unfenced text fallback. Compare actual owners, in order, before
  // letting that alternative displace the structured selection.
  static bool matches(const Block &claim,bool fenced,Field field,const QString &text,
                      const QString &language) {
    return ClipboardKernel::compatibleCode(claim.fenced,fenced,claim.field==field,claim.text==text,
                                         !claim.language.isEmpty(),claim.language==language);
  }
  static QString formatted(const QMimeData *mime,const QString &markdown) {
    if (markdown.isEmpty() || mime->hasFormat("application/x-guidance-rich")) return markdown;
    if (!mime->hasHtml()) return markdown;
    WebFormula math;
    const auto html=math.prepare(WebMarkup::project(mime->html(),WebMarkup::Mode::Images));
    const auto blocks=possible(html) ? collect(html) : QList<Block>{};
    if (blocks.isEmpty() && !math.hasSources() && !html.contains(u"<table",Qt::CaseInsensitive) &&
        !html.contains(u"<img",Qt::CaseInsensitive)) return markdown;
    QTextDocument parsed,incoming;
    for (auto *doc : {&parsed,&incoming}) {
      doc->setLayoutEnabled(false);
      doc->setUndoRedoEnabled(false);
    }
    if (!materialize(incoming,html,blocks)) return {};
    math.restore(incoming,&parsed,true);
    Formula::readMarkdown(&parsed,markdown,[](const QString &tex,bool display,double size) {
      return Formula::makeFormat(tex,display,size,1,nullptr,Formula::ReadMode::Metadata);
    },{},Formula::ReadMode::Metadata);
    if (!sameContent(incoming,parsed)) return {};
    Fields fields;
    qsizetype rank=0;
    for (auto b=parsed.begin();b.isValid();b=b.next()) {
      const auto field=fields.locate(b);
      if (!code(b)) {
        for (auto it=b.begin();!it.atEnd();++it) {
          const auto run=it.fragment();
          if (run.charFormat().isImageFormat() || !run.charFormat().fontFixedPitch()) continue;
          if (rank>=blocks.size() || !matches(blocks.at(rank),false,field,
              run.text().replace(QChar::LineSeparator,u'\n'),{})) return {};
          ++rank;
        }
        continue;
      }
      if (rank>=blocks.size()) return {};
      const auto label=b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
      if (!matches(blocks.at(rank),true,field,takeCodeLines(b).join(u'\n'),label)) return {};
      ++rank;
    }
    return rank==blocks.size() ? markdown : QString();
  }
  [[nodiscard]] static bool read(QTextDocument &doc,const QString &html) {
    if (!possible(html)) { readHtml(doc,html); return true; }
    const auto blocks=collect(html);
    return materialize(doc,html,blocks);
  }
private:
  static bool materialize(QTextDocument &doc,const QString &html,const QList<Block> &blocks) {
    if (blocks.isEmpty()) { readHtml(doc,html); return true; }
    const auto marker=MarkupToken::reserve(MarkupToken::Role::Clipboard,html);
    QString masked;
    qsizetype copied=0;
    for (qsizetype i=0;i<blocks.size();++i) {
      const auto &b=blocks.at(i);
      masked+=QStringView(html).sliced(copied,b.first-copied);
      const auto token=marker+QString::number(i)+marker;
      masked+=b.fenced ? "<pre>"+token+"</pre>" : "<span>"+token+"</span>";
      copied=b.past;
    }
    masked+=QStringView(html).sliced(copied);
    readHtml(doc,masked);
    Fields fields;
    QList<Slot> sites;
    for (auto b=doc.begin();b.isValid();b=b.next()) {
      const auto field=fields.locate(b);
      const auto text=b.text();
      qsizetype scan=0;
      while (scan<text.size()) {
        const auto at=text.indexOf(marker,scan);
        if (at<0) break;
        const auto rank=sites.size();
        if (rank>=blocks.size()) return discard(doc);
        const auto token=marker+QString::number(rank)+marker;
        const auto &claim=blocks.at(rank);
        if (!ClipboardKernel::fitsSlot(QStringView(text).sliced(at).startsWith(token),
                claim.field==field,claim.fenced,at==0,token.size()==text.size()-at))
          return discard(doc);
        scan=at+token.size();
        sites.append({b.position()+int(at),b.position()+int(scan)});
      }
    }
    if (sites.size()!=blocks.size()) return discard(doc);
    for (auto i=sites.size();i-- > 0;) install(doc,sites.at(i),blocks.at(i));
    return delivered(doc,sites,blocks) || discard(doc);
  }
};
} // namespace Markdown
