#include "document/ruby.h"
#include "document/markdown.h"
#include "document/markuptoken.h"
#include "document/inlinescope.h"
#include "document/readingkernel.h"
#include "document/sourceformat.h"
#include "editor/formatting.h"
#include "editor/textunits.h"
#include <atomic>
#include <cmath>
#include <limits>

namespace Ruby {
static QString styleOf(const QString &attributes) {
  static const QRegularExpression css(R"rx(\bstyle\s*=\s*(?:"([^"]*)"|'([^']*)'))rx",
                                       QRegularExpression::CaseInsensitiveOption);
  const auto m = css.match(attributes);
  return SourceFormat::decodeEntities(m.captured(1) + m.captured(2));
}

// An apparent tag inside a code span, an escape, or a destination is
// not an annotation. Ask the same parser as the body, over the same UTF-8
// spelling. Only original callback slices can supply a tag position.
class TagEvents final {
  QByteArrayView bytes;
  QBitArray heads;
  explicit TagEvents(QByteArrayView text) : bytes(text), heads(text.size()) {}
  void observe(MD_TEXTTYPE kind, const char *p, MD_SIZE n) {
    const auto offset=reinterpret_cast<std::uintptr_t>(p)-reinterpret_cast<std::uintptr_t>(bytes.data());
    const bool inside=InlineKernel::addressed(offset,n,bytes.size());
    if (ReadingKernel::markup(kind==MD_TEXT_HTML,inside,inside && bytes.at(offset)=='<'))
      heads.setBit(qsizetype(offset));
  }
public:
  static QBitArray read(QStringView source) {
    QBitArray result(source.size());
    const auto raw=Markdown::ParserBytes::encode(source);
    if (raw.size()>std::numeric_limits<MD_SIZE>::max()) return result;
    TagEvents index(raw);
    MD_PARSER parser{};
    parser.flags=Markdown::readerFlags;
    parser.enter_block=parser.leave_block=[](MD_BLOCKTYPE,void*,void*) { return 0; };
    parser.enter_span=parser.leave_span=[](MD_SPANTYPE,void*,void*) { return 0; };
    parser.text=[](MD_TEXTTYPE kind,const char *p,MD_SIZE n,void *self) {
      static_cast<TagEvents *>(self)->observe(kind,p,n);
      return 0;
    };
    if (md_parse(raw.constData(),MD_SIZE(raw.size()),&parser,&index)) return result;
    qsizetype column=0;
    for (qsizetype i=0;i<raw.size();++i) {
      const auto c=static_cast<unsigned char>(raw.at(i));
      if ((c&0xc0)==0x80) continue;
      if (index.heads.testBit(i)) result.setBit(column);
      column+=c>=0xf0 ? 2 : 1;
    }
    return result;
  }
};

// Protect inline ruby before the HTML reader flattens <rt> into body text.
// Leave the base in the normal Markdown pipeline for links, styles and fonts.
QList<Annotation> prepare(QString &source, const QString &marker) {
  QList<Annotation> notes;
  if (!source.contains("<ruby", Qt::CaseInsensitive))
    return notes;
  const auto tags=TagEvents::read(source);
  static const QRegularExpression token(
      R"rx(<ruby\b([^>\n]*)>((?:(?!<ruby\b).)+?)</ruby\s*>)rx",
      QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression pair(
      R"rx((?:<rb\s*>)?((?:[^<]|</?(?:span|a)\b[^>]*>)+?)(?:</rb\s*>)?(?:<rp>[^<]*</rp>)?<rt\b([^>]*)>)rx"
      R"rx(((?:[^<]|<(?!/?(?:rt|rp|rb|ruby)\b)[^>]*>)*)</rt\s*>(?:<rp>[^<]*</rp>)?)rx",
      QRegularExpression::CaseInsensitiveOption);
  QString output;
  SourceFormat::InlineContext context;
  qsizetype copied = 0;
  for (auto line : QStringView(source).tokenize(u'\n')) {
    if (!context.allowsMarkup(line) || !line.contains(u"<ruby", Qt::CaseInsensitive))
      continue;
    for (const auto &tag : token.globalMatch(line.toString())) {
      const auto at = line.data() - source.constData() + tag.capturedStart();
      if (!tags.testBit(at)) continue;
      const auto body = tag.captured(2);
      const auto css = styleOf(tag.captured(1));
      const auto first = notes.size();
      QString replacement;
      qsizetype pos = 0;
      while (pos < body.size()) {
        const auto m = pair.match(body, pos, QRegularExpression::NormalMatch,
                                  QRegularExpression::AnchorAtOffsetMatchOption);
        if (!m.hasMatch())
          break;
        const auto reading = m.capturedView(3);
        const auto text = reading.contains(u'<')
            ? EditHistory::textUnits(QTextDocumentFragment::fromHtml(reading.toString()).toRawText(),
                                     EditHistory::TextSpace::Content)
            : SourceFormat::decodeEntities(reading);
        QString key;
        if (!text.trimmed().isEmpty()) {
          key = marker + QString::number(notes.size()) + marker;
          notes.append({text, styleOf(m.captured(2))});
        }
        auto base = m.captured(1);
        if (!css.isEmpty())
          base = "<span style=\"" + Markdown::styleAttribute({css}) + "\">" + base + "</span>";
        replacement += key + base + key;
        pos = m.capturedEnd();
      }
      if (pos != body.size()) {
        notes.resize(first);
        continue;
      }
      output += QStringView(source).mid(copied, at - copied);
      output += replacement;
      copied = at + tag.capturedLength();
    }
  }
  if (copied)
    source = output + source.mid(copied);
  return notes;
}

void clear(QTextCharFormat &f) {
  f.clearProperty(Reading);
  f.clearProperty(Style);
  f.clearProperty(Group);
  f.clearProperty(Generated);
}

void apply(QTextCursor &range, const Annotation &note, bool generated) {
  static std::atomic<quint64> sequence{0};
  QTextCharFormat f;
  f.setProperty(Reading, note.text);
  f.setProperty(Group, ++sequence);
  if (generated)
    f.setProperty(Generated, true);
  if (!note.style.isEmpty())
    f.setProperty(Style, note.style);
  range.mergeCharFormat(f);
}

void restore(QTextDocument *doc, const QString &marker, const QList<Annotation> &notes) {
  if (notes.isEmpty())
    return;
  const QRegularExpression token(marker + "(\\d+)" + marker);
  QTextCursor run(doc), edit(doc);
  edit.beginEditBlock();
  while (!(run = doc->find(token, run)).isNull()) {
    const auto key = run.selectedText();
    bool ok=false;
    const auto index = key.mid(marker.size()).chopped(marker.size()).toInt(&ok);
    auto end = doc->find(key, run);
    const bool valid=ok && index>=0 && index<notes.size();
    const bool found=!end.isNull();
    if (!ReadingKernel::attach(valid,found,found && end.block()==run.block(),
                               run.selectionEnd(),found ? end.selectionStart() : 0)) continue;
    // Do not consume the opener until both ends and the owner agree.
    const int start=run.selectionStart(), count=end.selectionStart()-run.selectionEnd();
    end.removeSelectedText();
    run.removeSelectedText();
    run.setPosition(start);
    run.setPosition(start+count, QTextCursor::KeepAnchor);
    apply(run, notes.at(index));
  }
  edit.endEditBlock();
}

bool continuesReading(const QTextCharFormat &first,const QTextCharFormat &next) {
  const auto id=first.property(Group);
  return ReadingKernel::continues(id.isValid(),next.property(Group)==id,
      next.hasProperty(Reading),next.property(Reading)==first.property(Reading),
      next.property(Style)==first.property(Style));
}

bool startsReading(QTextBlock::iterator it,int offset,int at) {
  if (offset!=at) return false;
  const auto f=it.fragment().charFormat();
  if (!f.hasProperty(Reading)) return false;
  if (!offset) return true;
  return !continuesReading((--it).fragment().charFormat(),f);
}

QString markup(QTextBlock::iterator &it, bool heading, bool pure, QStringList *outerCss) {
  const auto format = it.fragment().charFormat();
  QString label;
  // Share the writer's outer span with neighbouring text and readings.
  // Mixed styles within a single reading must stay inside its base.
  QString plain;
  bool uniform = outerCss && !pure && !format.isAnchor();
  bool first=true;
  for (auto next = it; !next.atEnd(); ++next) {
    const auto part = next.fragment();
    const auto cf = part.charFormat();
    if (!first && !continuesReading(format,cf)) break;
    first=false;
    QStringList css;
    auto text = Markdown::spanContent(part, heading, {}, Markdown::linked(cf) || cf.fontItalic() || cf.fontStrikeOut() ||
                                       (!heading && cf.fontWeight() >= QFont::Bold), css, pure);
    if (text.isEmpty())
      text = Markdown::LinkText::encode(part.text());
    if (uniform && label.isEmpty())
      *outerCss = css;
    uniform = uniform && !css.isEmpty() && css == *outerCss && !cf.isAnchor();
    label += Markdown::styleSpan(css, text);
    plain += text;
    it = next;
  }
  if (uniform)
    label = plain;
  else if (outerCss)
    outerCss->clear();
  const auto css = format.stringProperty(Style);
  const auto attr = pure || css.isEmpty() ? QString() : " style=\"" + Markdown::styleAttribute({css}) + "\"";
  return "<ruby>" + label + "<rt" + attr + ">" +
         Markdown::LinkText::encode(format.stringProperty(Reading)) + "</rt></ruby>";
}

// The clipboard is HTML, not Markdown embedded in HTML. Keep the
// native reading and base together without internal style directives.
static QString clipboardRuby(QTextBlock::iterator &it) {
  const auto start=it.fragment().position();
  const auto first=it.fragment().charFormat();
  QString label;
  for (auto next=it;!next.atEnd();++next) {
    const auto part=next.fragment();
    const auto f=part.charFormat();
    if (part.position()!=start && !continuesReading(first,f)) break;
    auto text=part.text().toHtmlEscaped();
    if (f.fontWeight()>=QFont::Bold) text="<strong>"+text+"</strong>";
    if (f.fontItalic()) text="<em>"+text+"</em>";
    if (f.fontStrikeOut()) text="<del>"+text+"</del>";
    if (Markdown::linked(f))
      text="<a href=\""+f.anchorHref().toHtmlEscaped()+"\" title=\""+f.toolTip().toHtmlEscaped()+"\">"+text+"</a>";
    label+=text;
    it=next;
  }
  return "<ruby>"+label+"<rt>"+first.stringProperty(Reading).toHtmlEscaped()+"</rt></ruby>";
}

// The public HTML is a projection of the same selected rows as the plain
// and Markdown flavors. In particular, Qt paragraph wrappers never enter
// the payload of a code fence. Emit whitespace exactly once at its owner.
class ClipboardHtml final {
  static QString style(const QString &css) {
    return css.isEmpty() ? QString() : QStringLiteral(" style=\"")+css.toHtmlEscaped()+u'"';
  }
  static QString aligned(const QTextBlock &b) {
    const auto f=LayoutMeta::logicalAlignment(b.blockFormat());
    if (!f.hasProperty(QTextFormat::BlockAlignment)) return {};
    const auto a=f.alignment();
    return a.testFlag(Qt::AlignHCenter) ? QStringLiteral("text-align:center") :
           a.testFlag(Qt::AlignRight) ? QStringLiteral("text-align:right") :
           a.testFlag(Qt::AlignJustify) ? QStringLiteral("text-align:justify") :
                                         QStringLiteral("text-align:left");
  }
  static QString code(QTextBlock &b) {
    const auto language=b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
    const auto css=Markdown::fenceCss(b);
    const auto body=Markdown::takeCodeLines(b).join(u'\n');
    const auto attr=language.isEmpty() ? QString() :
        QStringLiteral(" data-language=\"")+language.toHtmlEscaped()+QStringLiteral("\" class=\"language-")+
        language.simplified().section(u' ',0,0).toHtmlEscaped()+u'"';
    return "<pre"+style(css)+"><code"+attr+">"+body.toHtmlEscaped()+"</code></pre>";
  }
  static QString picture(const QTextImageFormat &image) {
    QString tag="<img src=\""+image.name().toHtmlEscaped()+"\" alt=\""+
        image.stringProperty(QTextFormat::ImageAltText).toHtmlEscaped()+u'"';
    if (image.width()>0) tag+=" width=\""+QString::number(image.width())+u'"';
    if (image.height()>0) tag+=" height=\""+QString::number(image.height())+u'"';
    const auto title=image.stringProperty(QTextFormat::ImageTitle);
    if (!title.isEmpty()) tag+=" title=\""+title.toHtmlEscaped()+u'"';
    return tag+u'>';
  }
  static QString inlineText(const QTextBlock &b) {
    if (Markdown::sourceLine(b)) return b.text().toHtmlEscaped();
    QString out;
    bool inCode=false,inLink=false;
    QString href,title;
    auto closeLink=[&] {
      if (inCode) out+="</code>";
      if (inLink) out+="</a>";
      inCode=inLink=false;
    };
    for (auto it=b.begin();!it.atEnd();++it) {
      const auto part=it.fragment();
      const auto f=part.charFormat();
      const bool link=Markdown::linked(f) && !f.hasProperty(Reading);
      if (link!=inLink || (link && (href!=f.anchorHref() || title!=f.toolTip()))) {
        closeLink();
        if (link) {
          href=f.anchorHref();
          title=f.toolTip();
          out+="<a href=\""+href.toHtmlEscaped()+"\" title=\""+title.toHtmlEscaped()+"\">";
          inLink=true;
        }
      }
      const bool fixed=f.fontFixedPitch() && !f.isImageFormat() && !f.hasProperty(Reading);
      if (fixed!=inCode) {
        out+=fixed ? "<code>" : "</code>";
        inCode=fixed;
      }
      if (f.hasProperty(Reading)) {
        out+=clipboardRuby(it);
        continue;
      }
      QString text;
      if (f.isImageFormat()) {
        text=picture(f.toImageFormat()).repeated(part.length());
      } else {
        text=part.text().toHtmlEscaped();
        text.replace(QChar::LineSeparator,QStringLiteral("<br>"));
        auto css=Markdown::inlineCss(f);
        const auto family=f.fontFamilies().toStringList().value(0);
        if (!fixed && !family.isEmpty()) css+="font-family:"+Markdown::fontFamilyCss(family);
        if (!css.isEmpty()) text="<span"+style(Markdown::declarations(css))+">"+text+"</span>";
        if (f.fontWeight()>=QFont::Bold) text="<strong>"+text+"</strong>";
        if (f.fontItalic()) text="<em>"+text+"</em>";
        if (f.fontStrikeOut()) text="<del>"+text+"</del>";
      }
      out+=text;
    }
    closeLink();
    return out;
  }
  static QString grid(QTextTable *table) {
    QString out=QStringLiteral("<table style=\"border-collapse:collapse\">");
    for (int r=0;r<table->rows();++r) {
      out+="<tr>";
      const auto tag=r<table->format().headerRowCount() ? QStringLiteral("th") : QStringLiteral("td");
      for (int c=0;c<table->columns();++c) {
        const auto cell=table->cellAt(r,c);
        if (cell.row()!=r || cell.column()!=c) continue;
        out+=u'<'+tag;
        if (cell.columnSpan()>1) out+=" colspan=\""+QString::number(cell.columnSpan())+u'"';
        if (cell.rowSpan()>1) out+=" rowspan=\""+QString::number(cell.rowSpan())+u'"';
        auto css=QStringLiteral("border:1px solid currentColor;padding:2px");
        const auto bg=cell.format().background();
        if (bg.style()!=Qt::NoBrush) css+=";background-color:"+bg.color().name();
        out+=style(css)+u'>';
        out+=rows(cell.firstCursorPosition().block(),cell.lastCursorPosition().block().next(),true);
        out+="</"+tag+u'>';
      }
      out+="</tr>";
    }
    return out+"</table>";
  }
  static QString rows(QTextBlock first,QTextBlock stop,bool cell) {
    QString out,alignment;
    bool prose=false;
    int depth=0;
    struct List { QTextList *group; QString tag; };
    QList<List> levels;
    auto endProse=[&] { if (prose) { out+="</div>"; prose=false; } };
    auto closeList=[&] { out+="</li></"+levels.takeLast().tag+u'>'; };
    auto unwind=[&] {
      endProse();
      while (!levels.isEmpty()) closeList();
      while (depth>0) { out+="</blockquote>"; --depth; }
    };
    for (auto b=first;b.isValid() && b!=stop;b=b.next()) {
      if (!cell) {
        if (auto *table=QTextCursor(b).currentTable()) {
          unwind();
          out+=grid(table);
          b=table->lastCursorPosition().block();
          continue;
        }
        const auto frame=[](QTextBlock q) { return q.isValid() && QTextCursor(q).currentTable(); };
        if (b.length()==1 && Markdown::bodyLine(b) && (frame(b.previous()) || frame(b.next()))) continue;
      }
      const auto format=b.blockFormat();
      const int quote=qMax(0,format.intProperty(QTextFormat::BlockQuoteLevel));
      if (quote!=depth) {
        endProse();
        while (!levels.isEmpty()) closeList();
        while (depth>quote) { out+="</blockquote>"; --depth; }
        while (depth<quote) { out+="<blockquote>"; ++depth; }
      }
      auto *list=b.textList();
      if (list) {
        endProse();
        const auto f=list->format();
        while (!levels.isEmpty() && levels.last().group!=list &&
               levels.last().group->format().indent()>=f.indent()) closeList();
        if (levels.isEmpty() || levels.last().group!=list) {
          const bool bullet=f.style()==QTextListFormat::ListDisc || f.style()==QTextListFormat::ListCircle ||
                            f.style()==QTextListFormat::ListSquare;
          const auto tag=bullet ? QStringLiteral("ul") : QStringLiteral("ol");
          out+=u'<'+tag;
          if (!bullet) out+=" start=\""+QString::number(qint64(ListMarkers::start(f))+ListMarkers::rank(list,b))+u'"';
          out+=u'>';
          levels.append({list,tag});
        } else out+="</li>";
        out+="<li"+style(aligned(b))+">";
        if (format.marker()==QTextBlockFormat::MarkerType::Checked) out+="[x] ";
        if (format.marker()==QTextBlockFormat::MarkerType::Unchecked) out+="[ ] ";
      } else if (!format.indent() && !levels.isEmpty()) {
        endProse();
        while (!levels.isEmpty()) closeList();
      }
      if (Markdown::code(b)) {
        endProse();
        out+=code(b);
        continue;
      }
      if (Markdown::horizontalRule(b)) {
        endProse();
        out+="<hr>";
        if (b.length()==1) continue;
      }
      const auto text=inlineText(b);
      if (format.headingLevel()>0) {
        endProse();
        const auto tag=QStringLiteral("h")+QString::number(qBound(1,format.headingLevel(),6));
        out+=u'<'+tag+style(aligned(b))+u'>'+text+"</"+tag+u'>';
      } else if (list) out+=text;
      else {
        const auto css=aligned(b);
        if (prose && alignment!=css) endProse();
        if (!prose) {
          alignment=css;
          out+="<div"+style("white-space:pre-wrap;"+css)+">";
          prose=true;
        } else out+="<br>";
        out+=text;
      }
    }
    unwind();
    return out;
  }
public:
  static QString write(const QTextDocument *doc) {
    return "<html><head><meta charset=\"utf-8\"></head><body><!--StartFragment-->"+
           rows(doc->begin(),{},false)+"<!--EndFragment--></body></html>";
  }
};

// Non-clipboard HTML exports retain the native rich-text serializer.
// Only the detached annotated runs need substitution on this path.
QString toHtml(const QTextDocument *doc, bool fragment) {
  if (fragment) return ClipboardHtml::write(doc);
  struct Replacement { int start,end; QString html; };
  QList<Replacement> replacements;
  for (auto b=doc->begin();b.isValid();b=b.next()) {
    for (auto it=b.begin();!it.atEnd();++it) {
      const auto first=it.fragment();
      if (!first.charFormat().hasProperty(Reading)) continue;
      const auto html=markup(it,b.blockFormat().headingLevel()>0,false);
      replacements.append({first.position(),it.fragment().position()+it.fragment().length(),html});
    }
  }
  auto exportHtml=[](const QTextDocument *d) { return d->toHtml(); };
  if (replacements.isEmpty()) return exportHtml(doc);
  auto copy = Markdown::snapshotDocument(doc);
  QTextCursor cursor(copy.get());
  // The final replacement scans HTML, including attributes and links.
  Markdown::MarkupToken reserve(Markdown::MarkupToken::Role::RubyHtml);
  reserve.observe(doc->toRawText());
  reserve.observe(exportHtml(doc));
  const auto marker=reserve.token();
  for (auto i = replacements.size(); i-- > 0;) {
    const auto &change = replacements.at(i);
    cursor.setPosition(change.start);
    cursor.setPosition(change.end, QTextCursor::KeepAnchor);
    cursor.insertText(marker+QString::number(i)+marker,QTextCharFormat());
  }
  const QString html = exportHtml(copy.get());
  const QRegularExpression token(marker + "(\\d+)" + marker);
  QString result;
  qsizetype copied = 0;
  qsizetype rank=0;
  for (const auto &m : token.globalMatch(html)) {
    result += QStringView(html).mid(copied, m.capturedStart() - copied);
    if (rank>=replacements.size() || m.captured(1)!=QString::number(rank))
      return exportHtml(doc);
    result+=replacements.at(rank++).html;
    copied = m.capturedEnd();
  }
  if (rank!=replacements.size()) return exportHtml(doc);
  return result + html.mid(copied);
}

ReadingFace readingFace(const QTextCharFormat &format, const QTextDocument *doc) {
  ReadingFace result;
  auto &font = result.font;
  font = format.font().resolve(doc->defaultFont());
  // Resolve the logical choice before looking at the reading's own script.
  // The physical family used for a Han base says nothing about Latin ruby.
  ScriptFonts fonts{font.families(), {}};
  if (FontMeta::hasQueue(format) || FontMeta::usesFallback(format))
    fonts = ScriptFonts::defaults(doc->defaultFont()).forFormat(format);
  const auto base = font.pointSizeF() > 0 ? font.pointSizeF() : QFontInfo(font).pointSizeF();
  double points = base * .5;
  font.setUnderline(false);
  font.setStrikeOut(false);
  font.setOverline(false);
  if (format.hasProperty(Style)) {
    for (const auto &rule : format.stringProperty(Style).split(';')) {
      const auto name = rule.section(':', 0, 0).trimmed().toLower();
      const auto value = rule.section(':', 1).trimmed();
      if (name == "font-weight") {
        font.setBold(value == "bold" || value.toInt() >= 600);
      } else if (name == "font-style") {
        font.setItalic(value == "italic");
      } else if (name == "text-decoration") {
        font.setUnderline(value.contains("underline"));
        font.setStrikeOut(value.contains("line-through"));
      } else if (name == "font-family" && !value.isEmpty() && value != "inherit") {
        QStringList families;
        for (auto family : value.split(',', Qt::SkipEmptyParts))
          families << family.trimmed().remove('"').remove('\'');
        if (!families.isEmpty()) {
          fonts = {families, {}};
          result.inherited = false;
        }
      } else if (name == "font-size") {
        if (value.endsWith('%'))
          points = value.chopped(1).toDouble() * base / 100;
        else if (value.endsWith("em"))
          points = value.chopped(2).toDouble() * base;
        else if (value.endsWith("pt") || value.endsWith("px"))
          points = value.chopped(2).toDouble() * ZoomMeta::factor(doc) * (value.endsWith("px") ? .75 : 1.);
      }
    }
  }
  font.setPointSizeF(Prose::Style::readingPoints(points, base));
  result.displayName = fonts.displayName();
  const auto text = format.stringProperty(Reading);
  font.setFamilies(fonts.families(!text.isEmpty() && Formatting::isWesternCharacter(text.front())));
  if (!fonts.english.isEmpty()) {
    Formatting::scriptRuns(text, 0, text.size(), [&](int start, int end, bool western) {
      const auto names = fonts.families(western);
      if (names != font.families()) {
        QTextCharFormat cf;
        cf.setFontFamilies(names);
        result.runs.append({start, end - start, cf});
      }
    });
  }
  return result;
}

static QColor cssColor(const QTextCharFormat &format, const QString &key, QColor fallback) {
  for (const auto &rule : format.stringProperty(Style).split(';')) {
    if (rule.section(':', 0, 0).trimmed() != key)
      continue;
    const QColor value(rule.section(':', 1).trimmed());
    if (value.isValid())
      fallback = value;
  }
  return fallback;
}

static QColor baseInk(const QTextCharFormat &f) {
  return f.foreground().style() == Qt::NoBrush ? Markdown::paperPalette().text().color() : f.foreground().color();
}
QColor ink(const QTextCharFormat &f) {
  return cssColor(f, "color", baseInk(f));
}
QColor background(const QTextCharFormat &f) {
  return cssColor(f, "background-color", Qt::transparent);
}

// A single, document-local override for the live editing preview. Serializers
// and undo always see the committed ruby, never the provisional editor text.
static constexpr auto draftKey = "guidanceReadingDraft";
void preview(QTextDocument *doc, const QTextCharFormat &format) {
  doc->setProperty(draftKey, format.hasProperty(Group) ? QVariant::fromValue(format) : QVariant());
}
static QTextCharFormat effective(const QTextDocument *doc, QTextCharFormat f) {
  const auto draft = doc->property(draftKey).value<QTextCharFormat>();
  if (draft.hasProperty(Group) && f.property(Group) == draft.property(Group)) {
    f.setProperty(Reading, draft.stringProperty(Reading));
    f.setProperty(Style, draft.stringProperty(Style));
  }
  return f;
}

bool change(const QTextCursor &range, const Annotation &note) {
  if (!range.hasSelection() || range.hasComplexSelection())
    return false;
  const auto group = range.charFormat().property(Group);
  if (!group.isValid() || (range.charFormat().stringProperty(Reading) == note.text &&
                           range.charFormat().stringProperty(Style) == note.style))
    return false;
  QList<Markdown::FormatChange> changes;
  for (auto it = range.block().begin(); !it.atEnd(); ++it) {
    const auto frag = it.fragment();
    const int start = frag.position(), end = start + frag.length();
    if (end <= range.selectionStart() || start >= range.selectionEnd())
      continue;
    auto f = frag.charFormat();
    if (f.property(Group) != group || start < range.selectionStart() || end > range.selectionEnd())
      return false;
    if (note.text.isEmpty()) {
      clear(f);
    } else {
      f.clearProperty(Generated);
      f.setProperty(Reading, note.text);
      if (note.style.isEmpty())
        f.clearProperty(Style);
      else
        f.setProperty(Style, note.style);
    }
    changes.append({start, end, f});
  }
  Markdown::applyFormats(range, changes);
  return !changes.isEmpty();
}

struct Run {
  int start;
  int length;
  QTextCharFormat format;
};
static QList<Run> runs(const QTextBlock &block) {
  QList<Run> result;
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto frag = it.fragment();
    const auto f = frag.charFormat();
    if (!f.hasProperty(Reading))
      continue;
    const int start = frag.position() - block.position();
    if (!result.isEmpty() && result.last().start + result.last().length == start &&
        result.last().format.property(Group) == f.property(Group))
      result.last().length += frag.length();
    else
      result.append({start, frag.length(), effective(block.document(), f)});
  }
  return result;
}

QList<QTextCursor> ranges(const QTextCursor &selection) {
  QList<QTextCursor> result;
  const int from = selection.selectionStart(), to = selection.selectionEnd();
  for (auto b = selection.document()->findBlock(from); b.isValid() && b.position() < to; b = b.next()) {
    for (const auto &run : runs(b)) {
      const int pos = b.position() + run.start;
      if (pos < from || pos + run.length > to)
        continue;
      QTextCursor cursor(b);
      cursor.setPosition(pos);
      cursor.setPosition(pos + run.length, QTextCursor::KeepAnchor);
      result.append(cursor);
    }
  }
  return result;
}

// Keep shaping, width, the hit rectangle and the editor on the same runs.
struct ReadingLine {
  QTextLayout layout;
  QTextLine line;
  ReadingLine(const ReadingFace &face, const QString &text, QPaintDevice *device, int offset = 0)
      : layout(text, face.font, device) {
    if (!face.runs.isEmpty()) {
      QList<QTextLayout::FormatRange> ranges;
      for (const auto &run : face.runs) {
        const int start = qMax(0, run.start - offset);
        const int end = qMin<int>(text.size(), run.start + run.length - offset);
        if (start < end)
          ranges.append({start, end - start, run.format});
      }
      layout.setFormats(ranges);
    }
    layout.beginLayout();
    line = layout.createLine();
    if (line.isValid())
      line.setNumColumns(text.size());
    layout.endLayout();
  }
};

// Match the ascent and overhanging ink of the shaped annotation, not
// the extra paragraph separator that a native text editor can measure.
DraftGeometry draftGeometry(const ReadingFace &face, const QString &text, QPaintDevice *device) {
  ReadingLine rt(face, text, device);
  if (!rt.line.isValid()) return {};
  DraftGeometry result{rt.line.ascent(), rt.line.naturalTextRect()};
  for (const auto &run : rt.line.glyphRuns()) {
    const auto glyphs = run.glyphIndexes();
    const auto positions = run.positions();
    const auto font = run.rawFont();
    for (qsizetype i = 0; i < qMin(glyphs.size(), positions.size()); ++i)
      result.ink |= font.boundingRect(glyphs[i]).translated(positions[i]);
  }
  return result;
}

// Give the base the reading's full advance. Layout-only tracking moves the
// following text, wrapping positions and hit boxes together, without writing
// spacing into the user's character formats.
bool space(const QTextBlock &block) {
  auto *layout = block.layout();
  auto ranges = layout->formats();
  const auto previous = ranges;
  ranges.removeIf([](const auto &r) { return r.format.hasProperty(Padding); });
  const auto *doc = block.document();
  auto *device = doc->documentLayout()->paintDevice();
  const auto text = block.text();
  for (const auto &run : runs(block)) {
    const auto &f = run.format;
    const auto base = text.mid(run.start, run.length);
    const auto font = f.font().resolve(doc->defaultFont());
    const QFontMetricsF metrics(font, device);
    ReadingLine rt(readingFace(f, doc), f.stringProperty(Reading), device);
    const auto extra = rt.line.horizontalAdvance() - metrics.horizontalAdvance(base);
    if (extra <= 0)
      continue;
    QTextBoundaryFinder glyphs(QTextBoundaryFinder::Grapheme, base);
    int count = 0;
    while (glyphs.toNextBoundary() >= 0)
      ++count;
    const double padding = qCeil(extra * 64 / qMax(1, count)) / 64.;
    QTextCharFormat spacing;
    spacing.setProperty(Padding, padding);
    spacing.setFontLetterSpacingType(QFont::AbsoluteSpacing);
    spacing.setFontLetterSpacing(padding + (font.letterSpacingType() == QFont::AbsoluteSpacing ?
                                            font.letterSpacing() : 0));
    // Hide only the glyph. Qt paints all three text decorations with the
    // underline pen, across the full advance at the original line position.
    if (!f.underlineColor().isValid())
      spacing.setUnderlineColor(baseInk(f));
    spacing.setForeground(Qt::transparent);
    // Layout positions include the IME's provisional characters. They
    // never receive the base's transparent ink or its extra tracking.
    const int composing = layout->preeditAreaText().size();
    const int before = composing ? qBound(0, layout->preeditAreaPosition() - run.start, run.length) : run.length;
    if (before)
      ranges.append({run.start, before, spacing});
    if (before < run.length)
      ranges.append({run.start + before + composing, run.length - before, spacing});
  }
  if (ranges == previous)
    return false;
  layout->setFormats(ranges);
  return true;
}

// Shape the same visual fragments for row allocation, hit testing and
// painting. Provisional IME units are outside the annotated base.
template <class Visit> static void readingLines(const QTextBlock &b, Visit visit) {
  const auto *doc = b.document();
  const auto *layout = b.layout();
  const auto preedit = MonoMetrics::Preedit::of(layout);
  auto *device = doc->documentLayout()->paintDevice();
  for (const auto &run : runs(b)) {
    const auto &f = run.format;
    const int start = run.start, end = start + run.length;
    const auto reading = f.stringProperty(Reading);
    const auto face = readingFace(f, doc);
    for (int at = start; at < end;) {
      const int offset = preedit.visible(at, true) - at;
      const auto line = layout->lineForTextPosition(at + offset);
      if (!line.isValid()) break;
      const int stop = preedit.at > at ? qMin(end, preedit.at) : end;
      const int last = qMin(stop, line.textStart() + line.textLength() - offset);
      if (last <= at) break;
      auto boundary = [&](int pos) {
        int i = qRound(double(pos - start) * reading.size() / (end - start));
        if (i < reading.size() && reading.at(i).isLowSurrogate()) ++i;
        return i;
      };
      const auto part = reading.mid(boundary(at), boundary(last) - boundary(at));
      ReadingLine rt(face, part, device, boundary(at));
      if (rt.line.isValid()) visit(run, rt.line, line, at + offset, last - at, part);
      at = last;
    }
  }
}

static constexpr int bounded(quint64 pixels) {
  return int(qMin(pixels, quint64((std::numeric_limits<int>::max)())));
}
struct Envelope {
  int above = 0, below = 0;
  bool object = false, centered = false;
  qreal objectBaseline = 0;
  FontGrid::Box fonts;
  // A composition or a style boundary can split one reading into
  // multiple pieces on this row. Allocate their shared offset once.
  struct GroupBox {
    int base = 0, ascent = 0, descent = 0;
  };
  QHash<quint64, GroupBox> groups;
  void include(int ascent, int descent) {
    above = qMax(above, ascent);
    below = qMax(below, descent);
  }
};

// Reserve both sides of the shared baseline. The tallest annotation
// and the deepest object can belong to different runs on this line.
void arrange(QTextDocument *doc, QTextBlock first, QTextBlock stop) {
  const auto base = doc->defaultFont();
  const auto defaults = ScriptFonts::defaults(base);
  auto *dl = doc->documentLayout();
  FontGrid metrics{dl->paintDevice()};
  QList<QPair<int, QTextBlockFormat>> changes;
  for (auto b = first; b.isValid() && b != stop; b = b.next()) {
    auto f = b.blockFormat();
    // Objects intentionally bypass the paragraph-wide text grid.
    // They still need a stable text grid on every other visual line.
    const bool annotated = f.hasProperty(Rows);
    if (!annotated && (LayoutMeta::bodyStep(b) || Markdown::verbatim(b) ||
                       !b.text().contains(QChar::ObjectReplacementCharacter) ||
                       (b.length() == 2 && (!FormulaMeta::isFormula(b.begin().fragment().charFormat()) ||
                                            Markdown::standaloneFormula(b)))))
      continue;
    const auto percent = Markdown::lineHeightOrDefault(
        LayoutMeta::bodyStep(b)                                      ? f.doubleProperty(LayoutMeta::BodyLeading)
        : f.lineHeightType() == QTextBlockFormat::ProportionalHeight ? f.lineHeight()
                                                                     : Markdown::DefaultLineHeight);
    dl->blockBoundingRect(b);
    const auto *layout = b.layout();
    const int count = layout->lineCount();
    if (!count) continue;
    const auto pending = MonoMetrics::Preedit::of(layout);
    QList<Row> grid(count);
    QList<Envelope> limits(count);
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto cf = frag.charFormat();
      const auto font = cf.isImageFormat() ? FontGrid::Box{}
                                           : metrics.measure(cf.font().resolve(base), defaults.measurement(cf));
      MonoMetrics::outsidePreedit(
          frag.position() - b.position(), frag.length(), pending.at, pending.count, [&](int from, int length) {
            const auto initial = layout->lineForTextPosition(from);
            if (!initial.isValid()) return;
            for (int i = initial.lineNumber(); i < count && layout->lineAt(i).textStart() < from + length;
                 ++i) {
              auto &bounds = limits[i];
              if (cf.isImageFormat()) {
                bounds.object = true;
                bounds.objectBaseline = qMax(bounds.objectBaseline,
                                             FormulaMeta::baselineFromTop(cf.toImageFormat(), 0));
                const auto align = cf.verticalAlignment();
                bounds.centered |= align == QTextCharFormat::AlignTop || align == QTextCharFormat::AlignBottom;
              } else {
                bounds.fonts.observe(font.minBias, font.maxBias);
                bounds.fonts.height = qMax(bounds.fonts.height, font.height);
                bounds.include(font.ascent,
                               int(TypographyKernel::lower(font.height, font.ascent, font.descent)));
                if (cf.hasProperty(Reading)) {
                  auto &baseAscent = bounds.groups[cf.property(Group).toULongLong()].base;
                  baseAscent = qMax(baseAscent, font.ascent);
                }
              }
            }
          });
    }
    if (annotated)
      readingLines(
          b, [&](const Run &run, const QTextLine &rt, const QTextLine &line, int, int, const QString &part) {
            if (part.isEmpty()) return;
            auto &group = limits[line.lineNumber()].groups[run.format.property(Group).toULongLong()];
            group.ascent = qMax(group.ascent, qCeil(rt.ascent()));
            group.descent = qMax(group.descent, qCeil(rt.descent()));
          });
    int y = 0;
    for (int i = 0; i < count; ++i) {
      auto &row = grid[i];
      auto &bounds = limits[i];
      for (auto item = bounds.groups.cbegin(); item != bounds.groups.cend(); ++item) {
        const auto &group = item.value();
        const int height = bounded(quint64(group.ascent) + group.descent);
        if (!height) continue;
        const int above = bounded(TypographyKernel::upper(group.base, height));
        bounds.include(above, 0);
        row.readingOffsets.insert(item.key(), above - group.ascent);
      }
      if (bounds.object || (!bounds.above && !bounds.below)) {
        const auto line = layout->lineAt(i);
        // An all-object row has no text ascent in Qt. Measure the
        // paragraph's text queue before its first character appears.
        const bool emptyText = !bounds.fonts.height && bounds.objectBaseline > 0;
        if (emptyText) {
          const auto style = b.charFormat();
          bounds.fonts = metrics.measure(style.font().resolve(base), defaults.measurement(style));
          bounds.include(bounds.fonts.ascent, int(TypographyKernel::lower(
              bounds.fonts.height, bounds.fonts.ascent, bounds.fonts.descent)));
        } else
          bounds.include(qCeil(line.ascent()), qCeil(line.descent()));
        // Qt splits a tall top/bottom-aligned object's height at
        // (height + textAscent - textDescent) / 2. Reserve both
        // extrema of the configured queue before a new script appears.
        if (bounds.centered && bounds.fonts.minBias <= bounds.fonts.maxBias) {
          const qreal h = qMax(bounds.fonts.height, qCeil(line.ascent() + line.descent()));
          bounds.include(qCeil((h + bounds.fonts.maxBias) / 2), qCeil((h - bounds.fonts.minBias) / 2));
        }
        if (emptyText) {
          // The actual object is drawn at line.y(). Translate the text
          // envelope back to the native baseline without changing its span.
          const auto total = bounded(TypographyKernel::extent(bounds.above, bounds.below, 1));
          const qreal shift = line.ascent() - bounds.objectBaseline;
          bounds.above = qMax(qCeil(line.ascent()), qRound(qBound(0., bounds.above + shift, qreal(total))));
          bounds.below = qMax(qCeil(line.descent()), total - bounds.above);
        }
      }
      const int natural = bounded(TypographyKernel::extent(bounds.above, bounds.below, 1));
      row.height = bounded(
          TypographyKernel::extent(bounds.above, bounds.below, Markdown::lineAdvance(natural, percent)));
      row.top = y;
      row.baseline = bounded(quint64(y) + bounds.above);
      y = bounded(quint64(y) + row.height);
    }
    f.setProperty(LayoutMeta::BodyLeading, percent);
    // Qt reserves a single fixed advance per paragraph. Preserve the exact
    // total extent, then place each line at its own baseline in that space.
    f.setLineHeight(std::ceil(qreal(y) * 64. / count) / 64., QTextBlockFormat::FixedHeight);
    f.setProperty(Rows, QVariant::fromValue(grid));
    if (f != b.blockFormat()) changes.append({b.position(), f});
  }
  if (changes.isEmpty()) return;
  QTextCursor edit(doc);
  edit.beginEditBlock();
  for (const auto &change : changes) {
    edit.setPosition(change.first);
    edit.setBlockFormat(change.second);
  }
  edit.endEditBlock();
}

struct Piece {
  QTextLine line;
  int start, length;
  QString text;
  QPointF baseline;
  QRectF bounds;
};

// Painting and mouse hit testing use exactly the same per-line glyph advances.
template <class Visit> static void visitReadings(const QTextBlock &b, const QPointF &origin, Visit visit) {
  const auto *doc = b.document();
  const auto grid = rows(b.blockFormat());
  auto *device = doc->documentLayout()->paintDevice();
  readingLines(b, [&](const Run &run, const QTextLine &rt, const QTextLine &line, int at, int length,
                      const QString &part) {
    const auto &f = run.format;
    const auto a = line.cursorToX(at), z = line.cursorToX(at + length);
    const auto width = rt.horizontalAdvance();
    const int row = line.lineNumber();
    const auto rise = row < grid.size() ? grid[row].readingOffsets.value(f.property(Group).toULongLong())
                                        : QFontMetricsF(f.font().resolve(doc->defaultFont()), device).ascent() +
                                              1 + rt.descent();
    const auto baseline = origin + QPointF((a + z - width) / 2, line.y() + line.ascent() - rise);
    const QRectF bounds(baseline - QPointF(0, rt.ascent()), QSizeF(width, rt.height()));
    visit(run, rt, Piece{line, at, length, part, baseline, bounds});
  });
}

QRectF bounds(const QTextCursor &range, QPointF near) {
  if (!range.hasSelection())
    return {};
  const auto block = range.block();
  const auto origin = range.document()->documentLayout()->blockBoundingRect(block).topLeft();
  QRectF result;
  visitReadings(block, origin, [&](const Run &run, const QTextLine &, const Piece &part) {
    if (block.position() + run.start == range.selectionStart() &&
        (result.isEmpty() || part.bounds.contains(near)))
      result = part.bounds;
  });
  return result;
}

QTextCursor hitTest(QTextDocument *doc, const QPointF &point) {
  auto *dl = doc->documentLayout();
  const auto b = doc->findBlock(dl->hitTest(point, Qt::FuzzyHit));
  if (!b.isValid() || !b.blockFormat().hasProperty(Rows))
    return {};
  QTextCursor result;
  visitReadings(b, dl->blockBoundingRect(b).topLeft(), [&](const Run &run, const QTextLine &, const Piece &part) {
    if (!part.text.isEmpty() && part.bounds.contains(point)) {
      result = QTextCursor(b);
      result.setPosition(b.position() + run.start);
      result.setPosition(result.position() + run.length, QTextCursor::KeepAnchor);
    }
  });
  return result;
}

void draw(QPainter &painter, QTextDocument *doc, const QRectF &clip, int first, int stop) {
  auto *dl = doc->documentLayout();
  // Only screen text shares a physical canvas with an in-place editor.
  const bool screen = painter.device() && painter.device()->devType() == QInternal::Widget;
  const auto editing = doc->property(draftKey).value<QTextCharFormat>().property(Group);
  painter.save();
  const bool linear = doc->rootFrame()->childFrames().isEmpty();
  const auto start = first >= 0 ? doc->findBlockByNumber(first)
      : doc->findBlock(linear ? qMax(0, dl->hitTest(clip.topLeft(), Qt::FuzzyHit)) : 0);
  for (auto b = start; b.isValid() && (stop < 0 || b.blockNumber() < stop); b = b.next()) {
    const auto rect = dl->blockBoundingRect(b);
    if (linear && rect.top() > clip.bottom())
      break;
    if (!rect.intersects(clip) || !b.blockFormat().hasProperty(Rows))
      continue;
    const auto ranges = b.layout()->formats();
    visitReadings(b, rect.topLeft(), [&](const Run &run, const QTextLine &rt, const Piece &part) {
      const auto &f = run.format;
      painter.setPen(baseInk(f));
      for (const auto &range : ranges) {
        const int from = qMax(range.start, part.start);
        const int end = qMin(range.start + range.length, part.start + part.length);
        if (from >= end || !range.format.hasProperty(Padding))
          continue;
        const auto pad = range.format.doubleProperty(Padding);
        for (auto glyphs : part.line.glyphRuns(from, end - from)) {
          // drawGlyphRun anchors decorations at the painter origin, not at
          // the positioned glyphs. Only the glyph ink needs centering.
          glyphs.setFlags(glyphs.flags() & ~(QGlyphRun::Underline | QGlyphRun::Overline | QGlyphRun::StrikeOut));
          painter.drawGlyphRun(rect.topLeft() + QPointF(pad / 2, 0), glyphs);
        }
      }
      if (f.property(Group) != editing) {
        const auto fill = background(f);
        if (fill.alpha())
          painter.fillRect(part.bounds, fill);
        painter.setPen(ink(f));
        const auto top = part.bounds.topLeft();
        rt.draw(&painter, screen ? paintTop(painter.deviceTransform(), top, rt.ascent()) : top);
      }
    });
  }
  painter.restore();
}
} // namespace Ruby
