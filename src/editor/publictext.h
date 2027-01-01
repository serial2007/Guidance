#pragma once
#include "document/formulasource.h"
#include "document/markdownblocks.h"
#include "document/publickernel.h"

namespace ClipboardOutput {
// External transfer starts from logical Qt units, never from a storage
// spelling. HTML escaping is the final HTML serializer's job. Private
// records, history and object identifiers stay on the native channel.
class PublicText final {
  static QString literal(QStringView text) {
    QString result;
    for (const auto c:text) {
      if (PublicKernel::escape(c.unicode())) result+=u'\\';
      result+=c;
    }
    return result;
  }
  static QString code(QStringView source) {
    if (source.isEmpty()) return {};
    qsizetype ticks=0, width=1;
    bool spaces=true;
    for (const auto c:source) {
      ticks=c==u'`' ? ticks+1 : 0;
      width=qMax(width,ticks+1);
      spaces &= c==u' ';
    }
    const bool pad=PublicKernel::pad(source.front()==u'`',source.back()==u'`',
                                   source.front()==u' ' && source.back()==u' ',spaces);
    const QString marker(width,u'`');
    const auto content=source.toString();
    return pad ? marker+u' '+content+u' '+marker : marker+content+marker;
  }
  static QString link(const QString &label,QString href,QString title) {
    href.replace(u'<',"%3C").replace(u'>',"%3E").replace(u'\n',"%0A").replace(u'\r',"%0D");
    if (href.isEmpty() || href.contains(u' ') || href.contains(u'(') || href.contains(u')'))
      href=u'<'+href+u'>';
    title.replace(u'\\',"\\\\").replace(u'"',"\\\"");
    if (!title.isEmpty()) href+=" \""+title+u'"';
    return u'['+label+"]("+href+u')';
  }
  static QString span(const QTextCharFormat &face,QString text,bool heading) {
    const auto kind=PublicKernel::classify(face.isImageFormat(),FormulaMeta::isFormula(face),face.fontFixedPitch());
    switch (kind) {
    case PublicKernel::Kind::TeX:
      return formula(face).repeated(text.size());
    case PublicKernel::Kind::Picture:
      return (u'!'+link(literal(face.stringProperty(QTextFormat::ImageAltText)),
                        face.toImageFormat().name(),face.stringProperty(QTextFormat::ImageTitle))).repeated(text.size());
    case PublicKernel::Kind::Code:
      text=code(text);
      break;
    case PublicKernel::Kind::Text:
      text=literal(text);
      break;
    }
    return Markdown::wrapEmphasis(text,!heading && face.fontWeight()>=QFont::Bold,
                                  face.fontItalic(),face.fontStrikeOut());
  }
  static QString contents(const QTextBlock &b) {
    if (Markdown::verbatim(b)) return b.text();
    const auto level=b.blockFormat().headingLevel();
    QString result;
    for (auto it=b.begin();!it.atEnd();) {
      auto f=it.fragment().charFormat();
      const auto href=f.anchorHref(), title=f.toolTip();
      const bool active=Markdown::linked(f);
      QString label;
      // Qt may split one Markdown style at a font fallback or color
      // change. Never emit two touching backtick runs for that split.
      do {
        QString text=it.fragment().text();
        ++it;
        while (!it.atEnd() && !f.isImageFormat()) {
          const auto next=it.fragment();
          const auto other=next.charFormat();
          if (other.isImageFormat() || Markdown::linked(other)!=active ||
              (active && (other.anchorHref()!=href || other.toolTip()!=title)) ||
              f.fontFixedPitch()!=other.fontFixedPitch() ||
              f.fontItalic()!=other.fontItalic() || f.fontStrikeOut()!=other.fontStrikeOut() ||
              (!level && (f.fontWeight()>=QFont::Bold)!=(other.fontWeight()>=QFont::Bold))) break;
          text+=next.text();
          ++it;
        }
        label+=span(f,std::move(text),level>0);
        if (it.atEnd() || !active) break;
        f=it.fragment().charFormat();
      } while (Markdown::linked(f) && f.anchorHref()==href && f.toolTip()==title);
      result+=active ? link(label,href,title) : label;
    }
    if (level>0) result.prepend(QString(level,'#')+u' ');
    if (b.textList()) result.prepend(Markdown::BlockWriter::listPrefix(b));
    if (Markdown::horizontalRule(b)) result.prepend(result.isEmpty() ? "---" : "---\n\n");
    return result;
  }
  static QString grid(QTextTable *table) {
    QList<QStringList> rows;
    bool portable=true;
    for (int r=0;r<table->rows();++r) {
      QStringList row;
      for (int col=0;col<table->columns();++col) {
        const auto cell=table->cellAt(r,col);
        QStringList fields;
        if (cell.row()==r && cell.column()==col) {
          const auto last=cell.lastCursorPosition().block();
          for (auto b=cell.firstCursorPosition().block();b.isValid();b=b.next()) {
            fields.append(Markdown::code(b) ? code(b.text()) : contents(b));
            if (b==last) break;
          }
        }
        const auto field=fields.join(u'\n');
        portable &= !field.contains(u'|') && !field.contains(u'\n') && !field.contains(QChar::LineSeparator);
        row.append(field);
      }
      rows.append(row);
    }
    // A pipe inside TeX or code cannot be backslash-escaped without
    // changing its value. Use tab-separated fields for this public copy.
    if (portable) return SourceFormat::formatTable(rows,Markdown::columnAlignment(table),{},{});
    QStringList lines;
    for (const auto &row:std::as_const(rows)) lines.append(row.join(u'\t'));
    return lines.join(u'\n');
  }
  static QString blockCode(QTextBlock &block) {
    const auto first=block;
    const auto lang=block.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage).section(u'\n',0,0);
    const bool tilde=lang.contains(u'`');
    qint64 width=3;
    QStringList lines;
    for (;;) {
      const auto line=block.text();
      width=RawCode::FenceBoundary::read(line).enclosingWidth(tilde,width);
      lines.append(line);
      if (!Markdown::sameCodeBlock(first,block.next())) break;
      block=block.next();
    }
    const QString fence(width,tilde ? '~' : '`');
    return fence+lang+u'\n'+lines.join(u'\n')+u'\n'+fence;
  }
public:
  static QString formula(const QTextCharFormat &f) {
    const auto src=f.stringProperty(FormulaMeta::Source);
    const bool display=f.boolProperty(FormulaMeta::Display);
    const QString edge(display ? 2 : 1,u'$');
    const auto dollars=edge+src+edge;
    const auto slashes=display ? QStringLiteral("\\[")+src+QStringLiteral("\\]")
                               : QStringLiteral("\\(")+src+QStringLiteral("\\)");
    const auto choice=PublicKernel::formula(display,src.startsWith(u'$'),
         Formula::MathScope::close(dollars,int(edge.size()),true,display)==edge.size()+src.size(),
         Formula::MathScope::close(slashes,2,false,display)==2+src.size());
    if (choice==PublicKernel::Wrap::Dollars) return dollars;
    if (choice==PublicKernel::Wrap::Slashes) return slashes;
    return src;
  }
  static QString write(const QTextDocument &fragment) {
    QStringList blocks;
    for (auto b=fragment.begin();b.isValid();b=b.next()) {
      if (auto *table=QTextCursor(b).currentTable()) {
        blocks.append(grid(table));
        b=table->lastCursorPosition().block();
      } else if (Markdown::code(b)) {
        blocks.append(blockCode(b));
      } else {
        auto text=contents(b);
        const auto depth=b.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
        if (depth>0) text.prepend(QStringLiteral("> ").repeated(depth));
        blocks.append(text);
      }
    }
    return blocks.join(u'\n').replace(QChar::LineSeparator,u'\n');
  }
};
} // namespace ClipboardOutput
