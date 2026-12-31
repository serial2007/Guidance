#include "document/markdown.h"
#include "document/formulasource.h"
#include "document/markupkernel.h"
#include "document/markdownblocks.h"
#include "document/markdowntable.h"

namespace Markdown {
QString formulaText(const QTextCharFormat &format, const QTextBlock &block, bool inCell) {
  const auto source=format.stringProperty(FormulaMeta::Source);
  const bool display=format.boolProperty(FormulaMeta::Display);
  const bool separate=display && !inCell && !QTextCursor(block).currentTable() && standaloneFormula(block);
  const auto payload=separate ? u'\n'+source+u'\n' : source;
  // A payload imported between slash delimiters may contain literal
  // dollars. Choose a spelling whose FIRST closer is the authored end.
  const auto fence=display ? QStringLiteral("$$") : QStringLiteral("$");
  const auto dollars=fence+payload+fence;
  if ((display || !payload.startsWith(u'$')) &&
      Formula::MathScope::close(dollars,int(fence.size()),true,display)==fence.size()+payload.size())
    return dollars;
  const auto alternate=display ? QStringLiteral("\\[")+payload+QStringLiteral("\\]")
                               : QStringLiteral("\\(")+payload+QStringLiteral("\\)");
  if (Formula::MathScope::close(alternate,2,false,display)==2+payload.size()) return alternate;
  // Padding is trimmed by the reader. A trailing backslash may quote
  // that space without quoting a unit of the closer.
  const auto padded=fence+u' '+payload+u' '+fence;
  if (Formula::MathScope::close(padded,int(fence.size()),true,display)==fence.size()+payload.size()+2)
    return padded;
  const auto spaced=display ? QStringLiteral("\\[ ")+payload+QStringLiteral(" \\]")
                            : QStringLiteral("\\( ")+payload+QStringLiteral(" \\)");
  if (Formula::MathScope::close(spaced,2,false,display)==4+payload.size()) return spaced;
  return dollars;
}

namespace {
// Only logical markup creates boundaries. In particular, changing the
// display font within a word cannot restart a paragraph or a link.
QString linkTarget(QString path, QString title, bool cell) {
  // MD4C decodes both attributes. Quote authored syntax before
  // appending the optional title or introducing table references.
  path.replace('&', "&amp;").replace('\\', "&#92;");
  title.replace('&', "&amp;");
  path.replace(' ', "%20").replace('(', "%28").replace(')', "%29");
  if (!title.isEmpty())
    path += " \"" + title.replace('\\', "\\\\").replace('"', "\\\"") + "\"";
  // Table fields are separated before link attributes are decoded.
  // Both the destination and the optional title must remain one field.
  if (cell) path.replace('|', "&#124;");
  return path;
}

QString imageMarkup(const QTextCharFormat &f, bool pure, bool cell) {
  const auto img = f.toImageFormat();
  QString alt = img.stringProperty(QTextFormat::ImageAltText);
  alt.replace(']', "&#93;").replace('|', "&#124;");
  const int dimensions = f.intProperty(ImageMeta::ExplicitSize);
  if (!pure || dimensions) {
    const double width = f.hasProperty(ImageMeta::WantedWidth)
        ? f.doubleProperty(ImageMeta::WantedWidth) : ZoomMeta::baseImageWidth(f);
    const double height = f.hasProperty(ImageMeta::WantedHeight)
        ? f.doubleProperty(ImageMeta::WantedHeight) : ZoomMeta::baseImageHeight(f);
    if (width > 0) {
      alt += cell ? ";size=" : "|";
      alt += QString::number(qRound(width));
      if (height > 0 && dimensions != 1)
        alt += "x" + QString::number(qRound(height));
    }
  }
  auto title = img.stringProperty(QTextFormat::ImageTitle);
  const auto original = img.stringProperty(ImageMeta::Original);
  if (!pure && !original.isEmpty() && img.doubleProperty(ImageMeta::Rotation))
    title = "guidance:rotate=" + QString::number(img.doubleProperty(ImageMeta::Rotation)) +
            ";original=" + QString::fromLatin1(QUrl::toPercentEncoding(original, "/"));
  return "![" + alt + "](" + linkTarget(img.name(), title, cell) + ")";
}

// Table parsing already respects matching backticks. Backslashes within
// a code span are literal, so escaping a pipe would add user-visible text.
QString codeSpan(QString text) {
  QString fence = "`";
  while (text.contains(fence)) fence += '`';
  if (text.startsWith('`') || text.endsWith('`') ||
      (text.startsWith(' ') && text.endsWith(' ') && text.count(' ') != text.size()))
    text = ' ' + text + ' ';
  return fence + text + fence;
}

QString literal(QStringView text, bool cell, bool escaped, bool start, bool label) {
  if (label) return LinkText::encode(text);
  QString out;
  out.reserve(text.size());
  static const QRegularExpression prefix(R"(^ {0,3}(?:[#]{1,6}(?=\s|$)|>|[+-](?=\s|$)|[0-9]{1,9}[.)](?=\s)|-(?=--+\s*$)))");
  int marker = -1;
  if (start) {
    const auto match = prefix.matchView(text);
    if (match.hasMatch()) {
      marker = match.capturedEnd()-1;
      while (marker > 0 && text[marker] == '#' && text[marker-1] == '#') --marker;
    }
  }
  const bool linkSyntax = text.contains(u"](");
  for (int i = 0; i < text.size(); ++i) {
    const QChar ch = text[i];
    if (ch == QChar::LineSeparator) {
      out += "<br/>";
      continue;
    }
    if (cell && ch != ' ' && ch.isSpace()) {
      out += "&#" + QString::number(ch.unicode()) + ";";
      continue;
    }
    if (ch == '&' && text.sliced(i, qMin<qsizetype>(text.size()-i, 34)).contains(';')) {
      static const QRegularExpression entity(R"(^&(?:#[xX][0-9a-fA-F]+|#[0-9]+|[a-zA-Z][a-zA-Z0-9]*);)");
      if (entity.matchView(text.sliced(i)).hasMatch()) {
        out += "&amp;";
        continue;
      }
    }
    if (ch == '<' && i+1 < text.size() && ((text[i+1].unicode()<128 && text[i+1].isLetter()) ||
                                          text[i+1] == '/' || text[i+1] == '!')) {
      out += "&lt;";
      continue;
    }
    // The same glyph can be either authored text or the beginning of
    // an incomplete link. Protect it at the field boundary even if a
    // paragraph marker or style run separated it from the other end.
    if ((cell || linkSyntax) && ch=='[') {
      out += "&#91;";
      continue;
    }
    if ((escaped || linkSyntax) && ch == ']') {
      out += "&#93;";
      continue;
    }
    const bool inside = i > 0 && i+1 < text.size() && text[i-1].isLetterOrNumber() && text[i+1].isLetterOrNumber();
    // Formula objects have already gone through formulaText. A dollar
    // reaching the literal writer must never open a formula on replay.
    const bool protect = i == marker || ch == '*' || ch == '`' || ch == '$' || (cell && ch == '|') ||
        (escaped && QStringView(u"[_~-+#.>)").contains(ch)) ||
        (ch == '_' && !inside) ||
        (ch == '~' && !(inside && text[i-1].isDigit() && text[i+1].isDigit()));
    if (ch == '\\' || (protect && MarkupKernel::punctuation(ch.unicode())))
      out += '\\';
    out += ch;
  }
  return out;
}

class InlineWriter {
  const bool pure, cell, heading, independent;
  QString result;
  QString href, title, label;
  QStringList css;
  QString styled;
  QList<EmphasisRun> runs;

  QString &output() { return href.isEmpty() ? result : label; }
  static void appendRun(QString &dest, const QString &text) {
    if (!dest.isEmpty() && !text.isEmpty()) {
      // A delimiter touching punctuation on the inside and a word
      // on the outside cannot flank its payload in CommonMark.
      const auto word = [](QChar c) { return c.isLetterOrNumber() && c.script()!=QChar::Script_Han; };
      const auto punct = [](QChar c) { return MarkupKernel::punctuation(c.unicode()); };
      auto i = dest.size(), j = qsizetype(0);
      while (i && dest[i-1]==u'*') --i;
      while (j<text.size() && text[j]==u'*') ++j;
      auto escape = i;
      while (escape && dest[escape-1]==u'\\') --escape;
      const bool escapedStar = i+1==dest.size() && (i-escape)%2;
      const bool escapedPrevious = dest.size()>=2 && dest[dest.size()-2]==u'\\';
      if ((dest.back()==text.front() && QStringView(u"*`~").contains(text.front())) ||
          (i && i<dest.size() && !escapedStar && punct(dest[i-1]) && word(text.front())) ||
          (j && j<text.size() && punct(text[j]) && (word(dest.back()) || escapedPrevious)))
        dest+="<!---->";
    }
    dest+=text;
  }
  void flush() {
    if (!styled.isEmpty()) {
      output() += styleSpan(css, styled);
      styled.clear();
      css.clear();
    }
    if (runs.isEmpty()) return;
    if (runs.size() == 1 && !runs.first().style)
      appendRun(output(),literal(runs.first().text, cell, false, output().isEmpty(), !href.isEmpty()));
    else {
      for (auto &run : runs) {
        if (run.quoted) continue;
        run.text=literal(run.text, cell, false, false, !href.isEmpty());
        run.quoted=true;
      }
      appendRun(output(),nestedEmphasis(runs, 0, runs.size()));
    }
    runs.clear();
  }
  void link(const QString &next = {}, const QString &tooltip = {}) {
    if (href == next && title == tooltip) return;
    // Decide at the link boundary, never at a font or emphasis boundary.
    if (!href.isEmpty() && label.isEmpty() && styled.isEmpty() && runs.size()==1 &&
        !runs.first().style && !runs.first().quoted && LinkText::plain(runs.first().text, independent)) {
      label = std::move(runs.first().text);
      runs.clear();
    } else {
      flush();
    }
    if (!href.isEmpty()) {
      int depth = 0;
      for (auto c : std::as_const(label)) {
        if (c == '[') ++depth;
        else if (c == ']' && --depth < 0) break;
      }
      if (depth) label.replace('[', "\\[").replace(']', "\\]");
      result += "[" + label + "](" + linkTarget(href, title, cell) + ")";
      label.clear();
    }
    href = next;
    title = tooltip;
  }
  void markup(const QString &text, const QStringList &style = {}) {
    if (!runs.isEmpty() || css != style) flush();
    if (style.isEmpty()) appendRun(output(),text);
    else {
      css = style;
      appendRun(styled,text);
    }
  }
  int emphasis(const QTextCharFormat &f) const {
    return (!heading && f.fontWeight() >= QFont::Bold ? EmphasisRun::Bold : 0) |
                      (f.fontItalic() ? EmphasisRun::Italic : 0) |
                      (f.fontStrikeOut() ? EmphasisRun::Strike : 0);
  }
  // A star against a backtick cannot open after a word, or close
  // before one. In that case write an HTML emphasis boundary. Otherwise
  // adjacent prose and code can share a Markdown delimiter pair.
  bool joinCode(const QTextFragment &frag, const QString &text, const QStringList &style,
                int marks, const QTextBlock &b, const QTextBlock::iterator &next) {
    if (!marks) return false;
    const auto before = frag.position()-1, after = int(frag.position()+text.size());
    const bool left = !runs.isEmpty() && runs.last().style == marks;
    const bool right = !next.atEnd() && emphasis(next.fragment().charFormat()) == marks &&
                       Markdown::supportsScriptFont(next.fragment().charFormat());
    const auto word = [&](int p) {
      if (p < b.position() || p >= b.position()+b.length()-1) return false;
      const auto c = b.document()->characterAt(p);
      return !c.isSpace() && !c.isPunct();
    };
    if ((!word(before) || left) && (!word(after) || right)) {
      if (!style.isEmpty() || (!left && !right)) return false;
      if (!styled.isEmpty() || (!runs.isEmpty() && !runs.last().style)) flush();
      runs.append({marks,codeSpan(text),true});
      return true;
    }
    auto marked = codeSpan(text);
    if (marks & EmphasisRun::Bold) marked = "<strong>" + marked + "</strong>";
    if (marks & EmphasisRun::Italic) marked = "<em>" + marked + "</em>";
    if (marks & EmphasisRun::Strike) marked = "<del>" + marked + "</del>";
    markup(marked,style);
    return true;
  }
  void prose(const QString &text, const QTextCharFormat &f) {
    const int style = emphasis(f);
    if (!styled.isEmpty() || (!runs.isEmpty() && bool(style) != bool(runs.last().style))) flush();
    if (runs.isEmpty() || runs.last().style != style || runs.last().quoted) runs.append(EmphasisRun{style, {}});
    runs.last().text += text;
  }

public:
  InlineWriter(const QTextBlock &b, bool plain, bool inCell, bool standalone=false)
      : pure(plain), cell(inCell), heading(b.blockFormat().headingLevel() > 0),
        independent(standalone && !inCell) {}

  QString render(const QTextBlock &b, QChar column = {}) {
    if (verbatim(b)) return b.text();
    const auto paragraph = pure ? QString{} : paragraphStyle(b,column);
    for (const auto &id : b.blockFormat().property(BlockMeta::Anchors).toStringList())
      result += "<a id=\"" + id.toHtmlEscaped() + "\"></a>";
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto f = frag.charFormat();
      QStringList style;
      if (f.hasProperty(Ruby::Reading)) {
        const auto ruby = Ruby::markup(it, heading, pure, &style);
        link(f.anchorHref(), f.toolTip());
        markup(ruby, style);
      } else if (f.isImageFormat()) {
        link(f.anchorHref(), f.toolTip());
        if (FormulaMeta::isFormula(f)) {
          if (!pure) style = inlineCss(f);
          markup(formulaText(f, b, cell).repeated(frag.length()), style);
        } else {
          markup(imageMarkup(f, pure, cell).repeated(frag.length()));
        }
      } else if (f.fontFixedPitch()) {
        link(f.anchorHref(), f.toolTip());
        if (!pure) style = inlineCss(f);
        const auto marks=emphasis(f);
        auto text = frag.text();
        auto next = it;
        while (!(++next).atEnd()) {
          const auto part = next.fragment();
          const auto other = part.charFormat();
          if (!other.fontFixedPitch() || other.isImageFormat() || other.hasProperty(Ruby::Reading) ||
              emphasis(other)!=marks || other.anchorHref() != f.anchorHref() || other.toolTip() != f.toolTip() ||
              (!pure && inlineCss(other) != style)) break;
          text += part.text();
          it = next;
        }
        // Code quotes its payload, not its enclosing emphasis. Coalesce
        // only equal runs so a style transition survives re-import.
        if (!joinCode(frag,text,style,marks,b,next))
          markup(wrapEmphasis(codeSpan(text),marks & EmphasisRun::Bold,
                            marks & EmphasisRun::Italic,marks & EmphasisRun::Strike),style);
      } else if (f.boolProperty(InlineMeta::Escaped) && !special(f)) {
        link();
        markup(literal(frag.text(), cell, true, result.isEmpty(), false));
      } else {
        const auto content = pure ? QString() : spanContent(frag, heading, {}, false, style);
        if (!content.isEmpty()) {
          link();
          markup(QString(content).replace(QChar::LineSeparator, QStringLiteral("<br/>")), style);
        } else {
          link(f.anchorHref(), f.toolTip());
          prose(frag.text(), f);
        }
      }
    }
    link();
    flush();
    // Spaces bordering a structural prefix can be consumed as marker
    // padding, just as final spaces can become a hard break. Encode the
    // content edge before the block writer adds its own separators.
    if (!cell) {
      if (result.startsWith(u' ') && (!bodyLine(b) || b.blockFormat().indent()))
        result.replace(0, 1, "&#32;");
      if (result.endsWith(u' ')) result.replace(result.size()-1, 1, "&#32;");
    }
    return paragraph.startsWith("<p ") ? paragraph + result + "</p>" : paragraph + result;
  }
};
} // namespace

QString quoteCode(const QString &literal) { return codeSpan(literal); }

static QString writeSequence(QTextBlock first, QTextBlock last, bool pure, bool inCell, bool afterTable,
                             bool complete=true, bool attachStyles=true, bool standalone=false) {
  BlockWriter writer;
  if (afterTable) writer.appendTable({});
  QList<QTextTable *> grids;
  for (auto b = first; b.isValid() && b.position() <= last.position(); b = b.next()) {
    if (auto *table = QTextCursor(b).currentTable()) {
      grids.append(table);
      writer.appendTable(writeTable(table, [&](const QTextBlock &block, QChar column) {
        return InlineWriter(block, pure, true).render(block, column);
      }));
      b = table->lastCursorPosition().block();
    } else {
      writer.append(b, InlineWriter(b, pure, inCell, standalone).render(b));
    }
  }
  writer.finish(complete);
  if (attachStyles && !pure && !grids.isEmpty()) TableCss::insert(writer.result, grids);
  return writer.result;
}
QString write(QTextDocument *doc, bool pure, bool inCell) {
  if (doc->isEmpty() && bodyLine(doc->begin())) return {};
  // Detached owners cannot rule out a shortcut reference in the rest
  // of the file. Only a standalone export has the whole definition scope.
  const bool independent = !inCell && doc->find(QStringLiteral("]:")).isNull();
  return writeSequence(doc->begin(),doc->lastBlock(),pure,inCell,false,true,true,independent);
}
QString writeOwner(QTextBlock first, QTextBlock last, bool pure) {
  return writeSequence(first,last,pure,false,false,false,false);
}
QString writeInsertedFrames(QTextBlock first, QTextBlock last, bool pure) {
  return writeSequence(first,last,pure,false,false,false,true);
}
QString writeBlocks(QTextBlock first, QTextBlock last, bool pure, bool inCell) {
  return writeSequence(first,last,pure,inCell,false);
}
QString writeAfterTable(QTextBlock first, QTextBlock last, bool pure) {
  return writeSequence(first,last,pure,false,true);
}
} // namespace Markdown
