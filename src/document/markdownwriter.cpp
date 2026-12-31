#include "document/markdown.h"
#include "document/formulasource.h"
#include "document/markupkernel.h"
#include "document/literalkernel.h"
#include "document/markdownblocks.h"
#include "document/markdowntable.h"

namespace Markdown {
QString formulaText(const QTextCharFormat &format, const QTextBlock &block, bool inCell) {
  const auto source=format.stringProperty(FormulaMeta::Source);
  const bool display=format.boolProperty(FormulaMeta::Display);
  const bool separate=display && !linked(format) && !inCell && !QTextCursor(block).currentTable() && standaloneFormula(block);
  const auto payload=separate ? u'\n'+source+u'\n' : source;
  // A payload imported between slash delimiters may contain literal
  // dollars. Choose a spelling whose FIRST closer is the authored end.
  const auto fence=display ? QStringLiteral("$$") : QStringLiteral("$");
  if (Formula::Payload::needsProtection(source,inCell || QTextCursor(block).currentTable(),linked(format)))
    return fence+Formula::Payload::protect(source)+fence;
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
  // No native spelling owns the entire payload. Escape its data
  // exactly once before adding the outer pair.
  return fence+Formula::Payload::protect(source)+fence;
}

namespace {
// Only logical markup creates boundaries. In particular, changing the
// display font within a word cannot restart a paragraph or a link.
QString linkTarget(QStringView path, QStringView title, bool metadata=false) {
  // Empty destinations with titles require an explicit empty path. A
  // percent escape belongs to the URL itself, never to this syntax layer.
  QString target = path.isEmpty() ? QStringLiteral("<>") : LinkText::attribute(path,false,false);
  if (!title.isEmpty())
    target += " \"" + LinkText::attribute(title,true,metadata) + "\"";
  return target;
}

QString imageMarkup(const QTextCharFormat &f, bool pure, bool cell) {
  const auto img = f.toImageFormat();
  QString alt = LinkText::encode(img.stringProperty(QTextFormat::ImageAltText));
  const auto placement=ImageMeta::Placement::read(f,!pure);
  if (placement.width) {
    alt += cell ? ";size=" : "|";
    alt += LinkText::digits(placement.width);
    if (placement.height)
      alt += "x" + LinkText::digits(placement.height);
  }
  auto title = img.stringProperty(QTextFormat::ImageTitle);
  const auto original = img.stringProperty(ImageMeta::Original);
  const bool rotated=!pure && !original.isEmpty() && img.doubleProperty(ImageMeta::Rotation);
  if (rotated) {
    auto record="guidance:rotate=" + QString::number(img.doubleProperty(ImageMeta::Rotation));
    if (!title.isEmpty()) record+=";title="+QString::fromLatin1(QUrl::toPercentEncoding(title));
    title=record+";original="+QString::fromLatin1(QUrl::toPercentEncoding(original,"/"));
  }
  return "![" + alt + "](" + linkTarget(img.name(), title, rotated) + ")";
}

// The first literal run can be an empty numbered item or a Setext
// underline shorter than a thematic break. Inspect only the marker.
int literalBlockMarker(QStringView text) {
  int at=0;
  while (at<3 && at<text.size() && text[at]==u' ') ++at;
  if (at==text.size()) return -1;
  const auto head=text[at];
  if (head==u'>') return at;
  int stop=at;
  if (head==u'#') {
    while (stop<text.size() && stop-at<6 && text[stop]==head) ++stop;
    return stop==text.size() || text[stop].isSpace() ? at : -1;
  }
  if ((head==u'+' || head==u'-') && (at+1==text.size() || text[at+1].isSpace())) return at;
  if (head==u'-' || head==u'=') {
    const auto row=text.sliced(at).trimmed();
    return LiteralKernel::underline(head.unicode(),row.count(head)==row.size()) ? at : -1;
  }
  while (stop<text.size() && stop-at<9 && text[stop]>=u'0' && text[stop]<=u'9') ++stop;
  if (stop==text.size()) return -1;
  const bool missing=stop+1==text.size();
  return LiteralKernel::ordinal(stop-at,text[stop].unicode(),missing,
                                missing ? 0 : text[stop+1].unicode()) ? stop : -1;
}

QString literal(QStringView text, bool cell, bool escaped, bool start, bool label) {
  if (label) return LinkText::encode(text);
  QString out;
  out.reserve(text.size());
  const int marker = start ? literalBlockMarker(text) : -1;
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
  bool inLink=false;
  QString href, title, label;
  QStringList css;
  QString styled;
  QList<EmphasisRun> runs;

  QString &output() { return inLink ? label : result; }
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
      if ((dest.back()==text.front() && QStringView(u"*~").contains(text.front())) ||
          InlineCode::joins(dest,text) ||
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
      appendRun(output(),literal(runs.first().text, cell, false, output().isEmpty(), inLink));
    else {
      for (auto &run : runs) {
        if (run.quoted) continue;
        run.text=literal(run.text, cell, false, false, inLink);
        run.quoted=true;
      }
      appendRun(output(),nestedEmphasis(runs, 0, runs.size()));
    }
    runs.clear();
  }
  void link(const QTextCharFormat &face = {}) {
    const bool active=linked(face);
    const auto next=face.anchorHref();
    const auto tooltip=face.toolTip();
    if (inLink==active && (!active || (href==next && title==tooltip))) return;
    // Decide at the link boundary, never at a font or emphasis boundary.
    if (inLink && label.isEmpty() && styled.isEmpty() && runs.size()==1 &&
        !runs.first().style && !runs.first().quoted && LinkText::plain(runs.first().text, independent)) {
      label = std::move(runs.first().text);
      runs.clear();
    } else {
      flush();
    }
    if (inLink) {
      // The label contains independently encoded objects, including
      // images. Never rewrite a bracket owned by an inner encoder.
      // A literal exclamation mark cannot claim the next link as an image.
      if (result.endsWith(u'!')) result+="<!---->";
      result += "[" + label + "](" + linkTarget(href, title) + ")";
      label.clear();
    }
    inLink = active;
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
      runs.append({marks,InlineCode::write(text,cell,inLink),true});
      return true;
    }
    auto marked = InlineCode::write(text,cell,inLink);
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
        // Ruby may cover several independently linked base fragments.
        // Those anchors are emitted within the annotation itself.
        link();
        markup(ruby, style);
      } else if (f.isImageFormat()) {
        link(f);
        if (FormulaMeta::isFormula(f)) {
          if (!pure) style = inlineCss(f);
          markup(formulaText(f, b, cell).repeated(frag.length()), style);
        } else {
          markup(imageMarkup(f, pure, cell).repeated(frag.length()));
        }
      } else if (f.fontFixedPitch()) {
        link(f);
        if (!pure) style = inlineCss(f);
        const auto marks=emphasis(f);
        auto text = frag.text();
        auto next = it;
        while (!(++next).atEnd()) {
          const auto part = next.fragment();
          const auto other = part.charFormat();
          if (!other.fontFixedPitch() || other.isImageFormat() || other.hasProperty(Ruby::Reading) ||
              emphasis(other)!=marks || linked(other)!=inLink ||
              other.anchorHref() != f.anchorHref() || other.toolTip() != f.toolTip() ||
              (!pure && inlineCss(other) != style)) break;
          text += part.text();
          it = next;
        }
        // Code quotes its payload, not its enclosing emphasis. Coalesce
        // only equal runs so a style transition survives re-import.
        if (!joinCode(frag,text,style,marks,b,next))
          markup(wrapEmphasis(InlineCode::write(text,cell,inLink),marks & EmphasisRun::Bold,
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
          link(f);
          prose(frag.text(), f);
        }
      }
    }
    link();
    flush();
    // At the container edge only the block writer owns structural
    // punctuation. Check the assembled text across font boundaries.
    if (result.size()>=3 && result.startsWith(u'[')) {
      const bool plainItem=b.textList() && b.blockFormat().marker()==QTextBlockFormat::MarkerType::NoMarker;
      if (LiteralKernel::checkbox(plainItem,result[0].unicode(),result[1].unicode(),result[2].unicode(),
                                  result.size()==3,result.size()==3 ? 0 : result[3].unicode()))
        result.replace(0,1,"&#91;"); // A backslash before [ could start display math.
    }
    if (heading && result.endsWith(u'#')) {
      auto first=result.size()-1;
      while (first && result[first-1]==u'#') --first;
      if (LiteralKernel::closingHashes(heading,!first,first ? result[first-1].unicode() : 0))
        result.insert(first,u'\\');
    }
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

QString quoteCode(const QString &literal) { return InlineCode::write(literal,true,true); }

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
// Preserve semantic fragment properties, never Qt's synthesized HTML.
QString writeInlineSlice(const QTextBlock &block, int start, int stop, bool pure) {
  if (verbatim(block)) return block.text().mid(start-block.position(),stop-start);
  QTextDocument slice;
  slice.setUndoRedoEnabled(false);
  slice.setLayoutEnabled(false);
  QTextCursor out(&slice);
  for (auto it=block.begin(); !it.atEnd(); ++it) {
    const auto fragment=it.fragment();
    const int a=qMax(start,fragment.position());
    const int z=qMin(stop,fragment.position()+fragment.length());
    if (a<z) out.insertText(fragment.text().mid(a-fragment.position(),z-a),fragment.charFormat());
  }
  const auto row=slice.begin();
  return InlineWriter(row,pure,false).render(row);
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
