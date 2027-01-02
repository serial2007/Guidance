#pragma once
#include "document/markdownblocks.h"
#include "document/ownerkernel.h"
#include "document/semantickernel.h"

namespace Markdown {
// A format belongs to an interval, including when another interval
// has identical text. Use the same complete comparison for a clipboard
// alternative, a retained spelling and an edited owner.
struct OwnerComparison final {
  static bool sameGrids(const QTextDocument *live, const QTextDocument *candidate, bool pure) {
    const auto grids = Markdown::tables(live);
    const auto restored = Markdown::tables(candidate);
    if (grids.size() != restored.size())
      return false;
    for (int i = 0; i < grids.size(); ++i)
      if (grids[i]->rows() != restored[i]->rows() || grids[i]->columns() != restored[i]->columns() ||
          Markdown::columnAlignment(grids[i]) != Markdown::columnAlignment(restored[i]) ||
          (!pure && !TableCss::sameLayout(grids[i], restored[i])))
        return false;
    return true;
  }
  static bool sameInlineContent(const QTextBlock &b, const QTextBlock &other, bool pureMarkdown) {
    const int count=b.length();
    if (count<=0 || count!=other.length()) return false;
    if (Markdown::code(b) && Markdown::fenceCss(b)!=Markdown::fenceCss(other)) return false;
    const int base=b.position(), peer=other.position();
    if (base<0 || peer<0) return false;
    // A simultaneous end is not enough. Each side must partition the
    // whole block, even if both iterators omit the same text.
    int left=0, right=0;
    auto it = b.begin(), jt = other.begin();
    while (!it.atEnd() && !jt.atEnd()) {
      const auto a = it.fragment(), d = jt.fragment();
      if (!a.isValid() || !d.isValid()) return false;
      const int x=a.position(), y=d.position(), n=a.length(), m=d.length();
      if (x<base || y<peer || n<=0 || m<=0 ||
          !SemanticKernel::fragment(left,x-base,n,count-1) ||
          !SemanticKernel::fragment(right,y-peer,m,count-1)) return false;
      const auto f = a.charFormat(), g = d.charFormat();
      if (FormulaMeta::isFormula(f)!=FormulaMeta::isFormula(g)) return false;
      // CSS can omit a point size, and fixed-pitch flags do not identify it.
      // Compare the logical value, never the size fitted to the current grid.
      if (!f.isImageFormat() && Markdown::authoredPointSize(f)!=Markdown::authoredPointSize(g))
        return false;
      if (!pureMarkdown && !Markdown::code(b) &&
          Markdown::inlineCss(f)!=Markdown::inlineCss(g)) return false;
      if (FormulaMeta::isFormula(f)) {
        if (f.stringProperty(FormulaMeta::Source) != g.stringProperty(FormulaMeta::Source) ||
            f.boolProperty(FormulaMeta::Display) != g.boolProperty(FormulaMeta::Display) ||
            (!pureMarkdown && (Markdown::authoredPointSize(f) != Markdown::authoredPointSize(g) ||
             f.foreground() != g.foreground() || f.background() != g.background() || f.fontUnderline() != g.fontUnderline())))
          return false;
      } else if (f.isImageFormat() && g.isImageFormat() &&
                 (f.toImageFormat().name()!=g.toImageFormat().name() ||
                  f.stringProperty(QTextFormat::ImageAltText)!=g.stringProperty(QTextFormat::ImageAltText) ||
                  f.stringProperty(QTextFormat::ImageTitle)!=g.stringProperty(QTextFormat::ImageTitle) ||
                  !(ImageMeta::Placement::read(f)==ImageMeta::Placement::read(g)))) {
        return false;
      }
      // The two run partitions need not split at the same characters.
      // Visit each common interval once. A run already in progress
      // cannot open a second annotation in the middle of that interval.
      if (f.hasProperty(Ruby::Reading)!=g.hasProperty(Ruby::Reading) ||
          (f.hasProperty(Ruby::Reading) &&
           Ruby::startsReading(it,left,qMax(left,right))!=Ruby::startsReading(jt,right,qMax(left,right))))
        return false;
      if (f.stringProperty(Ruby::Reading) != g.stringProperty(Ruby::Reading) ||
          f.stringProperty(Ruby::Style) != g.stringProperty(Ruby::Style) ||
          f.isImageFormat() != g.isImageFormat() || Markdown::linked(f)!=Markdown::linked(g) ||
          f.anchorHref() != g.anchorHref() || f.toolTip()!=g.toolTip() ||
          (!Markdown::code(b) && !f.isImageFormat() &&
           ((f.fontWeight() >= QFont::Bold) != (g.fontWeight() >= QFont::Bold) ||
            f.fontItalic() != g.fontItalic() || f.fontStrikeOut() != g.fontStrikeOut() ||
            f.fontUnderline() != g.fontUnderline() || f.fontFixedPitch() != g.fontFixedPitch() ||
            f.foreground() != g.foreground() || f.background() != g.background() ||
            f.verticalAlignment() != g.verticalAlignment() || f.fontOverline() != g.fontOverline())))
        return false;
      const int stop=left+n, end=right+m;
      if (stop<=end) { left=stop; ++it; }
      if (end<=stop) { right=end; ++jt; }
    }
    return it.atEnd() && jt.atEnd() && left==count-1 && right==count-1;
  }
  // Bind to tables supplied before encoding. Additional paragraphs at
  // the host seam can shift absolute positions but never cell addresses.
  static bool keepsTables(const QTextDocument &input, const QTextDocument &projected, bool pure) {
    if (!sameGrids(&input, &projected, pure)) return false;
    const auto expected = tables(&input), actual = tables(&projected);
    for (int i = 0; i < expected.size(); ++i) {
      const auto *a = expected.at(i), *b = actual.at(i);
      if (a->rows() != b->rows() || a->columns() != b->columns()) return false;
      auto x = a->firstCursorPosition().block(), y = b->firstCursorPosition().block();
      while (x.isValid() && y.isValid()) {
        if (!sameRow(x, y, pure)) return false;
        const bool left = x == a->lastCursorPosition().block();
        const bool right = y == b->lastCursorPosition().block();
        if (left || right) {
          if (!left || !right) return false;
          break;
        }
        x = x.next();
        y = y.next();
      }
      if (!x.isValid() || !y.isValid()) return false;
    }
    return true;
  }
  // Only host prose can be skipped. Use the writer's own block classifier.
  // A lost structural row or inline object must select the typed fragment
  // even when the text on either side still matches.
  static bool keepsStructure(const QTextDocument &input, const QTextDocument &projection, bool pure) {
    if (!keepsTables(input, projection, pure)) return false;
    auto before = input.begin(), after = projection.begin();
    auto advance = [](QTextBlock &row) {
      while (row.isValid() && blockKind(row)==BlockKind::Body && !sourceLine(row) &&
             !row.text().contains(QChar::ObjectReplacementCharacter))
        row = row.next();
    };
    for (;;) {
      advance(before);
      advance(after);
      if (!before.isValid() || !after.isValid()) return !before.isValid() && !after.isValid();
      if (!sameRow(before, after, pure)) return false;
      before = before.next();
      after = after.next();
    }
  }
  // Compare the actual authorship of each corresponding block. In
  // particular, equal U+FFFC columns say nothing about their payloads.
  static bool continuesList(const QTextBlock &b) {
    const auto previous=b.previous();
    return b.textList() && previous.isValid() && b.textList()==previous.textList();
  }
  static bool sameParagraphRole(const QTextBlock &a, const QTextBlock &b) {
    const auto f=a.blockFormat(), g=b.blockFormat();
    if (f.property(BlockMeta::Anchors).toStringList()!=g.property(BlockMeta::Anchors).toStringList() ||
        BlockWriter::explicitParagraph(a,f,blockKind(a))!=BlockWriter::explicitParagraph(b,g,blockKind(b)) ||
        Markdown::sourceLine(a)!=Markdown::sourceLine(b) ||
        Markdown::literalTableRow(a)!=Markdown::literalTableRow(b) || Markdown::code(a)!=Markdown::code(b) ||
        Markdown::horizontalRule(a)!=Markdown::horizontalRule(b) ||
        Markdown::sameCodeBlock(a,a.previous())!=Markdown::sameCodeBlock(b,b.previous()) ||
        continuesList(a)!=continuesList(b) ||
        bool(a.textList())!=bool(b.textList()) || f.headingLevel()!=g.headingLevel() ||
        f.marker()!=g.marker() || BlockWriter::ownedBreak(a,f)!=BlockWriter::ownedBreak(b,g) ||
        f.intProperty(QTextFormat::BlockQuoteLevel)!=g.intProperty(QTextFormat::BlockQuoteLevel) ||
        f.stringProperty(QTextFormat::BlockCodeLanguage)!=g.stringProperty(QTextFormat::BlockCodeLanguage) ||
        Markdown::paragraphStyle(a)!=Markdown::paragraphStyle(b)) return false;
    if (f.indent()!=g.indent()) return false;
    if (a.textList() && !SemanticKernel::list(
          ListMarkers::sameStyle(a.textList()->format(),b.textList()->format()),
          Markdown::BlockWriter::listPrefix(a)==Markdown::BlockWriter::listPrefix(b))) return false;
    return true;
  }
  // A cell sample deliberately projects its source row to row 0 or 1.
  // Full owners must additionally agree on the original table coordinates.
  static bool sameBlockRole(const QTextBlock &a, const QTextBlock &b) {
    if (!sameParagraphRole(a,b)) return false;
    auto *left=QTextCursor(a).currentTable(), *right=QTextCursor(b).currentTable();
    if (!left || !right) return left==right;
    const auto x=left->cellAt(a.position()), y=right->cellAt(b.position());
    return x.isValid() && y.isValid() && x.row()==y.row() && x.column()==y.column() &&
           x.rowSpan()==y.rowSpan() && x.columnSpan()==y.columnSpan();
  }
  static bool sameRow(const QTextBlock &a, const QTextBlock &b, bool pureMarkdown) {
    const auto x=a.text(), y=b.text();
    if (x.size()!=qint64(a.length())-1 || y.size()!=qint64(b.length())-1) return false;
    return OwnerKernel::agrees(x==y,sameBlockRole(a,b),sameInlineContent(a,b,pureMarkdown));
  }
};
} // namespace Markdown
