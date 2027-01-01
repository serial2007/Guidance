#pragma once
#include "document/semantickernel.h"
#include "editor/bodyowners.h"

namespace Logical {
// A structure command has an old source owner even if its block has no
// characters. Hold the old range by value and the live paragraphs by
// identity. No rendered string is allowed to choose a source address.
struct ParagraphCommand {
  QPointer<QTextDocument> document;
  QString basis;
  QTextBlock first,last;
  int start,tail;
  BodyOwners::Slice cut;
  QString leading,trailing;

  static std::optional<ParagraphCommand> bind(const QTextCursor &cursor,const QString &raw,
                                               const BodyOwners &owners) {
    if (cursor.isNull() || cursor.hasComplexSelection()) return {};
    auto *doc=cursor.document();
    const auto first=doc->findBlock(cursor.selectionStart());
    const auto last=doc->findBlock(qMax(cursor.selectionStart(),cursor.selectionEnd()-1));
    if (!first.isValid() || !last.isValid()) return {};
    ParagraphCommand result{doc,raw,first,last,first.position(),
        doc->characterCount()-last.position()-last.length(),{-1,-1},{},{}};
    for (auto b=first;b.isValid();b=b.next()) {
      if (Markdown::verbatim(b) || Markdown::horizontalRule(b) ||
          QTextCursor(b).currentFrame()!=doc->rootFrame()) return {};
      const int end=b.position()+b.length()-1;
      if (first==last && b.length()==1 && Markdown::bodyLine(b)) {
        const auto blank=owners.blankSite(b,raw);
        if (!blank || !SemanticKernel::grant(blank->at,blank->at,raw.size(),true)) return {};
        result.cut={blank->at,blank->at};
        result.leading=blank->leading;
        result.trailing=blank->trailing;
        return result;
      }
      const auto bound=owners.lineAt(b.position());
      const auto item=b.textList() ? owners.item(end) : std::optional<BodyOwners::Slice>{};
      const bool whole=bound && !bound->fence && bound->body.first==b.position() && bound->body.last==end;
      if (!whole && !item) return {};
      const auto row=whole ? bound->raw : *item;
      if (!SemanticKernel::grant(row.first,row.last,raw.size(),false)) return {};
      if (b==first) result.cut.first=row.first;
      else {
        if (row.first<=result.cut.last) return {};
        for (int i=result.cut.last;i<row.first;++i) if (raw.at(i)!=u'\n') return {};
      }
      result.cut.last=row.last;
      if (b==last) return result;
    }
    return {};
  }
  bool current(QTextDocument *doc,const QString &raw) const {
    if (!doc || !document || !first.isValid() || !last.isValid()) return false;
    return SemanticKernel::attached(document==doc,
        basis.constData()==raw.constData() && basis.size()==raw.size(),
        first.document()==doc,last.document()==doc,first.position()==start,
        doc->characterCount()-last.position()-last.length()==tail);
  }
  static bool separate(const QTextBlock &a,const QTextBlock &b) {
    if (!a.isValid() || !b.isValid() || (a.length()==1 && !a.textList()) || (b.length()==1 && !b.textList())) return false;
    return SemanticKernel::separate(a.textList()!=nullptr,b.textList()!=nullptr,
       a.blockFormat().intProperty(QTextFormat::BlockQuoteLevel)==
       b.blockFormat().intProperty(QTextFormat::BlockQuoteLevel),true);
  }
  QString spelling(bool pure) const {
    auto value=Markdown::writeOwner(first,last,pure);
    if (cut.first==cut.last) return leading+value+trailing;
    // A list boundary can turn a following single LF into lazy
    // continuation text. Additional separators belong inside this cut.
    if (cut.first>=2 && basis.at(cut.first-1)==u'\n' && basis.at(cut.first-2)!=u'\n' &&
        separate(first.previous(),first)) value.prepend(u'\n');
    if (cut.last+1<basis.size() && basis.at(cut.last)==u'\n' && basis.at(cut.last+1)!=u'\n' &&
        separate(last,last.next())) value.append(u'\n');
    return value;
  }
};
} // namespace Logical
