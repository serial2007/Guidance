#pragma once
#include "document/logicalselection.h"
#include "document/textdiff.h"
#include "document/edit.h"
#include "editor/textunits.h"

namespace EditHistory {
// Qt can report the bounding interval of a rectangular clear as one
// replacement. Retain each intervening island using both snapshots.
// No inferred match by value can choose another cell of identical text.
struct CellCuts final {
  QList<Logical::Span> cuts;
  explicit CellCuts(const QTextCursor &cursor):cuts(Logical::Selection(cursor).cellCuts()) {}
  void erase(QTextDocument *document) const {
    QTextCursor edit(document);
    for (auto it=cuts.crbegin();it!=cuts.crend();++it) {
      edit.setPosition(it->first);
      edit.setPosition(it->end,QTextCursor::KeepAnchor);
      edit.removeSelectedText();
    }
  }
  QList<TextDiff::Change> observe(const QTextDocument *before,const QTextDocument *after,
                                 int length,int pos,int removed,int added) const {
    if (!before || !after || before->characterCount()-1!=length ||
        !SourceEdit::InputRange::editableExtent(length,after->characterCount()-1,pos,removed,added)) return {};
    const int oldEnd=pos+removed, newEnd=pos+added;
    QList<TextDiff::Change> result;
    int x=pos, y=pos;
    const auto same=[&](int n) {
      if (n>newEnd-y) return false;
      if (!n) return true;
      const auto old=captureUnits(before,x,n);
      return old.size()==n && old==captureUnits(after,y,n);
    };
    for (const auto &cut:cuts) {
      if (!CellSelectionKernel::interval(x,cut.first,cut.end,oldEnd)) return {};
      const int kept=cut.first-x;
      if (!same(kept)) return {};
      y+=kept;
      result.append({y,cut.end-cut.first,y,0});
      x=cut.end;
    }
    if (oldEnd-x!=newEnd-y || !same(oldEnd-x)) return {};
    return result;
  }
};
} // namespace EditHistory
