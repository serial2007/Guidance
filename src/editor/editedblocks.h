#pragma once
#include "document/blockwritekernel.h"
#include "editor/bodyowners.h"

namespace Logical {
// Only a retained boundary may identify an original block. A selection
// endpoint or the rendered spelling cannot stand in for its identity.
// The plan contains no Markdown produced by the live document.
class EditedBlocks {
public:
  struct Block {
    BodyOwners::Slice raw;
    BodyOwners::Slice before, now;
    QTextBlock first,last;
    bool contains(int a,int z,int p,int q) const {
      return BlockWriteKernel::inside(a,z,before.first,before.last) &&
             BlockWriteKernel::inside(p,q,now.first,now.last);
    }
  };
private:
  QVector<Block> ranges;
  static std::optional<Block> resolve(const SourceFormat::Origins &base,const BodyOwners &owners,
                                      QTextDocument *doc,int oldPoint,int point) {
    auto first=doc->findBlock(point);
    if (!first.isValid() || Markdown::sourceLine(first)) return {};
    if (auto *table=QTextCursor(first).currentTable()) {
      const int left=table->firstPosition()-1, right=table->lastPosition();
      const int edge=base.original(left), limit=base.original(right);
      if (edge<0 || limit<=edge) return {};
      const auto frame=owners.frame(edge,*table);
      if (!frame) return {};
      const int end=owners.frameEnd(edge,*table);
      if (end<=frame->start) return {};
      return Block{{frame->start,end},{edge+1,limit},{left+1,right},
                   table->firstCursorPosition().block(),table->lastCursorPosition().block()};
    }
    const auto line=owners.lineAt(oldPoint);
    if (!line || first.textList() || first.blockFormat().intProperty(QTextFormat::BlockQuoteLevel) ||
        Markdown::horizontalRule(first)) return {};
    auto last=first;
    const bool code=Markdown::code(first);
    if (code) {
      while (Markdown::sameCodeBlock(first.previous(),first)) first=first.previous();
      while (Markdown::sameCodeBlock(last,last.next())) last=last.next();
    } else if (first.length()==1) return {};
    const int left=first.position(), right=last.position()+last.length()-1;
    const int a=left ? base.original(left-1)+1 : 0;
    const int z=right==doc->characterCount()-1 ? int(base.text.size()) : base.original(right);
    if ((left && !a) || z<a || z>base.text.size()) return {};
    auto source=line->raw;
    if (line->fence) {
      const auto begin=owners.lineAt(a), end=owners.lineAt(z);
      if (!begin || !end || !begin->fence || !end->fence ||
          begin->enclosure.first!=line->enclosure.first || end->enclosure.last!=line->enclosure.last ||
          begin->body.first!=a || end->body.last!=z) return {};
      source=line->enclosure;
    } else if (line->body.first!=a || line->body.last!=z) return {};
    return Block{source,{a,z},{left,right},first,last};
  }
public:
  static std::optional<EditedBlocks> plan(const SourceFormat::Origins &base,const BodyOwners &owners,
                                          QTextDocument *doc,int size) {
    if (!doc || size<0 || base.runs.covered()!=doc->characterCount()-1) return {};
    EditedBlocks plan;
    int x=0,y=0;
    auto add=[&](int z,int q) {
      if (z<x || q<y) return false;
      if (!BlockWriteKernel::edited(x,z,y,q)) return true;
      // Several disjoint receipts in the same table cost one export.
      if (!plan.ranges.isEmpty() && plan.ranges.last().contains(x,z,y,q)) return true;
      const auto block=resolve(base,owners,doc,x,y);
      if (!block || !block->contains(x,z,y,q)) return false;
      const int low=plan.ranges.isEmpty() ? 0 : plan.ranges.last().raw.last;
      if (!BlockWriteKernel::ordered(low,block->raw.first,block->raw.last,size)) return false;
      plan.ranges.append(*block);
      return true;
    };
    for (auto it=base.runs.begin(); it!=nullptr; ++it) {
      const auto r=*it;
      // A hidden format command has its own independent raw grant.
      if (it.annotation() || !add(r.original,r.start)) return {};
      x=r.original+r.length;
      y=r.start+r.length;
    }
    if (!add(int(base.text.size()),base.runs.covered()) || plan.ranges.isEmpty()) return {};
    return plan;
  }
  // A grid owns every cell, but not its surrounding paragraphs. Keeping
  // existing column separators is optional. Only compare the same slot in
  // the old and new export of this one grid, never search by cell text.
  static std::optional<QString> retainGrid(const QString &original,const QString &prior,
                                           const QString &written) {
    const auto raw=original.split(u'\n'), before=prior.split(u'\n'), after=written.split(u'\n');
    if (raw.size()!=before.size() || raw.size()!=after.size() || raw.size()<2) return {};
    if (QString(before[1]).remove(u'-')!=QString(after[1]).remove(u'-')) return {};
    const int columns=int(SourceFormat::tableCells(before.at(1)).size());
    if (columns<=0) return {};
    QStringList rows;
    for (int r=0;r<raw.size();++r) {
      if (r==1 || before.at(r)==after.at(r)) { rows.append(raw.at(r)); continue; }
      auto row=raw.at(r);
      const auto fields=SourceFormat::tableCells(row,columns);
      const auto a=SourceFormat::tableCells(before.at(r),columns);
      const auto b=SourceFormat::tableCells(after.at(r),columns);
      if (fields.size()!=columns || a.size()!=columns || b.size()!=columns) return {};
      for (int c=columns-1;c>=0;--c) {
        auto token=[&](const QString &s,QPair<int,int> range) {
          return s.mid(range.first,range.second-range.first).trimmed();
        };
        const auto left=token(before.at(r),a.at(c)), right=token(after.at(r),b.at(c));
        if (left==right) continue;
        auto [x,z]=fields.at(c);
        const int leading=x;
        SourceFormat::trimCellPadding(row,x,z);
        if (x==z && x-leading>1) x=z=leading+(x-leading)/2;
        row.replace(x,z-x,right);
      }
      rows.append(row);
    }
    return rows.join(u'\n');
  }
  const QVector<Block> &blocks() const { return ranges; }
};
} // namespace Logical
