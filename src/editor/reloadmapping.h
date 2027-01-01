#pragma once
#include "document/reloadkernel.h"
#include "document/textdiff.h"

namespace Logical {
// One immutable edit script for the directed selection and reading edge.
// Use the same validated unchanged runs as PieceText::applyChanges.
// Never locate an old passage by searching the new document for its text.
class ReloadMapping final {
  static int point(const QList<TextDiff::Change> &changes,int size,int p,bool follow) {
    int x=0,y=0;
    for (const auto &c:changes) {
      if (ReloadKernel::left(p,c.before,c.removed==0,follow,p==size))
        return y+(p-x);
      if (p<c.before+c.removed)
        return c.after+int(ReloadKernel::local(p-c.before,c.added));
      x=c.before+c.removed;
      y=c.after+c.added;
    }
    return y+(p-x);
  }
public:
  static void move(int &anchor,int &focus,int &first,int base,QStringView before,QStringView after) {
    if (before==after) return;
    const auto changes=TextDiff::changes(before,after);
    const bool valid=TextDiff::visitChanges(before,after,changes,
        [](TextDiff::Change,QStringView){ return true; });
    const int oldSize=int(before.size()),newSize=int(after.size());
    auto relocate=[&](int pos,bool follow) {
      if (ReloadKernel::beforeCursor(pos,base)) return pos;
      const int p=pos-base;
      if (p>oldSize) return base+newSize+(p-oldSize);
      int q=valid ? point(changes,oldSize,p,follow) : qMin(p,newSize);
      // A relative offset inside newly written text can cross a pair.
      if (q>0 && q<newSize && after[q-1].isHighSurrogate() && after[q].isLowSurrogate()) --q;
      return base+q;
    };
    const int a=anchor,b=focus;
    anchor=relocate(a,ReloadKernel::follow(a,b));
    focus=relocate(b,ReloadKernel::follow(b,a));
    first=relocate(first,true);
  }
};
} // namespace Logical
