#pragma once
#include "document/sourceformat.h"
#include "document/switchkernel.h"
#include "document/textdiff.h"
#include <algorithm>

namespace Logical {
// Both arguments already belong to the same bound paragraph or cell.
// This transform supplies navigation hints only, never source grants.
class SwitchMapping final {
  static int project(QStringView from, QStringView to, int pos) {
    if (from==to) return pos;
    const auto changes=TextDiff::changes(from,to);
    int result=-1, x=0, y=0;
    const bool valid=TextDiff::visitChanges(from,to,changes,[&](TextDiff::Change c,QStringView) {
      if (result<0) {
        if (pos<c.before) result=y+(pos-x);
        else if (pos<c.before+c.removed)
          result=c.after+int(SwitchKernel::bound(pos-c.before,c.added));
      }
      x=c.before+c.removed;
      y=c.after+c.added;
      return true;
    });
    if (!valid) return -1;
    return result<0 ? y+(pos-x) : result;
  }
public:
  static int column(bool raw, int offset, int rawLength,
                    const SourceFormat::CursorMap &map, QStringView body) {
    if (offset<0 || rawLength<0 || map.sourceStart.size()!=map.plain.size() ||
        offset>(raw ? rawLength : body.size())) return -1;
    // Qt can display a source LF as a space or a visual line separator.
    // Keep both positions in the same paragraph, even with repeated text.
    auto plain=map.plain;
    if (plain.contains(u'\n')) {
      for (qsizetype i=0;i<plain.size();++i)
        if (plain.at(i)==u'\n' && (i>=body.size() || body[i]!=u'\n'))
          plain[i]=i<body.size() && body[i]==QChar::LineSeparator ? QChar::LineSeparator : QChar::Space;
    }
    if (raw) {
      const auto first=map.sourceStart.cbegin();
      const auto pos=std::lower_bound(first,map.sourceStart.cend(),offset);
      return project(plain,body,int(pos-first));
    }
    const int pos=project(body,plain,offset);
    if (pos<0) return -1;
    const int mapped=map.sourceStart.value(pos,rawLength);
    return mapped>=0 && mapped<=rawLength ? mapped : -1;
  }
};
} // namespace Logical
