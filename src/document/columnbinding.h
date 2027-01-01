#pragma once
#include "document/columnkernel.h"
#include "document/textdiff.h"
#include <QSet>

namespace SourceFormat {
// A proposed diff may choose either copy of a repeated substring.
// Only transfer a run that has the same ordinal on both sides. A
// mismatch leaves a hole for the enclosing block resolver.
class ColumnBinding final {
public:
  static void assign(QStringView lexical, QStringView visible,
                     const QList<int> &original, QList<int> &out,
                     int source, int destination) {
    const auto changes=TextDiff::changes(lexical,visible);
    QSet<QChar> ambiguous;
    if (!TextDiff::visitChanges(lexical,visible,changes,
        [&](TextDiff::Change c,QStringView added) {
          for (auto ch:lexical.sliced(c.before,c.removed)) ambiguous.insert(ch);
          for (auto ch:added) ambiguous.insert(ch);
          return true;
        })) return;
    int x=0, y=0;
    auto retain=[&](int past,bool last) {
      int a=x,z=past;
      if (x || y) while (a<z && ambiguous.contains(lexical[a])) ++a;
      if (!last) while (a<z && ambiguous.contains(lexical[z-1])) --z;
      for (int k=a;k<z;++k) {
        const auto c=lexical[k];
        const int j=y+(k-x);
        if (ColumnKernel::transfer(c==visible[j],c==QChar::ObjectReplacementCharacter))
          out[destination+j]=original.at(source+k);
      }
    };
    for (const auto &c:changes) {
      retain(c.before,false);
      x=c.before+c.removed;
      y=c.after+c.added;
    }
    retain(int(lexical.size()),true);
  }
};
} // namespace SourceFormat
