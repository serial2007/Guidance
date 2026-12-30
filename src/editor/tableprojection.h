#pragma once
#include "document/sourceformat.h"

namespace Logical {
// The two axes are a transient part of the issued command. Equal text is
// never an identity. -1 denotes a freshly inserted row or column.
class TableProjection final {
  QVector<int> rows, columns;
  static QVector<int> original(int count) {
    QVector<int> owners;
    owners.reserve(count);
    for (int i=0; i<count; ++i) owners.append(i);
    return owners;
  }
  static int physical(int row) { return row>0 ? row+1 : row; }
  static bool identity(const QVector<int> &axis, int extent) {
    if (axis.size()!=extent) return false;
    for (int i=0; i<extent; ++i)
      if (axis.at(i)!=i) return false;
    return true;
  }
  static auto fields(const QString &line, int expected) {
    auto result=SourceFormat::tableCells(line,expected);
    if (result.size()+1==expected && SourceFormat::trailingEmptyCell(line))
      result.append({int(line.lastIndexOf(u'|'))+1,int(line.size())});
    return result;
  }
public:
  TableProjection(int height, int width) : rows(original(height)), columns(original(width)) {}
  bool fits(int height, int width) const {
    return height>0 && width>0 && rows.size()==height && columns.size()==width;
  }
  void resize(int height, int width, bool vertical, int at, int count) {
    // A replay can retire a previous, not yet serialized extent.
    auto &axis=vertical ? rows : columns;
    if (!fits(height,width) || at<0 || at>axis.size() || count<at-axis.size() || !count) {
      rows.clear();
      columns.clear();
      return;
    }
    if (count>0) axis.insert(at,count,-1);
    else axis.remove(at,-count);
  }

  // The two exports can only tell us whether the *same* cell changed.
  // Surviving fields, including their padding, come from authored input.
  // Stream changes around them so they are not part of the edit grant.
  template<class Emit>
  bool project(const QString &input, const QString &before, const QString &after,
               int oldWidth, Emit change) const {
    const auto source=input.split(u'\n'), prior=before.split(u'\n'), next=after.split(u'\n');
    if (source.size()!=prior.size() || next.size()!=rows.size()+1 ||
        rows.isEmpty() || columns.isEmpty() || oldWidth<=0) return false;
    // A balanced insertion and deletion can leave equal-looking rows
    // while moving every surviving occurrence to a different column.
    const bool sameColumns=identity(columns,oldWidth);
    QVector<int> starts;
    int position=0;
    for (const auto &line:source) {
      starts.append(position);
      position+=int(line.size())+1;
    }
    int copied=0;
    QString pending;
    const auto flush=[&](int stop) {
      if (stop!=copied || !pending.isEmpty()) {
        const auto removed=stop-copied;
        if (QStringView(input).sliced(copied,removed)!=pending)
          change(copied,removed,pending);
        pending.clear();
      }
    };
    const auto keep=[&](int a,int z) {
      if (a==z) return;
      // Promoting or demoting a header can move the separator past a
      // retained row. Copy the moved syntax exactly, never move back
      // the original-coordinate cursor.
      if (a<copied) {
        pending+=QStringView(input).sliced(a,z-a);
        return;
      }
      flush(a);
      copied=z;
    };
    for (int i=0; i<next.size(); ++i) {
      if (i) pending+=u'\n';
      const auto &line=next.at(i);
      const int old=i==1 ? 1 : physical(rows.at(i==0 ? 0 : i-1));
      if (old<0) { pending+=line; continue; }
      if (old>=source.size()) return false;
      const auto &raw=source.at(old);
      const auto &previous=prior.at(old);
      const int start=starts.at(old);
      if (sameColumns && previous==line) {
        keep(start,start+int(raw.size()));
        continue;
      }
      const auto originalFields=fields(raw,oldWidth);
      const auto was=fields(previous,oldWidth);
      const auto now=fields(line,int(columns.size()));
      if (originalFields.size()!=oldWidth || was.size()!=oldWidth || now.size()!=columns.size()) return false;
      const int first=originalFields.first().first, last=originalFields.last().second;
      keep(start,start+first);
      // The only pipe of an open-sided table can be the one deleted.
      // An empty new edge field likewise needs a real outer delimiter.
      if ((columns.size()==1 || columns.first()!=0) && !QStringView(raw).first(first).contains(u'|'))
        pending+=u'|';
      for (int col=0; col<columns.size(); ++col) {
        if (col) pending+=u'|';
        const auto [a,z]=now.at(col);
        const auto value=QStringView(line).sliced(a,z-a);
        const int from=columns.at(col);
        if (from>=oldWidth) return false;
        if (from>=0) {
          const auto [x,y]=was.at(from);
          int p=x,q=y,r=a,s=z;
          SourceFormat::trimCellPadding(previous,p,q);
          SourceFormat::trimCellPadding(line,r,s);
          if (QStringView(previous).sliced(p,q-p)==QStringView(line).sliced(r,s-r)) {
            const auto [left,right]=originalFields.at(from);
            keep(start+left,start+right);
            continue;
          }
        }
        pending+=value;
      }
      if ((columns.size()==1 || columns.last()!=oldWidth-1) && !QStringView(raw).sliced(last).contains(u'|'))
        pending+=u'|';
      keep(start+last,start+int(raw.size()));
    }
    flush(int(input.size()));
    return true;
  }
};
} // namespace Logical
