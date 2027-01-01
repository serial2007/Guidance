#pragma once
#include <QTextDocument>
#include "editor/textunits.h"
#include <QTextList>
#include <QTextTable>

// For a local drag both cursors point into the same document. Snapshot
// the selected units and their authored formats, not the MIME export.
// Fragments may split/coalesce. Relative ranges and object data may not.
namespace ClipboardInput {
struct DropPayload {
  struct Mark {
    int first, past;
    QTextFormat value;
    bool operator==(const Mark &other) const {
      return first==other.first && past==other.past && value==other.value;
    }
  };
  bool valid=false;
  QString raw;
  QList<Mark> marks;
  void append(int first,int past,QTextFormat format) {
    if (past<=first) return;
    if (!marks.isEmpty() && marks.last().past==first && marks.last().value==format)
      marks.last().past=past;
    else
      marks.append({first,past,format});
  }
  static DropPayload capture(const QTextCursor &cursor) {
    DropPayload result;
    if (cursor.isNull() || !cursor.hasSelection()) return result;
    const int first=cursor.selectionStart(), past=cursor.selectionEnd();
    result.raw=EditHistory::captureUnits(cursor.document(),first,past-first);
    if (result.raw.size()!=past-first) return result;
    int covered=first;
    for (auto block=cursor.document()->findBlock(first);block.isValid() && block.position()<past;block=block.next()) {
      for (auto it=block.begin();!it.atEnd();++it) {
        const auto part=it.fragment();
        if (part.position()>=past) break;
        const int a=qMax(first,part.position()), z=qMin(past,part.position()+part.length());
        if (a>=z) continue;
        if (a!=covered) return result;
        covered=z;
        result.append(a-first,z-first,part.charFormat());
      }
      const int end=block.position()+block.length()-1;
      if (end>=past) break;
      if (covered!=end) return result;
      ++covered;
      // Only a selected inter-block boundary transfers a paragraph.
      // Local list and table identifiers may be allocated afresh.
      auto header=block.blockFormat();
      header.setObjectIndex(-1);
      result.append(end-first,end-first+1,header);
      if (auto *list=block.textList())
        result.append(end-first,end-first+1,list->format());
      if (auto *table=QTextCursor(block).currentTable()) {
        const auto slot=table->cellAt(block.position());
        if (!slot.isValid()) return result;
        auto cell=slot.format();
        cell.setObjectIndex(-1);
        result.append(end-first,end-first+1,cell);
      }
    }
    result.valid=covered==past;
    return result;
  }
  bool matches(const QTextCursor &cursor) const {
    const auto actual=capture(cursor);
    return valid && actual.valid && raw==actual.raw && marks==actual.marks;
  }
};
} // namespace ClipboardInput
