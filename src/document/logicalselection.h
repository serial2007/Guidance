#pragma once
#include "document/logicalanchors.h"
#include "document/cellselectionkernel.h"
#include <QPointer>
#include <QTextBlock>
#include <QTextCursor>
#include <QTextDocument>
#include <QTextTable>

namespace Logical {
// A read-only snapshot for a single operation. Holding a QTextCursor here
// would silently move the selection after an edit. Reject stale coordinates.
class Selection {
  QPointer<const QTextDocument> doc;
  int revision = 0;
  Endpoints points{};
  struct Rectangle {
    QPointer<const QTextTable> table;
    Span rows, columns;
    bool contains(const QTextTableCell &cell) const {
      return cell.isValid() && CellSelectionKernel::owns(cell.row(),cell.column(),
          rows.first,rows.end,columns.first,columns.end);
    }
  } cells;
public:
  explicit Selection(const QTextCursor &cursor) {
    // QTextEdit can emit currentCharFormatChanged while replacing its
    // contents. Qt 6.8 dereferences a null cursor in document().
    if (cursor.isNull())
      return;
    doc = cursor.document();
    revision = doc->revision();
    points = {cursor.anchor(), cursor.position()};
    if (cursor.hasComplexSelection()) {
      int row=-1,rows=0,col=-1,cols=0;
      cursor.selectedTableCells(&row, &rows, &col, &cols);
      const auto *table=cursor.currentTable();
      if (!table || !CellSelectionKernel::axis(row,rows,table->rows()) ||
          !CellSelectionKernel::axis(col,cols,table->columns())) {
        doc.clear();
        return;
      }
      cells = {table, {row,row+rows}, {col,col+cols}};
    }
  }
  bool current(const QTextDocument *document) const {
    return doc && doc == document && revision == doc->revision() &&
           points.valid(doc->characterCount()-1) && (!cells.rows.end || !cells.table.isNull());
  }
  Endpoints endpoints() const { return points; }
  Span selectedRows() const { return cells.rows; }
  Span selectedColumns() const { return cells.columns; }
  bool rectangular() const { return cells.rows.end>0; }
  // A cell owns its paragraphs and its objects, never its enclosing
  // frame markers. Empty cells issue no edit; a merged cell issues once.
  QList<Span> cellCuts() const {
    QList<Span> result;
    if (!rectangular() || !current(doc)) return result;
    int previous=0;
    for (int row=cells.rows.first;row<cells.rows.end;++row)
      for (int col=cells.columns.first;col<cells.columns.end;++col) {
        const auto cell=cells.table->cellAt(row,col);
        if (!cell.isValid()) return {};
        if (cell.row()!=row || cell.column()!=col) continue;
        const int first=cell.firstPosition(),past=cell.lastPosition();
        if (first==past) continue;
        if (!CellSelectionKernel::interval(previous,first,past,doc->characterCount()-1)) return {};
        result.append({first,past});
        previous=past;
      }
    return result;
  }
  bool columnBreak(const QTextBlock &block) const {
    if (!rectangular() || !current(block.document())) return false;
    const auto cell=cells.table->cellAt(block.position());
    return cells.contains(cell) && cell.lastCursorPosition().block()==block &&
           cell.column()+cell.columnSpan()<cells.columns.end;
  }
  BlockSlice project(const QTextBlock &block) const {
    if (!block.isValid() || !current(block.document()))
      return {};
    if (!rectangular())
      return BlockSlice::of(points.ordered(), block.position(), block.length());
    if (!cells.contains(cells.table->cellAt(block.position())))
      return {};
    return {{block.position(), block.position()+block.length()-1}, true};
  }
  // No viewport clipping. Used for copies and collecting format changes.
  // A rectangular selection is a set of cells, never its bounding text span.
  template<class Visit> void visit(Visit visitBlock) const {
    if (!current(doc))
      return;
    if (!rectangular()) {
      const auto span = points.ordered();
      if (!span.empty())
        for (auto b = doc->findBlock(span.first); b.isValid() && b.position() < span.end; b = b.next())
          visitBlock(b, project(b));
      return;
    }
    for (int row = cells.rows.first; row < cells.rows.end; ++row)
      for (int col = cells.columns.first; col < cells.columns.end; ++col) {
        const auto cell = cells.table->cellAt(row, col);
        if (cell.row() != row || cell.column() != col)
          continue; // a merged cell occurs once
        for (auto b = cell.firstCursorPosition().block(); b.isValid() && b.position() <= cell.lastPosition(); b = b.next())
          visitBlock(b, project(b));
      }
  }
};
} // namespace Logical
