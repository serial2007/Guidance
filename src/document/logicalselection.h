#pragma once
#include "document/logicalanchors.h"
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
    const QTextTable *table = nullptr;
    Span rows, columns;
    bool contains(const QTextTableCell &cell) const {
      return cell.isValid() && rows.contains(cell.row()) && columns.contains(cell.column());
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
      int row, rows, col, cols;
      cursor.selectedTableCells(&row, &rows, &col, &cols);
      cells = {cursor.currentTable(), {row, row+rows}, {col, col+cols}};
    }
  }
  bool current(const QTextDocument *document) const {
    return doc && doc == document && revision == doc->revision() &&
           points.valid(doc->characterCount()-1);
  }
  Endpoints endpoints() const { return points; }
  bool rectangular() const { return cells.table; }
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
