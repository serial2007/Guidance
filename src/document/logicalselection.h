#pragma once
#include <QPointer>
#include <QTextBlock>
#include <QTextCursor>
#include <QTextDocument>
#include <QTextTable>

// Logical UTF-16 coordinates. No dependency on line wrapping, screen ranges,
// source offsets, or a second copy of the text. The document's block tree
// supplies rank and position lookups even when no layout has been created.
namespace Logical {
struct Span {
  int first = 0, end = 0;
  constexpr bool empty() const { return first >= end; }
  constexpr int length() const { return empty() ? 0 : end-first; }
  constexpr bool contains(int pos) const { return first <= pos && pos < end; }
  constexpr Span intersect(Span other) const {
    const int a = first > other.first ? first : other.first;
    const int b = end < other.end ? end : other.end;
    return a < b ? Span{a, b} : Span{};
  }
};

struct Endpoints {
  int anchor, focus;
  constexpr Span ordered() const {
    return anchor <= focus ? Span{anchor, focus} : Span{focus, anchor};
  }
  constexpr bool valid(int units) const {
    return ordered().first >= 0 && ordered().end <= units;
  }
  // The document terminator is not editable. Interior paragraph separators
  // belong to the preceding block, including an otherwise empty paragraph.
  static constexpr Endpoints all(int characters) { return {0, characters-1}; }
};

struct BlockSlice {
  Span text; // absolute positions, without the block separator
  bool separator = false;
  constexpr bool empty() const { return text.empty() && !separator; }
  static constexpr BlockSlice of(Span selection, int position, int length) {
    const int stop = position + length - 1;
    return {selection.intersect({position, stop}), selection.contains(stop)};
  }
};
static_assert([] {
  for (int a = 0; a <= 9; ++a)
    for (int b = 0; b <= 9; ++b) {
      const Endpoints endpoints{a, b};
      const auto span = endpoints.ordered();
      if (!endpoints.valid(9) || span.length() != (a > b ? a-b : b-a))
        return false;
      int count = 0;
      for (int n = 0; n < 3; ++n) {
        const auto part = BlockSlice::of(span, n*3, 3);
        count += part.text.length() + int(part.separator);
      }
      if (count != span.length())
        return false;
    }
  return Endpoints::all(1).ordered().empty() && Endpoints::all(10).focus == 9 &&
         !Endpoints{-1, 0}.valid(9) && !Endpoints{10, 0}.valid(9) &&
         BlockSlice::of({3, 4}, 3, 1).separator && BlockSlice::of({0, 3}, 3, 4).empty();
}(), "Every selected unit belongs to one and only one block in either direction");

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
