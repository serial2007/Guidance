#pragma once
#include "document/sourceformat.h"
#include "editor/blocksummary.h"

namespace Logical {
// This is the immutable correspondence at the last import/commit, not
// navigation data. Keys are surviving body positions, never screen rows,
// equal neighbouring text, live Qt object addresses or current table ranks.
class BodyOwners final {
  SourceFormat::BlockSources index;
  QHash<int, int> frames, items;
public:
  struct Slice { int first, last; };
  void bind(const QString &source, QTextDocument *doc, const BlockSummary &blocks) {
    frames.clear();
    items.clear();
    index = {};
    const auto tables = Markdown::tables(doc);
    const bool lists = blocks.current(doc) && blocks.any(Summary::ListItem);
    if (!lists && tables.isEmpty()) return;
    index = SourceFormat::blockSources(source);
    if (index.tables.size() == tables.size()) {
      for (int i = 0; i < tables.size(); ++i) {
        const auto *t = tables.at(i);
        const auto grid = index.tables.at(i);
        if (t->rows() == grid.rows && t->columns() == grid.columns)
          frames.insert(t->firstPosition()-1, i);
      }
    }
    if (lists) {
      int i = 0;
      blocks.visit(Summary::ListItem, [&](const QTextBlock &b) {
        if (i < index.items.size()) items.insert(b.position()+b.length()-1, index.items.at(i));
        ++i;
      });
      if (i != index.items.size()) items.clear();
    }
  }
  bool empty() const { return frames.isEmpty() && items.isEmpty(); }
  std::optional<Slice> item(int end) const {
    const int n = items.value(end, -1);
    if (n < 0) return {};
    return Slice{index.starts.at(n), index.starts.at(n+1)-1};
  }
  std::optional<Slice> cell(const QString &source, const SourceFormat::Origins &visible,
                            const QTextTable &table, const QTextTableCell &cell) const {
    const int edge = visible.original(table.firstPosition()-1);
    const int number = frames.value(edge, -1);
    if (number < 0 || !cell.isValid() || cell.rowSpan() != 1 || cell.columnSpan() != 1) return {};
    const auto grid = index.tables.at(number);
    if (grid.columns != table.columns() || grid.rows != table.rows()) return {};
    const int row = grid.first+cell.row()+int(cell.row() > 0);
    const int at = index.starts.at(row);
    const auto line = source.mid(at, index.starts.at(row+1)-1-at);
    auto cells = SourceFormat::tableCells(line);
    if (cells.size()+1 == grid.columns && SourceFormat::trailingEmptyCell(line))
      cells.append({int(line.lastIndexOf(u'|'))+1, int(line.size())});
    if (cells.size() != grid.columns) return {};
    auto [left, right] = cells.at(cell.column());
    const int padding = left;
    SourceFormat::trimCellPadding(line, left, right);
    if (left == right && right-padding > 1) left = right = padding+(right-padding)/2;
    return Slice{at+left, at+right};
  }
};
} // namespace Logical
