#pragma once
#include "document/sourceformat.h"
#include "document/fenceboundary.h"
#include "editor/blocksummary.h"

namespace Logical {
// This is the immutable correspondence at the last import/commit, not
// navigation data. Keys are surviving body positions, never screen rows,
// equal neighbouring text, live Qt object addresses or current table ranks.
class BodyOwners final {
  SourceFormat::BlockSources index;
  QHash<int, int> frames, items;
  QVector<int> frameEdges;
public:
  struct Slice { int first, last; };
  struct Line { Slice body, raw; };
private:
  QVector<Line> lines;
  // Record ordinal pairs only where every nonempty body line has exactly
  // one source row. The actual row is checked again at the insertion seam.
  // In particular, a repeated line cannot borrow an equal neighbour.
  void bindLines(QStringView raw, QStringView body) {
    lines.clear();
    auto next = [](QStringView input, int &at) -> std::optional<Slice> {
      while (at < input.size()) {
        const int start = at;
        const int lf = int(input.indexOf(u'\n', start));
        const int end = lf < 0 ? int(input.size()) : lf;
        at = end+1;
        if (end > start) return Slice{start, end};
      }
      return {};
    };
    int x = 0, y = 0;
    int delimiter = 0;
    while (auto left = next(raw, x)) {
      const auto line = raw.sliced(left->first, left->last-left->first);
      // A fence contributes its contents but not its delimiters to the
      // logical line rank. Never drop a literal fence inside a longer one.
      const int previous = delimiter;
      RawCode::FenceBoundary::read(line).consume(delimiter);
      if (previous != delimiter) continue;
      const auto right = next(body, y);
      if (!right) { lines.clear(); return; }
      lines.append({*right, *left});
    }
    if (next(body, y)) lines.clear();
  }
public:
  std::optional<Line> lineAt(int body) const {
    const auto it = std::lower_bound(lines.cbegin(), lines.cend(), body,
        [](const Line &line, int pos) { return line.body.last < pos; });
    if (it == lines.cend() || body < it->body.first) return {};
    return *it;
  }
  void bind(const QString &source, QTextDocument *doc, const BlockSummary &blocks, QStringView body) {
    frames.clear();
    frameEdges.clear();
    items.clear();
    index = {};
    const auto tables = Markdown::tables(doc);
    lines.clear();
    if (tables.isEmpty()) bindLines(source, body);
    const bool lists = blocks.current(doc) && blocks.any(Summary::ListItem);
    if (!lists && tables.isEmpty()) return;
    index = SourceFormat::blockSources(source);
    if (index.tables.size() == tables.size()) {
      frameEdges.fill(-1, tables.size());
      for (int i = 0; i < tables.size(); ++i) {
        const auto *t = tables.at(i);
        const auto grid = index.tables.at(i);
        if (t->rows() == grid.rows && t->columns() == grid.columns) {
          frameEdges[i] = t->firstPosition()-1;
          frames.insert(t->firstPosition()-1, i);
        }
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
  struct Grid { int ordinal, start; };
  // Only an unchanged snapshot can use these original coordinates. The
  // caller verifies the live frame again before navigating to a cell.
  int originalFrameEdge(int sourceRow) const {
    if (frameEdges.isEmpty()) return -1;
    const auto it = std::upper_bound(index.tables.cbegin(), index.tables.cend(), sourceRow,
        [](int row, const auto &table) { return row < table.first; });
    if (it == index.tables.cbegin() || sourceRow > (it-1)->first + (it-1)->rows) return -1;
    return frameEdges.at(it-index.tables.cbegin()-1);
  }
  std::optional<Grid> frame(int original, const QTextTable &table) const {
    const int number = frames.value(original, -1);
    if (number < 0) return {};
    const auto grid = index.tables.at(number);
    if (grid.columns != table.columns() || grid.rows != table.rows()) return {};
    return Grid{number, index.starts.at(grid.first)};
  }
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
