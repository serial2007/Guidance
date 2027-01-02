#pragma once
#include "document/markdownblocks.h"

namespace Markdown {
// A whole field owns the list markers of its paragraphs. An inline
// slice owns only its characters, never a second copy of the marker.
struct CellField final {
  static void append(QString &field, const QTextBlock &block, const QString &text, bool whole) {
    if (whole && block.textList()) {
      auto prefix = BlockWriter::listPrefix(block);
      if (block.length() == 1 && prefix.endsWith(' ')) prefix.chop(1);
      field += prefix;
    }
    field += text;
  }
  static void protect(QString &field, qsizetype at) {
    const auto ch = field.at(at);
    if (ch.isSpace())
      field.replace(at, 1, "&#" + LinkText::digits(ch.unicode()) + ";");
  }
  static void finish(QString &field, const QTextBlock &first) {
    // Only an authored list can supply an interactive task prefix.
    if (!first.textList() && SourceFormat::tableTaskPrefix(field))
      field.replace(field.indexOf('['), 1, "&#91;");
    // Protect the right edge first, while its position is still valid.
    if (field.size() > 1) protect(field,field.size()-1);
    if (!field.isEmpty()) protect(field,0);
  }
};
template<class Inline>
QString writeTable(QTextTable *table, Inline render) {
  const auto alignment = columnAlignment(table);
  QList<QStringList> rows;
  rows.reserve(table->rows());
  QHash<int,QString> literal;
  for (int row = 0; row < table->rows(); ++row) {
    QStringList fields(table->columns());
    const auto head=table->cellAt(row,0).firstCursorPosition().block();
    // A promoted row must participate in the header grammar. Preserve
    // its spelling as a quoted field, never replace the divider with it.
    if (row>0 && literalTableRow(head) && table->cellAt(row,0).columnSpan()==table->columns()) {
      literal.insert(row,head.text());
      rows.append(std::move(fields));
      continue;
    }
    for (int col = 0; col < table->columns(); ++col) {
      // GFM needs one field at every coordinate. A repair field is raw
      // source. Its display-only monospace face is never authored code.
      const auto cell = table->cellAt(row, col);
      if (cell.row() != row || cell.column() != col) continue;
      auto &field = fields[col];
      const auto first = cell.firstCursorPosition().block();
      const auto last=cell.lastCursorPosition().block();
      const auto end=last.next();
      for (auto block = first; block != end; block = block.next()) {
        if (block != first) field += "&#x2029;";
        if (code(block)) {
          field+=takeCellCode(block,last);
          continue;
        }
        if (sourceLine(block)) {
          field += RepairField::encode(block.text());
          continue;
        }
        CellField::append(field,block,render(block,alignment.at(col)),true);
      }
      CellField::finish(field,first);
    }
    rows.append(std::move(fields));
  }
  return SourceFormat::formatTable(rows, alignment, {}, literal);
}
} // namespace Markdown
