#pragma once
#include "document/markdownblocks.h"

namespace Markdown {
template<class Inline>
QString writeTable(QTextTable *table, Inline render) {
  const auto alignment = columnAlignment(table);
  QList<QStringList> rows;
  rows.reserve(table->rows());
  QHash<int,QString> literal;
  for (int row = 0; row < table->rows(); ++row) {
    QStringList fields(table->columns());
    const auto head=table->cellAt(row,0).firstCursorPosition().block();
    if (literalTableRow(head)) {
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
        if (block.textList()) {
          auto prefix = BlockWriter::listPrefix(block);
          if (block.length() == 1 && prefix.endsWith(' ')) prefix.chop(1);
          field += prefix;
        }
        field += render(block, alignment.at(col));
      }
      // Preserve literal checkbox labels across export and reimport.
      if (!first.textList() && SourceFormat::tableTaskPrefix(field))
        field.replace(field.indexOf('['), 1, "&#91;");
      // Protect actual edge whitespace before adding the column padding.
      // A single escaped unit at each end also preserves interior spaces.
      auto protect = [&](qsizetype at) {
        const auto ch = field.at(at);
        if (ch.isSpace())
          field.replace(at, 1, "&#" + QString::number(ch.unicode()) + ";");
      };
      if (field.size() > 1) protect(field.size() - 1);
      if (!field.isEmpty()) protect(0);
    }
    rows.append(std::move(fields));
  }
  return SourceFormat::formatTable(rows, alignment, {}, literal);
}
} // namespace Markdown
