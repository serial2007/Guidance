#pragma once
#include <QStringList>

namespace SourceFormat {
// Empty marker = unspecified, L/C/R = explicit Markdown alignment.
struct TableLayout {
  QString alignment;
  int blankLines;
};
using Columns = QList<TableLayout>;
QString format(const QString &text, bool formulas = false,
               const Columns &alignments = {}, int first = 0, int last = -1);
QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak = {});
}
