#pragma once
#include <QHash>
#include <QString>
#include <QTextTable>

namespace TableCss {
// Standard CSS next to a GFM table. The style element's ID and the adjacent
// sibling selector bind the rules to that table even if earlier tables move.
QHash<int, QString> extract(QString &markdown);
void apply(QTextTable *table, const QString &rules);
bool sameLayout(QTextTable *a, QTextTable *b);
void insert(QString &markdown, const QList<QTextTable *> &tables);
}
