#pragma once

#include <QTextBlock>
#include <QTextLayout>

namespace CodeSyntax {
QStringList languages();
// One color per UTF-16 unit, or an empty vector for the native fallback.
QVector<QColor> colors(const QString &language, const QString &code);
// Return -1 to let the original Markdown highlighter handle this line.
int highlight(QTextBlock block, const QString &text, const QTextCharFormat &base,
              QList<QTextLayout::FormatRange> &ranges);
}
