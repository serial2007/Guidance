#pragma once

#include <QTextBlock>
#include <QTextLayout>

namespace CodeSyntax {
QStringList languages();
// Return -1 to let the original Markdown highlighter handle this line.
int highlight(QTextBlock block, const QString &text, const QTextCharFormat &base,
              QList<QTextLayout::FormatRange> &ranges);
}
