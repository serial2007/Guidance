#pragma once
#include <QStringList>

namespace Formula::TeX {
// Expansions are per document, in source order, before dispatching any
// parallel typesetting. The caller keeps the authored sources unchanged.
// Null signals an input error. Empty, non-null output is a valid declaration.
QStringList expand(const QStringList &expressions);
QString expand(const QString &expression);
} // namespace Formula::TeX
