#pragma once
#include <QTemporaryFile>

namespace PdfOutline {
struct Mark {
  QString title;
  int parent, page;
  qreal top; // PDF points, measured from the bottom of the page
};
bool save(QTemporaryFile &pdf, const QString &path, const QList<Mark> &marks);
} // namespace PdfOutline
