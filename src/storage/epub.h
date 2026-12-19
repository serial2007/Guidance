#pragma once
#include <QDir>

namespace Epub {
struct Section {
  QString title, body, rich;
  int parent = -1;
  QString directory;
};
struct Book {
  Section front;
  QList<Section> chapters;
};
bool read(const QString &file, const QDir &data, Book &book, QString &error);
bool write(const QString &file, const QDir &data, const Book &book, QString &error);
} // namespace Epub
