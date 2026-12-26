#pragma once
#include <QDir>
#include <functional>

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
bool write(const QString &file, const QDir &data, const Book &book, QString &error,
           const std::function<void(int)> &progress = {});
} // namespace Epub
