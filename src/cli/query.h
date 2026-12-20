#pragma once
#include <QtCore>
#include "storage/fulltext.h"

namespace Cli {
// Results are paged by occurrence, not by source file.
class Query {
public:
  Query(const QDir &dir, const QJsonObject &request, const QString &target);
  bool scan(const QJsonObject &entry);
  QJsonObject result();
private:
  bool add(QJsonObject row);
  QDir dir;
  QJsonObject request;
  QString command, target;
  FullText::Matcher pattern;
  std::unique_ptr<FullText::Reader> reader;
  QMap<QString, int> tags;
  QJsonArray items;
  QJsonObject error;
  int offset, limit, seen = 0;
};

QJsonObject taskEdit(const QJsonObject &request, QString &body);
QJsonObject readLines(const QJsonObject &request, const QString &body);
} // namespace Cli
