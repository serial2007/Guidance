#pragma once
#include "cli/cli.h"
#include "storage/mdstore.h"

namespace Cli {
QJsonObject editBody(const QJsonObject &r, QString &body, QString &rich, const Cache &cache);
void describeStyle(QJsonObject &result, const QString &file, const MdStore::FileStyle &style);
QJsonObject document(const QString &file, const QJsonObject &r, const Cache &cache, bool implicit = false);
} // namespace Cli
