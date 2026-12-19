#pragma once
#include <QtCore>
#include "document/sourceformat.h"

namespace Cli {
using Handler = std::function<QJsonObject(const QJsonObject &)>;
using Cache = std::function<QString(QString &, const SourceFormat::Origins &)>;
using Export = std::function<QJsonObject(const QJsonObject &, const QJsonArray &)>;
inline QJsonObject fail(const QString &message, int code = 1) {
  return {{"ok", false}, {"code", code}, {"error", message}};
}
inline QJsonObject success(QJsonObject result = {}) {
  result.insert("ok", true);
  return result;
}
inline QJsonObject missing() { return fail("词条不存在或不在当前可见范围内。", 3); }
int printVersion(bool json);
int run(const QStringList &args, const QString &defaultDir, const Handler &offline);
void listen(QObject *owner, Handler handle);
QJsonObject notebook(const QJsonObject &request, const Cache &cache, const Export &exportBook);
} // namespace Cli
