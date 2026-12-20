#pragma once
#include <QDir>
#include <QJsonObject>

namespace MdStore {
// Export a disk snapshot. Callers with pending document edits must save first.
bool exportPortable(const QDir &book, const QString &destination, bool includePrivate,
                    QString &error, QJsonObject *report = nullptr);
}
