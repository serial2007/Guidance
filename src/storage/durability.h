#pragma once
#include <QtCore>

namespace MdStore {
// Call before opening a book, before acquiring editor or index locks.
bool recover(const QDir &book, QString &error);
// History is local to a notebook and a physical file. Results are newest first.
QJsonArray history(const QDir &book, const QString &absoluteFile, QString &error);
bool clearHistory(const QDir &book, const QString &absoluteFile, QString &error);
// A caller already checking text and style can supply its text hash to check
// just the persisted hashes and versions without rereading untracked files.
bool verifyFile(const QDir &book, const QString &absoluteFile, QString &error,
                const QByteArray &knownRevision = {});
// The caller enforces notebook permissions and holds the document write lock.
// Empty revisions mean that the corresponding file must be absent.
bool restoreVersion(const QDir &book, const QString &absoluteFile, const QString &id,
                    const QByteArray &expectedTextRevision, const QByteArray &expectedHtmlRevision,
                    QString &error);
} // namespace MdStore
