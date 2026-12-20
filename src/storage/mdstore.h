#pragma once
#include <QtCore>
#include <optional>

namespace MdStore {
constexpr qint64 MaxBytes = 64LL << 20;
QRegularExpressionMatchIterator imageLinks(const QString &body);
QByteArray hash(const QByteArray &bytes);
bool readBytes(const QString &path, QByteArray &bytes);
inline constexpr auto Version = GUIDANCE_FORMAT_VERSION;
bool readIndex(const QString &path, QJsonArray &items, QByteArray *revision = nullptr,
               QString *version = nullptr, const QJsonArray *previous = nullptr,
               const QString &visibleDirectory = {});
QString atlasMetadata(const QString &file);
QString allocateAtlas(const QDir &book, const QString &base, const QSet<QString> &used);
bool mergeIndex(const QJsonArray &base, QJsonArray &local, const QJsonArray &disk);
using WriteLock = std::shared_ptr<QLockFile>;
WriteLock tryWriteLock(const QString &path);
WriteLock tryIndexLock(const QDir &dir);
QString richFile(const QString &file);
QString entryBaseName(const QString &title);
QString allocateEntryFile(const QString &base, const QSet<QString> &used,
                          const QString &folder = QStringLiteral("main"));
QString childFolder(const QString &parentFile, bool atlasParent);
QString notebookForFile(const QString &file, const QString &current = {});
bool prepareFolder(const QDir &dir, const QString &folder);
bool discover(const QDir &dir, QJsonArray &items);
bool readAtlas(const QDir &dir, const QJsonObject &ref, QJsonArray &items, QSet<QString> &ids,
               QByteArray *digest = nullptr);
bool copyAssets(const QDir &from, const QDir &to, const QString &body, QString &error);
bool readEntry(const QDir &dir, const QString &file, QString &body,
               QString &rich, bool &bom, QByteArray &revision);
// Entries and standalone files share a sibling HTML document keyed to the text
// revision. Track both revisions to detect concurrent window edits.
struct FileStyle {
  QString html;
  QByteArray revision;
  QString problem;
  QString version;
};
FileStyle readFileStyle(const QString &file, const QByteArray &textRevision);
QByteArray styleHeader(const QByteArray &textRevision);
bool validStyle(const QString &html);
class SaveBatch {
  struct Change {
    QString path;
    std::optional<QByteArray> before, after;
  };
  QList<Change> changes;
  QList<WriteLock> metadataLocks;
  QStringList createdFolders;

public:
  ~SaveBatch();
  bool prepareDirectory(const QDir &dir, const QString &folder);
  bool stageIndex(const QDir &dir, const QJsonArray &items, const QByteArray &expected,
                  QString &error, QByteArray *next = nullptr);
  bool stage(const QString &path, std::optional<QByteArray> bytes,
             QString &error, const QByteArray *expected = nullptr);
  bool stageFileStyle(const QString &file, const QByteArray &textRevision,
                      FileStyle &style, QString &error);
  bool stageEntry(const QDir &dir, const QString &file, const QString &body,
                  const QString &rich, bool bom, QByteArray &revision,
                  QString &error);
  bool commit(QString &error);
};
bool writeBytes(const QString &path, const QByteArray &data,
                QString *error = nullptr);
bool snapshot(const QDir &from, const QDir &to, const QSet<QString> &files,
              QString &error,
              const QHash<QString, QByteArray> *expected = nullptr);
void removeEntry(const QDir &dir, const QString &file,
                 const QByteArray &revision);
bool validPath(const QString &file);
bool safeParents(const QDir &dir, const QString &file);
QString snapshotName(const QString &file);
QString mountPath(const QDir &dir, const QString &link);
bool discoverEntries(const QDir &dir, const QJsonObject &atlas, const QJsonArray &saved,
                     QJsonArray &items, QSet<QString> &ids);
bool validRoot(const QDir &book, const QString &path);
bool setMount(const QDir &dir, QJsonObject &row, const QString &destination, bool create, QString &error);
bool readContent(const QDir &dir, const QJsonObject &item, QString &body, QString &rich,
                 bool &bom, QByteArray &revision);
void rebaseLinks(QString &text, const QDir &from, const QDir &to, bool html = false);
} // namespace MdStore
