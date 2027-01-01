#pragma once
#include <QtCore>
#include "document/editversion.h"
#include <functional>
#include <optional>

namespace MdStore {
// Size of an entire library, independent of the limits on a single import or CLI page.
inline constexpr int MaxLibraryNodes = 1'100'000;
// Import and batch-response budgets only. Never cap document I/O here.
constexpr qint64 MaxBytes = 64LL << 20;
QSet<QString> imageAssets(const QString &body);
QByteArray hash(const QByteArray &bytes);
// Synchronous observers count bytes, including any BOM and line endings.
// They must not re-enter storage or modify a transaction being observed.
using ByteProgress = std::function<void(qint64 done, qint64 total)>;
bool readBytes(const QString &path, QByteArray &bytes, const ByteProgress &progress = {});
inline constexpr auto Version = GUIDANCE_FORMAT_VERSION;
bool readIndex(const QString &path, QJsonArray &items, QByteArray *revision = nullptr,
               QString *version = nullptr, const QJsonArray *previous = nullptr,
               const QString &visibleDirectory = {});
inline constexpr auto MetadataDir = "assets/guidance";
bool hasAtlas(const QDir &dir, const QString &file);
bool isMetadata(const QString &name);
QSet<QString> metadataFiles(const QDir &dir, const QJsonArray &items);
QJsonArray mountReferences(const QDir &dir, const QJsonObject &index);
bool readAtlasMetadata(const QDir &dir, const QString &file, QJsonObject &atlas, QJsonArray &pages);
QString allocateAtlas(const QDir &book, const QString &base, const QSet<QString> &used);
bool mergeIndex(const QJsonArray &base, QJsonArray &local, const QJsonArray &disk);
void resolvePaths(QJsonArray &items);
using WriteLock = std::shared_ptr<QLockFile>;
WriteLock tryWriteLock(const QString &path);
WriteLock tryIndexLock(const QDir &dir);
QString richFile(const QString &file);
const QStringList &documentFilters();
bool supportedDocument(const QString &path);
QString documentName(const QString &name);
inline bool markdownDocument(const QString &path) {
  const auto suffix = QFileInfo(path).suffix().toLower();
  return suffix.isEmpty() || (suffix != "txt" && suffix != "text" && suffix != "log" && supportedDocument(path));
}
QString documentTitle(const QString &path);
inline QString titleKey(const QString &title) {
  return title.trimmed().normalized(QString::NormalizationForm_C).toCaseFolded();
}
inline QString availableTitle(const QString &title, const QSet<QString> &used) {
  const QString base = title.trimmed().isEmpty() ? QStringLiteral("未命名") : title.trimmed();
  QString candidate = base;
  for (int i = 2; used.contains(titleKey(candidate)); ++i)
    candidate = base + " " + QString::number(i);
  return candidate;
}
QString exportBaseName(const QString &title);
QString entryBaseName(const QString &title);
QString allocateEntryFile(const QString &base, const QSet<QString> &used,
                          const QString &folder = QStringLiteral("main"), const QString &original = {});
QString childFolder(const QString &parentFile, bool atlasParent);
QString notebookForFile(const QString &file, const QString &current = {});
bool prepareFolder(const QDir &dir, const QString &folder);
bool discover(const QDir &dir, QJsonArray &items);
bool readAtlas(const QDir &dir, const QJsonObject &ref, QJsonArray &items, QSet<QString> &ids,
               QByteArray *digest = nullptr);
bool copyAssets(const QDir &from, const QDir &to, const QString &body, QString &error);
bool readEntry(const QDir &dir, const QString &file, QString &body,
               QString &rich, bool &bom, QByteArray &revision, const ByteProgress &progress = {});
// Read-only compatibility with signed sibling HTML from older releases.
struct FileStyle {
  QString html;
  QByteArray revision;
  QString problem;
  QString version;
};
FileStyle readFileStyle(const QString &file, const QByteArray &textRevision);
FileStyle decodeFileStyle(const QByteArray &bytes, const QByteArray &textRevision);
bool mergeLegacy(QString &body, const QString &rich, QString &error);
bool validStyle(const QString &html);
// A user removal goes to the system trash. After a move the surviving
// destination already owns the data. Rollback also retires temporary
// creations, never by interpreting them as a new user request.
enum class Removal { Internal, Relocated, Trash };
[[nodiscard]] inline bool recycle(const QString &path) {
  return QFile::moveToTrash(path);
}
class SaveBatch {
  struct Change {
    QString path;
    std::optional<QByteArray> before, after;
    Removal removal = Removal::Internal;
  };
  QList<Change> changes;
  QList<WriteLock> metadataLocks;
  QStringList createdFolders;
  QString notebook;
  friend struct FolderMove;
  friend bool snapshot(const QDir &, const QDir &, const QSet<QString> &, QString &,
                       const QHash<QString, QByteArray> *, bool);
  friend bool restoreVersion(const QDir &, const QString &, const QString &,
                             const QByteArray &, const QByteArray &, QString &);
  bool stageRaw(const QString &, std::optional<QByteArray>, QString &, const QByteArray *,
                Removal = Removal::Internal);

public:
  ~SaveBatch();
  void setNotebook(const QDir &book) { notebook = book.absolutePath(); }
  bool prepareDirectory(const QDir &dir, const QString &folder);
  bool stageIndex(const QDir &dir, const QJsonArray &items, const QByteArray &expected,
                  QString &error, QByteArray *next = nullptr, const QSet<QString> &moved = {});
  bool stage(const QString &path, const SourceEdit::Encoded &payload,
             QString &error, const QByteArray *expected = nullptr) {
    return stageRaw(path, payload.bytes(), error, expected);
  }
  bool remove(const QString &path, std::nullopt_t, QString &error, const QByteArray *expected = nullptr,
              Removal removal = Removal::Trash) {
    return stageRaw(path, std::nullopt, error, expected, removal);
  }
  bool stageAuxiliary(const QString &, std::optional<QByteArray>, QString &, const QByteArray * = nullptr);
  bool retireStyle(const QString &file, const FileStyle &style, QString &error);
  bool stageEntry(const QDir &dir, const QString &file, const SourceEdit::Version &body,
                  bool bom, QByteArray &revision,
                  QString &error);
  bool commit(QString &error, const ByteProgress &writing = {}, const ByteProgress &checking = {});
};
static_assert(!std::is_invocable_v<decltype(&SaveBatch::stage), SaveBatch &, const QString &,
                                   QByteArray, QString &, const QByteArray *> &&
              !std::is_invocable_v<decltype(&SaveBatch::stageEntry), SaveBatch &, const QDir &,
                                   const QString &, QString, bool, QByteArray &, QString &>,
              "Document saves require a published version, never caller-supplied bytes");
bool writeBytes(const QString &path, const QByteArray &data,
                QString *error = nullptr, const ByteProgress &progress = {});
bool snapshot(const QDir &from, const QDir &to, const QSet<QString> &files,
              QString &error,
              const QHash<QString, QByteArray> *expected = nullptr, bool append = false);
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
QString defaultAtlasFolder(const QDir &book, const QString &title);
bool relocateAtlas(const QDir &book, const QJsonObject &atlas, const QJsonArray &items,
                   const QByteArray &revision, const QString &target, bool restore, QString &error);
void rebaseLinks(QString &text, const QDir &from, const QDir &to, bool html = false);
} // namespace MdStore
