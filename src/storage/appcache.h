#pragma once
#include <QtCore>

namespace AppCache {
inline QString directory(const QString &name) {
  const auto root = QStandardPaths::writableLocation(QStandardPaths::CacheLocation);
  if (root.isEmpty())
    return {};
  const auto path = QDir(root).filePath(name);
  const QFileInfo info(path);
  if (info.isSymLink() || info.isJunction() || !QDir().mkpath(path))
    return {};
  return path;
}

inline bool legacyFormula(const QString &name) {
  static const QRegularExpression pattern(
      R"(^assets/formula-(?:svg-[0-9a-f]{40}\.svg|[mt]-[0-9a-f]{40}\.png)$)");
  return pattern.match(name).hasMatch();
}

inline constexpr qint64 FormulaBytes = 64LL << 20;
inline constexpr int FormulaFiles = 4096;

// Evict cold entries in batches. Rejecting an oversized value must never
// flush a useful working set. QCache owns (and deletes) rejected pointers.
template<class T>
inline void retain(QCache<QString, T> &cache, const QString &key, T *value, qsizetype cost) {
  const auto high = cache.maxCost();
  if (cost <= high && cache.totalCost() + cost > high) {
    cache.remove(key);
    cache.setMaxCost(qMax<qsizetype>(0, high * 3 / 4 - cost));
    cache.setMaxCost(high);
  }
  cache.insert(key, value, cost);
}

struct Usage {
  qint64 bytes = 0;
  int files = 0;
};

// Only discard generated files. In-progress writes, symlinks and unrelated
// files in the same directory must survive even when over budget.
enum class Generated { Formula, Grammar };
inline Usage trimGenerated(const QDir &root, Generated kind, qint64 bytes = FormulaBytes, int files = FormulaFiles) {
  QLockFile cleanup(root.filePath(".trim.lock"));
  cleanup.setStaleLockTime(0);
  if (!cleanup.tryLock())
    return {bytes, files}; // A different process is reconciling this directory.
  const auto cutoff = QDateTime::currentDateTimeUtc().addDays(-30);
  const auto removeUnchanged = [](const QFileInfo &file) {
    const QFileInfo now(file.filePath());
    return !now.isSymLink() && now.size() == file.size() && now.lastModified() == file.lastModified() &&
           QFile::remove(file.filePath());
  };
  const QStringList patterns = kind == Generated::Formula ? QStringList{"formula-*.svg", "formula-*.png"}
                                                          : QStringList{"grammar-*.json"};
  auto entries = root.entryInfoList(patterns, QDir::Files | QDir::NoSymLinks, QDir::Unsorted);
  static const QRegularExpression grammarName(R"(^grammar-[0-9a-f]{64}\.json$)");
  Usage usage;
  entries.removeIf([&](const QFileInfo &entry) {
    if (kind == Generated::Formula ? !legacyFormula("assets/" + entry.fileName())
                                   : !grammarName.match(entry.fileName()).hasMatch())
      return true;
    if ((entry.lastModified() < cutoff || entry.size() > bytes) && removeUnchanged(entry))
      return true;
    usage.bytes += entry.size();
    ++usage.files;
    return false;
  });
  if (usage.bytes > bytes || usage.files > files) {
    const auto targetBytes = usage.bytes > bytes ? bytes * 3 / 4 : bytes;
    const auto targetFiles = usage.files > files ? qMax(1, files * 3 / 4) : files;
    std::sort(entries.begin(), entries.end(), [](const auto &a, const auto &b) {
      return a.lastModified() < b.lastModified();
    });
    for (const auto &entry : std::as_const(entries)) {
      if (usage.bytes <= targetBytes && usage.files <= targetFiles)
        break;
      if (removeUnchanged(entry)) {
        usage.bytes -= entry.size();
        --usage.files;
      }
    }
  }
  return usage;
}

inline Usage trimFormulas(const QDir &root, qint64 bytes = FormulaBytes, int files = FormulaFiles) {
  return trimGenerated(root, Generated::Formula, bytes, files);
}

// Count committed writes, not queue wakeups. A replacement only overestimates
// usage, so the next threshold check will simply reconcile it with disk.
template<Generated Kind>
inline void accountGenerated(const QDir &root, qint64 written) {
  static QMutex mutex;
  static QString previous;
  static Usage usage, delta;
  QMutexLocker guard(&mutex);
  delta.bytes += written;
  ++delta.files;
  usage.bytes += written;
  ++usage.files;
  if (!written || previous != root.absolutePath() ||
      usage.bytes > FormulaBytes || usage.files > FormulaFiles ||
      delta.files >= 512 || delta.bytes >= (8 << 20)) {
    previous = root.absolutePath();
    usage = trimGenerated(root, Kind);
    delta = {};
  }
}

inline void accountFormula(const QDir &root, qint64 written) {
  accountGenerated<Generated::Formula>(root, written);
}

// Only use this identity for comparisons and local state. Keep the original
// spelling for display, filesystem access and portable notebook metadata.
inline QString pathKey(QString path) {
#ifdef Q_OS_WIN
  return path.toCaseFolded();
#else
  return path;
#endif
}
inline bool samePath(const QString &a, const QString &b) {
  return a == b || pathKey(a) == pathKey(b);
}
inline QString pathId(const QString &path) {
  return QString::fromLatin1(QCryptographicHash::hash(pathKey(path).toUtf8(), QCryptographicHash::Sha256).toHex());
}

// A single line has no newline bytes from which to infer a preference.
// Only an explicit CRLF preference needs a local file. Bind it to the
// current content so reusing a path does not affect another document.
inline QString endingFile(const QString &path) {
  const auto base = QStandardPaths::writableLocation(QStandardPaths::CacheLocation);
  if (path.isEmpty() || base.isEmpty())
    return {};
  return QDir(base).filePath("line-endings/" + pathId(QFileInfo(path).absoluteFilePath()) + ".crlf");
}
inline QString ending(const QString &path, const QByteArray &revision) {
  QFile file(endingFile(path));
  if (!revision.isEmpty() && !file.fileName().isEmpty() && !QFileInfo(file).isSymLink() &&
      file.open(QIODevice::ReadOnly) && file.read(65) == revision)
    return QStringLiteral("CRLF");
  return {};
}
inline void rememberEnding(const QString &path, const QByteArray &revision, const QString &body,
                           const QString &ending) {
  const auto name = endingFile(path);
  if (name.isEmpty() || revision.isEmpty() || QFileInfo(name).isSymLink())
    return;
  if (ending != "CRLF" || body.contains('\n') || body.contains('\r')) {
    QFile::remove(name);
    return;
  }
  if (directory("line-endings").isEmpty())
    return;
  QSaveFile file(name);
  if (file.open(QIODevice::WriteOnly) && file.write(revision) == revision.size())
    file.commit();
}

inline QString lockPath(const QString &target) {
  const QFileInfo file(target);
  const auto parent = file.absoluteDir().canonicalPath();
  if (parent.isEmpty())
    return {};
  // A new file and its later atomic replacements must all share a lock,
  // including when the parent was reached through a symlink.
  const auto canonical = file.exists() ? file.canonicalFilePath() : QDir(parent).filePath(file.fileName());
  const auto root = directory("locks");
  if (canonical.isEmpty() || root.isEmpty())
    return {};
  const QFileInfo lock(QDir(root), pathId(canonical) + ".lock");
  return lock.isSymLink() || lock.isJunction() ? QString() : lock.filePath();
}

inline void reapLocks() {
  const auto root = directory("locks");
  if (root.isEmpty())
    return;
  static const QRegularExpression name(R"(^[0-9a-f]{64}\.lock$)");
  for (const auto &file : QDir(root).entryInfoList({"*.lock"}, QDir::Files | QDir::NoSymLinks)) {
    if (!name.match(file.fileName()).hasMatch())
      continue;
    QLockFile lock(file.absoluteFilePath());
    lock.setStaleLockTime(0);
    // Only the owner or a process that successfully reclaimed a dead
    // owner's lock may remove it. QLockFile releases it on destruction.
    lock.tryLock();
  }
}

inline QString snapshotPrefix(const QDir &notebook) {
  return pathId(notebook.canonicalPath()) + "-";
}

// Lock before creating the directory and release after removing it. Another
// window can then safely retry an interrupted creation or failed cleanup.
class Snapshot {
public:
  Snapshot(const QDir &root, const QDir &notebook)
      : path_(root.filePath(snapshotPrefix(notebook) + QUuid::createUuid().toString(QUuid::Id128))),
        lock_(path_ + ".lock") {
    lock_.setStaleLockTime(0);
    if (!lock_.tryLock() || !QDir().mkdir(path_, QFileDevice::ReadOwner |
                                                  QFileDevice::WriteOwner | QFileDevice::ExeOwner))
      path_.clear();
  }
  ~Snapshot() {
    if (!path_.isEmpty())
      QDir(path_).removeRecursively();
  }
  QString path() const { return path_; }

private:
  QString path_;
  QLockFile lock_;
};

inline void reapSnapshots(const QDir &root) {
  static const QRegularExpression session(R"(^([0-9a-f]{64}-[0-9a-f]{32})(?:\.lock)?$)");
  QSet<QString> sessions;
  for (const auto &name : root.entryList(QDir::Dirs | QDir::Files | QDir::NoSymLinks)) {
    const auto match = session.match(name);
    if (match.hasMatch())
      sessions.insert(root.filePath(match.captured(1)));
  }
  for (const auto &path : std::as_const(sessions)) {
    if (QFileInfo(path + ".lock").isSymLink())
      continue;
    QLockFile lock(path + ".lock");
    lock.setStaleLockTime(0);
    if (!lock.tryLock())
      continue;
    const QFileInfo dir(path);
    if (dir.isDir() && !dir.isSymLink() && !dir.isJunction())
      QDir(dir.filePath()).removeRecursively();
  }
}
} // namespace AppCache
