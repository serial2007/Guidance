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

// Keep the newest renders. Other files (including in-progress atomic writes)
// are never candidates, even when the directory exceeds the budget.
inline void trimFormulas(const QDir &root, qint64 bytes = FormulaBytes, int files = FormulaFiles) {
  const auto cutoff = QDateTime::currentDateTimeUtc().addDays(-30);
  const auto entries = root.entryInfoList({"formula-*.svg", "formula-*.png"},
                                           QDir::Files | QDir::NoSymLinks, QDir::Time);
  for (const auto &entry : entries) {
    if (!legacyFormula("assets/" + entry.fileName()))
      continue;
    if (entry.lastModified() < cutoff || files <= 0 || entry.size() > bytes) {
      QFile::remove(entry.absoluteFilePath());
      continue;
    }
    bytes -= entry.size();
    --files;
  }
}

inline QString pathId(QString path) {
#ifdef Q_OS_WIN
  path = path.toCaseFolded();
#endif
  return QString::fromLatin1(QCryptographicHash::hash(path.toUtf8(), QCryptographicHash::Sha256).toHex());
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
