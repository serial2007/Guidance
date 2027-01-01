#include "storage/revisionguard.h"
#include "storage/durability.h"
#include "storage/appcache.h"
#include "storage/mdstore.h"
#include "storage/byteio.h"

namespace MdStore {
namespace {
using Bytes = std::optional<QByteArray>;
constexpr int MaxVersions = 20;
constexpr qint64 MaxHistoryBytes = 128LL << 20;

bool fail(QString &error, const QString &message) {
  error = message;
  return false;
}

bool present(const QFileInfo &info) {
  return info.exists() || info.isSymLink() || info.isJunction();
}

// Freeze the physical parent selected at staging time. Never follow a new
// symlink/junction if a directory was replaced after an interrupted save.
QString physical(const QString &file) {
  const QFileInfo info(file);
  const auto parent = info.absoluteDir().canonicalPath();
  if (parent.isEmpty() || info.fileName().isEmpty() || info.isSymLink() || info.isJunction() ||
      file.contains(QChar::Null) || (info.exists() && !info.isFile()))
    return {};
  return QDir(parent).filePath(info.fileName());
}

QString revision(const Bytes &data) {
  return data ? QString::fromLatin1(hash(*data)) : QStringLiteral("");
}

bool readOptional(const QString &path, Bytes &data, const ByteProgress &progress = {}) {
  data.reset();
  return !present(QFileInfo(path)) || readBytes(path, data.emplace(), progress);
}

// Count the document payload exactly once per phase. Backups, sidecars,
// the final conflict check and rollback are deliberately not progress.
struct DocumentBytes {
  const ByteProgress &report;
  qint64 total = 0, offset = 0;
  void add(const QString &path, const Bytes &body) {
    if (report && body && supportedDocument(path)) total += body->size();
  }
  void start() const { if (total) report(0, total); }
  ByteProgress next(const QString &path, const Bytes &body) {
    if (!total || !body || body->isEmpty() || !supportedDocument(path)) return {};
    const auto base = offset;
    offset += body->size();
    return [this, base, size = body->size()](qint64 n, qint64 actual) {
      if (actual == size && n && base+n < total) report(base+n, total);
    };
  }
  // A completed transfer need not mean that the transaction committed.
  void finish() const { if (total) report(total, total); }
};

bool validHash(const QString &value) {
  static const QRegularExpression digest("\\A[0-9a-f]{64}\\z");
  return digest.match(value).hasMatch();
}

QByteArray checksum(const QByteArray &body, const QByteArray &key) {
  if (key.isEmpty())
    return hash(body);
  return QMessageAuthenticationCode::hash(body, key, QCryptographicHash::Sha256).toHex();
}

QByteArray encode(const QJsonObject &object, const QByteArray &key = {}) {
  const auto body = QJsonDocument(object).toJson(QJsonDocument::Compact);
  return checksum(body, key) + '\n' + body;
}

bool decode(const QString &path, QJsonObject &object, QString &error, const QByteArray &key = {}) {
  QByteArray bytes;
  if (readBytes(path, bytes) && bytes.size() > 65 && bytes[64] == '\n' &&
      checksum(bytes.mid(65), key) == bytes.left(64)) {
    object = QJsonDocument::fromJson(bytes.mid(65)).object();
    if (!object.isEmpty())
      return true;
  }
  return fail(error, "本机恢复记录损坏，已保留：" + path);
}

bool privateDirectory(const QString &path, QString &error) {
  constexpr auto permissions = QFileDevice::ReadOwner | QFileDevice::WriteOwner | QFileDevice::ExeOwner;
  const QFileInfo info(path);
  if (info.isSymLink() || info.isJunction() ||
      (!info.isDir() && !QDir().mkdir(path, permissions) && !QFileInfo(path).isDir()))
    return fail(error, "无法安全访问本机恢复目录：" + path);
  return true;
}

bool apply(const QString &path, const Bytes &expected, const Bytes &next, QString &error,
           const ByteProgress &progress = {}, Removal removal = Removal::Internal) {
  RevisionGuard tx(expected);
  Bytes current;
  if (physical(path) != path || !readOptional(path, current) || current != tx.read())
    return fail(error, "文件已被外部修改：" + path);
  return std::move(tx).commit(current, next, [&](const Bytes &data) {
    if (!data) {
      // The journal contains the original bytes. If the trash is not
      // available, use the normal transaction rollback, never unlink.
      if (removal == Removal::Trash)
        return recycle(path) || fail(error, "无法移入系统回收站：" + path);
      if (QFile::remove(path))
        return true;
      return fail(error, "无法删除：" + path);
    }
    if (expected)
      return writeBytes(path, *data, &error, progress);
    // Never replace a new name taken by another editor after the comparison.
    QTemporaryFile output(QFileInfo(path).absolutePath() + "/.save-XXXXXX");
    if (!output.open() || !ByteIO::write(output, *data, progress) ||
        !output.flush() || !output.rename(path))
      return fail(error, "无法创建：" + path + "\n" + output.errorString());
    output.setAutoRemove(false);
    return true;
  });
}

QString document(const QString &path) {
  return path.endsWith(".html", Qt::CaseInsensitive) && supportedDocument(path.chopped(5))
             ? path.chopped(5) : path;
}

// A private, per-notebook write-ahead undo log. Catalogs participate in the
// same transaction as the files. Their immutable blobs double as undo data.
class Store {
  std::unique_ptr<QLockFile> lock;
  QString bookId;
  QDir root;

  // Mounted targets may lie outside the notebook. Accept their absolute
  // paths only from an authenticated journal created by this local store.
  bool journalKey(QByteArray &key, bool create, QString &error) const {
    const auto path = root.filePath("journal.key");
    if (create && !present(QFileInfo(path))) {
      key = QUuid::createUuid().toRfc4122() + QUuid::createUuid().toRfc4122();
      return writeBytes(path, key, &error);
    }
    return (readBytes(path, key) && key.size() == 32) ||
           fail(error, "本机恢复密钥缺失或损坏：" + path);
  }

public:
  QString journal() const { return root.filePath("pending"); }
  QDir folder(const QString &path) const {
    return QDir(root.filePath(AppCache::pathId(document(path))));
  }
  QString catalog(const QString &path) const { return folder(path).filePath("catalog"); }

  bool open(const QDir &book, QString &error, bool onlyRecovery = false,
            const QString &checkCatalog = {}) {
    error.clear();
    const auto local = QStandardPaths::writableLocation(QStandardPaths::AppLocalDataLocation);
    if (local.isEmpty())
      return fail(error, "没有本机应用数据目录。");
    if (!book.exists())
      return onlyRecovery || fail(error, "笔记本目录不存在：" + book.absolutePath());
    const auto canonical = book.canonicalPath();
    if (canonical.isEmpty())
      return fail(error, "无法定位笔记本目录：" + book.absolutePath());
    bookId = AppCache::pathId(canonical);
    const auto base = QDir(local).filePath("durability");
    root = QDir(QDir(base).filePath(bookId));
    const auto guard = root.filePath("transaction.lock");
    if (onlyRecovery && !present(QFileInfo(guard)) && !present(QFileInfo(journal())))
      return true;
    if (!checkCatalog.isEmpty() && !present(QFileInfo(catalog(checkCatalog))) &&
        !present(QFileInfo(guard)) && !present(QFileInfo(journal())))
      return true;
    if (!QDir().mkpath(local) || !privateDirectory(base, error) || !privateDirectory(root.path(), error))
      return fail(error, "无法使用本机恢复目录：" + root.path());
    const QFileInfo info(guard);
    if (info.isSymLink() || info.isJunction())
      return fail(error, "恢复锁路径不安全：" + guard);
    lock = std::make_unique<QLockFile>(guard);
    lock->setStaleLockTime(0);
    if (!lock->tryLock(1500))
      return fail(error, "另一个窗口正在保存或恢复，请稍后重试。");
    if (!present(QFileInfo(journal())))
      return true;
    return onlyRecovery ? undo(error) : fail(error, "存在未完成的保存，请关闭并重新打开笔记本。");
  }

  bool readCatalog(const QString &file, QJsonObject &result, QString &error) const {
    const auto dir = folder(file);
    if (present(QFileInfo(dir.path())) && !privateDirectory(dir.path(), error))
      return false;
    if (!present(QFileInfo(catalog(file)))) {
      result = {};
      return true;
    }
    if (!decode(catalog(file), result, error))
      return false;
    if (result["file"].toString() != AppCache::pathId(file) || !result["versions"].isArray())
      return fail(error, "历史记录与文件不匹配：" + file);
    return true;
  }

  bool backup(const QString &file, const QString &digest, const QByteArray &data, QString &error) const {
    const auto dir = folder(file);
    if (!privateDirectory(dir.path(), error))
      return false;
    const auto name = dir.filePath(digest);
    if (!present(QFileInfo(name)))
      return writeBytes(name, data, &error);
    QByteArray existing;
    if (readBytes(name, existing) && existing == data)
      return true;
    return fail(error, "本机版本备份损坏，已保留：" + name);
  }

  bool load(const QString &file, const QString &digest, Bytes &data, QString &error) const {
    data.reset();
    if (digest.isEmpty())
      return true;
    if (!validHash(digest) || !privateDirectory(folder(file).path(), error) ||
        !readBytes(folder(file).filePath(digest), data.emplace()) || revision(data) != digest)
      return fail(error, "本机版本备份缺失或校验失败：" + file);
    return true;
  }

  bool begin(const QJsonArray &records, QString &error) const {
    QByteArray key;
    return journalKey(key, true, error) &&
           writeBytes(journal(), encode({{"book", bookId}, {"changes", records}}, key), &error);
  }

  bool finish(QString &error) const {
    return QFile::remove(journal()) || fail(error, "无法完成保存：" + journal());
  }

  // Called only after the journal is gone. Never prune a blob that an undo
  // operation could still need. Ignore unrelated names in private directories.
  bool trim(const QString &file) const {
    const auto dir = folder(file);
    const QFileInfo info(dir.path());
    if (!present(info))
      return true;
    if (!info.isDir() || info.isSymLink() || info.isJunction())
      return false;
    QSet<QString> keep;
    QJsonObject index;
    QString error;
    if (!readCatalog(document(file), index, error))
      return false;
    for (const QJsonValue v : index["versions"].toArray()) {
      keep.insert(v["revision"].toString());
      keep.insert(v["htmlRevision"].toString());
    }
    bool ok = true;
    for (const auto &name : dir.entryList(QDir::Files | QDir::NoSymLinks))
      if (validHash(name) && !keep.contains(name) && !QFile::remove(dir.filePath(name)))
        ok = false;
    QDir().rmdir(dir.path());
    return ok;
  }

  bool undo(QString &error) const;
};

bool Store::undo(QString &error) const {
  QJsonObject data;
  QByteArray journalSecret;
  if (!journalKey(journalSecret, false, error) || !decode(journal(), data, error, journalSecret))
    return false;
  const auto changes = data["changes"].toArray();
  if (data["book"].toString() != bookId || changes.isEmpty())
    return fail(error, "恢复记录与笔记本不匹配：" + journal());
  // Check *all* current revisions and all required backups before touching
  // any file. A later interruption is safe: reverted records are skipped.
  QList<WriteLock> guards;
  QSet<QString> locked, targets;
  for (const QJsonValue row : changes) {
    const auto path = row["path"].toString();
    const auto before = row["before"].toString(), after = row["after"].toString();
    const auto key = AppCache::pathId(path);
    if (!QDir::isAbsolutePath(path) || physical(path) != path || targets.contains(key) ||
        !row["before"].isString() || !row["after"].isString() || before == after ||
        (!before.isEmpty() && !validHash(before)) || (!after.isEmpty() && !validHash(after)))
      return fail(error, "恢复路径或版本无效：" + path);
    targets.insert(key);
    const auto target = document(path);
    if (!locked.contains(target)) {
      auto guard = tryWriteLock(target);
      if (!guard)
        return fail(error, "恢复目标正在使用或不可写：" + target);
      guards.append(guard);
      locked.insert(target);
    }
    Bytes bytes;
    if (!readOptional(path, bytes))
      return fail(error, "无法检查恢复目标：" + path);
    const auto actual = revision(bytes);
    if (actual == before)
      continue;
    if (actual != after)
      return fail(error, "中断保存后文件已被外部修改，已保留文件和恢复记录：" + path);
    if (!load(path, before, bytes, error))
      return false;
  }
  for (auto it = changes.constEnd(); it != changes.constBegin();) {
    const QJsonValue row = *--it;
    const auto path = row["path"].toString();
    Bytes current, original;
    if (!readOptional(path, current))
      return fail(error, "无法读取恢复目标：" + path);
    const auto actual = revision(current);
    if (actual == row["before"].toString())
      continue;
    if (actual != row["after"].toString())
      return fail(error, "恢复时文件已被外部修改：" + path);
    if (!load(path, row["before"].toString(), original, error) ||
        !apply(path, current, original, error))
      return false;
  }
  if (!finish(error))
    return false;
  for (const QJsonValue row : changes)
    trim(row["path"].toString());
  return true;
}

bool versionData(const Store &store, const QString &file, const QJsonObject &entry,
                 Bytes &text, Bytes &html, QString &error) {
  const auto rev = entry["revision"].toString();
  if (!validHash(rev) || !entry["htmlRevision"].isString())
    return fail(error, "历史版本记录无效：" + file);
  return store.load(file, rev, text, error) &&
         store.load(file, entry["htmlRevision"].toString(), html, error);
}
} // namespace

bool recover(const QDir &book, QString &error) {
  Store store;
  return store.open(book, error, true);
}

bool SaveBatch::commit(QString &error, const ByteProgress &writing, const ByteProgress &checking) {
  error.clear();
  if (changes.isEmpty()) {
    createdFolders.clear();
    return true;
  }

  // Notebook callers also set this explicitly for mounted files. Standalone
  // saves use the containing directory, including Save As with copied assets.
  QString base = notebook;
  if (base.isEmpty()) {
    base = QFileInfo(changes.constLast().path).absolutePath();
    for (const auto &change : std::as_const(changes)) {
      if (QFileInfo(change.path).fileName() == "notebook.json") {
        base = QFileInfo(change.path).absolutePath();
        break;
      }
    }
  }
  Store store;
  if (!store.open(QDir(base), error))
    return false;

  QList<Change> plan;
  QHash<QString, qsizetype> staged;
  QSet<QString> documents;
  DocumentBytes verify{checking};
  if (checking)
    for (const auto &change : std::as_const(changes))
      verify.add(change.path, change.before);
  verify.start();
  for (const auto &change : std::as_const(changes)) {
    const auto path = physical(change.path);
    Bytes current;
    if (path.isEmpty() || path != change.path ||
        !readOptional(path, current, verify.next(path, change.before)) || current != change.before)
      return fail(error, "文件已被外部修改，请重新打开：" + change.path);
    const auto key = AppCache::pathId(path);
    if (staged.contains(key)) {
      auto &prior = plan[staged.value(key)];
      if (prior.after != change.after)
        return fail(error, "同一文件有多个保存目标：" + path);
      // Coalescing equal changes cannot downgrade a trash request.
      if (change.removal == Removal::Trash) prior.removal = Removal::Trash;
      continue;
    }
    staged.insert(key, plan.size());
    plan.append({path, change.before, change.after, change.removal});
    const auto file = document(path);
    if (MdStore::supportedDocument(file) && change.before != change.after)
      documents.insert(file);
  }
  verify.finish();

  QSet<QString> touched;
  // Also collect backups prepared before an early failure (e.g. disk full).
  // An outstanding journal always takes precedence over pruning.
  const auto cleanup = qScopeGuard([&] {
    if (!present(QFileInfo(store.journal())))
      for (const auto &path : std::as_const(touched))
        store.trim(path);
  });
  // Keep the unchanged half as well: a style-only edit must be independently
  // restorable, and removing formatting must not lose the previous HTML.
  for (const auto &file : std::as_const(documents)) {
    auto pair = [&](const QString &name, Change &out) {
      const auto key = AppCache::pathId(name);
      if (staged.contains(key)) {
        out = plan.at(staged.value(key));
        return true;
      }
      out.path = name;
      if (!readOptional(name, out.before))
        return fail(error, "无法备份配套文件：" + name);
      out.after = out.before;
      return true;
    };
    Change text, html;
    if (!pair(file, text) || !pair(richFile(file), html))
      return false;
    QJsonObject index;
    if (!privateDirectory(store.folder(file).path(), error) || !store.readCatalog(file, index, error))
      return false;
    touched.insert(file);
    QJsonArray versions = index["versions"].toArray();
    if (text.before) {
      const auto textHash = revision(text.before), htmlHash = revision(html.before);
      // Changed halves will be backed up with the rest of the undo log.
      if ((text.before == text.after && !store.backup(file, textHash, *text.before, error)) ||
          (html.before && html.before == html.after && !store.backup(file, htmlHash, *html.before, error)))
        return false;
      const auto bytes = text.before->size() + (html.before ? html.before->size() : 0);
      versions.prepend(QJsonObject{{"id", QUuid::createUuid().toString(QUuid::Id128)},
                                   {"time", QDateTime::currentDateTimeUtc().toString(Qt::ISODateWithMs)},
                                   {"bytes", qint64(bytes)}, {"revision", textHash}, {"htmlRevision", htmlHash}});
      qint64 total = 0;
      qsizetype retained = 0;
      for (const QJsonValue v : std::as_const(versions)) {
        total += v["bytes"].toInteger();
        if (total > MaxHistoryBytes || retained == MaxVersions)
          break;
        ++retained;
      }
      while (versions.size() > retained)
        versions.removeLast();
    }
    const auto catalog = store.catalog(file);
    Bytes old;
    if (!readOptional(catalog, old))
      return fail(error, "无法读取本机版本记录：" + file);
    const auto next = encode({{"file", AppCache::pathId(file)}, {"versions", versions},
                              {"revision", revision(text.after)}, {"htmlRevision", revision(html.after)}});
    plan.append({catalog, old, next});
  }
  plan.removeIf([](const Change &change) { return change.before == change.after; });
  if (plan.isEmpty()) {
    changes.clear();
    createdFolders.clear();
    return true;
  }

  QJsonArray records;
  DocumentBytes publish{writing};
  for (const auto &change : std::as_const(plan)) {
    publish.add(change.path, change.after);
    const auto digest = revision(change.before);
    if (change.before) {
      touched.insert(document(change.path));
      if (!store.backup(change.path, digest, *change.before, error))
        return false;
    }
    records.append(QJsonObject{{"path", change.path}, {"before", digest}, {"after", revision(change.after)}});
  }
  if (!store.begin(records, error))
    return false;

  qsizetype done = 0;
  publish.start();
  for (const auto &change : std::as_const(plan)) {
    if (!apply(change.path, change.before, change.after, error, publish.next(change.path, change.after),
               change.removal))
      break;
    ++done;
  }
  const bool committed = done == plan.size() && store.finish(error);
  if (!committed) {
    bool restored = true;
    while (done > 0) {
      const auto &undo = plan.at(--done);
      QString reason;
      if (!apply(undo.path, undo.after, undo.before, reason)) {
        error += "\n恢复失败：" + undo.path + "\n" + reason;
        restored = false;
      }
    }
    QString reason;
    if (!restored || !store.finish(reason)) {
      createdFolders.clear();
      error += "\n已保留恢复记录：" + store.journal();
      return false;
    }
  }
  if (committed) {
    changes.clear();
    createdFolders.clear();
    publish.finish();
  }
  return committed;
}

QJsonArray history(const QDir &book, const QString &absoluteFile, QString &error) {
  const auto file = physical(absoluteFile);
  Store store;
  QJsonObject index;
  if (file.isEmpty()) {
    error = "无法定位文件：" + absoluteFile;
    return {};
  }
  if (!store.open(book, error) || !store.readCatalog(file, index, error))
    return {};
  return index["versions"].toArray();
}

bool clearHistory(const QDir &book, const QString &absoluteFile, QString &error) {
  const auto file = physical(absoluteFile);
  if (file.isEmpty())
    return fail(error, "无法定位文件：" + absoluteFile);
  Store store;
  QJsonObject index;
  if (!store.open(book, error))
    return false;
  if (!store.readCatalog(file, index, error)) {
    // An explicitly requested purge also lets the user recover from a broken
    // catalog without manually editing anything in the private storage tree.
    const QFileInfo dir(store.folder(file).path());
    const QFileInfo catalog(store.catalog(file));
    if (!dir.isDir() || dir.isSymLink() || dir.isJunction() || !catalog.isFile() ||
        catalog.isSymLink() || catalog.isJunction() || !QFile::remove(catalog.filePath()))
      return false;
    error.clear();
    index = {};
  }
  if (!index.isEmpty()) {
    index["versions"] = QJsonArray();
    if (!writeBytes(store.catalog(file), encode(index), &error))
      return false;
  }
  return store.trim(file) || fail(error, "无法清除本机历史版本：" + file);
}

bool verifyFile(const QDir &book, const QString &absoluteFile, QString &error,
                const QByteArray &knownRevision) {
  const auto file = physical(absoluteFile);
  if (file.isEmpty())
    return fail(error, "无法定位文件：" + absoluteFile);
  Store store;
  QJsonObject index;
  if (!store.open(book, error, false, file) || !store.readCatalog(file, index, error))
    return false;
  auto digest = knownRevision;
  QByteArray htmlDigest;
  if (digest.isEmpty()) {
    QByteArray bytes;
    if (!readBytes(file, bytes))
      return fail(error, "无法读取正文：" + file);
    digest = hash(bytes);
    const auto style = readFileStyle(file, digest);
    if (!style.problem.isEmpty())
      return fail(error, style.problem + "：" + file);
    htmlDigest = style.revision;
  } else if (!index.isEmpty()) {
    Bytes html;
    if (!readOptional(richFile(file), html))
      return fail(error, "无法读取配套 HTML：" + file);
    if (html)
      htmlDigest = hash(*html);
  }
  if (!index.isEmpty() && (index["revision"].toString() != QString::fromLatin1(digest) ||
                           index["htmlRevision"].toString() != QString::fromLatin1(htmlDigest)))
    return fail(error, "文件与最近一次保存的校验值不同：" + file);
  for (const auto &entry : index["versions"].toArray()) {
    Bytes text, html;
    if (!versionData(store, file, entry.toObject(), text, html, error))
      return false;
  }
  return true;
}

bool restoreVersion(const QDir &book, const QString &absoluteFile, const QString &id,
                    const QByteArray &expectedTextRevision, const QByteArray &expectedHtmlRevision,
                    QString &error) {
  const auto file = physical(absoluteFile);
  if (file.isEmpty())
    return fail(error, "无法定位文件：" + absoluteFile);
  Bytes text, html;
  {
    Store store;
    QJsonObject index;
    if (!store.open(book, error) || !store.readCatalog(file, index, error))
      return false;
    for (const QJsonValue v : index["versions"].toArray()) {
      if (v["id"].toString() != id)
        continue;
      if (!versionData(store, file, v.toObject(), text, html, error))
        return false;
      break;
    }
  }
  if (!text)
    return fail(error, "找不到历史版本：" + id);
  if (html) {
    const auto style = decodeFileStyle(*html, hash(*text));
    if (!style.problem.isEmpty())
      return fail(error, style.problem);
    const auto encoding = QStringConverter::encodingForData(*text);
    QStringDecoder decoder(encoding.value_or(QStringConverter::Utf8), QStringConverter::Flag::Stateless);
    const QString original = decoder.decode(*text);
    if (decoder.hasError())
      return fail(error, "无法解码历史正文。");
    auto body = original;
    if (!mergeLegacy(body, style.html, error))
      return false;
    if (body != original) {
      QStringEncoder encoder(encoding.value_or(QStringConverter::Utf8), QStringConverter::Flag::Stateless);
      if (encoding)
        body.prepend(QChar::ByteOrderMark);
      *text = encoder.encode(body);
      if (encoder.hasError())
        return fail(error, "无法编码历史正文。");
    }
  }
  SaveBatch batch;
  batch.setNotebook(book);
  return batch.stageRaw(file, text, error, &expectedTextRevision) &&
         batch.stageRaw(richFile(file), std::nullopt, error, &expectedHtmlRevision) && batch.commit(error);
}
} // namespace MdStore
