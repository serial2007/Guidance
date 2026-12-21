#include "storage/mdstore.h"
#include "storage/filelink.h"

namespace MdStore {
namespace {
QString key(const QString &name) {
  return name.normalized(QString::NormalizationForm_C).toCaseFolded();
}

bool contains(const QDir &root, const QString &path) {
  const auto rel = root.relativeFilePath(path);
  return !QDir::isAbsolutePath(rel) && rel != ".." && !rel.startsWith("../");
}

// Resolve every old address before writing either tree. In particular, two
// identical Markdown files can refer to two different colliding attachments.
struct FolderMove {
  QDir book, source, target;
  QString &error;
  SaveBatch batch;
  QList<WriteLock> locks;
  QSet<QString> locked, reserved, split;
  QHash<QString, QString> mapped, existing;
  QStringList folders, files, residents;
  QHash<QString, QByteArray> digests;
  struct Attachment {
    QString from, to;
    QByteArray digest;
    bool created;
  };
  QList<Attachment> attachments;

  static bool attachment(const QString &path) {
    return !supportedDocument(path) &&
           !(path.endsWith(".html", Qt::CaseInsensitive) && supportedDocument(path.chopped(5)));
  }

  bool fail(const QString &message) {
    error = message;
    return false;
  }

  bool lock(const QString &path) {
    if (locked.contains(path))
      return true;
    auto guard = tryWriteLock(path);
    if (!guard)
      return fail("文件正在使用或不可写：" + path);
    locks.append(guard);
    locked.insert(path);
    return true;
  }

  bool scan(const QDir &root, bool incoming) {
    QStringList dirs{root.absolutePath()};
    QSet<QString> seen;
    for (int i = 0; i < dirs.size(); ++i) {
      const QDir dir(dirs.at(i));
      if (!dir.isReadable())
        return fail("无法读取目录：" + dir.path());
      for (const auto &info : dir.entryInfoList(QDir::AllEntries | QDir::Hidden | QDir::System |
                                                 QDir::NoDotAndDotDot, QDir::Name)) {
        const auto path = info.absoluteFilePath();
        const auto name = key(root.relativeFilePath(path));
        if (seen.contains(name) || info.isSymLink() || info.isJunction() ||
            (!info.isFile() && !info.isDir()))
          return fail("无法安全合并链接、特殊文件或仅大小写不同的路径：" + path);
        if (info.isDir() && (QFileInfo::exists(path + "/notebook.json") ||
                             QFileInfo::exists(path + "/atlas.json")))
          return fail("目录内还有独立的日记本或图鉴：" + path);
        seen.insert(name);
        reserved.insert(name);
        if (!incoming)
          existing.insert(name, path);
        if (info.isDir())
          dirs.append(path);
        else if (incoming)
          files.append(path);
        else
          residents.append(path);
      }
    }
    if (incoming)
      folders = dirs;
    return true;
  }

  QString available(const QString &path) {
    const QFileInfo file(path);
    const auto suffix = file.suffix().isEmpty() || file.fileName().lastIndexOf('.') <= 0
                            ? QString() : "." + file.suffix();
    const auto base = file.fileName().chopped(suffix.size());
    for (int i = 2;; ++i) {
      const auto stem = file.absoluteDir().filePath(base + "-" + QString::number(i));
      const auto name = key(target.relativeFilePath(stem));
      const auto candidate = name + suffix.toCaseFolded();
      if (reserved.contains(name) || reserved.contains(candidate) || reserved.contains(candidate + ".html"))
        continue;
      reserved.insert(name);
      reserved.insert(candidate);
      reserved.insert(candidate + ".html");
      return stem + suffix;
    }
  }

  QString destination(const QString &path) const {
    const auto found = mapped.constFind(path);
    if (found != mapped.cend())
      return found.value();
    const QFileInfo info(path);
    return QDir(mapped.value(info.absolutePath(), info.absolutePath())).filePath(info.fileName());
  }

  bool read(const QString &path, QByteArray &bytes) {
    if (!readBytes(path, bytes))
      return fail("无法读取文件或单个文件超过 64 MiB：" + path);
    const auto digest = hash(bytes);
    if (digests.value(path, digest) != digest)
      return fail("移动时文件内容已变化：" + path);
    digests.insert(path, digest);
    return true;
  }

  QByteArray rewrite(const QString &path, const QByteArray &bytes) const {
    if (!supportedDocument(path) || !markdownDocument(path) || !bytes.isValidUtf8())
      return bytes;
    const auto from = QFileInfo(path).absolutePath();
    const auto to = QFileInfo(destination(path)).absolutePath();
    auto text = QString::fromUtf8(bytes);
    rewriteFileLinks(text, [&](const QString &href, bool) {
      if (href.isEmpty() || href.startsWith('#') || href.startsWith('?') || href.startsWith("//"))
        return href;
      const auto url = documentLink(href, from);
      if (!url.isLocalFile())
        return href;
      const auto original = QDir::cleanPath(url.toLocalFile());
      const auto next = mapped.value(original, original);
      if (QDir::cleanPath(documentLink(href, to).toLocalFile()) == next)
        return href;
      auto link = encodeFileLink(to, next, QUrl(href).isRelative() && !href.startsWith('/'));
      if (url.hasQuery())
        link += "?" + url.query(QUrl::FullyEncoded);
      if (url.hasFragment())
        link += "#" + url.fragment(QUrl::FullyEncoded);
      return link;
    });
    auto result = text.toUtf8();
    if (bytes.startsWith("\xef\xbb\xbf"))
      result.prepend("\xef\xbb\xbf");
    return result;
  }

  bool plan() {
    const auto names = reserved;
    bool changed;
    do {
      changed = false;
      reserved = names;
      mapped.clear();
      mapped.insert(source.path(), target.path());
      for (const auto &folder : std::as_const(folders)) {
        const QDir dir(folder);
        const auto children = dir.entryInfoList(QDir::AllEntries | QDir::NoDotAndDotDot |
                                                QDir::Hidden | QDir::System, QDir::DirsLast | QDir::Name);
        for (const auto &file : children) {
          const auto path = file.absoluteFilePath();
          if (mapped.contains(path))
            continue;
          auto next = destination(path);
          const auto rel = key(target.relativeFilePath(next));
          const auto taken = existing.value(rel);
          const bool homepage = path == source.filePath("README.md");
          const bool companion = supportedDocument(path) && QFileInfo::exists(richFile(path));
          const auto oldStyle = supportedDocument(path) ? existing.value(rel + ".html") : QString();
          if (file.isDir()) {
            if (!taken.isEmpty())
              next = QFileInfo(taken).isDir() ? taken : available(next);
          } else if (!taken.isEmpty() || !oldStyle.isEmpty()) {
            const bool conflict = split.contains(path) || QFileInfo(taken).isDir() || taken != next ||
                                  companion || !oldStyle.isEmpty();
            if (homepage && conflict) {
              if (taken != next || QFileInfo(taken).isDir() || !oldStyle.isEmpty())
                return fail("目标首页路径与目录或大小写冲突：" + taken);
              mapped.insert(taken, available(next));
            } else if (conflict) {
              next = available(next);
            }
          }
          mapped.insert(path, next);
          if (companion)
            mapped.insert(richFile(path), richFile(next));
          if (supportedDocument(path) && !homepage) {
            const auto sub = dir.filePath(documentTitle(file.fileName()));
            if (QFileInfo(sub).isDir() && file.fileName() != QFileInfo(next).fileName())
              mapped.insert(sub, QFileInfo(next).dir().filePath(documentTitle(next)));
          }
        }
      }
      for (const auto &path : std::as_const(files)) {
        const auto next = mapped.value(path);
        if (path == source.filePath("atlas.json") || !QFileInfo(next).isFile() || mapped.contains(next))
          continue;
        bool same;
        if (attachment(path)) {
          const auto digest = fileDigest(path);
          same = !digest.isEmpty() && digest == fileDigest(next);
        } else {
          QByteArray left, right;
          if (!read(path, left) || !read(next, right))
            return false;
          same = left == right && rewrite(path, left) == rewrite(next, right);
        }
        if (!same) {
          if (split.contains(path))
            return fail("文件名冲突：" + next);
          split.insert(path);
          changed = true;
        }
      }
    } while (changed);
    return true;
  }

  // A copied attachment is never the only copy until the notebook commits.
  // Only remove a verified duplicate. A concurrent edit must survive cleanup.
  void releaseAttachments(bool committed) const {
    for (const auto &asset : attachments) {
      if (!committed && !asset.created)
        continue;
      const auto path = committed ? asset.from : asset.to;
      const auto other = committed ? asset.to : asset.from;
      if (fileDigest(other) != asset.digest || fileDigest(path) != asset.digest)
        continue;
      const auto temp = path + ".move-" + QUuid::createUuid().toString(QUuid::Id128);
      if (QFile::rename(path, temp) && (fileDigest(temp) != asset.digest || !QFile::remove(temp)))
        QFile::rename(temp, path);
    }
  }

  bool stageFile(const QString &path, bool incoming) {
    const auto next = destination(path);
    if (!incoming && path == next && (!supportedDocument(path) || !markdownDocument(path)))
      return true;
    if (incoming && attachment(path)) {
      const auto digest = fileDigest(path);
      const bool create = !QFileInfo::exists(next);
      if (digest.isEmpty() || (create && !QFile::copy(path, next)))
        return fail("无法复制附件：" + path);
      attachments.append({path, next, digest, create});
      return fileDigest(next) == digest || fail("附件校验失败：" + next);
    }
    QByteArray bytes;
    if (!read(path, bytes))
      return false;
    const auto result = rewrite(path, bytes);
    if (!incoming && path == next && result == bytes)
      return true;
    if (!lock(path) || !lock(next))
      return false;
    if (supportedDocument(path) && result != bytes && QFileInfo::exists(richFile(path)))
      return fail("请先处理需更新链接的旧版排版：" + path);
    // The old target homepage has already been staged at its new name.
    // Identical files share one destination, with both revisions checked.
    const auto expected = digests.value(next);
    if (!batch.stage(next, result, error, &expected))
      return false;
    if (incoming) {
      const auto old = digests.value(path);
      if (!batch.stage(path, std::nullopt, error, &old))
        return false;
    }
    return true;
  }

  bool run(const QJsonObject &atlas, QJsonArray items, const QByteArray &revision, bool restore) {
    const auto id = atlas["id"].toString();
    const auto home = atlas["file"].toString();
    const auto dest = target.absolutePath();
    batch.setNotebook(book);
    if (source.isRoot() || source.canonicalPath() != source.path() || source.exists("notebook.json") ||
        !source.exists("README.md") ||
        contains(source, dest) || contains(target, source.path()) || contains(target, book.absolutePath()) ||
        !safeParents(book, home) || !safeParents(book, dest + "/README.md"))
      return fail("请选择独立的普通目录，不能与源目录重叠或经过系统链接。");
    if (restore) {
      if (!atlas.contains("mount") || dest != defaultAtlasFolder(book, atlas["title"].toString()) ||
          !batch.prepareDirectory(book, dest))
        return fail("无法使用默认图鉴目录。");
    } else if (!validRoot(book, dest)) {
      return fail("目标须为现有的独立目录。");
    }
    for (const auto &v : std::as_const(items)) {
      const auto row = v.toObject();
      if (row["kind"] != "first" || row["id"] == id)
        continue;
      const QDir other = QFileInfo(book, row["file"].toString()).absoluteDir();
      if (contains(other, dest) || contains(target, other.absolutePath()))
        return fail("目标与另一个图鉴目录重叠。");
    }
    if (!scan(source, true) || !scan(target, false))
      return false;
    if (existing.contains("atlas.json") || existing.contains("notebook.json"))
      return fail("目标已有图鉴或日记本索引，无法合并两个独立索引。");
    if (!plan())
      return false;

    for (const auto &folder : std::as_const(folders))
      if (!batch.prepareDirectory(book, destination(folder)))
        return fail("无法创建目录：" + destination(folder));
    auto rollback = qScopeGuard([this] { releaseAttachments(false); });
    for (const auto &path : std::as_const(residents))
      if (!stageFile(path, false))
        return false;
    const auto metadata = source.filePath("atlas.json");
    for (const auto &path : std::as_const(files))
      if (path != metadata && !stageFile(path, true))
        return false;

    // Keep entry IDs, tree order and parent IDs. stageIndex owns both
    // metadata locks and verifies the original notebook revision.
    const auto root = restore ? book.relativeFilePath(dest) : dest;
    QSet<QString> indexed;
    for (int i = 0; i < items.size(); ++i) {
      auto row = items.at(i).toObject();
      if (row["id"] == id) {
        row.remove("mount");
        if (!restore && !setMount(book, row, dest, false, error))
          return false;
        row["file"] = root + "/README.md";
      } else if (row["owner"] == id) {
        const auto old = book.absoluteFilePath(row["file"].toString());
        const auto next = destination(old);
        if (row["title"] == documentTitle(old))
          row["title"] = documentTitle(next);
        row["file"] = root + "/" + target.relativeFilePath(next);
      } else {
        continue;
      }
      indexed.insert(key(row["file"].toString()));
      items[i] = row;
    }
    // Discovery hashes the original relative path. After a collision that
    // ID may already belong to the renamed incoming page, so register the
    // resident pages explicitly, including the displaced target README.
    for (const auto &path : std::as_const(residents)) {
      const auto next = destination(path);
      const auto name = target.relativeFilePath(next);
      const auto full = root + "/" + name;
      if (name.contains('/') || !validPath("sub/" + name) || indexed.contains(key(full)))
        continue;
      if (items.size() >= MaxLibraryNodes)
        return fail("合并后词条数量超出限制。");
      items.append(QJsonObject{{"id", QUuid::createUuid().toString(QUuid::Id128)},
                               {"owner", id}, {"parent", ""}, {"kind", "second"},
                               {"title", documentTitle(name)}, {"file", full}});
    }
    // Removing a mount normally leaves its metadata in place. A move
    // transfers the metadata as well, including moves between two mounts.
    if (atlas.contains("mount") && !batch.stage(metadata, std::nullopt, error))
      return false;
    if (!batch.stageIndex(book, items, revision, error) || !batch.commit(error))
      return false;
    rollback.dismiss();
    releaseAttachments(true);
    for (auto it = folders.crbegin(); it != folders.crend(); ++it)
      QDir().rmdir(*it);
    return true;
  }
};
} // namespace

bool relocateAtlas(const QDir &book, const QJsonObject &atlas, const QJsonArray &items,
                   const QByteArray &revision, const QString &target, bool restore, QString &error) {
  const auto source = QFileInfo(book, atlas["file"].toString()).absoluteDir();
  FolderMove move{book, source, QDir(target), error};
  return move.run(atlas, items, revision, restore);
}
} // namespace MdStore
