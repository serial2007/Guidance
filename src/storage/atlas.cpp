#include "storage/mdstore.h"

namespace MdStore {
QString atlasMetadata(const QString &file) {
  return QFileInfo(file).path() + "/atlas.json";
}

QString allocateAtlas(const QDir &book, const QString &base, const QSet<QString> &used) {
  for (int i = 1;; ++i) {
    const auto folder = "main/" + base + (i == 1 ? QString() : "-" + QString::number(i));
    const auto file = folder + "/README.md";
    if (!used.contains(file.toCaseFolded()) && !book.exists(folder) &&
        !QFileInfo(book, folder).isSymLink())
      return file;
  }
}

namespace {
bool numeric(const QJsonValue &version) {
  static const QRegularExpression digits("^[0-9]+$");
  return digits.match(version.toString()).hasMatch();
}
QString home(const QDir &dir, const QJsonObject &ref) {
  if (ref.contains("mount")) {
    const auto path = mountPath(dir, ref["mount"].toString());
    if (ref.contains("directory") || !validRoot(dir, path))
      return {};
    return path + "/README.md";
  }
  const auto folder = ref["directory"].toString();
  if (!folder.startsWith("main/") || folder.count('/') != 1 ||
      !safeParents(dir, folder + "/README.md"))
    return {};
  return folder + "/README.md";
}
bool registerRoot(QSet<QString> &paths, const QString &file) {
  const auto folder = QFileInfo(file).path().toCaseFolded() + "/";
  if (paths.contains(folder))
    return false;
  if (QDir::isAbsolutePath(file))
    for (const auto &other : std::as_const(paths))
      if (folder.startsWith(other) || other.startsWith(folder))
        return false;
  paths.insert(folder);
  return true;
}
// The optimistic revision covers every metadata file. notebook.json itself
// contains only the ordered references and notebook-specific parent links.
QByteArray revision(const QByteArray &index, const QMap<QString, QByteArray> &metadata) {
  QByteArray bytes;
  for (auto it = metadata.cbegin(); it != metadata.cend(); ++it)
    bytes += hash(it.key().toUtf8()) + it.value();
  return hash(index) + hash(bytes);
}
}

bool readAtlas(const QDir &dir, const QJsonObject &ref, QJsonArray &items, QSet<QString> &ids,
               QByteArray *digest) {
  const auto file = home(dir, ref);
  QByteArray bytes;
  if (file.isEmpty() || !readBytes(dir.filePath(atlasMetadata(file)), bytes))
    return false;
  auto atlas = QJsonDocument::fromJson(bytes).object();
  const auto entries = atlas.take("items");
  const auto id = atlas["id"].toString();
  if (!numeric(atlas.take("version")) || !entries.isArray() || id.isEmpty() ||
      !atlas["title"].isString() || ids.contains(id) || items.size() >= MaxLibraryNodes ||
      atlas.contains("mount") || atlas.contains("owner") || atlas.contains("parent") ||
      (atlas.contains("private") && !atlas["private"].isBool()) ||
      (atlas.contains("readOnly") && !atlas["readOnly"].isBool()))
    return false;
  if (digest)
    *digest = hash(bytes);
  ids.insert(id);
  atlas["file"] = file;
  atlas["kind"] = "first";
  atlas["parent"] = ref["parent"].toString();
  if (ref.contains("mount"))
    atlas["mount"] = ref["mount"];
  items.append(atlas);
  return discoverEntries(dir, atlas, entries.toArray(), items, ids);
}

bool readIndex(const QString &path, QJsonArray &items, QByteArray *rev, QString *version,
               const QJsonArray *previous, const QString &visibleDirectory) {
  const auto dir = QFileInfo(path).absoluteDir();
  QByteArray bytes;
  if (!readBytes(path, bytes))
    return false;
  const auto doc = QJsonDocument::fromJson(bytes).object();
  if (!numeric(doc["version"]) || !doc["atlases"].isArray())
    return false;
  if (version)
    *version = doc["version"].toString();
  items = {};
  QSet<QString> ids, roots;
  QMap<QString, QByteArray> metadata;
  const auto refs = doc["atlases"].toArray();
  // On a directory notification reuse the other trees only when the entire
  // persisted index is unchanged. Never enumerate an inactive workspace here.
  QHash<QString, QJsonArray> cached;
  if (previous && rev) {
    for (const auto &v : refs) {
      const auto file = home(dir, v.toObject());
      QByteArray data;
      if (file.isEmpty() || !readBytes(dir.filePath(atlasMetadata(file)), data))
        return false;
      metadata.insert(atlasMetadata(file), hash(data));
    }
    if (revision(bytes, metadata) == *rev) {
      QHash<QString, QString> files;
      for (const auto &v : *previous) {
        const auto row = v.toObject();
        if (row["kind"] == "first")
          files.insert(row["id"].toString(), row["file"].toString());
      }
      for (const auto &v : *previous) {
        const auto row = v.toObject();
        const auto file = row["kind"] == "first" ? row["file"].toString() : files.value(row["owner"].toString());
        if (QFileInfo(dir, file).absolutePath() != visibleDirectory)
          cached[file].append(row);
      }
    }
  }
  for (const auto &v : refs) {
    const auto ref = v.toObject();
    const auto file = home(dir, ref);
    if (file.isEmpty() || !registerRoot(roots, file) ||
        (ref.contains("parent") && !ref["parent"].isString()))
      return false;
    if (cached.contains(file)) {
      const auto rows = cached.value(file);
      for (const auto &row : rows) {
        const auto id = row.toObject()["id"].toString();
        if (ids.contains(id) || items.size() >= MaxLibraryNodes)
          return false;
        ids.insert(id);
        items.append(row);
      }
    } else if (!readAtlas(dir, ref, items, ids, &metadata[atlasMetadata(file)]))
      return false;
  }
  if (rev)
    *rev = revision(bytes, metadata);
  return true;
}

bool discover(const QDir &dir, QJsonArray &items) {
  // Never infer or rewrite a previous notebook layout on startup.
  items = {};
  QSet<QString> ids;
  const QDir main(dir.filePath("main"));
  if (main.exists() && !safeParents(dir, "main/page.md"))
    return false;
  for (const auto &name : main.entryList(QDir::Dirs | QDir::NoDotAndDotDot | QDir::NoSymLinks)) {
    if (main.exists(name + "/atlas.json") &&
        !readAtlas(dir, {{"directory", "main/" + name}}, items, ids))
      return false;
  }
  return true;
}

bool SaveBatch::stageIndex(const QDir &dir, const QJsonArray &items, const QByteArray &expected,
                           QString &error, QByteArray *next) {
  const auto path = dir.filePath("notebook.json");
  QMap<QString, QByteArray> old, metadata;
  QSet<QString> local, roots;
  QSet<QString> locked;
  auto reserve = [&](const QString &name) {
    if (locked.contains(name))
      return true;
    const auto target = dir.filePath(name);
    auto guard = tryWriteLock(target);
    if (!guard) {
      error = "图鉴元数据正在使用：" + target;
      return false;
    }
    locked.insert(name);
    metadataLocks.append(guard);
    return true;
  };
  QByteArray before;
  error = "图鉴目录或元数据已变化，请重新打开日记本。";
  if (!expected.isEmpty()) {
    if (!readBytes(path, before))
      return false;
    const auto refs = QJsonDocument::fromJson(before).object()["atlases"].toArray();
    for (const auto &v : refs) {
      const auto ref = v.toObject();
      const auto file = home(dir, ref);
      const auto name = atlasMetadata(file);
      QByteArray bytes;
      if (file.isEmpty() || !reserve(name) || !readBytes(dir.filePath(name), bytes))
        return false;
      old.insert(name, hash(bytes));
      if (!ref.contains("mount"))
        local.insert(name);
    }
    if (revision(before, old) != expected)
      return false;
  }
  QHash<QString, QJsonArray> entries;
  for (const auto &v : items) {
    const auto row = v.toObject();
    if (row["kind"] == "second")
      entries[row["owner"].toString()].append(row);
  }
  QJsonArray refs;
  for (const auto &v : items) {
    auto atlas = v.toObject();
    if (atlas["kind"] != "first")
      continue;
    const auto file = atlas.take("file").toString();
    const auto folder = QFileInfo(file).path();
    const auto name = atlasMetadata(file);
    QJsonObject ref{{"parent", atlas.take("parent").toString()}};
    if (atlas.contains("mount"))
      ref["mount"] = atlas.take("mount");
    else
      ref["directory"] = folder;
    if (file.isEmpty() || home(dir, ref) != file || !registerRoot(roots, file) || !reserve(name))
      return false;
    refs.append(ref);
    atlas.remove("kind");
    atlas.remove("owner");
    atlas["version"] = Version;
    QJsonArray pages;
    const auto children = entries.take(atlas["id"].toString());
    for (const auto &child : children) {
      auto page = child.toObject();
      const auto full = page["file"].toString();
      const auto rel = full.mid(folder.size() + 1);
      if (!full.startsWith(folder + "/") || !validPath("sub/" + rel) ||
          rel.compare("README.md", Qt::CaseInsensitive) == 0)
        return false;
      page.remove("owner");
      page.remove("kind");
      page["file"] = rel;
      pages.append(page);
    }
    atlas["items"] = pages;
    const auto bytes = QJsonDocument(atlas).toJson();
    auto rev = old.value(name);
    if (rev.isEmpty() && ref.contains("mount") && dir.exists(name)) {
      // A reattached standalone atlas owns its existing metadata.
      QByteArray existing;
      if (!readBytes(dir.filePath(name), existing) ||
          QJsonDocument::fromJson(existing).object()["id"] != atlas["id"])
        return false;
      metadata.insert(name, hash(existing));
      continue;
    }
    metadata.insert(name, hash(bytes));
    if (metadata.value(name) != rev && !stage(dir.filePath(name), bytes, error, &rev))
      return false;
  }
  if (!entries.isEmpty())
    return false;
  for (const auto &name : std::as_const(local)) {
    const auto rev = old.value(name);
    if (!metadata.contains(name) && !stage(dir.filePath(name), std::nullopt, error, &rev))
      return false;
  }
  const auto bytes = QJsonDocument(QJsonObject{{"version", Version}, {"atlases", refs}}).toJson();
  const auto indexRev = expected.left(64);
  if (!stage(path, bytes, error, &indexRev))
    return false;
  if (next)
    *next = revision(bytes, metadata);
  error.clear();
  return true;
}
} // namespace MdStore
