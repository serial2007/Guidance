#include "storage/mdstore.h"

namespace MdStore {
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
constexpr auto Layout = "paths";
QString folderFor(const QString &homeFile) {
  return QFileInfo(homeFile).path() + "/" + MetadataDir;
}
bool safeFolder(const QDir &book, const QString &folder) {
  const auto path = book.absoluteFilePath(folder);
  const QFileInfo info(path);
  return safeParents(book, path + "/page.md") && (!info.exists() || (info.isDir() && info.isReadable()));
}
QString natural(const QString &file) {
  // Hex preserves Unicode ordering. A terminator keeps prefix names ordered
  // and leaves room to insert a fractional position before any natural key.
  return QString::fromLatin1(titleKey(documentTitle(file)).toUtf8().toHex()) + "008";
}
QString between(const QString &left, const QString &right) {
  if (right.isEmpty() || !right.startsWith(left))
    return left + "8";
  int i = left.size();
  while (i < right.size() && right[i] == '0')
    ++i;
  return right.left(i) + "08";
}
struct Catalog {
  struct PendingPage { QString home, path; };
  QByteArray marker;
  QMap<QString, QByteArray> files;
  QHash<QString, PendingPage> pending;
  QHash<QString, QString> order;
  QHash<QString, QString> bindings;
  QSet<QString> homes;

  QByteArray revision() const {
    QCryptographicHash digest(QCryptographicHash::Sha256);
    auto sorted = homes.values();
    std::sort(sorted.begin(), sorted.end());
    for (const auto &path : sorted)
      digest.addData(hash(path.toUtf8()));
    for (auto it = files.cbegin(); it != files.cend(); ++it) {
      digest.addData(hash(it.key().toUtf8()));
      digest.addData(hash(it.value()));
      // The body can arrive without changing a single metadata byte.
      if (pending.contains(it.key()))
        digest.addData(QByteArrayView("pending"));
    }
    return hash(marker) + digest.result().toHex();
  }
  bool read(const QDir &dir, const QString &name, QJsonObject &data) {
    QByteArray bytes;
    if (!readBytes(dir.filePath(name), bytes) || files.size() > 2 * MaxLibraryNodes)
      return false;
    data = QJsonDocument::fromJson(bytes).object();
    if (data.take("version") != Version)
      return false;
    files.insert(name, bytes);
    return true;
  }
  void add(const QString &name, QJsonObject data) {
    if (data.isEmpty())
      return;
    data["version"] = Version;
    files.insert(name, QJsonDocument(data).toJson());
  }
};

// A record mirrors a document's path inside assets/guidance, including its
// extension. Never follow links or scan arbitrary subtrees of a mount.
bool records(const QDir &book, const QString &folder, QStringList &out, bool recurse) {
  if (!safeFolder(book, folder))
    return false;
  const QDir dir(book.filePath(folder));
  for (const auto &info : dir.entryInfoList(QDir::AllEntries | QDir::NoDotAndDotDot | QDir::System)) {
    const auto name = folder + "/" + info.fileName();
    if (info.isSymLink() || info.isJunction())
      return false;
    if (info.isDir()) {
      if (!recurse || folder.count('/') > 100 || !records(book, name, out, true))
        return false;
    } else if (info.isFile() && name.endsWith(".json")) {
      out.append(name);
    } else {
      return false;
    }
  }
  return true;
}
bool readMounts(const QDir &book, Catalog &catalog, QJsonArray &refs) {
  QStringList files;
  if (!records(book, MetadataDir, files, false))
    return false;
  for (const auto &name : files) {
    QJsonObject ref;
    if (!name.endsWith(".mount.json") || !catalog.read(book, name, ref) ||
        !ref["mount"].isString() || (ref.contains("parent") && !ref["parent"].isString()))
      return false;
    for (const auto &key : ref.keys())
      if (key != "mount" && key != "parent")
        return false;
    const auto file = home(book, ref);
    if (file.isEmpty() || catalog.bindings.contains(file))
      return false;
    catalog.bindings.insert(file, name);
    refs.append(ref);
  }
  return true;
}

bool readSection(const QDir &dir, const QString &file, Catalog &catalog,
                 QJsonObject &atlas, QJsonArray &entries, bool includePending = false) {
  const auto folder = folderFor(file);
  QStringList files;
  if (file.isEmpty() || dir.exists(QFileInfo(file).path() + "/atlas.json") ||
      !records(dir, folder, files, true))
    return false;
  QSet<QString> paths;
  for (const auto &name : files) {
    const auto rel = name.mid(folder.size() + 1).chopped(5);
    QJsonObject data;
    if (!validPath("sub/" + rel) || paths.contains(titleKey(rel)) || !catalog.read(dir, name, data))
      return false;
    paths.insert(titleKey(rel));
    for (const auto &key : data.keys()) {
      const auto value = data.value(key);
      if (key == "private" || key == "readOnly" || key == "implicit") {
        if (!value.isBool()) return false;
      } else if (key == "title" || (key == "parent" && rel == "README.md")) {
        if (!value.isString() || value.toString().trimmed().isEmpty()) return false;
      } else if (key == "order" && rel != "README.md") {
        static const QRegularExpression rank("^[0-9a-f]+[1-9a-f]$");
        if (!rank.match(value.toString()).hasMatch()) return false;
        catalog.order.insert(QFileInfo(file).path() + "/" + rel, value.toString());
      } else
        return false;
    }
    if (rel == "README.md")
      atlas = data;
    else {
      // A sidecar may be synced before its page. Keep the exact record in
      // the catalog without inventing a visible page or applying its flags
      // to some other document. A real child folder is an implicit parent.
      const auto path = QFileInfo(file).path() + "/" + rel;
      if (!dir.exists(path) && !(rel.endsWith(".md", Qt::CaseInsensitive) &&
                                 QFileInfo(dir, path.chopped(3)).isDir())) {
        catalog.pending.insert(name, {file, path});
        if (!includePending)
          continue;
      }
      data["file"] = rel;
      entries.append(data);
    }
  }
  if (!atlas.contains("title"))
    atlas["title"] = QFileInfo(QFileInfo(file).path()).fileName();
  return true;
}

bool appendSection(const QDir &dir, const QJsonObject &ref, Catalog &catalog, QJsonArray &items,
                   QSet<QString> &paths, const QJsonArray &cached = {}) {
  const auto file = home(dir, ref);
  QJsonObject atlas;
  QJsonArray entries;
  if (paths.contains(file) || items.size() >= MaxLibraryNodes ||
      !readSection(dir, file, catalog, atlas, entries))
    return false;
  catalog.homes.insert(file);
  paths.insert(file);
  atlas["file"] = file;
  atlas["kind"] = "first";
  atlas["sourcePath"] = file;
  if (ref.contains("mount")) {
    atlas["mount"] = ref["mount"];
    atlas["parent"] = ref["parent"].toString();
  }
  const auto parent = atlas.value("parent").toString();
  atlas["parent"] = parent.isEmpty() || parent.startsWith("main/") ? parent :
      QDir::cleanPath(dir.absoluteFilePath(parent));
  items.append(atlas);
  if (!cached.isEmpty()) {
    for (const auto &entry : cached) {
      if (entry.toObject()["kind"] == "first")
        continue;
      const auto path = entry.toObject()["file"].toString();
      if (paths.contains(path))
        return false;
      paths.insert(path);
      items.append(entry);
    }
    return true;
  }
  const int start = items.size();
  if (!discoverEntries(dir, atlas, entries, items, paths))
    return false;
  // Merge ordinary documents and explicitly ordered entries in one pass.
  QList<QJsonObject> pages;
  for (int i = start; i < items.size(); ++i)
    pages.append(items.at(i).toObject());
  auto position = [](const QJsonObject &page) {
    return page["order"].toString(natural(page["file"].toString()));
  };
  std::sort(pages.begin(), pages.end(), [&](const auto &a, const auto &b) {
    const auto x = position(a), y = position(b);
    return x == y ? a["file"].toString() < b["file"].toString() : x < y;
  });
  for (int i = 0; i < pages.size(); ++i) {
    pages[i].remove("order");
    items[start + i] = pages.at(i);
  }
  return true;
}

bool load(const QDir &dir, Catalog &catalog, QJsonArray &items, bool discoverOnly = false,
          const QHash<QString, QJsonArray> &cached = {}) {
  if (!discoverOnly) {
    if (!readBytes(dir.filePath("notebook.json"), catalog.marker))
      return false;
    const auto index = QJsonDocument::fromJson(catalog.marker).object();
    if (index.size() != 2 || index["layout"] != Layout || index["version"] != Version)
      return false;
  }
  QJsonArray refs;
  const QDir main(dir.filePath("main"));
  if (main.exists() && (!safeParents(dir, "main/page.md") || !main.isReadable()))
    return false;
  for (const auto &name : main.entryList(QDir::Dirs | QDir::NoDotAndDotDot | QDir::NoSymLinks)) {
    const auto folder = "main/" + name;
    if (dir.exists(folder + "/atlas.json"))
      return false;
    if (dir.exists(folder + "/README.md"))
      refs.append(QJsonObject{{"directory", folder}});
    else if (hasAtlas(dir, folder + "/README.md"))
      return false;
  }
  if (!readMounts(dir, catalog, refs))
    return false;
  items = {};
  QSet<QString> paths, roots;
  for (const auto &value : refs) {
    const auto ref = value.toObject();
    const auto file = home(dir, ref);
    if (file.isEmpty() || !dir.exists(file) || !registerRoot(roots, file) ||
        !appendSection(dir, ref, catalog, items, paths, cached.value(file)))
      return false;
  }
  return true;
}
} // namespace

bool hasAtlas(const QDir &dir, const QString &file) {
  QStringList files;
  return dir.exists(QFileInfo(file).path() + "/atlas.json") ||
         !records(dir, folderFor(file), files, true) || !files.isEmpty();
}
bool isMetadata(const QString &name) {
  return name.contains(QString(MetadataDir) + "/") && name.endsWith(".json");
}
QSet<QString> metadataFiles(const QDir &dir, const QJsonArray &items) {
  QStringList files;
  records(dir, MetadataDir, files, false);
  for (const auto &v : items) {
    const auto row = v.toObject();
    if (row["kind"] == "first")
      records(dir, folderFor(row["file"].toString()), files, true);
  }
  return {files.begin(), files.end()};
}
QJsonArray mountReferences(const QDir &dir, const QJsonObject &index) {
  Catalog catalog;
  QJsonArray refs;
  if (index["layout"] == Layout)
    readMounts(dir, catalog, refs);
  return refs;
}
bool readAtlasMetadata(const QDir &dir, const QString &file, QJsonObject &atlas, QJsonArray &pages) {
  Catalog catalog;
  // Portable export must still report an incomplete source.
  return readSection(dir, file, catalog, atlas, pages, true);
}
bool readAtlas(const QDir &dir, const QJsonObject &ref, QJsonArray &items, QSet<QString> &paths, QByteArray *digest) {
  Catalog catalog;
  if (!appendSection(dir, ref, catalog, items, paths))
    return false;
  if (digest)
    *digest = catalog.revision();
  return true;
}
bool readIndex(const QString &path, QJsonArray &items, QByteArray *rev, QString *version,
               const QJsonArray *previous, const QString &visibleDirectory) {
  const auto dir = QFileInfo(path).absoluteDir();
  QHash<QString, QJsonArray> cached;
  if (previous && rev)
    for (const auto &v : *previous) {
      const auto row = v.toObject();
      const auto owner = row["kind"] == "first" ? row["file"].toString() : row["owner"].toString();
      if (QFileInfo(dir, owner).absolutePath() != visibleDirectory)
        cached[owner].append(v);
    }
  Catalog catalog;
  if (!load(dir, catalog, items, false, cached))
    return false;
  if (!cached.isEmpty() && *rev != catalog.revision())
    return readIndex(path, items, rev, version);
  if (rev)
    *rev = catalog.revision();
  if (version)
    *version = Version;
  return true;
}
bool discover(const QDir &dir, QJsonArray &items) {
  Catalog catalog;
  return load(dir, catalog, items, true);
}

// During a move the editor retains the old paths until commit. Resolve the
// entire tree in one pass, including children whose parent moved with them.
void resolvePaths(QJsonArray &items) {
  QHash<QString, QString> paths;
  for (const auto &value : items) {
    const auto row = value.toObject();
    paths.insert(row["sourcePath"].toString(), row["file"].toString());
  }
  for (int i = 0; i < items.size(); ++i) {
    auto row = items.at(i).toObject();
    for (const auto field : {"parent", "owner"}) {
      const auto old = row.value(field).toString();
      if (!old.isEmpty())
        row[field] = paths.value(old, old);
    }
    row["sourcePath"] = row.value("file");
    items[i] = row;
  }
}

namespace {
QJsonObject properties(const QJsonObject &row, const QString &title) {
  QJsonObject data;
  if (row["title"].toString() != title && !row["title"].toString().isEmpty())
    data["title"] = row["title"];
  for (const auto &flag : {"private", "readOnly", "implicit"})
    if (row[flag].toBool())
      data[flag] = true;
  return data;
}

struct Page {
  QString name, original, position;
  QJsonObject data;
  bool moved;
};

enum class PendingAction { Keep, Detach, Conflict };
constexpr PendingAction pendingAction(bool detached, bool sameHome, bool claimed) {
  if (detached)
    return PendingAction::Detach;
  return sameHome && !claimed ? PendingAction::Keep : PendingAction::Conflict;
}
static_assert(pendingAction(false, true, false) == PendingAction::Keep);
static_assert(pendingAction(false, true, true) == PendingAction::Conflict);
static_assert(pendingAction(false, false, false) == PendingAction::Conflict);
static_assert(pendingAction(true, false, false) == PendingAction::Detach);

void storePages(Catalog &next, QList<Page> &siblings) {
  QString left;
  for (int i = 0; i < siblings.size();) {
    int end = i;
    while (end < siblings.size() && siblings[end].moved)
      ++end;
    const auto right = end == siblings.size() ? QString() : siblings[end].position;
    if (i == end)
      ++end;
    for (; i < end; ++i) {
      auto &page = siblings[i];
      if (page.moved) {
        auto fits = [&](const QString &p) { return left < p && (right.isEmpty() || p < right); };
        if (fits(page.original))
          page.position = page.original;
        else if (!fits(page.position))
          page.position = between(left, right);
      }
      left = page.position;
      if (left != page.original)
        page.data["order"] = left;
      next.add(page.name, page.data);
    }
  }
}
} // namespace

bool SaveBatch::stageIndex(const QDir &dir, const QJsonArray &items, const QByteArray &expected,
                           QString &error, QByteArray *next, const QSet<QString> &moved) {
  setNotebook(dir);
  error = "图鉴目录或元数据已变化，请先检查同步状态。";
  Catalog old, after;
  QJsonArray disk;
  if (!load(dir, old, disk, expected.isEmpty()) || (!expected.isEmpty() && old.revision() != expected))
    return false;
  QHash<QString, QString> paths;
  QHash<QString, QJsonArray> children;
  QMap<QPair<QString, QString>, QSet<QString>> titles;
  QSet<QString> roots, known;
  for (const auto &value : items) {
    const auto row = value.toObject();
    const auto key = row["sourcePath"].toString(), file = row["file"].toString();
    if (file.isEmpty() || key.isEmpty() || paths.contains(key) || known.contains(titleKey(file)))
      return false;
    paths.insert(key, file);
    known.insert(titleKey(file));
    auto &used = titles[{row["owner"].toString(), row["parent"].toString()}];
    const auto title = titleKey(row["title"].toString());
    if (used.contains(title)) {
      error = "同一层级已有同名项，请重命名后重试。";
      return false;
    }
    used.insert(title);
    if (row["kind"] == "second")
      children[row["owner"].toString()].append(row);
    else if (row["kind"] != "first")
      return false;
  }
  for (const auto &value : items) {
    const auto atlas = value.toObject();
    if (atlas["kind"] != "first")
      continue;
    const auto file = atlas["file"].toString(), folder = QFileInfo(file).path();
    const auto meta = folderFor(file);
    const auto dirname = QFileInfo(folder).fileName();
    if (file != folder + "/README.md" || !registerRoot(roots, file) || !safeFolder(dir, meta))
      return false;
    after.homes.insert(file);
    auto header = properties(atlas, dirname);
    const auto parent = paths.value(atlas["parent"].toString());
    if (!atlas["parent"].toString().isEmpty() && parent.isEmpty())
      return false;
    const auto relation = QDir::isAbsolutePath(parent) ? dir.relativeFilePath(parent) : parent;
    if (atlas.contains("mount")) {
      QJsonObject ref{{"mount", atlas["mount"]}};
      if (!relation.isEmpty())
        ref["parent"] = relation;
      if (home(dir, ref) != file)
        return false;
      auto name = old.bindings.value(file);
      if (name.isEmpty()) {
        const auto prefix = QString(MetadataDir) + "/" + exportBaseName(dirname);
        name = prefix + ".mount.json";
        for (int i = 2; old.files.contains(name) || after.files.contains(name); ++i)
          name = prefix + "-" + QString::number(i) + ".mount.json";
      }
      after.add(name, ref);
      if (!old.homes.contains(file) && hasAtlas(dir, file)) {
        QJsonObject existing;
        QJsonArray entries;
        if (!readSection(dir, file, after, existing, entries))
          return false;
        children.remove(atlas["sourcePath"].toString());
        continue;
      }
    } else {
      if (home(dir, {{"directory", folder}}) != file)
        return false;
      if (!relation.isEmpty())
        header["parent"] = relation;
    }
    after.add(meta + "/README.md.json", header);
    QHash<QString, QList<Page>> groups;
    const auto pages = children.take(atlas["sourcePath"].toString());
    for (const auto &child : pages) {
      const auto page = child.toObject();
      const auto full = page["file"].toString();
      const auto rel = full.mid(folder.size() + 1);
      if (!full.startsWith(folder + "/") || !validPath("sub/" + rel) ||
          rel.compare("README.md", Qt::CaseInsensitive) == 0)
        return false;
      const auto previous = page["sourcePath"].toString();
      const auto base = natural(rel);
      const auto position = old.order.value(previous, page["order"].toString(base));
      groups[page["parent"].toString()].append(
          {meta + "/" + rel + ".json", base, position, properties(page, documentTitle(rel)), moved.contains(previous)});
    }
    for (auto &group : groups)
      storePages(after, group);
  }
  if (!children.isEmpty())
    return false;

  // Detaching a mount leaves its complete directory untouched.
  QSet<QString> detached;
  for (auto it = old.bindings.cbegin(); it != old.bindings.cend(); ++it)
    if (!paths.contains(it.key()) && !after.homes.contains(it.key()))
      detached.insert(folderFor(it.key()) + "/");
  for (auto it = old.pending.cbegin(); it != old.pending.cend(); ++it) {
    const auto &page = it.value();
    const auto action = pendingAction(detached.contains(folderFor(page.home) + "/"),
                                      paths.value(page.home) == page.home,
                                      paths.contains(page.path) || known.contains(titleKey(page.path)));
    if (action == PendingAction::Detach)
      continue;
    if (action == PendingAction::Conflict) {
      error = "正文缺失或正在同步，不能占用原路径或移动所属图鉴：" + page.path;
      return false;
    }
    after.files.insert(it.key(), old.files.value(it.key()));
    after.pending.insert(it.key(), page);
  }
  // Only metadata belonging to an explicitly deleted document follows
  // it to the system trash. Index maintenance and moves have no such owner.
  QSet<QString> deletedDocuments;
  for (const auto &change : std::as_const(changes))
    if (change.removal == Removal::Trash && change.before && !change.after)
      deletedDocuments.insert(change.path);
  auto publish = [&](const QString &name, std::optional<QByteArray> bytes,
                     Removal removal = Removal::Internal) {
    const auto target = dir.filePath(name);
    if (!prepareDirectory(dir, QFileInfo(target).absolutePath()))
      return false;
    auto lock = tryWriteLock(target);
    if (!lock) {
      error = "元数据正在使用：" + target;
      return false;
    }
    metadataLocks.append(lock);
    const auto digest = old.files.contains(name) ? hash(old.files.value(name)) : QByteArray();
    return stageRaw(target, bytes, error, &digest, removal);
  };
  for (auto it = after.files.begin(); it != after.files.end(); ++it) {
    const auto prior = old.files.value(it.key());
    if (!prior.isEmpty() && QJsonDocument::fromJson(prior) == QJsonDocument::fromJson(it.value())) {
      it.value() = prior;
      continue;
    }
    if (!old.files.contains(it.key()) && dir.exists(it.key())) {
      QByteArray bytes;
      if (!readBytes(dir.filePath(it.key()), bytes) || bytes != it.value())
        return false;
      continue;
    }
    if (!publish(it.key(), it.value()))
      return false;
  }
  for (auto it = old.files.cbegin(); it != old.files.cend(); ++it) {
    const auto name = it.key();
    if (after.files.contains(name) || std::any_of(detached.begin(), detached.end(),
        [&](const auto &prefix) { return name.startsWith(prefix); }))
      continue;
    auto removal = Removal::Internal;
    if (!name.endsWith(".mount.json")) {
      const auto path = QString(name).replace("/assets/guidance/", "/").chopped(5);
      if (!dir.exists(path)) {
        error = "正文缺失或正在同步，保留原元数据：" + path;
        return false;
      }
      if (deletedDocuments.contains(QFileInfo(dir, path).canonicalFilePath()))
        removal = Removal::Trash;
    }
    if (!publish(name, std::nullopt, removal))
      return false;
  }
  after.marker = old.marker;
  if (after.marker.isEmpty()) {
    after.marker = QJsonDocument(QJsonObject{{"version", Version}, {"layout", Layout}}).toJson();
    const QByteArray absent;
    if (!stageRaw(dir.filePath("notebook.json"), after.marker, error, &absent))
      return false;
  }
  if (next)
    *next = after.revision();
  error.clear();
  return true;
}
} // namespace MdStore
