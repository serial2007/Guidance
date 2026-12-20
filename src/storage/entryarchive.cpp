#include "storage/entryarchive.h"
#include "storage/appcache.h"
#include "storage/mdstore.h"
#include <archive.h>
#include <archive_entry.h>

namespace EntryArchive {
namespace {
constexpr qint64 MaxFile = 64LL << 20;
constexpr qint64 MaxManifest = 256LL << 20;
constexpr qint64 MaxTotal = 2LL << 30;
constexpr auto Manifest = "guidance.json";
using Writer = std::unique_ptr<archive, decltype(&archive_write_free)>;
using Reader = std::unique_ptr<archive, decltype(&archive_read_free)>;

QString digest(const QByteArray &bytes) {
  return QString::fromLatin1(
      QCryptographicHash::hash(bytes, QCryptographicHash::Sha256).toHex());
}

// ZIP member names are ASCII content hashes. Original names live only in the
// manifest, not in paths handed to an extractor.
bool validAsset(const QString &name) {
  static const QRegularExpression invalid(
      R"([\\:*?"<>|\x00-\x1f]|(?:^|/)(?:[. ]|(?:CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\.|/|$))|[. ]/|//)",
      QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression image(
      R"(\.(?:png|jpe?g|gif|bmp|webp|svg|avif|tiff?|ico|heic)$)",
      QRegularExpression::CaseInsensitiveOption);
  return name.startsWith("assets/") && name.size() <= 1024 &&
         !invalid.match(name).hasMatch() && image.match(name).hasMatch() &&
         QDir::cleanPath(name) == name;
}

bool safePath(const QDir &data, const QString &name) {
  if (!validAsset(name))
    return false;
  QString current = data.absolutePath();
  for (const auto &part : name.split('/')) {
    current += "/" + part;
    const QFileInfo info(current);
    if (info.isSymLink() || info.isJunction())
      return false;
  }
  return true;
}

void references(const QString &body, const QString &rich, QSet<QString> &refs,
                QSet<QString> *legacy = nullptr) {
  auto add = [&](const QString &ref) {
    const auto name = QUrl(ref).path();
    if (validAsset(name))
      refs.insert(name);
  };
  static const QRegularExpression html(
      R"rx(<img\b[^>]*\bsrc=["'](assets/[^"']+)["'])rx",
      QRegularExpression::CaseInsensitiveOption);
  for (const auto &asset : MdStore::imageAssets(body))
    add(asset);
  const auto pos = rich.lastIndexOf("\n<!--Guidance:");
  bool hasFormulas = false;
  if (pos >= 0 && rich.endsWith("-->")) {
    const auto blocks = QJsonDocument::fromJson(
        QByteArray::fromBase64(rich.mid(pos + 14).chopped(3).toLatin1())).array();
    for (const auto &block : blocks) {
      hasFormulas |= !block.toObject()["formulas"].toArray().isEmpty();
      for (const auto &image : block.toObject()["images"].toArray())
        add(image.toArray().at(1).toString());
    }
  }
  auto matches = html.globalMatch(rich);
  while (matches.hasNext()) {
    const auto name = matches.next().captured(1).replace("&amp;", "&");
    if (hasFormulas && AppCache::legacyFormula(name)) {
      if (legacy)
        legacy->insert(name);
    } else {
      add(name);
    }
  }
}

bool appendFile(archive *zip, const QByteArray &name, const QByteArray &bytes) {
  std::unique_ptr<archive_entry, decltype(&archive_entry_free)> entry(
      archive_entry_new(), archive_entry_free);
  archive_entry_set_pathname(entry.get(), name.constData());
  archive_entry_set_filetype(entry.get(), AE_IFREG);
  archive_entry_set_perm(entry.get(), 0600);
  archive_entry_set_size(entry.get(), bytes.size());
  return archive_write_header(zip, entry.get()) == ARCHIVE_OK &&
         archive_write_data(zip, bytes.constData(), bytes.size()) ==
             bytes.size() &&
         archive_write_finish_entry(zip) == ARCHIVE_OK;
}

bool readZip(const QString &file, const QTemporaryDir &stage,
             QJsonObject &manifest, QSet<QString> &hashes) {
  QFile input(file);
  Reader zip(archive_read_new(), archive_read_free);
  if (!input.open(QIODevice::ReadOnly) ||
      archive_read_support_format_zip_seekable(zip.get()) != ARCHIVE_OK ||
      archive_read_open_fd(zip.get(), input.handle(), 65536) != ARCHIVE_OK)
    return false;
  qint64 remaining = MaxTotal;
  archive_entry *entry = nullptr;
  int status;
  static const QRegularExpression member(R"(^assets/[a-f0-9]{64}$)");
  while ((status = archive_read_next_header(zip.get(), &entry)) == ARCHIVE_OK) {
    const auto name = QString::fromUtf8(archive_entry_pathname(entry));
    const auto size = archive_entry_size(entry);
    const bool index = name == Manifest;
    if (archive_entry_filetype(entry) != AE_IFREG ||
        archive_entry_is_encrypted(entry) || archive_entry_symlink(entry) ||
        archive_entry_hardlink(entry) ||
        (index ? !manifest.isEmpty() : !member.match(name).hasMatch()) ||
        size <= 0 || size > (index ? MaxManifest : MaxFile) ||
        size > remaining || (!index && hashes.size() >= MaxNodes))
      return false;
    remaining -= size;
    QByteArray bytes(size, Qt::Uninitialized);
    char extra;
    if (archive_read_data(zip.get(), bytes.data(), size) != size ||
        archive_read_data(zip.get(), &extra, 1) != 0)
      return false;
    if (index) {
      manifest = QJsonDocument::fromJson(bytes).object();
      if (manifest.isEmpty())
        return false;
    } else {
      const auto hash = digest(bytes);
      if (hashes.contains(hash) || name != "assets/" + hash)
        return false;
      hashes.insert(hash);
      QFile staged(stage.filePath(hash));
      if (!staged.open(QIODevice::WriteOnly) || staged.write(bytes) != size ||
          !staged.flush())
        return false;
    }
  }
  return status == ARCHIVE_EOF && archive_read_close(zip.get()) == ARCHIVE_OK &&
         manifest["format"] == "Guidance-1";
}

bool installAssets(const QDir &data, const QTemporaryDir &stage,
                   const QJsonObject &assets, const QSet<QString> &hashes,
                   const QSet<QString> &refs, const QSet<QString> &legacy, QString &error) {
  QStringList created;
  QSet<QString> used;
  qint64 remaining = MaxTotal;
  for (auto it = assets.begin(); it != assets.end(); ++it) {
    const auto hash = it.value().toString();
    if (!hashes.contains(hash) || (!refs.contains(it.key()) && !legacy.contains(it.key())) ||
        !safePath(data, it.key()))
      return false;
    used.insert(hash);
    remaining -= QFileInfo(stage.filePath(hash)).size();
    if (remaining < 0)
      return false;
  }
  if (used != hashes)
    return false;
  for (const auto &ref : refs)
    if (!assets.contains(ref))
      return false;
  for (auto it = assets.begin(); it != assets.end(); ++it) {
    // Older packages included generated formula files. Validate their hashes
    // above, but only install actual attachments referenced by the document.
    if (!refs.contains(it.key()))
      continue;
    const auto hash = it.value().toString();
    const auto target = data.filePath(it.key());
    QFile existing(target);
    if (existing.exists()) {
      if (existing.open(QIODevice::ReadOnly) && existing.size() <= MaxFile &&
          digest(existing.readAll()) == hash)
        continue;
      error = "同名素材内容不同：" + it.key();
    } else if (QDir().mkpath(QFileInfo(target).absolutePath()) &&
               QFile::copy(stage.filePath(hash), target)) {
      created << target;
      continue;
    } else {
      error = "无法写入素材：" + it.key();
    }
    for (const auto &path : created)
      QFile::remove(path);
    return false;
  }
  return true;
}
} // namespace

bool write(const QString &file, const QDir &data, Tree *tree, Branch *branch,
           Item *source, bool includePrivate, QString &error) {
  if (!includePrivate && Tree::privateRoot(source)) {
    error = "请先开启私密视图。";
    return false;
  }
  const QString scope = !source                 ? "dictionary"
                        : isSecondLevel(source) ? "second"
                                                : "first";
  QHash<QString, QDir> sources;
  int count = 0;
  error = "词条数量、层级或内容大小超出限制。";
  std::function<bool(Item *, int, QJsonArray &)> encode =
      [&](Item *item, int depth, QJsonArray &out) {
        if (!includePrivate && Tree::isPrivate(item))
          return true;
        if (++count > MaxNodes || depth > MaxTreeDepth)
          return false;
        const auto body = item->data(0, Body).toString();
        const auto rich = item->data(0, Rich).toString();
        QSet<QString> refs;
        references(body, rich, refs);
        const auto path = item->data(0, EntryFile).toString();
        const auto base = path.isEmpty() ? data : QFileInfo(QDir(data.filePath("..")), path).absoluteDir();
        for (const auto &ref : refs) {
          if (sources.contains(ref) && sources.value(ref) != base) {
            QByteArray a, b;
            if (!safePath(base, ref) || !safePath(sources.value(ref), ref) ||
                !MdStore::readBytes(base.filePath(ref), a) ||
                !MdStore::readBytes(sources.value(ref).filePath(ref), b) || a != b) {
              error = "不同目录有同名且内容不同的素材：" + ref;
              return false;
            }
          }
          sources.insert(ref, base);
        }
        QJsonArray children, entries;
        for (int i = 0; i < item->childCount(); ++i)
          if (!encode(item->child(i), depth + 1, children))
            return false;
        for (auto *root : branch->entries(item))
          if (!encode(root, 1, entries))
            return false;
        out.append(QJsonObject{{"title", item->text(0)},
                               {"body", body},
                               {"eol", item->data(0, LineEnding).toString()},
                               {"bom", item->data(0, EntryBom).toBool()},
                               {"private", Tree::isPrivate(item)},
                               {"readOnly", item->data(0, EntryReadOnly).toBool()},
                               {"children", children},
                               {"entries", entries}});
        return true;
      };
  QJsonArray roots;
  if (source) {
    if (!encode(source, 1, roots))
      return false;
  } else {
    for (int i = 0; i < tree->entryCount(); ++i)
      if (!encode(tree->entryAt(i), 1, roots))
        return false;
  }
  QSaveFile output(file);
  Writer zip(archive_write_new(), archive_write_free);
  error = "无法写入压缩包：" + file;
  auto writeBytes = [](archive *, void *device, const void *p,
                       size_t n) -> la_ssize_t {
    return static_cast<QSaveFile *>(device)->write(static_cast<const char *>(p),
                                                   n);
  };
  if (!output.open(QIODevice::WriteOnly) ||
      archive_write_set_format_zip(zip.get()) != ARCHIVE_OK ||
      archive_write_open(zip.get(), &output, nullptr, writeBytes, nullptr) !=
          ARCHIVE_OK)
    return false;
  QJsonObject assets;
  if (sources.size() > MaxNodes)
    return false;
  QSet<QString> hashes;
  qint64 remaining = MaxTotal;
  for (auto it = sources.cbegin(); it != sources.cend(); ++it) {
    const auto &ref = it.key();
    QFile asset(it.value().filePath(ref));
    if (!safePath(it.value(), ref) || !asset.open(QIODevice::ReadOnly) ||
        asset.size() <= 0 || asset.size() > MaxFile ||
        asset.size() > remaining) {
      error = "无法打包素材：" + ref;
      return false;
    }
    const auto bytes = asset.readAll();
    remaining -= bytes.size();
    const auto hash = digest(bytes);
    if (bytes.size() != asset.size() ||
        (!hashes.contains(hash) &&
         !appendFile(zip.get(), "assets/" + hash.toLatin1(), bytes)))
      return false;
    hashes.insert(hash);
    assets.insert(ref, hash);
  }
  const auto json = QJsonDocument(QJsonObject{{"format", "Guidance-1"},
                                              {"scope", scope},
                                              {"roots", roots},
                                              {"assets", assets}})
                        .toJson(QJsonDocument::Compact);
  if (json.size() > MaxManifest || json.size() > remaining ||
      !appendFile(zip.get(), Manifest, json) ||
      archive_write_close(zip.get()) != ARCHIVE_OK || !output.commit())
    return false;
  error.clear();
  return true;
}

bool read(const QString &file, const QDir &data, Tree *tree, Branch *branch,
          Item *destination, Item *&selected, QString &error) {
  selected = nullptr;
  error = "压缩包损坏或格式不受支持。";
  QTemporaryDir stage;
  QJsonObject manifest;
  QSet<QString> hashes, refs, legacy;
  if (!stage.isValid() || !readZip(file, stage, manifest, hashes))
    return false;
  const auto scope = manifest["scope"].toString();
  const bool second = scope == "second";
  auto roots = manifest["roots"].toArray();
  if ((!second && scope != "first" && scope != "dictionary") ||
      !manifest["assets"].isObject() || !manifest["roots"].isArray() ||
      (scope != "dictionary" && roots.size() != 1))
    return false;
  Item *owner = nullptr, *parent = nullptr;
  if (second) {
    parent = isSecondLevel(destination) ? destination : nullptr;
    owner = parent        ? itemOwner(parent)
            : destination ? destination
                          : tree->currentEntry();
    if (!owner) {
      error = "请先选择接收词条的图鉴。";
      return false;
    }
  } else if (scope == "first") {
    if (isSecondLevel(destination)) {
      error = "请选择图鉴，或从文件菜单加载到根目录。";
      return false;
    }
    parent = destination;
  }
  int count = 0, depth = 1;
  tree->forEachEntry([&](Item *) { ++count; });
  branch->forEachEntry([&](Item *) { ++count; });
  for (Item *p = parent; p; p = p->parent())
    ++depth;
  std::function<bool(QJsonArray &, bool, int)> validate =
      [&](QJsonArray &nodes, bool sub, int level) {
        for (qsizetype i = 0; i < nodes.size(); ++i) {
          auto obj = nodes.at(i).toObject();
          auto children = obj["children"].toArray(), entries = obj["entries"].toArray();
          if (++count > MaxNodes || level > MaxTreeDepth ||
              !obj["title"].isString() || !obj["body"].isString() ||
              (obj.contains("rich") && !obj["rich"].isString()) || !obj["private"].isBool() ||
              (obj.contains("readOnly") && !obj["readOnly"].isBool()) ||
              !obj["children"].isArray() || !obj["entries"].isArray() ||
              (sub && !entries.isEmpty()) ||
              !validate(children, sub, level + 1) || !validate(entries, true, 1))
            return false;
          auto body = obj["body"].toString();
          const auto rich = obj.take("rich").toString();
          references(body, rich, refs, &legacy);
          if (!MdStore::mergeLegacy(body, rich, error))
            return false;
          obj["body"] = body;
          obj["children"] = children;
          obj["entries"] = entries;
          nodes[i] = obj;
        }
        return true;
      };
  if (!validate(roots, second, depth) ||
      !installAssets(data, stage, manifest["assets"].toObject(), hashes, refs, legacy,
                     error))
    return false;
  QSignalBlocker blockTree(tree), blockBranch(branch);
  std::function<void(const QJsonArray &, Item *, Item *)> attach =
      [&](const QJsonArray &nodes, Item *owner, Item *parent) {
        for (const auto &node : nodes) {
          const auto obj = node.toObject();
          auto *item = new Entry(nullptr, obj["title"].toString());
          item->setData(0, Body, obj["body"].toString());
          item->setData(0, LineEnding, obj["eol"].toString());
          item->setData(0, EntryBom, obj["bom"].toBool());
          item->setData(0, Private, obj["private"].toBool());
          item->setData(0, EntryReadOnly, obj["readOnly"].toBool());
          item->setData(0, Dirty, true);
          if (owner)
            branch->appendEntry(owner, item, parent);
          else
            (parent ? parent : tree->invisibleRootItem())->addChild(item);
          if (!selected)
            selected = item;
          attach(obj["children"].toArray(), owner, item);
          attach(obj["entries"].toArray(), item, nullptr);
        }
      };
  attach(roots, owner, parent);
  error.clear();
  return true;
}
} // namespace EntryArchive
