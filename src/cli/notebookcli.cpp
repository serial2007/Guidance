#include "document/sourceedit.h"
#include "cli/cli.h"
#include "cli/query.h"
#include "cli/documentcli.h"
#include "storage/mdstore.h"
#include "storage/fulltext.h"
#include "storage/durability.h"
#include "storage/portable.h"
#include "app/tree.h"

namespace Cli {
namespace {
// Validate both columns before resolving a document path. A missing ancestor must not
// turn a private descendant into a public root.
struct Index {
  QHash<QString, int> position;
  QHash<QString, QStringList> children;
  QSet<QString> hidden, readOnly;
  QJsonArray rows;

  QJsonObject get(const QString &id) const {
    return rows.at(position.value(id, -1)).toObject();
  }
  bool build(const QJsonArray &items) {
    rows = items;
    if (rows.size() > MdStore::MaxLibraryNodes)
      return false;
    for (int i = 0; i < rows.size(); ++i) {
      const auto obj = rows.at(i).toObject();
      const auto id = obj["sourcePath"].toString();
      if (id.isEmpty() || position.contains(id) || !obj["title"].isString() ||
          (obj["kind"] != "first" && obj["kind"] != "second") ||
          (obj.contains("private") && !obj["private"].isBool()) ||
          (obj.contains("parent") && !obj["parent"].isString()) ||
          (obj.contains("owner") && !obj["owner"].isString()))
        return false;
      position.insert(id, i);
    }
    for (const auto &v : rows) {
      const auto obj = v.toObject();
      const auto id = obj["sourcePath"].toString(), owner = obj["owner"].toString(), parent = obj["parent"].toString();
      if ((obj["kind"] == "first") != owner.isEmpty() ||
          (!owner.isEmpty() && get(owner)["kind"] != "first") ||
          (!parent.isEmpty() && (!position.contains(parent) || get(parent)["owner"].toString() != owner)))
        return false;
      children[parent.isEmpty() ? owner : parent].append(id);
    }
    int visited = 0;
    auto walk = [&](auto &&self, const QString &id, bool secret, int depth) -> bool {
      const auto row = get(id);
      if (row["kind"] == "second" && row["parent"].toString().isEmpty())
        depth = 1;
      if (depth > MaxTreeDepth)
        return false;
      ++visited;
      const auto parent = row["parent"].toString();
      if (row["readOnly"].toBool() || readOnly.contains(parent.isEmpty() ? row["owner"].toString() : parent))
        readOnly.insert(id);
      secret |= row["private"].toBool();
      if (secret)
        hidden.insert(id);
      for (const auto &child : children.value(id))
        if (!self(self, child, secret, depth + 1))
          return false;
      return true;
    };
    for (const auto &root : children.value({}))
      if (!walk(walk, root, false, 1))
        return false;
    return visited == rows.size();
  }
  bool visible(const QString &id, bool privacy) const {
    return position.contains(id) && (privacy || !hidden.contains(id));
  }
  QStringList subtree(const QString &root, bool privacy) const {
    QStringList out;
    auto walk = [&](auto &&self, const QString &id) -> void {
      if (!visible(id, privacy))
        return;
      out << id;
      for (const auto &child : children.value(id))
        self(self, child);
    };
    if (root.isEmpty()) {
      for (const auto &id : children.value({}))
        walk(walk, id);
    } else {
      walk(walk, root);
    }
    return out;
  }
  QJsonObject describe(QString id) const {
    auto result = get(id);
    result.remove("sourcePath");
    result["private"] = hidden.contains(id);
    result["readOnly"] = readOnly.contains(id);
    QStringList path;
    while (!id.isEmpty()) {
      const auto row = get(id);
      path.prepend(row["title"].toString());
      id = row["parent"].toString();
      if (id.isEmpty())
        id = row["owner"].toString();
    }
    result["path"] = QJsonArray::fromStringList(path);
    return result;
  }
};

QJsonObject resolve(const QDir &dir, const Index &index, const QJsonObject &request, QString &id) {
  const bool privacy = request["private"].toBool();
  if (!id.isEmpty() && (index.visible(id, privacy) || request["command"] != "locate"))
    return index.visible(id, privacy) ? success() : missing();
  const auto name = request["file"].toString(id);
  const auto path = QDir::fromNativeSeparators(request["path"].toString(id));
  const auto absolute = path.isEmpty() ? QString() : QDir::cleanPath(dir.absoluteFilePath(path));
  QJsonArray candidates;
  for (const auto &value : index.rows) {
    const auto row = value.toObject();
    const auto key = row["sourcePath"].toString();
    if (!index.visible(key, privacy))
      continue;
    const auto file = row["file"].toString();
    const auto full = dir.absoluteFilePath(file);
    if (absolute == full || absolute == MdStore::richFile(full) ||
        (!name.isEmpty() && (row["title"] == name || QFileInfo(file).fileName() == name ||
                             QFileInfo(file).completeBaseName() == name ||
                             (name.contains('/') && index.describe(key)["path"].toVariant().toStringList().join('/') == name)))) {
      candidates.append(index.describe(key));
      id = key;
    }
  }
  if (candidates.isEmpty())
    return missing();
  if (candidates.size() > 1) {
    auto result = fail("匹配到多个词条，请用 --path 指定路径。", 4);
    result["candidates"] = candidates;
    return result;
  }
  return success();
}

QJsonObject bookInfo(const QDir &dir, const Index &index, bool privacy, const QString &version) {
  int first = 0, second = 0, styled = 0, absent = 0;
  qint64 bytes = 0;
  for (const auto &value : index.rows) {
    const auto row = value.toObject();
    if (!index.visible(row["sourcePath"].toString(), privacy))
      continue;
    row["kind"] == "first" ? ++first : ++second;
    const QFileInfo file(dir.absoluteFilePath(row["file"].toString()));
    if (file.isFile() && !file.isSymLink())
      bytes += file.size();
    else if (!file.isDir() && !row["implicit"].toBool())
      ++absent;
    styled += QFileInfo::exists(MdStore::richFile(file.absoluteFilePath()));
  }
  return success({{"name",dir.dirName()},{"notebook",dir.absolutePath()},{"version",version},
                  {"index",dir.absoluteFilePath("notebook.json")},{"main",dir.absoluteFilePath("main")},
                  {"count",first+second},{"first",first},
                  {"second",second},{"styled",styled},{"missing",absent},{"markdownBytes",bytes}});
}

QJsonObject listing(const QDir &dir, const Index &index, const QJsonObject &r) {
  const auto root = r["root"].toString();
  const bool privacy = r["private"].toBool(), search = r["command"] == "search";
  if (!root.isEmpty() && !index.visible(root, privacy))
    return missing();
  bool ok = false;
  const int limit = r["limit"].toString("100").toInt(&ok);
  if (!ok || limit < 1 || limit > MaxNodes)
    return fail("limit 必须在 1 到 100000 之间。", 2);
  const int offset = r["offset"].toString("0").toInt(&ok);
  if (!ok || offset < 0)
    return fail("offset 必须是非负整数。", 2);
  FullText::Matcher pattern;
  std::unique_ptr<FullText::Reader> reader;
  if (search) {
    const auto needle = r["arg"].toString();
    const bool words = r["words"].toBool();
    pattern.set(needle, !r["exact"].toBool(), r["case-sensitive"].toBool(), words);
    if (!r["titles"].toBool())
      reader = std::make_unique<FullText::Reader>(dir, needle, words, privacy);
  }
  QJsonArray results;
  int skipped = 0;
  for (const auto &id : index.subtree(root, privacy)) {
    const auto row = index.get(id);
    QString snippet;
    int line = 0;
    if (search && !pattern.contains(row["title"].toString())) {
      if (!reader || !reader->mayContain(row))
        continue;
      QString body, rich;
      QByteArray rev;
      bool bom;
      if (!MdStore::readContent(dir, row, body, rich, bom, rev))
        return fail("无法读取词条：" + id);
      const auto pos = pattern.indexIn(body);
      if (pos < 0)
        continue;
      line = 1 + QStringView(body).left(pos).count('\n');
      snippet = body.mid(qMax<qsizetype>(0, pos - 48), 160);
    }
    if (skipped++ < offset)
      continue;
    if (results.size() == limit)
      return success({{"items", results}, {"next", offset + limit}});
    auto item = index.describe(id);
    item["absolutePath"] = dir.absoluteFilePath(row["file"].toString());
    if (search) {
      item["match"] = snippet.isEmpty() ? "title" : "body";
      if (!snippet.isEmpty()) {
        item["snippet"] = snippet;
        item["line"] = line;
      }
    }
    results.append(item);
  }
  return success({{"items", results}, {"next", QJsonValue::Null}});
}

QJsonObject changeMount(const QDir &dir, const Index &index, QJsonObject atlas,
                        const QJsonObject &r, const QByteArray &revision) {
  const bool create = r["command"] == "create", detach = r["command"] == "unmount";
  if (atlas["kind"] != "first" || atlas.contains("mount") != detach)
    return fail("请选择挂载状态相符的图鉴。", 4);
  const auto id = atlas["sourcePath"].toString();
  QList<MdStore::WriteLock> locks;
  auto lock = [&](const QString &file) {
    auto guard = MdStore::tryWriteLock(dir.filePath(file));
    if (!guard)
      return false;
    locks.append(guard);
    return true;
  };
  QJsonArray rows;
  QSet<QString> ids;
  for (const auto &v : index.rows) {
    const auto row = v.toObject();
    const auto key = row["sourcePath"].toString();
    if (key != id && row["owner"] != id) {
      if (detach && row["parent"] == id)
        return fail("请先移出子图鉴。", 4);
      rows.append(row);
      ids.insert(key);
      continue;
    }
    if (!detach && row["owner"] == id)
      return fail("图鉴已有词条，请先移出。", 4);
    if (!index.visible(key, r["private"].toBool()) ||
        (!row["implicit"].toBool() && !lock(row["file"].toString())))
      return fail("图鉴或词条私密、只读或正在使用。", 4);
  }
  MdStore::SaveBatch batch;
  batch.setNotebook(dir);
  QString error;
  QByteArray rev;
  if (!detach) {
    const auto destination = r[create ? "mount" : "second"].toString();
    if (!MdStore::setMount(dir, atlas, destination, r["mkdir"].toBool(), error))
      return fail(error, 4);
    const auto folder = MdStore::mountPath(dir, atlas["mount"].toString());
    const auto file = folder + "/README.md";
    if (!lock(file))
      return fail("图鉴首页正在使用或不可写。", 4);
    if (MdStore::hasAtlas(dir, file)) {
      if (!create || r.contains("text") || r.contains("secret"))
        return fail("已有独立图鉴，请用 create 标题 --mount 目录直接链接。", 4);
      const auto first = rows.size();
      const QJsonObject ref{{"mount",atlas["mount"]},{"parent",atlas["parent"]}};
      if (!MdStore::readAtlas(dir, ref, rows, ids))
        return fail("无法加载图鉴或路径冲突。", 4);
      atlas = rows.at(first).toObject();
      if (atlas["private"].toBool() && !r["private"].toBool())
        return missing();
    } else {
      const auto old = atlas["file"].toString();
      QString body = r["text"].toString(), rich;
      bool bom = false;
      if (!create) {
        QByteArray oldRev;
        if (!MdStore::readContent(dir, atlas, body, rich, bom, oldRev))
          return fail("无法读取图鉴首页。", 4);
        const auto source = dir.filePath(old);
        const auto style = MdStore::readFileStyle(source, oldRev);
        if (!style.problem.isEmpty()) {
          auto reply = fail(style.problem, 4);
          describeStyle(reply, source, style);
          return reply;
        }
        if (!batch.remove(source, std::nullopt, error, &oldRev, MdStore::Removal::Relocated) ||
            !batch.remove(MdStore::richFile(source), std::nullopt, error, &style.revision, MdStore::Removal::Relocated))
          return fail(error, 4);
        if (!body.isEmpty() || !rich.isEmpty()) {
          if (dir.exists(file))
            return fail("目标目录已有 README.md，未覆盖。", 4);
          const auto from = QFileInfo(source).absoluteDir();
          if (!MdStore::mergeLegacy(body, rich, error) ||
              !MdStore::copyAssets(from, QDir(folder), body, error))
            return fail(error, 4);
          MdStore::rebaseLinks(body, from, QDir(folder));
        }
      }
      if (dir.exists(file)) {
        if (r.contains("text"))
          return fail("目标目录已有 README.md，未覆盖。", 4);
      } else if (dir.exists(MdStore::richFile(file)) ||
                 !batch.stageEntry(dir, file, SourceEdit::Edit::imported(body), bom, rev, error)) {
        return fail(error.isEmpty() ? "目标目录已有排版文件。" : error, 4);
      }
      atlas["file"] = file;
      rows.append(atlas);
      ids.insert(id);
      if (!MdStore::discoverEntries(dir, atlas, {}, rows, ids))
        return fail("目录不可读或词条层级无效。", 4);
    }
    if (rev.isEmpty()) {
      QByteArray bytes;
      if (!MdStore::readBytes(file, bytes) || !bytes.isValidUtf8())
        return fail("无法读取 README.md。", 4);
      rev = MdStore::hash(bytes);
    }
  }
  Index checked;
  if (!checked.build(rows))
    return fail("图鉴层级或路径冲突。", 4);
  if (!batch.stageIndex(dir, rows, revision, error) || !batch.commit(error))
    return fail(error, 4);
  auto result = success({{"file",atlas["file"]}});
  if (!detach) {
    const auto file = atlas["file"].toString();
    auto entry = checked.describe(atlas["sourcePath"].toString());
    result["entry"] = entry;
    result["revision"] = QString::fromLatin1(rev);
    describeStyle(result, file, MdStore::readFileStyle(file, rev));
  }
  return result;
}

QJsonObject removeEntries(const QDir &dir, const Index &index, const QString &id,
                          const QJsonObject &r, const QByteArray &indexRevision) {
  const auto ids = index.subtree(id, true);
  if (ids.size() > 1 && !r["recursive"].toBool())
    return fail("该词条含子项，请明确指定 --recursive。", 4);
  QSet<QString> removed(ids.begin(), ids.end());
  QList<MdStore::WriteLock> locks;
  MdStore::SaveBatch batch;
  batch.setNotebook(dir);
  QString error;
  QJsonArray keep;
  for (auto v : index.rows) {
    const auto row = v.toObject();
    const auto key = row["sourcePath"].toString();
    if (!removed.contains(key)) {
      keep.append(row);
      continue;
    }
    if (!index.visible(key, r["private"].toBool()))
      return fail("操作包含不可见词条。", 4);
    if (index.readOnly.contains(key))
      return fail("操作包含只读词条。", 4);
    if (row.contains("mount"))
      return fail("请先解除图鉴的目录挂载。", 4);
    if (row["implicit"].toBool())
      continue;
    const auto file = dir.absoluteFilePath(row["file"].toString());
    auto lock = MdStore::tryWriteLock(file);
    QByteArray bytes;
    if (!lock || !MdStore::readBytes(file, bytes))
      return fail("词条正在使用或无法读取。", 4);
    locks.append(lock);
    const auto rev = MdStore::hash(bytes);
    if (key == id && r.contains("if-match") && r["if-match"] != QString::fromLatin1(rev))
      return fail("正文版本已改变。", 4);
    const auto style = MdStore::readFileStyle(file, rev);
    if (!style.problem.isEmpty()) {
      auto error = fail(style.problem + "，已停止删除。", 4);
      describeStyle(error, file, style);
      return error;
    }
    if (!batch.remove(file, std::nullopt, error, &rev) ||
        !batch.remove(MdStore::richFile(file), std::nullopt, error, &style.revision))
      return fail(error, 4);
  }
  if (!batch.stageIndex(dir, keep, indexRevision, error) ||
      !batch.commit(error))
    return fail(error, 4);
  return success({{"deleted",QJsonArray::fromStringList(ids)}});
}
} // namespace

QJsonObject notebook(const QJsonObject &r, const Cache &cache, const Export &exportBook) {
  if (r.contains("standalone")) {
    QString error;
    const auto file = r["standalone"].toString();
    if (!MdStore::recover(QFileInfo(file).absoluteDir(), error))
      return fail(error, 4);
    return document(file, r, cache);
  }
  const QDir dir(r["notebook"].toString());
  const auto path = dir.filePath("notebook.json");
  const auto cmd = r["command"].toString(), arg = r["arg"].toString();
  const bool privacy = r["private"].toBool(), create = cmd == "create", rename = cmd == "rename";
  const bool copy = cmd == "copy";
  const bool mount = cmd == "mount" || cmd == "unmount";
  const bool relocate = cmd == "move-folder" || cmd == "restore-folder";
  const bool changeIndex = mount || relocate || create || copy || rename || cmd == "move" || cmd == "init" || cmd == "delete";
  if (cmd == "init" && !dir.mkpath("."))
    return fail("无法创建日记本目录。");
  if (!dir.exists())
    return fail("日记本目录不存在。", 3);
  QString recoveryError;
  if (!MdStore::recover(dir, recoveryError))
    return fail(recoveryError, 4);
  const auto lock = changeIndex ? MdStore::tryIndexLock(dir) : nullptr;
  if (changeIndex && !lock)
    return fail("日记本目录正在写入。", 4);
  QString error;
  MdStore::SaveBatch batch;
  batch.setNotebook(dir);
  QByteArray indexRevision;
  if (cmd == "init") {
    if (QFileInfo::exists(path))
      return fail("日记本已存在。", 4);
    QJsonArray discovered;
    if (!MdStore::prepareFolder(dir, "main") ||
        !MdStore::discover(dir, discovered) ||
        !batch.stageIndex(dir, discovered, indexRevision, error) || !batch.commit(error))
      return fail(error.isEmpty() ? "无法创建日记本。" : error);
    return success({{"notebook", dir.absolutePath()}});
  }
  QJsonArray rows;
  Index index;
  QString version;
  if (!MdStore::readIndex(path, rows, &indexRevision, &version) || !index.build(rows))
    return fail("无法读取日记本。请检查同步是否完整、元数据是否冲突。");
  if (cmd == "index") {
    if (r["clear-private"].toBool()) {
      if (privacy || r["rebuild"].toBool())
        return fail("清理私密索引不能与索引更新同时使用。", 2);
      return FullText::clearPrivate(dir, error) ? success() : fail(error);
    }
    const auto result = FullText::lookup(dir, rows, index.hidden, {}, false, r["rebuild"].toBool(), privacy);
    if (!result.ready)
      return fail(result.error);
    return success({{"indexed",result.indexed},{"updated",result.updated},
                    {"removed",result.removed},{"skipped",result.skipped}});
  }
  if (cmd == "portable") {
    QJsonObject report;
    if (!MdStore::exportPortable(dir, QFileInfo(arg).absoluteFilePath(), privacy, error, &report))
      return fail(error);
    return success(report);
  }
  if (cmd == "info")
    return bookInfo(dir, index, privacy, version);
  if (cmd == "list" || cmd == "search")
    return listing(dir, index, r);
  if (cmd == "export") {
    const auto root = r["root"].toString();
    if (!root.isEmpty() && !index.visible(root, privacy))
      return missing();
    QJsonArray visible;
    for (const auto &v : rows)
      if (index.visible(v.toObject()["sourcePath"].toString(), privacy))
        visible.append(v);
    return exportBook(r, visible);
  }
  static const QSet<QString> scans{"tasks","tags","assets","unresolved","check","search:context"};
  auto id = arg;
  if (!create && !scans.contains(cmd)) {
    const auto found = resolve(dir, index, r, id);
    if (!found["ok"].toBool())
      return found;
  }
  if (scans.contains(cmd) || cmd == "links" || cmd == "outline" || cmd == "backlinks") {
    const auto root = r["root"].toString();
    if (!root.isEmpty() && !index.visible(root, privacy))
      return missing();
    Query query(dir, r, cmd == "backlinks" ? dir.absoluteFilePath(index.get(id)["file"].toString()) : QString());
    const auto ids = cmd == "links" || cmd == "outline" ? QStringList{id} : index.subtree(root, privacy);
    for (const auto &key : ids)
      if (!query.scan(index.get(key)))
        break;
    return query.result();
  }
  if (cmd == "delete")
    return removeEntries(dir, index, id, r, indexRevision);
  if (cmd == "history") {
    const auto entries = MdStore::history(dir, dir.absoluteFilePath(index.get(id)["file"].toString()), error);
    return error.isEmpty() ? success({{"file",id},{"versions",entries}}) : fail(error);
  }
  const bool protectedEntry = !create && index.readOnly.contains(id);
  if (protectedEntry && cmd != "unmount" && !copy && cmd != "read" && cmd != "locate" && cmd != "wordcount")
    return fail("词条已设为只读。", 4);
  auto item = index.get(id);
  const auto oldFile = item["file"].toString();
  if (mount)
    return changeMount(dir, index, item, r, indexRevision);
  if (relocate) {
    const bool restore = cmd == "restore-folder";
    const auto folder = r["second"].toString();
    if (item["kind"] != "first" || (restore ? !item.contains("mount") : folder.isEmpty()))
      return fail(restore ? "请选择已挂载的图鉴。" : "请选择图鉴和目标目录。", 4);
    const auto destination = restore ? MdStore::defaultAtlasFolder(dir, item["title"].toString())
                                     : QDir(folder).absolutePath();
    if (r.contains("sourceFolder") &&
        (r["sourceFolder"] != QFileInfo(dir, oldFile).absolutePath() || r["targetFolder"] != destination))
      return fail("图鉴位置已变化，请重新确认。", 4);
    for (const auto &v : rows) {
      const auto row = v.toObject();
      const auto key = row["sourcePath"].toString();
      if (row["owner"] == id && (!index.visible(key, privacy) || index.readOnly.contains(key)))
        return fail("图鉴含有不可见或只读词条。", 4);
    }
    if (!MdStore::relocateAtlas(dir, item, rows, indexRevision, destination, restore, error))
      return fail(error, 4);
    const auto newFile = (restore ? dir.relativeFilePath(destination) : destination) + "/README.md";
    return success({{"file", newFile}, {"directory", destination}});
  }
  const auto target = dir.absoluteFilePath(oldFile);
  if (cmd == "read" || cmd == "locate" || cmd == "wordcount" || cmd == "write") {
    auto reply = document(target, r, cache, item["implicit"].toBool());
    reply["notebook"] = dir.absolutePath();
    if (protectedEntry && cmd == "locate")
      reply["locked"] = true;
    reply["entry"] = index.describe(id);
    reply["file"] = id;
    return reply;
  }
  if (cmd == "restore") {
    auto guard = MdStore::tryWriteLock(target);
    if (!guard)
      return fail("词条正在使用或只读。", 4);
    QByteArray bytes;
    if (!MdStore::readBytes(target, bytes))
      return fail("无法读取当前版本。");
    const auto current = MdStore::hash(bytes);
    if (r.contains("if-match") && r["if-match"].toString() != QString::fromLatin1(current))
      return fail("正文版本已改变。", 4);
    const auto style = MdStore::readFileStyle(target, current);
    if (!MdStore::restoreVersion(dir, target, r["second"].toString(), current, style.revision, error))
      return fail(error);
    return success({{"file",id},{"restored",r["second"]}});
  }
  if (!changeIndex && cmd != "append" && cmd != "prepend" && cmd != "replace" && cmd != "task")
    return fail("未知的词条操作。", 2);
  QString body, rich;
  QByteArray revision;
  bool bom = false;
  MdStore::WriteLock writeLock;
  if (!create) {
    if (!copy) {
      writeLock = MdStore::tryWriteLock(target);
      if (!writeLock)
        return fail("词条已被占用或只读。可用 windows 查看已打开的窗口。", 4);
    }
    if (!MdStore::readContent(dir, item, body, rich, bom, revision))
      return fail("无法读取词条。");
    if (r.contains("if-match") && r["if-match"].toString() != QString::fromLatin1(revision))
      return fail("正文版本已改变。", 4);
    const auto full = target;
    const auto style = MdStore::readFileStyle(full, revision);
    if (!style.problem.isEmpty()) {
      auto reply = fail(style.problem + "，已停止修改。", 4);
      describeStyle(reply, full, style);
      return reply;
    }
  }
  QJsonObject result = success();
  if (copy || create) {
    item.remove("mount");
    item.remove("implicit");
    if (copy && index.hidden.contains(id))
      item["private"] = true;
    // A transaction-local placeholder until allocation chooses the path.
    id = ":new";
    item["sourcePath"] = id;
  }
  if (create) {
    body = r["text"].toString();
    item = {{"sourcePath", id}};
    if (r["secret"].toBool())
      item["private"] = true;
  }
  if (create || cmd == "move" || (copy && (r.contains("parent") || r.contains("owner") || r.contains("top")))) {
    const auto parent = r["parent"].toString();
    auto owner = r["owner"].toString();
    if (!parent.isEmpty()) {
      if (!index.visible(parent, privacy))
        return missing();
      owner = index.get(parent)["owner"].toString();
    }
    if (!owner.isEmpty() && (!index.visible(owner, privacy) || index.get(owner)["kind"] != "first"))
      return missing();
    if (index.readOnly.contains(parent) || index.readOnly.contains(owner))
      return fail("目标词条已设为只读。", 4);
    const QString kind = owner.isEmpty() ? "first" : "second";
    if (!create && item["kind"] != kind)
      return fail("移动仅支持同栏，请指定同栏父项或词条所属的图鉴。", 2);
    item["parent"] = parent;
    item["kind"] = kind;
    if (!owner.isEmpty()) {
      item["owner"] = owner;
      QStringList todo = index.children.value(id);
      while (!todo.isEmpty()) {
        const auto child = todo.takeLast();
        auto row = index.get(child);
        row["owner"] = owner;
        rows[index.position.value(child)] = row;
        todo.append(index.children.value(child));
      }
    }
    if (!create && index.hidden.contains(id))
      item["private"] = true;
  }
  if (create || rename || copy) {
    const auto title = (create ? arg : r["second"].toString()).trimmed();
    if (title.isEmpty() || title.contains('\n') || title.contains('\r'))
      return fail("词条名须为单行非空文本。", 2);
    if (rename && item["title"] == title)
      return success({{"entry",index.describe(id)}, {"changed",false}});
    item["title"] = title;
  }
  QString file = oldFile;
  if (changeIndex) {
    QSet<QString> used;
    for (const auto &value : std::as_const(rows)) {
      const auto row = value.toObject();
      if (row["sourcePath"] != id && row["owner"].toString() == item.value("owner").toString() &&
          row["parent"].toString() == item.value("parent").toString())
        used.insert(MdStore::titleKey(row["title"].toString()));
    }
    const auto title = item.value("title").toString();
    if (used.contains(MdStore::titleKey(title))) {
      if (copy || (create && title == "未命名"))
        item["title"] = MdStore::availableTitle(title, used);
      else
        return fail("同一层级已有此名称，请换一个名字。", 4);
    }
  }
  if (create && r.contains("mount"))
    return changeMount(dir, index, item, r, indexRevision);
  if (create && r.contains("mkdir") && !r.contains("mount"))
    return fail("--mkdir 需配合 --mount。", 2);
  QList<MdStore::WriteLock> held;
  if (changeIndex) {
    if (!create && !copy)
      rows.removeAt(index.position.value(id));
    if (rename)
      rows.insert(index.position.value(id), item);
    else
      rows.append(item);
    Index updated;
    if (!updated.build(rows))
      return fail("操作会造成循环引用、层级过深或超出词条数限制。", 2);
    QSet<QString> used, scanned;
    for (const auto &v : rows)
      used.insert(v.toObject()["file"].toString().toCaseFolded());
    for (const auto &key : updated.subtree(id, true)) {
      auto row = updated.get(key);
      const auto parent = row.value("parent").toString().isEmpty() ? row.value("owner").toString() : row.value("parent").toString();
      const auto base = parent.isEmpty() ? QString() : rows.at(updated.position.value(parent)).toObject()["file"].toString();
      const bool first = row["kind"] == "first";
      const auto before = row["file"].toString();
      if (first && !(key == id && (create || copy || (rename && !row.contains("mount")))))
        continue;
      const auto stem = key == id ? MdStore::entryBaseName(row["title"].toString()) : QFileInfo(before).completeBaseName();
      const auto home = first ? MdStore::allocateAtlas(dir, stem, used) : QString();
      const auto folder = first ? QFileInfo(home).path() :
          MdStore::childFolder(base, row["parent"].toString().isEmpty());
      if (!first && QFileInfo(before).path() == folder && (key != id || cmd == "move"))
        continue;
      if (!scanned.contains(folder)) {
        if (!batch.prepareDirectory(dir, folder))
          return fail("无法创建目录。", 4);
        scanned.insert(folder);
        for (const auto &name : QDir(dir.filePath(folder)).entryList(QDir::AllEntries | QDir::Hidden))
          used.insert((folder + "/" + name).toCaseFolded());
      }
      const auto next = first ? home : MdStore::allocateEntryFile(stem, used, folder, before);
      used.insert(next.toCaseFolded());
      auto guard = MdStore::tryWriteLock(dir.filePath(next));
      if (!guard)
        return fail("无法锁定新词条。", 4);
      held.append(guard);
      QString md = body, html = rich;
      bool marker = bom;
      QByteArray rev = revision;
      if (key != id) {
        if (!index.visible(key, privacy) || index.readOnly.contains(key))
          return fail("下级词条受保护。", 4);
        auto old = MdStore::tryWriteLock(dir.filePath(before));
        if (!old || !MdStore::readContent(dir, row, md, html, marker, rev))
          return fail("下级词条被占用或不可读。", 4);
        held.append(old);
      }
      if (!before.isEmpty() && !row["implicit"].toBool()) {
        const auto from = QFileInfo(dir, before).absoluteDir(), to = QFileInfo(dir, next).absoluteDir();
        if (!MdStore::mergeLegacy(md, html, error) || !MdStore::copyAssets(from, to, md, error))
          return fail(error, 4);
        MdStore::rebaseLinks(md, from, to);
        if (!copy) {
          const auto full = dir.filePath(before);
          const auto style = MdStore::readFileStyle(full, rev);
          if (!style.problem.isEmpty() || !batch.remove(full, std::nullopt, error, &rev, MdStore::Removal::Relocated) ||
              !batch.remove(MdStore::richFile(full), std::nullopt, error, &style.revision, MdStore::Removal::Relocated))
            return fail(style.problem.isEmpty() ? error : style.problem, 4);
        }
      }
      rev.clear();
      if (!row["implicit"].toBool() && !batch.stageEntry(dir, next, SourceEdit::Edit::imported(md), marker, rev, error))
        return fail(error, 4);
      row["file"] = next;
      rows[updated.position.value(key)] = row;
      if (key == id) {
        file = next;
        revision = rev;
      }
    }
    updated.rows = rows;
    auto description = updated.describe(id);
    result["entry"] = description;
  } else {
    if (!MdStore::mergeLegacy(body, rich, error))
      return fail(error, 4);
    rich.clear();
    result = editBody(r, body, rich, cache);
    if (!result["ok"].toBool())
      return result;
  }
  if (!changeIndex && result["changed"].toBool()) {
    if (!batch.stageEntry(dir, file, SourceEdit::Edit::imported(body), bom, revision, error))
      return fail(error, 4);
  }
  if (changeIndex && !batch.stageIndex(dir, rows, indexRevision, error))
    return fail(error, 4);
  if (!batch.commit(error))
    return fail(error, 4);
  result["file"] = file;
  result["revision"] = QString::fromLatin1(revision);
  const auto finalPath = dir.absoluteFilePath(file);
  describeStyle(result, finalPath, MdStore::readFileStyle(finalPath, revision));
  return result;
}
} // namespace Cli
