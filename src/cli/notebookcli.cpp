#include "cli/cli.h"
#include "cli/query.h"
#include "cli/documentcli.h"
#include "storage/mdstore.h"
#include "editor/searchpattern.h"
#include "app/tree.h"

namespace Cli {
namespace {
// Validate both columns before resolving an ID. A missing ancestor must not
// turn a private descendant into a public root.
struct Index {
  QHash<QString, int> position;
  QHash<QString, QStringList> children;
  QSet<QString> hidden;
  QJsonArray rows;

  QJsonObject get(const QString &id) const {
    return rows.at(position.value(id, -1)).toObject();
  }
  bool build(const QJsonArray &items) {
    rows = items;
    if (rows.size() > MaxNodes)
      return false;
    for (int i = 0; i < rows.size(); ++i) {
      const auto obj = rows.at(i).toObject();
      const auto id = obj["id"].toString();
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
      const auto id = obj["id"].toString(), owner = obj["owner"].toString(), parent = obj["parent"].toString();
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
    result["private"] = hidden.contains(id);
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
    const auto key = row["id"].toString();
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
    auto result = fail("匹配到多个词条，请改用 ID 或 --path。", 4);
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
    if (!index.visible(row["id"].toString(), privacy))
      continue;
    row["kind"] == "first" ? ++first : ++second;
    const QFileInfo file(dir, row["file"].toString());
    if (file.isFile() && !file.isSymLink())
      bytes += file.size();
    else
      ++absent;
    styled += QFileInfo::exists(MdStore::richFile(file.absoluteFilePath()));
  }
  return success({{"name",dir.dirName()},{"notebook",dir.absolutePath()},{"version",version},
                  {"index",dir.absoluteFilePath("notebook.json")},{"entries",dir.absoluteFilePath("entries")},
                  {"assets",dir.absoluteFilePath("entries/assets")},{"count",first+second},{"first",first},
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
  SearchPattern pattern;
  if (search)
    pattern.set(r["arg"].toString(), !r["exact"].toBool(), r["case-sensitive"].toBool());
  QJsonArray results;
  int skipped = 0;
  for (const auto &id : index.subtree(root, privacy)) {
    const auto row = index.get(id);
    QString snippet;
    int line = 0;
    if (search && !pattern.contains(row["title"].toString())) {
      if (r["titles"].toBool())
        continue;
      QString body, rich;
      QByteArray rev;
      bool bom;
      if (!MdStore::readEntry(dir, row["file"].toString(), body, rich, bom, rev))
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

QJsonObject removeEntries(const QDir &dir, const Index &index, const QString &id,
                          const QJsonObject &r, const QByteArray &indexRevision) {
  const auto ids = index.subtree(id, true);
  if (ids.size() > 1 && !r["recursive"].toBool())
    return fail("该词条含子项，请明确指定 --recursive。", 4);
  QSet<QString> removed(ids.begin(), ids.end());
  QList<MdStore::WriteLock> locks;
  MdStore::SaveBatch batch;
  QString error;
  QJsonArray keep;
  for (auto v : index.rows) {
    const auto row = v.toObject();
    const auto key = row["id"].toString();
    if (!removed.contains(key)) {
      keep.append(row);
      continue;
    }
    if (!index.visible(key, r["private"].toBool()))
      return fail("操作包含不可见词条。", 4);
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
    if (!batch.stage(file, std::nullopt, error, &rev) ||
        !batch.stage(MdStore::richFile(file), std::nullopt, error, &style.revision))
      return fail(error, 4);
  }
  if (!batch.stage(dir.filePath("notebook.json"), MdStore::indexText(keep), error, &indexRevision) ||
      !batch.commit(error))
    return fail(error, 4);
  return success({{"deleted",QJsonArray::fromStringList(ids)}});
}
} // namespace

QJsonObject notebook(const QJsonObject &r, const Cache &cache, const Export &exportBook) {
  if (r.contains("standalone"))
    return document(r["standalone"].toString(), r, cache);
  const QDir dir(r["notebook"].toString());
  const auto path = dir.filePath("notebook.json");
  const auto cmd = r["command"].toString(), arg = r["arg"].toString();
  const bool privacy = r["private"].toBool(), create = cmd == "create", rename = cmd == "rename";
  const bool copy = cmd == "copy";
  const bool changeIndex = create || copy || rename || cmd == "move" || cmd == "init" || cmd == "delete";
  if (cmd == "init" && !dir.mkpath("."))
    return fail("无法创建日记本目录。");
  if (!dir.exists())
    return fail("日记本目录不存在。", 3);
  const auto lock = changeIndex ? MdStore::tryIndexLock(dir) : nullptr;
  if (changeIndex && !lock)
    return fail("日记本目录正在写入。", 4);
  QString error;
  MdStore::SaveBatch batch;
  QByteArray indexRevision;
  if (cmd == "init") {
    if (QFileInfo::exists(path))
      return fail("日记本已存在。", 4);
    if (!dir.mkpath("entries/assets") ||
        !batch.stage(path, MdStore::indexText({}), error, &indexRevision) || !batch.commit(error))
      return fail(error.isEmpty() ? "无法创建日记本。" : error);
    return success({{"notebook", dir.absolutePath()}});
  }
  QJsonArray rows;
  Index index;
  QString version;
  const QFileInfo entries(dir, "entries");
  if (entries.isSymLink() || entries.isJunction() ||
      !MdStore::readIndex(path, rows, &indexRevision, &version) || !index.build(rows))
    return fail("无法读取笔记本索引或词条目录。");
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
      if (index.visible(v.toObject()["id"].toString(), privacy))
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
  auto item = index.get(id);
  const auto oldFile = item["file"].toString();
  if (cmd == "read" || cmd == "locate" || cmd == "wordcount" || cmd == "write") {
    auto reply = document(dir.absoluteFilePath(oldFile), r, cache);
    reply["notebook"] = dir.absolutePath();
    reply["entry"] = index.describe(id);
    reply["id"] = id;
    return reply;
  }
  if (!changeIndex && cmd != "append" && cmd != "prepend" && cmd != "replace" && cmd != "task")
    return fail("未知的词条操作。", 2);
  QString body, rich;
  QByteArray revision;
  bool bom = false;
  MdStore::WriteLock writeLock, newLock;
  if (!create) {
    if (!copy) {
      writeLock = MdStore::tryWriteLock(dir.filePath(oldFile));
      if (!writeLock)
        return fail("词条已被占用或只读。可用 windows 查看已打开的窗口。", 4);
    }
    if (!MdStore::readEntry(dir, oldFile, body, rich, bom, revision))
      return fail("无法读取词条。");
    if (r.contains("if-match") && r["if-match"].toString() != QString::fromLatin1(revision))
      return fail("正文版本已改变。", 4);
    const auto full = dir.absoluteFilePath(oldFile);
    const auto style = MdStore::readFileStyle(full, revision);
    if (!style.problem.isEmpty()) {
      auto reply = fail(style.problem + "，已停止修改。", 4);
      describeStyle(reply, full, style);
      return reply;
    }
  }
  QJsonObject result = success();
  if (copy || create) {
    if (copy && index.hidden.contains(id))
      item["private"] = true;
    id = QUuid::createUuid().toString(QUuid::Id128);
    item["id"] = id;
  }
  if (create) {
    body = r["text"].toString();
    item = {{"id",id},{"eol",body.contains("\r\n") ? "CRLF" : "LF"}};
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
    const QString kind = owner.isEmpty() ? "first" : "second";
    if (!create && item["kind"] != kind)
      return fail("移动仅支持同栏，请指定同栏父词条或二级词条所属的一级词条。", 2);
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
    QSet<QString> used;
    for (const auto &v : rows)
      used.insert(v.toObject()["file"].toString().toCaseFolded());
    for (const auto &name : QDir(dir.filePath("entries")).entryList(QDir::AllEntries | QDir::Hidden))
      used.insert("entries/" + name.toCaseFolded());
    item["file"] = MdStore::allocateEntryFile(MdStore::entryBaseName(title), used);
    item["title"] = title;
  }
  const auto file = item["file"].toString();
  const auto oldRevision = revision;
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
    result["entry"] = updated.describe(id);
    if (cmd != "move") {
      newLock = MdStore::tryWriteLock(dir.filePath(file));
      if (!newLock)
        return fail("无法锁定新词条文件。", 4);
      revision.clear();
    }
  } else {
    result = editBody(r, body, rich, cache);
    if (!result["ok"].toBool())
      return result;
  }
  if ((create || copy || rename || result["changed"].toBool()) &&
      !batch.stageEntry(dir, file, body, rich, bom, revision, error))
    return fail(error.isEmpty() ? "无法写入词条。" : error, 4);
  if (changeIndex && !batch.stage(path, MdStore::indexText(rows), error, &indexRevision))
    return fail(error, 4);
  if (!batch.commit(error))
    return fail(error, 4);
  if (rename)
    MdStore::removeEntry(dir, oldFile, oldRevision);
  result["id"] = id;
  result["revision"] = QString::fromLatin1(revision);
  describeStyle(result, dir.absoluteFilePath(file), MdStore::readFileStyle(dir.absoluteFilePath(file), revision));
  return result;
}
} // namespace Cli
