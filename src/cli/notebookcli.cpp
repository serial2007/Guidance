#include "cli/cli.h"
#include "storage/mdstore.h"
#include "document/rawcode.h"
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
  QStringList stack = root.isEmpty() ? index.children.value({}) : QStringList{root};
  std::reverse(stack.begin(), stack.end());
  while (!stack.isEmpty()) {
    const auto id = stack.takeLast();
    if (!index.visible(id, privacy))
      continue;
    const auto children = index.children.value(id);
    for (auto it = children.crbegin(); it != children.crend(); ++it)
      stack.append(*it);
    const auto row = index.get(id);
    QString snippet;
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
      snippet = body.mid(qMax<qsizetype>(0, pos - 48), 160);
    }
    if (skipped++ < offset)
      continue;
    if (results.size() == limit)
      return success({{"items", results}, {"next", offset + limit}});
    auto item = index.describe(id);
    if (search) {
      item["match"] = snippet.isEmpty() ? "title" : "body";
      if (!snippet.isEmpty())
        item["snippet"] = snippet;
    }
    results.append(item);
  }
  return success({{"items", results}, {"next", QJsonValue::Null}});
}

QJsonObject editBody(const QJsonObject &r, QString &body, QString &rich, const Cache &cache) {
  const auto input = RawCode::normalized(r["text"].toString());
  const auto old = RawCode::normalized(body);
  SourceFormat::Origins origins;
  origins.reset(old, rich);
  QString next;
  int count = 0;
  if (r["command"] == "replace") {
    const auto needle = RawCode::normalized(r["second"].toString());
    int from = 0;
    const bool all = r["all"].toBool();
    // Build surviving ranges in one pass, including for many replacements.
    origins.runs.clear();
    auto keep = [&](int end) {
      if (!origins.text.isEmpty() && end > from)
        origins.runs.append({int(next.size()), from, end - from});
      next += QStringView(old).mid(from, end - from);
    };
    for (;;) {
      const int pos = old.indexOf(needle, from);
      if (pos < 0)
        break;
      if (++count > 1 && !all)
        return fail("原文不唯一，请提供更多上下文或使用 --all。", 4);
      keep(pos);
      next += input;
      if (next.size() > MdStore::MaxBytes)
        return fail("替换结果超过大小限制。");
      from = pos + needle.size();
    }
    if (!count)
      return fail("未找到原文。", 3);
    keep(old.size());
  } else if (r["command"] == "append") {
    next = old + input;
    origins.replace(old.size(), 0, input.size());
  } else {
    next = input;
    int left = 0, right = 0;
    const int common = qMin(old.size(), next.size());
    while (left < common && old[left] == next[left])
      ++left;
    while (right < common - left && old[old.size()-right-1] == next[next.size()-right-1])
      ++right;
    origins.replace(left, old.size() - left - right, next.size() - left - right);
  }
  if (next != old) {
    if (!origins.text.isEmpty())
      rich = cache(next, origins);
    else
      rich.clear();
    if (body.contains("\r\n"))
      next.replace("\n", "\r\n");
    body = next;
  }
  return success({{"changed", next != old}, {"replacements", count}});
}
} // namespace

QJsonObject notebook(const QJsonObject &r, const Cache &cache, const Export &exportBook) {
  const QDir dir(r["notebook"].toString());
  const auto path = dir.filePath("diary.json");
  const auto cmd = r["command"].toString(), arg = r["arg"].toString();
  const bool privacy = r["private"].toBool(), create = cmd == "create", rename = cmd == "rename";
  const bool changeIndex = create || rename || cmd == "move" || cmd == "init";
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
    if (!dir.mkpath("entries") || !dir.mkpath("assets") ||
        !batch.stage(path, MdStore::indexText({}), error, &indexRevision) || !batch.commit(error))
      return fail(error.isEmpty() ? "无法创建日记本。" : error);
    return success({{"notebook", dir.absolutePath()}});
  }
  QJsonArray rows;
  Index index;
  if (!MdStore::readIndex(path, rows, nullptr, &indexRevision) || !index.build(rows))
    return fail("无法读取日记本索引，旧版日记本请先用 Guidance 打开迁移。");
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
  const auto id = create ? QUuid::createUuid().toString(QUuid::Id128) : arg;
  if (!create && !index.visible(id, privacy))
    return missing();
  auto item = index.get(id);
  const auto oldFile = item["file"].toString();
  QString body, rich;
  QByteArray revision;
  bool bom = false;
  MdStore::WriteLock writeLock, newLock;
  if (!create) {
    if (cmd != "read") {
      writeLock = MdStore::tryWriteLock(dir.filePath(oldFile));
      if (!writeLock)
        return fail("词条已被占用或只读。可用 windows 查看已打开的窗口。", 4);
    }
    if (!MdStore::readEntry(dir, oldFile, body, rich, bom, revision))
      return fail("无法读取词条。");
    if (r.contains("if-match") && r["if-match"].toString() != QString::fromLatin1(revision))
      return fail("正文版本已改变。", 4);
    if (cmd == "read")
      return success({{"entry",index.describe(id)}, {"markdown",body}, {"revision",QString::fromLatin1(revision)}});
  }
  QJsonObject result = success();
  if (create) {
    body = r["text"].toString();
    item = {{"id",id},{"eol",body.contains("\r\n") ? "CRLF" : "LF"}};
    if (r["secret"].toBool())
      item["private"] = true;
  }
  if (create || cmd == "move") {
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
  if (create || rename) {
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
    if (!create)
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
  if ((create || rename || result["changed"].toBool()) &&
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
  return result;
}
} // namespace Cli
