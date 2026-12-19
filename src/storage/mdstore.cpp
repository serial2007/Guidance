#include "storage/mdstore.h"
#include "storage/appcache.h"
#ifdef Q_OS_WIN
#include <qt_windows.h>
#endif

namespace MdStore {
// Skip code samples. Captures 3–5 are the image prefix, optional parent
// directory and the asset URL, respectively.
QRegularExpressionMatchIterator imageLinks(const QString &body) {
  static const QRegularExpression links(
      R"rx((?m)^[ \t]*(`{3,}|~{3,})[^\r\n]*\r?\n[\s\S]*?(?:^[ \t]*\1[ \t]*\r?$|\z)|(`+)[^\n]*?\2|(!\[[^\]\n]*\]\(<?)(\.\./)?(assets/(?:[^<>()\r\n]|\([^()\n]*\))+?)(?:>?(?:[ \t]+["'][^"'\r\n]*["'])?\)))rx");
  return links.globalMatch(body);
}
QByteArray hash(const QByteArray &bytes) {
  return QCryptographicHash::hash(bytes, QCryptographicHash::Sha256).toHex();
}
bool readBytes(const QString &path, QByteArray &bytes) {
  const QFileInfo info(path);
  if (!info.isFile() || info.isSymLink() || info.size() > MaxBytes)
    return false;
#ifdef Q_OS_WIN
  // A reader must not prevent QSaveFile/other editors from replacing the
  // original, even for the short time it takes to read a large document.
  const auto native = QDir::toNativeSeparators(info.absoluteFilePath());
  HANDLE file = CreateFileW(reinterpret_cast<LPCWSTR>(native.utf16()), GENERIC_READ,
                            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                            nullptr, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
  if (file == INVALID_HANDLE_VALUE)
    return false;
  bytes.resize(info.size() + 1);
  DWORD count = 0;
  const bool ok = ReadFile(file, bytes.data(), DWORD(bytes.size()), &count, nullptr);
  CloseHandle(file);
  bytes.resize(count);
  return ok && count == info.size();
#else
  QFile file(path);
  if (!file.open(QIODevice::ReadOnly))
    return false;
  bytes = file.readAll();
  return file.error() == QFile::NoError && bytes.size() == info.size();
#endif
}
namespace {
bool decode(const QByteArray &data, QString &text) {
  QStringDecoder utf8(QStringDecoder::Utf8, QStringDecoder::Flag::Stateless);
  text = utf8.decode(data);
  return !utf8.hasError();
}
bool safeDir(const QDir &dir, const QString &sub) {
  const QFileInfo info(dir.filePath(sub));
  return !info.isSymLink() && !info.isJunction();
}
} // namespace

QString richFile(const QString &file) {
  return file + ".html";
}
QString entryBaseName(const QString &title) {
  QString name = title.trimmed();
  name.remove(QRegularExpression(QStringLiteral("^关于\\s*")));
  name.replace(QRegularExpression(QStringLiteral(R"([/\\:*?"<>|\x00-\x1f])")), "_");
  name.remove(QRegularExpression(QStringLiteral(R"(\.+$)")));
  name = name.trimmed();
  while (name.startsWith('.'))
    name.remove(0, 1);
  if (name.size() > 80)
    name.truncate(80);
  if (!name.isEmpty() && name.back().isHighSurrogate())
    name.chop(1);
  name = name.trimmed();
  name.remove(QRegularExpression(QStringLiteral("[. ]+$")));
  static const QRegularExpression reserved(
      QStringLiteral("^(?:CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\\.|$)"),
      QRegularExpression::CaseInsensitiveOption);
  if (reserved.match(name).hasMatch() || name.compare("assets", Qt::CaseInsensitive) == 0)
    name.prepend('_');
  return name.isEmpty() ? QStringLiteral("未命名") : name;
}
QString childFolder(const QString &parentFile, bool second) {
  if (parentFile.isEmpty())
    return second ? "sub" : "main";
  auto stem = parentFile.chopped(3);
  if (second && stem.startsWith("main/"))
    stem.replace(0, 5, "sub/");
  return stem;
}
QString allocateEntryFile(const QString &base, const QSet<QString> &used, const QString &folder) {
  for (int n = 1;; ++n) {
    const QString stem = n == 1 ? base : base + "-" + QString::number(n);
    const auto rel = folder + "/" + stem + ".md";
    if (!used.contains(rel.toCaseFolded()) && !used.contains(richFile(rel).toCaseFolded()))
      return rel;
  }
}

static WriteLock tryLock(const QString &path, int timeout) {
  const auto name = AppCache::lockPath(path);
  if (name.isEmpty())
    return {};
  auto lock = std::make_shared<QLockFile>(name);
  lock->setStaleLockTime(0);
  return lock->tryLock(timeout) ? lock : nullptr;
}

WriteLock tryIndexLock(const QDir &dir) {
  return tryLock(dir.filePath("notebook.json"), 1500);
}

WriteLock tryWriteLock(const QString &path) {
  const QFileInfo file(path);
  if ((file.exists() && !file.isWritable()) || !QFileInfo(file.absolutePath()).isWritable())
    return {};
  return tryLock(path, 0);
}

bool mergeIndex(const QJsonArray &base, QJsonArray &local, const QJsonArray &disk) {
  // IDs survive sorting, renames and moves. Array order is significant only
  // among second-level siblings. Merge their order independently of metadata.
  using Records = QHash<QString, QJsonObject>;
  auto records = [](const QJsonArray &rows) {
    Records result;
    for (const auto &value : rows) {
      auto row = value.toObject();
      result.insert(row["id"].toString(), row);
    }
    return result;
  };
  const auto original = records(base), mine = records(local), theirs = records(disk);
  if (original.size() != base.size() || mine.size() != local.size() || theirs.size() != disk.size())
    return false;
  Records merged = theirs;
  for (auto it = original.begin(); it != original.end(); ++it) {
    const auto id = it.key();
    const auto before = it.value(), left = mine.value(id), right = theirs.value(id);
    if (left == before || left == right)
      continue;
    if (right == before) {
      if (left.isEmpty())
        merged.remove(id);
      else
        merged.insert(id, left);
      continue;
    }
    if (left.isEmpty() || right.isEmpty())
      return false;
    auto row = right;
    for (const auto &key : {"title", "file", "kind", "parent", "owner", "private", "readOnly", "mount", "eol"}) {
      if (left[key] == before[key])
        continue;
      if (right[key] != before[key] && right[key] != left[key])
        return false;
      row.insert(key, left[key]);
    }
    merged.insert(id, row);
  }
  for (auto it = mine.begin(); it != mine.end(); ++it)
    if (!original.contains(it.key())) {
      if (theirs.contains(it.key()))
        return false;
      merged.insert(it.key(), it.value());
    }
  using Group = QPair<QString, QString>;
  auto groups = [&](const QJsonArray &rows) {
    QMap<Group, QStringList> lists;
    for (const auto &v : rows) {
      const auto row = v.toObject();
      const auto id = row["id"].toString();
      const auto final = merged.value(id);
      if (final.isEmpty() || row["parent"] != final["parent"] || row["owner"] != final["owner"])
        continue;
      lists[{row["owner"].toString(), row["parent"].toString()}].append(id);
    }
    return lists;
  };
  const auto oldGroups = groups(base), localGroups = groups(local), diskGroups = groups(disk);
  QJsonArray result;
  auto keys = diskGroups.keys();
  for (const auto &g : localGroups.keys())
    if (!diskGroups.contains(g))
      keys.append(g);
  for (const auto &key : std::as_const(keys)) {
    auto left = localGroups.value(key), right = diskGroups.value(key);
    const auto old = oldGroups.value(key);
    const QSet<QString> common(old.begin(), old.end());
    auto order = [&](QStringList list) {
      list.removeIf([&](const QString &id) { return !common.contains(id); });
      return list;
    };
    if (!key.first.isEmpty() && order(left) != old) {
      if (order(right) != old && order(right) != order(left))
        return false;
      left.swap(right);
    }
    // Insert new runs before the next sibling shared by both versions.
    const QSet<QString> present(right.begin(), right.end());
    QHash<QString, QStringList> additions;
    QStringList run;
    for (const auto &id : std::as_const(left)) {
      if (!present.contains(id))
        run.append(id);
      else if (!run.isEmpty()) {
        additions.insert(id, run);
        run.clear();
      }
    }
    for (const auto &id : std::as_const(right)) {
      for (const auto &extra : additions.value(id))
        result.append(merged.value(extra));
      result.append(merged.value(id));
    }
    for (const auto &id : std::as_const(run))
      result.append(merged.value(id));
  }
  if (result.size() != merged.size())
    return false;
  local = result;
  return true;
}

bool validPath(const QString &file) {
  if (!(file.startsWith("main/") || file.startsWith("sub/")) ||
      !file.endsWith(".md", Qt::CaseInsensitive) || file.contains('\\') ||
      file.contains(':') || file.contains(QChar::Null))
    return false;
  for (const auto &part : file.split('/'))
    if (part.isEmpty() || part.startsWith('.') || part.compare("assets", Qt::CaseInsensitive) == 0)
      return false;
  return true;
}
QString notebookForFile(const QString &file) {
  auto root = QFileInfo(file).absoluteDir();
  while (root.cdUp()) {
    if (root.exists("notebook.json") && validPath(root.relativeFilePath(file)))
      return root.absolutePath();
  }
  return {};
}
static bool safeParents(const QDir &dir, const QString &file) {
  if (!validPath(file))
    return false;
  QString path;
  const auto folders = QFileInfo(file).path().split('/');
  for (const auto &part : folders) {
    path += part;
    if (!safeDir(dir, path))
      return false;
    path += '/';
  }
  return true;
}
bool prepareFolder(const QDir &dir, const QString &folder) {
  return safeParents(dir, folder + "/page.md") && dir.mkpath(folder);
}
bool copyAssets(const QDir &from, const QDir &to, const QString &body, QString &error) {
  if (from == to)
    return true;
  auto matches = imageLinks(body);
  while (matches.hasNext()) {
    const auto m = matches.next();
    if (!m.hasCaptured(5) || m.hasCaptured(4))
      continue;
    const auto ref = QUrl(m.captured(5)).path();
    if (!ref.startsWith("assets/") || QDir::cleanPath(ref) != ref || ref.contains('\\') ||
        !from.exists(ref))
      continue;
    const auto target = to.filePath(ref);
    const auto source = from.filePath(ref);
    const auto folder = QFileInfo(ref).path();
    QString current;
    for (const auto &part : folder.split('/')) {
      current += part;
      if (!safeDir(from, current) || !safeDir(to, current)) {
        error = "素材路径含系统链接：" + ref;
        return false;
      }
      current += '/';
    }
    QByteArray a, b;
    if (readBytes(source, a) && ((readBytes(target, b) && a == b) ||
        (!QFileInfo::exists(target) && to.mkpath(folder) && QFile::copy(source, target))))
      continue;
    error = "素材重名或无法复制：" + ref;
    return false;
  }
  return true;
}

// Only regular Markdown files participate. Reconstruct missing ancestors in
// memory, using stable IDs so that reopening a folder doesn't reorder pages.
bool discover(const QDir &dir, QJsonArray &items) {
  QHash<QString, int> positions;
  QHash<QString, QString> ids;
  QSet<QString> seen;
  auto add = [&](QJsonObject row) {
    const auto file = row["file"].toString();
    const auto key = file.toCaseFolded();
    if (!safeParents(dir, file) || positions.contains(key) || items.size() >= 100000 ||
        (row.contains("readOnly") && !row["readOnly"].isBool()) ||
        (row.contains("mount") && !row["mount"].isString()))
      return false;
    if (row["id"].toString().isEmpty())
      row["id"] = QString::fromLatin1(hash(file.toUtf8()).left(32));
    const auto id = row["id"].toString();
    if (seen.contains(id))
      return false;
    seen.insert(id);
    if (!row["title"].isString())
      row["title"] = QFileInfo(file).completeBaseName();
    if (!row.contains("kind"))
      row["kind"] = file.startsWith("main/") ? "first" : "second";
    if (row["kind"] != (file.startsWith("main/") ? "first" : "second"))
      return false;
    ids.insert(key, id);
    positions.insert(key, items.size());
    items.append(row);
    return true;
  };
  const auto original = items;
  items = {};
  for (const auto &v : original)
    if (!add(v.toObject()))
      return false;
  auto ensure = [&](const QString &file) {
    if (positions.contains(file.toCaseFolded()))
      return true;
    QJsonObject row{{"file", file}};
    if (!dir.exists(file))
      row["implicit"] = true;
    return add(row);
  };
  for (const auto &root : {"main", "sub"}) {
    if (!safeDir(dir, root))
      return false;
    QDirIterator it(dir.filePath(root), QDir::Files | QDir::NoSymLinks, QDirIterator::Subdirectories);
    while (it.hasNext()) {
      const auto file = dir.relativeFilePath(it.next());
      if (validPath(file) && !ensure(file))
        return false;
    }
  }
  for (int i = 0; i < items.size(); ++i) {
    auto row = items.at(i).toObject();
    const auto file = row["file"].toString();
    auto folder = QFileInfo(file).path();
    const bool second = row["kind"] == "second";
    QString owner, parent;
    if (second) {
      auto probe = folder;
      while (probe != "sub") {
        owner = ids.value(("main/" + probe.mid(4) + ".md").toCaseFolded());
        if (!owner.isEmpty())
          break;
        probe = QFileInfo(probe).path();
      }
      if (owner.isEmpty()) {
        const auto fallback = QString("main/") + (folder == "sub" ? "Unfiled" : folder.section('/', 1, 1)) + ".md";
        if (!ensure(fallback))
          return false;
        owner = ids.value(fallback.toCaseFolded());
        probe = folder == "sub" ? folder : folder.section('/', 0, 1);
      }
      if (!seen.contains(row["owner"].toString()))
        row["owner"] = owner;
      if (folder != probe)
        parent = folder + ".md";
    } else if (folder != "main") {
      parent = folder + ".md";
    }
    if (!seen.contains(row["parent"].toString()))
      row.remove("parent");
    if (!parent.isEmpty() && !row.contains("parent")) {
      if (!ensure(parent))
        return false;
      row["parent"] = ids.value(parent.toCaseFolded());
    }
    if (!row.contains("parent"))
      row["parent"] = "";
    items[i] = row;
  }
  return true;
}
bool writeBytes(const QString &path, const QByteArray &data, QString *error) {
  QSaveFile file(path);
  if (data.size() > MaxBytes || QFileInfo(path).isSymLink() ||
      !file.open(QIODevice::WriteOnly) ||
      (!QFileInfo::exists(path) &&
       !file.setPermissions(QFileDevice::ReadOwner |
                            QFileDevice::WriteOwner)) ||
      file.write(data) != data.size() || !file.commit()) {
    if (error)
      *error = data.size() > MaxBytes ? QStringLiteral("文件过大")
                                      : file.errorString();
    return false;
  }
  return true;
}

QByteArray indexText(const QJsonArray &items) {
  return QJsonDocument(QJsonObject{{"version", Version}, {"items", items}}).toJson();
}

bool readIndex(const QString &path, QJsonArray &items, QByteArray *revision, QString *version) {
  QByteArray bytes;
  if (!readBytes(path, bytes))
    return false;
  const auto obj = QJsonDocument::fromJson(bytes).object();
  static const QRegularExpression validVersion(R"(^[0-9]+$)");
  const auto format = obj["version"].toString();
  if (!obj["items"].isArray() || !validVersion.match(format).hasMatch())
    return false;
  if (version)
    *version = format;
  if (revision)
    *revision = hash(bytes);
  items = obj["items"].toArray();
  return discover(QFileInfo(path).absoluteDir(), items);
}

bool readEntry(const QDir &dir, const QString &file, QString &body,
               QString &rich, bool &bom, QByteArray &revision) {
  QByteArray bytes;
  if (!safeParents(dir, file) ||
      !readBytes(dir.filePath(file), bytes) || !decode(bytes, body))
    return false;
  revision = hash(bytes);
  bom = bytes.startsWith("\xef\xbb\xbf");
  rich = readFileStyle(dir.filePath(file), revision).html;
  return true;
}
QByteArray styleHeader(const QByteArray &textRevision) {
  return "<!-- Guidance file version=\"" GUIDANCE_FORMAT_VERSION "\" sha256=\"" + textRevision + "\" -->\n";
}

bool validStyle(const QString &html) {
  const auto pos = html.lastIndexOf("\n<!--Guidance:");
  if (pos < 0 || !html.endsWith("-->") || html.contains(QChar::Null))
    return false;
  const auto page = QStringView(html).left(pos).trimmed();
  if (!(page.startsWith(u"<!DOCTYPE HTML", Qt::CaseInsensitive) ||
        page.startsWith(u"<html", Qt::CaseInsensitive)) ||
      !page.contains(u"<body", Qt::CaseInsensitive) || !page.endsWith(u"</body></html>", Qt::CaseInsensitive))
    return false;
  const auto decoded = QByteArray::fromBase64Encoding(html.mid(pos + 14).chopped(3).toLatin1(),
                                                      QByteArray::AbortOnBase64DecodingErrors);
  if (!decoded)
    return false;
  const auto doc = QJsonDocument::fromJson(decoded.decoded);
  if (!doc.isArray())
    return false;
  for (const auto &value : doc.array()) {
    const auto block = value.toObject();
    if (!block["block"].isDouble() && !block["tableIndex"].isDouble())
      return false;
    for (const auto *key : {"formulas","images","inline"})
      if (block.contains(key) && !block[key].isArray())
        return false;
  }
  return true;
}

FileStyle readFileStyle(const QString &file, const QByteArray &textRevision) {
  FileStyle style;
  const QFileInfo path(richFile(file));
  if (!path.exists() && !path.isSymLink())
    return style;
  QByteArray bytes;
  if (!readBytes(path.filePath(), bytes)) {
    style.problem = "无法安全读取配套 HTML";
    return style;
  }
  style.revision = hash(bytes);
  static const QRegularExpression header(
      R"rx(\A<!-- Guidance file version="([0-9]+)" sha256="([0-9a-f]{64})" -->\n)rx");
  const auto match = header.match(QString::fromLatin1(bytes.left(256)));
  style.version = match.captured(1);
  if (!match.hasMatch())
    style.problem = "配套 HTML 文件头损坏";
  else if (!textRevision.isEmpty() && match.captured(2).toLatin1() != textRevision)
    style.problem = "配套 HTML 的签名与正文不匹配";
  else if (!decode(bytes.mid(match.capturedLength()), style.html) || !validStyle(style.html)) {
    style.html.clear();
    style.problem = "配套 HTML 或排版元数据损坏";
  }
  return style;
}

bool SaveBatch::stageFileStyle(const QString &file, const QByteArray &textRevision,
                               FileStyle &style, QString &error) {
  const QString path = richFile(file);
  if (!style.problem.isEmpty()) {
    if (style.html.isEmpty())
      return true;
    error = style.problem + "，已保留原文件：\n" + path;
    return false;
  }
  if (style.html.isEmpty() && style.revision.isEmpty())
    return true;
  if (style.revision.isEmpty() && QFileInfo::exists(path)) {
    error = "已存在同名 HTML 文件，未覆盖。请另存为其他文件名：\n" + path;
    return false;
  }
  std::optional<QByteArray> bytes;
  if (!style.html.isEmpty())
    bytes = styleHeader(textRevision) + style.html.toUtf8();
  if (!stage(path, bytes, error, &style.revision))
    return false;
  style.revision = bytes ? hash(*bytes) : QByteArray();
  return true;
}

bool SaveBatch::stage(const QString &path, std::optional<QByteArray> bytes,
                      QString &error, const QByteArray *expected) {
  const QFileInfo info(path);
  std::optional<QByteArray> old;
  if (info.isSymLink() || info.isJunction() ||
      (info.exists() && !readBytes(path, old.emplace()))) {
    error = "无法读取文件：" + path;
    return false;
  }
  if (expected && (old ? hash(*old) != *expected : !expected->isEmpty())) {
    error = "文件已被外部修改，请先保留当前编辑并重新打开：\n" + path;
    return false;
  }
  if (bytes && bytes->size() > MaxBytes) {
    error = "文件过大：" + path;
    return false;
  }
  if (bytes != old)
    changes.append(Change{path, std::move(old), std::move(bytes)});
  return true;
}

bool SaveBatch::commit(QString &error) {
  // Validate the whole batch before touching the first file. The caller
  // stages the index last, and publishes new item paths only on success.
  auto apply = [](const QString &path,
                  const std::optional<QByteArray> &expected,
                  const std::optional<QByteArray> &bytes, QString &message) {
    QByteArray current;
    if (!expected) {
      // Publish a new name without replacing a file created since staging.
      QTemporaryFile output(QFileInfo(path).absolutePath() + "/.save-XXXXXX");
      if (!output.open() || output.write(*bytes) != bytes->size() ||
          !output.flush() || !output.rename(path)) {
        message = output.errorString();
        return false;
      }
      output.setAutoRemove(false);
      return true;
    }
    if (!readBytes(path, current) || current != *expected) {
      message = "文件已被外部修改";
      return false;
    }
    if (bytes)
      return writeBytes(path, *bytes, &message);
    QFile f(path);
    if (f.remove())
      return true;
    message = f.errorString();
    return false;
  };
  for (qsizetype i = 0; i < changes.size(); ++i) {
    const auto &change = changes.at(i);
    if (apply(change.path, change.before, change.after, error))
      continue;
    error.prepend(change.path + "\n");
    while (i > 0) {
      const auto &undo = changes.at(--i);
      QString reason;
      if (!apply(undo.path, undo.after, undo.before, reason))
        error += "\n恢复失败：" + undo.path + "\n" + reason;
    }
    return false;
  }
  changes.clear();
  return true;
}

bool SaveBatch::stageEntry(const QDir &dir, const QString &file,
                           const QString &body, const QString &rich, bool bom,
                           QByteArray &revision, QString &error) {
  if (!safeParents(dir, file) || !dir.mkpath(QFileInfo(file).path()))
    return false;
  const auto path = dir.filePath(file);
  auto bytes = body.toUtf8();
  if (bom)
    bytes.prepend("\xef\xbb\xbf");
  if (!stage(path, bytes, error, &revision))
    return false;
  const auto next = hash(bytes);
  auto style = readFileStyle(path, revision);
  if (!style.problem.isEmpty())
    style.html.clear();
  else
    style.html = rich;
  if (!stageFileStyle(path, next, style, error))
    return false;
  revision = next;
  return true;
}
void removeEntry(const QDir &dir, const QString &file,
                 const QByteArray &revision) {
  const QString path = dir.filePath(file);
  QByteArray bytes;
  if (!safeParents(dir, file) ||
      !readBytes(path, bytes) || hash(bytes) != revision)
    return;
  // An external editor may atomically replace the file between hashing and
  // cleanup. Recheck the detached file; never unlink the original pathname.
  const QString detached = QFileInfo(path).absoluteDir().filePath(
      "保留-" + QUuid::createUuid().toString(QUuid::Id128) + ".md");
  if (!QFile::rename(path, detached))
    return;
  if (!readBytes(detached, bytes) || hash(bytes) != revision ||
      !QFile::remove(detached)) {
    // rename() does not overwrite a newer file. In that case both survive.
    QFile::rename(detached, path);
    return;
  }
  if (!QFileInfo::exists(path) && !readFileStyle(path, revision).html.isEmpty())
    QFile::remove(dir.filePath(richFile(file)));
}
bool snapshot(const QDir &from, const QDir &to, const QSet<QString> &files,
              QString &error, const QHash<QString, QByteArray> *expected) {
  SaveBatch batch;
  auto copy = [&](const QString &name) {
    QByteArray bytes;
    if (!readBytes(from.filePath(name), bytes)) {
      error = "无法读取：" + from.filePath(name);
      return false;
    }
    // The session-only snapshot is published only after the entire copy
    // succeeds. Avoid a synchronous disk commit for every temporary file.
    if (!expected) {
      QFile file(to.filePath(name));
      if (!file.open(QIODevice::WriteOnly | QIODevice::NewOnly,
                     QFileDevice::ReadOwner | QFileDevice::WriteOwner) ||
          file.write(bytes) != bytes.size() || !file.flush()) {
        error = file.errorString();
        return false;
      }
      return true;
    }
    const auto revision = expected->value(name);
    return batch.stage(to.filePath(name), std::move(bytes), error, &revision);
  };
  for (const auto &file : files) {
    if (!safeParents(from, file) || !prepareFolder(to, QFileInfo(file).path()) || !copy(file))
      return false;
    const auto cache = richFile(file);
    if (QFileInfo::exists(from.filePath(cache))) {
      if (!copy(cache))
        return false;
    } else if (expected) {
      const auto revision = expected->value(cache);
      if (!batch.stage(to.filePath(cache), std::nullopt, error, &revision))
        return false;
    }
  }
  return copy("notebook.json") && batch.commit(error);
}
} // namespace MdStore
