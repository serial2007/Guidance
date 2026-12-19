#include "storage/mdstore.h"
#include "document/rawcode.h"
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
// The editor resolves assets from the dictionary root; an external Markdown
// reader resolves them from entries/. Do not rewrite literal code examples.
QString assetPaths(const QString &body, bool onDisk) {
  if (!body.contains("assets/"))
    return body;
  auto it = imageLinks(body);
  QString out;
  qsizetype pos = 0;
  while (it.hasNext()) {
    auto m = it.next();
    if (!m.hasCaptured(3) || m.hasCaptured(4) == onDisk)
      continue;
    out += QStringView(body).mid(pos, m.capturedEnd(3) - pos);
    if (onDisk)
      out += "../";
    pos = m.capturedEnd(3) + m.capturedLength(4);
  }
  return pos ? out + body.mid(pos) : body;
}
} // namespace

QString richFile(const QString &file) {
  return "entries/.rich/" + QFileInfo(file).completeBaseName() + ".html";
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
  if (reserved.match(name).hasMatch())
    name.prepend('_');
  return name.isEmpty() ? QStringLiteral("未命名") : name;
}
QString allocateEntryFile(const QString &base, const QSet<QString> &used) {
  for (int n = 1;; ++n) {
    const QString stem = n == 1 ? base : base + "-" + QString::number(n);
    const auto rel = QStringLiteral("entries/") + stem + ".md";
    if (!used.contains(rel.toCaseFolded()))
      return rel;
  }
}

WriteLock tryIndexLock(const QDir &dir) {
  auto lock = std::make_shared<QLockFile>(dir.filePath("notebook.lock"));
  lock->setStaleLockTime(0);
  return lock->tryLock(1500) ? lock : nullptr;
}

WriteLock tryWriteLock(const QString &path) {
  const QFileInfo file(path);
  const auto target = file.exists() ? file.canonicalFilePath() : file.absoluteFilePath();
  if (target.isEmpty() || (file.exists() && !file.isWritable()))
    return {};
  // Only the sidecar stays open. Windows must be able to replace the document
  // atomically while another window is reading it.
  auto lock = std::make_shared<QLockFile>(target + ".guidance.lock");
  lock->setStaleLockTime(0);
  return lock->tryLock() ? lock : nullptr;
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
    for (const auto &key : {"title", "file", "kind", "parent", "owner", "private", "eol"}) {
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

bool validPath(const QString &file, bool legacy) {
  return file.startsWith("entries/") &&
         file.endsWith(legacy ? ".json" : ".md") &&
         file.lastIndexOf('/') == 7 && !file.contains('\\') &&
         !file.contains(':') && !file.contains(QChar::Null) &&
         !file.mid(8).startsWith('.');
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
  return QJsonDocument(QJsonObject{{"format", 5}, {"items", items}}).toJson();
}

bool readIndex(const QString &path, QJsonArray &items, bool *legacy,
               QByteArray *revision) {
  QByteArray bytes;
  if (!readBytes(path, bytes))
    return false;
  const auto obj = QJsonDocument::fromJson(bytes).object();
  const int version = obj["format"].toInt();
  if (!obj["items"].isArray() ||
      (version != 5 && !(legacy != nullptr && version == 4)))
    return false;
  if (legacy)
    *legacy = version == 4;
  if (revision)
    *revision = hash(bytes);
  items = obj["items"].toArray();
  QSet<QString> files;
  for (const auto &v : items) {
    const auto file = v.toObject()["file"].toString();
    const auto key = version == 4 ? file : file.toCaseFolded();
    if (!validPath(file, version == 4) || files.contains(key))
      return false;
    files.insert(key);
  }
  return true;
}

bool readEntry(const QDir &dir, const QString &file, QString &body,
               QString &rich, bool &bom, QByteArray &revision) {
  QByteArray bytes;
  if (!validPath(file, false) || !safeDir(dir, "entries") ||
      !readBytes(dir.filePath(file), bytes) || !decode(bytes, body))
    return false;
  revision = hash(bytes);
  bom = bytes.startsWith("\xef\xbb\xbf");
  body = assetPaths(body, false);
  rich.clear();
  // The Markdown file is authoritative. Only reuse Qt-specific formatting
  // when the text still matches, including after a newline-only conversion.
  QByteArray cache;
  if (safeDir(dir, "entries/.rich") &&
      readBytes(dir.filePath(richFile(file)), cache)) {
    const auto header =
        "<!-- " + hash(RawCode::normalized(body).toUtf8()) + " -->\n";
    if (cache.startsWith(header))
      rich = QString::fromUtf8(cache.mid(header.size()));
  }
  return true;
}
FileStyle readFileStyle(const QString &file, const QByteArray &textRevision) {
  FileStyle style;
  QByteArray bytes;
  if (!readBytes(file + ".html", bytes) || !bytes.startsWith("<!-- Guidance file ") ||
      !bytes.contains("\n<!--Guidance:") || !bytes.endsWith("-->"))
    return style;
  style.revision = hash(bytes);
  const QByteArray header = "<!-- Guidance file " + textRevision + " -->\n";
  if (bytes.startsWith(header) && !decode(bytes.mid(header.size()), style.html))
    style.html.clear();
  return style;
}

bool SaveBatch::stageFileStyle(const QString &file, const QByteArray &textRevision,
                               FileStyle &style, QString &error) {
  const QString path = file + ".html";
  if (style.html.isEmpty() && style.revision.isEmpty())
    return true;
  if (style.revision.isEmpty() && QFileInfo::exists(path)) {
    error = "已存在同名 HTML 文件，未覆盖。请另存为其他文件名：\n" + path;
    return false;
  }
  std::optional<QByteArray> bytes;
  if (!style.html.isEmpty())
    bytes = "<!-- Guidance file " + textRevision + " -->\n" + style.html.toUtf8();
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
  if (!validPath(file, false) || !safeDir(dir, "entries") ||
      !safeDir(dir, "entries/.rich"))
    return false;
  const auto path = dir.filePath(file);
  auto bytes = assetPaths(body, true).toUtf8();
  if (bom)
    bytes.prepend("\xef\xbb\xbf");
  if (!stage(path, bytes, error, &revision))
    return false;
  const auto cachePath = dir.filePath(richFile(file));
  std::optional<QByteArray> cache;
  if (!rich.isEmpty()) {
    if (!dir.mkpath("entries/.rich")) {
      error = "无法创建排版缓存目录";
      return false;
    }
    cache = "<!-- " + hash(RawCode::normalized(body).toUtf8()) + " -->\n" +
            rich.toUtf8();
  }
  if (!stage(cachePath, std::move(cache), error))
    return false;
  revision = hash(bytes);
  return true;
}
void removeEntry(const QDir &dir, const QString &file,
                 const QByteArray &revision) {
  const bool legacy = file.endsWith(".json");
  const QString path = dir.filePath(file);
  QByteArray bytes;
  if (!validPath(file, legacy) || !safeDir(dir, "entries") ||
      !readBytes(path, bytes) || hash(bytes) != revision)
    return;
  // An external editor may atomically replace the file between hashing and
  // cleanup. Recheck the detached file; never unlink the original pathname.
  const QString detached = dir.filePath(
      "entries/保留-" + QUuid::createUuid().toString(QUuid::Id128) +
      (legacy ? ".json" : ".md"));
  if (!QFile::rename(path, detached))
    return;
  if (!readBytes(detached, bytes) || hash(bytes) != revision ||
      !QFile::remove(detached)) {
    // rename() does not overwrite a newer file. In that case both survive.
    QFile::rename(detached, path);
    return;
  }
  if (!legacy && safeDir(dir, "entries/.rich") && !QFileInfo::exists(path))
    QFile::remove(dir.filePath(richFile(file)));
}
bool snapshot(const QDir &from, const QDir &to, const QSet<QString> &files,
              QString &error, const QHash<QString, QByteArray> *expected) {
  if (!safeDir(from, "entries") || !safeDir(to, "entries") ||
      !safeDir(from, "entries/.rich") || !safeDir(to, "entries/.rich") ||
      !to.mkpath("entries/.rich"))
    return false;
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
    if (!validPath(file, false) || !copy(file))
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
  return copy("diary.json") && batch.commit(error);
}
bool backupLegacy(const QDir &dir, const QJsonArray &items) {
  QTemporaryDir stage(dir.filePath(".legacy-XXXXXX"));
  if (!stage.isValid() || !QDir(stage.path()).mkpath("entries"))
    return false;
  QSet<QString> files{"diary.json"};
  for (const auto &v : items)
    files.insert(v.toObject()["file"].toString());
  for (const auto &name : files) {
    QByteArray bytes;
    if ((name != "diary.json" && !validPath(name, true)) ||
        !readBytes(dir.filePath(name), bytes) ||
        !writeBytes(stage.filePath(name), bytes))
      return false;
  }
  QString backup = dir.filePath(".legacy-json");
  if (QFileInfo::exists(backup))
    backup += "-" + QUuid::createUuid().toString(QUuid::Id128);
  if (!QDir().rename(stage.path(), backup))
    return false;
  stage.setAutoRemove(false);
  return true;
}
} // namespace MdStore
