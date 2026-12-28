#include "storage/mdstore.h"
#include "storage/byteio.h"
#include "document/edit.h"
#include "document/sourceedit.h"
#include "storage/appcache.h"
#include <limits>
#include "document/document.h"
#ifdef Q_OS_WIN
#include <qt_windows.h>
#endif

namespace MdStore {
// Only local assets of real Markdown images, including rotated originals.
QSet<QString> imageAssets(const QString &body) {
  static const QRegularExpression links(
      R"rx((?m)^[ \t]*(`{3,}|~{3,})[^\r\n]*\r?\n[\s\S]*?(?:^[ \t]*\1[ \t]*\r?$|\z)|(`+)[^\n]*?\2|(!\[[^\]\n]*\]\(<?)(\.\./)?(assets/(?:[^<>()\r\n]|\([^()\n]*\))+?)(?:>?(?:[ \t]+["'][^"'\r\n]*["'])?\)))rx");
  static const QRegularExpression original(R"rx("guidance:rotate=-?[\d.]+;original=(assets/[^/\\:"\s]+)"\)$)rx");
  QSet<QString> assets;
  for (const auto &match : links.globalMatch(body)) {
    if (!match.hasCaptured(5) || match.hasCaptured(4))
      continue;
    assets.insert(match.captured(5));
    const auto title = original.match(match.captured());
    if (title.hasMatch())
      assets.insert(title.captured(1));
  }
  return assets;
}
QByteArray hash(const QByteArray &bytes) {
  return QCryptographicHash::hash(bytes, QCryptographicHash::Sha256).toHex();
}
bool readBytes(const QString &path, QByteArray &bytes, const ByteProgress &progress) {
  const QFileInfo info(path);
  if (!info.isFile() || info.isSymLink() || info.size() < 0 || info.size() >= std::numeric_limits<qsizetype>::max())
    return false;
  const qint64 size = info.size();
#ifdef Q_OS_WIN
  // A reader must not prevent QSaveFile/other editors from replacing the
  // original, even for the short time it takes to read a large document.
  auto native = QDir::toNativeSeparators(info.absoluteFilePath());
  // Content-addressed local backups and nested atlas paths can exceed
  // MAX_PATH even when the original file name is short.
  if (native.size() >= MAX_PATH && !native.startsWith("\\\\?\\") && !native.startsWith("\\\\.\\"))
    native = native.startsWith("\\\\") ? "\\\\?\\UNC\\" + native.mid(2) : "\\\\?\\" + native;
  HANDLE file = CreateFileW(reinterpret_cast<LPCWSTR>(native.utf16()), GENERIC_READ,
                            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                            nullptr, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
  if (file == INVALID_HANDLE_VALUE)
    return false;
  const auto close = qScopeGuard([&] { CloseHandle(file); });
#else
  QFile file(path);
  if (!file.open(QIODevice::ReadOnly))
    return false;
  if (!progress) {
    bytes = file.readAll();
    return file.error() == QFile::NoError && bytes.size() == size;
  }
#endif
  bytes.resize(size+1);
  const bool ok = ByteIO::transfer(size, progress, [&](qint64 at, qint64 n) {
    // Request one extra byte in the last transfer to detect a growing file.
    const auto wanted = n + (at+n == size);
#ifdef Q_OS_WIN
    DWORD count = 0;
    return ReadFile(file, bytes.data()+at, DWORD(wanted), &count, nullptr) && count == n;
#else
    return file.read(bytes.data()+at, wanted) == n && file.error() == QFile::NoError;
#endif
  });
  bytes.resize(ok ? size : 0);
  return ok;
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
  return exportBaseName(name);
}
QString exportBaseName(const QString &title) {
  QString name = title.trimmed();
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
const QStringList &documentFilters() {
  static const QStringList filters{"*.md", "*.markdown", "*.mdown", "*.mkd", "*.mkdn", "*.mdwn",
                                   "*.txt", "*.text", "*.log", "README"};
  return filters;
}
bool supportedDocument(const QString &path) {
  const auto name = QStringView(path).mid(path.lastIndexOf('/') + 1);
  for (const auto &filter : documentFilters()) {
    if (filter.startsWith('*') ? name.endsWith(QStringView(filter).mid(1), Qt::CaseInsensitive)
                               : name.compare(filter, Qt::CaseInsensitive) == 0)
      return true;
  }
  return false;
}
QString documentName(const QString &name) {
  if (name.endsWith(".md")) {
    const auto stem = name.chopped(3);
    if (!stem.isEmpty() && !supportedDocument(stem))
      return stem;
  }
  return name;
}
QString documentTitle(const QString &path) {
  return documentName(QFileInfo(path).fileName());
}
QString childFolder(const QString &parentFile, bool atlasParent) {
  return atlasParent ? QFileInfo(parentFile).path() : QFileInfo(parentFile).path() + "/" + documentTitle(parentFile);
}
QString allocateEntryFile(const QString &base, const QSet<QString> &used, const QString &folder,
                          const QString &original) {
  Q_UNUSED(original);
  QString name = base, ext;
  if (supportedDocument(base)) {
    const auto dot = base.lastIndexOf('.');
    if (dot > 0) {
      name = base.left(dot);
      ext = base.mid(dot);
    }
  } else {
    ext = QStringLiteral(".md");
  }
  for (int n = 1;; ++n) {
    const QString stem = n == 1 ? name : name + "-" + QString::number(n);
    const auto rel = folder + "/" + stem + ext;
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

namespace {
enum class MergeChoice { KeepDisk, ApplyLocal, Conflict };
template<class Value> constexpr MergeChoice mergeProperty(const Value &base, const Value &local, const Value &disk) {
  if (local == base || local == disk) return MergeChoice::KeepDisk;
  if (disk == base) return MergeChoice::ApplyLocal;
  return MergeChoice::Conflict;
}
static_assert([] {
  // Three distinct states cover absence, explicit false and explicit true.
  for (int base = 0; base < 3; ++base)
    for (int local = 0; local < 3; ++local)
      for (int disk = 0; disk < 3; ++disk) {
        const auto choice = mergeProperty(base, local, disk);
        if (choice == MergeChoice::Conflict) {
          if (base == local || base == disk || local == disk) return false;
        } else {
          const int merged = choice == MergeChoice::ApplyLocal ? local : disk;
          if ((local != base && merged != local) || (disk != base && merged != disk)) return false;
        }
      }
  return true;
}(), "A metadata merge must preserve every change or report a conflict");
}

bool mergeIndex(const QJsonArray &base, QJsonArray &local, const QJsonArray &disk) {
  // Resolve edits against the paths that were opened, before a pending
  // rename or move changes them. Merge sibling order independently.
  using Records = QHash<QString, QJsonObject>;
  auto records = [](const QJsonArray &rows) {
    Records result;
    for (const auto &value : rows) {
      auto row = value.toObject();
      result.insert(row["sourcePath"].toString(), row);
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
    for (const auto &key : {"title", "file", "kind", "parent", "owner", "private", "readOnly", "mount"}) {
      switch (mergeProperty(before[key], left[key], right[key])) {
      case MergeChoice::KeepDisk: break;
      case MergeChoice::ApplyLocal: row.insert(key, left[key]); break;
      case MergeChoice::Conflict: return false;
      }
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
      const auto id = row["sourcePath"].toString();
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
      !supportedDocument(file) || file.contains('\\') ||
      file.contains(':') || file.contains(QChar::Null))
    return false;
  for (const auto &part : file.split('/'))
    if (part.isEmpty() || part.startsWith('.') || part.compare("assets", Qt::CaseInsensitive) == 0)
      return false;
  return true;
}
QString notebookForFile(const QString &file, const QString &current) {
  auto root = QFileInfo(file).absoluteDir();
  QStringList candidates;
  if (!current.isEmpty())
    candidates.append(current);
  while (root.cdUp()) {
    if (root.exists("notebook.json") && validPath(AppCache::pathKey(root.relativeFilePath(file))))
      return root.absolutePath();
    if (root.exists(".Guidance/notebook.json"))
      candidates.append(root.filePath(".Guidance"));
  }
  candidates.removeDuplicates();
  for (const auto &book : std::as_const(candidates)) {
    const QDir dir(book);
    QByteArray bytes;
    if (!readBytes(dir.filePath("notebook.json"), bytes))
      continue;
    const auto rows = mountReferences(dir, QJsonDocument::fromJson(bytes).object());
    for (const auto &v : rows) {
      const auto path = mountPath(dir, v.toObject()["mount"].toString());
      if (!path.isEmpty() && validPath("sub/" + QDir(path).relativeFilePath(file)))
        return book;
    }
  }
  return {};
}
bool safeParents(const QDir &dir, const QString &file) {
  // Only atlas discovery expands validated, owner-relative paths into absolute
  // external names. Recheck the directories in case they changed since load.
  if (QDir::isAbsolutePath(file)) {
    if (QDir::cleanPath(file) != file || !supportedDocument(file))
      return false;
    auto path = QFileInfo(file).absolutePath();
    while (!QDir(path).isRoot()) {
      const QFileInfo info(path);
      if (info.isSymLink() || info.isJunction())
        return false;
      const auto parent = info.absolutePath();
      if (parent == path)
        return false;
      path = parent;
    }
    return true;
  }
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
  for (const auto &asset : imageAssets(body)) {
    const auto ref = QUrl(asset).path();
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

bool writeBytes(const QString &path, const QByteArray &data, QString *error, const ByteProgress &progress) {
  QSaveFile file(path);
  if (QFileInfo(path).isSymLink() ||
      !file.open(QIODevice::WriteOnly) ||
      (!QFileInfo::exists(path) &&
       !file.setPermissions(QFileDevice::ReadOwner |
                            QFileDevice::WriteOwner)) ||
      !ByteIO::write(file, data, progress) || !file.commit()) {
    if (error)
      *error = file.errorString();
    return false;
  }
  return true;
}

bool readEntry(const QDir &dir, const QString &file, QString &body,
               QString &rich, bool &bom, QByteArray &revision, const ByteProgress &progress) {
  QByteArray bytes;
  if (!safeParents(dir, file) ||
      !readBytes(dir.filePath(file), bytes, progress) || !decode(bytes, body))
    return false;
  revision = hash(bytes);
  bom = bytes.startsWith("\xef\xbb\xbf");
  rich = readFileStyle(dir.filePath(file), revision).html;
  return true;
}

namespace {
// The file owns all physical line endings at EOF. A legacy HTML companion
// may have omitted them or supplied its own empty terminal paragraphs.
constexpr qsizetype legacyContentLength(QStringView value) {
  while (!value.isEmpty() && (value.back() == u'\r' || value.back() == u'\n'))
    value.chop(1);
  return value.size();
}
static_assert(legacyContentLength(u"a\r\n\n\r") == 1 && legacyContentLength(u"\r\n") == 0 &&
              legacyContentLength(u"\na \t\r\n") == 4 && legacyContentLength(u"a\u00a0") == 2);

// A Markdown parser can consume indentation and trailing spaces. Check
// those edges verbatim before comparing content across different markup.
auto legacyPadding(QStringView value) {
  qsizetype first = 0, last = value.size();
  while (first < last && value[first].isSpace()) ++first;
  while (last > first && value[last-1].isSpace()) --last;
  return std::pair{value.first(first), value.sliced(last)};
}
} // namespace

// Only legacy inputs need conversion. Never serialize the editor's transient
// HTML snapshot over an authored source edit.
bool mergeLegacy(QString &body, const QString &rich, QString &error) {
  if (rich.isEmpty())
    return true;
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  if (!RichDocument::read(&doc, rich)) {
    error = "无法读取旧排版。";
    return false;
  }
  const auto end = legacyContentLength(body);
  const auto raw = body.left(end);
  const auto source = RawCode::normalized(raw);
  auto styled = Markdown::write(&doc, false);
  styled.truncate(legacyContentLength(styled));
  if (source == styled)
    return true;
  auto plain = Markdown::write(&doc, true);
  plain.truncate(legacyContentLength(plain));
  if (source != plain) {
    QTextDocument original;
    original.setLayoutEnabled(false);
    Markdown::read(&original, source);
    auto content = [](const QTextDocument &document) {
      auto text = document.toRawText();
      while (text.endsWith(QChar::ParagraphSeparator)) text.chop(1);
      return text;
    };
    if (legacyPadding(source) != legacyPadding(styled) || content(original) != content(doc)) {
      error = "旧排版和 Markdown 内容不一致，已保留原文件。";
      return false;
    }
  }
  auto merged = SourceEdit::preserveEndings(raw, source, styled, body.contains("\r\n"));
  merged += QStringView(body).sliced(end);
  body = std::move(merged);
  return true;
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
  return decodeFileStyle(bytes, textRevision);
}

FileStyle decodeFileStyle(const QByteArray &bytes, const QByteArray &textRevision) {
  FileStyle style;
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

bool SaveBatch::retireStyle(const QString &file, const FileStyle &style, QString &error) {
  // Only detach a validated companion in the same transaction as its body.
  // A damaged or unrelated .html belongs to the user.
  return !style.problem.isEmpty() || style.revision.isEmpty() ||
         stageRaw(richFile(file), std::nullopt, error, &style.revision);
}

SaveBatch::~SaveBatch() {
  // A failed rename must not reserve its intended name on the next attempt.
  for (auto it = createdFolders.crbegin(); it != createdFolders.crend(); ++it)
    QDir().rmdir(*it);
}

bool SaveBatch::prepareDirectory(const QDir &dir, const QString &folder) {
  if (!safeParents(dir, folder + "/page.md"))
    return false;
  const auto target = dir.absoluteFilePath(folder);
  if (QFileInfo(target).isDir())
    return true;
  const auto parent = QFileInfo(target).absolutePath();
  if (!QFileInfo(parent).isDir() && (parent == target || !prepareDirectory(dir, parent)))
    return false;
  if (!QDir().mkdir(target))
    return false;
  createdFolders.append(target);
  return true;
}

bool SaveBatch::stageAuxiliary(const QString &path, std::optional<QByteArray> bytes,
                               QString &error, const QByteArray *expected) {
  if (supportedDocument(path)) {
    error = "正文必须通过已提交版本保存：" + path;
    return false;
  }
  return stageRaw(path, std::move(bytes), error, expected);
}

bool SaveBatch::stageRaw(const QString &path, std::optional<QByteArray> bytes,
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
  if (bytes != old || expected) {
    // Freeze the physical parent now. A redirected folder must not turn a
    // staged creation into a write at a new location before commit.
    const auto parent = info.absoluteDir().canonicalPath();
    const auto target = parent.isEmpty() ? info.absoluteFilePath() : QDir(parent).filePath(info.fileName());
    changes.append(Change{target, std::move(old), std::move(bytes)});
  }
  return true;
}

bool SaveBatch::stageEntry(const QDir &dir, const QString &file,
                           const SourceEdit::Version &body, bool bom,
                           QByteArray &revision, QString &error) {
  if (!safeParents(dir, file) || !dir.mkpath(QFileInfo(file).path()))
    return false;
  const auto path = dir.filePath(file);
  const auto prior = revision.isEmpty() ? FileStyle{} : readFileStyle(path, revision);
  auto payload = body.encode(QStringConverter::Utf8, bom);
  // Never detach an authenticated legacy companion while it is the only
  // representation of surviving formatting. Do not migrate ordinary files.
  if (!prior.html.isEmpty() && !body.rich().isEmpty()) {
    auto merged = body.text();
    if (!mergeLegacy(merged, body.rich(), error))
      return false;
    if (merged != body.text())
      payload = SourceEdit::Edit::imported(merged).encode(QStringConverter::Utf8, bom);
  }
  if (!payload || !stage(path, *payload, error, &revision))
    return false;
  if (!revision.isEmpty() && !retireStyle(path, prior, error))
    return false;
  revision = hash(payload->bytes());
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
QString snapshotName(const QString &file) {
  if (QDir::isRelativePath(file))
    return file;
  return "sub/" + QString::fromLatin1(hash(file.toUtf8())) + ".md";
}
bool snapshot(const QDir &from, const QDir &to, const QSet<QString> &files,
              QString &error, const QHash<QString, QByteArray> *expected, bool append) {
  SaveBatch batch;
  if (expected)
    batch.setNotebook(to);
  auto copy = [&](const QString &name, const QString &cached) {
    const auto source = from.filePath(expected ? cached : name);
    const auto target = to.filePath(expected ? name : cached);
    QByteArray bytes;
    if (!readBytes(source, bytes)) {
      error = "无法读取：" + source;
      return false;
    }
    // The session-only snapshot is published only after the entire copy
    // succeeds. Avoid a synchronous disk commit for every temporary file.
    if (!expected) {
      QFile file(target);
      if (!file.open(QIODevice::WriteOnly | QIODevice::NewOnly,
                     QFileDevice::ReadOwner | QFileDevice::WriteOwner) ||
          file.write(bytes) != bytes.size() || !file.flush()) {
        error = file.errorString();
        return false;
      }
      return true;
    }
    if (supportedDocument(name)) {
      const auto style = readFileStyle(source, hash(bytes));
      if (!style.problem.isEmpty()) {
        error = style.problem;
        return false;
      }
      if (!style.html.isEmpty()) {
        QString body;
        if (!decode(bytes, body) || !mergeLegacy(body, style.html, error))
          return false;
        bytes = (bytes.startsWith("\xef\xbb\xbf") ? QByteArray("\xef\xbb\xbf") : QByteArray()) + body.toUtf8();
      }
    }
    const auto revision = expected->value(name);
    return batch.stageRaw(target, std::move(bytes), error, &revision);
  };
  for (const auto &file : files) {
    const auto cached = snapshotName(file);
    const bool meta = isMetadata(file);
    const auto source = expected ? cached : file;
    const auto sourceFolder = QFileInfo(from, source).absolutePath();
    const auto destinationFolder = QFileInfo(to, expected ? file : cached).absolutePath();
    if (!safeParents(from, meta ? sourceFolder + "/README.md" : source) ||
        !prepareFolder(to, destinationFolder) || !copy(file, cached))
      return false;
    if (meta)
      continue;
    const auto cache = richFile(file);
    if (!expected && QFileInfo::exists(from.filePath(cache))) {
      if (!copy(cache, richFile(cached)))
        return false;
    } else if (expected) {
      const auto revision = expected->value(cache);
      if (!batch.stageRaw(to.filePath(cache), std::nullopt, error, &revision))
        return false;
    }
  }
  if (expected) {
    for (auto it = expected->cbegin(); it != expected->cend(); ++it)
      if (isMetadata(it.key()) && !files.contains(it.key()) &&
          !batch.stageRaw(to.filePath(it.key()), std::nullopt, error, &it.value()))
        return false;
  }
  return (append || copy("notebook.json", "notebook.json")) && batch.commit(error);
}
} // namespace MdStore
