#include "storage/portable.h"
#include "storage/appcache.h"
#include "storage/filelink.h"
#include "storage/mdstore.h"

namespace MdStore {
namespace {
bool within(const QDir &root, const QString &path) {
  const auto rel = root.relativeFilePath(path);
  return !QDir::isAbsolutePath(rel) && rel != ".." && !rel.startsWith("../");
}

QString key(QString path) {
#ifdef Q_OS_WIN
  path = path.toCaseFolded();
#endif
  return path;
}

// Check on Linux too, before handing the directory to a Windows filesystem.
bool portablePath(const QString &name) {
  static const QRegularExpression invalid(
      R"([\\:*?"<>|\x00-\x1f]|(?:^|/)(?:\.|CON(?:\.|/|$)|PRN(?:\.|/|$)|AUX(?:\.|/|$)|NUL(?:\.|/|$)|(?:COM|LPT)[1-9](?:\.|/|$))|[. ](?:/|$)|//)",
      QRegularExpression::CaseInsensitiveOption);
  return !name.isEmpty() && !name.startsWith('/') && !invalid.match(name).hasMatch();
}

struct Export {
  QDir book, stage, destination;
  QString &error;
  QJsonArray items;
  QHash<QString, QString> roots, pages, sources, copies;
  QSet<QString> excluded;
  QHash<QString, QByteArray> revisions;
  qint64 external = 0, mounts = 0;

  bool fail(const QString &message) {
    error = message;
    return false;
  }

  bool plan(const QJsonArray &rows, bool includePrivate) {
    QHash<QString, QJsonObject> records;
    QSet<QString> discovered;
    for (const auto &v : rows) {
      const auto row = v.toObject();
      records.insert(row["id"].toString(), row);
      discovered.insert(row["file"].toString());
    }
    QSet<QString> names;
    QString source, folder;
    for (const auto &v : rows) {
      auto row = v.toObject();
      auto ancestor = row;
      bool hidden = false;
      for (int depth = 0;; ++depth) {
        if (depth >= 128 || ancestor.isEmpty())
          return fail("图鉴层级不完整或存在循环。");
        hidden |= ancestor.value("private").toBool();
        const auto parent = ancestor.value("parent").toString();
        const auto owner = ancestor.value("owner").toString();
        if (parent.isEmpty() && owner.isEmpty())
          break;
        ancestor = records.value(parent.isEmpty() ? owner : parent);
        if (ancestor.value("owner").toString() != (parent.isEmpty() ? QString() : owner))
          return fail("图鉴或词条的父级无效。");
      }
      const auto path = book.absoluteFilePath(row["file"].toString());
      const bool first = row["kind"] == "first";
      if (first) {
        source = QFileInfo(path).absolutePath();
        if (within(QDir(source), destination.absolutePath()))
          return fail("不能导出到源图鉴内。");
      }
      if (hidden && !includePrivate) {
        excluded.insert(key(path));
        excluded.insert(key(first ? source : path.chopped(3)));
        continue;
      }
      if (first) {
        // Discovery ignores stale references to removed files. Do not silently
        // drop them from a migration, particularly if a mount is only half synced.
        QByteArray bytes;
        const auto metadata = atlasMetadata(row["file"].toString());
        if (!readBytes(book.filePath(metadata), bytes))
          return fail("无法读取图鉴：" + metadata);
        const auto saved = QJsonDocument::fromJson(bytes).object();
        if (saved["version"] != Version)
          return fail("请先核对图鉴版本：" + metadata);
        for (const auto &page : saved["items"].toArray()) {
          const auto original = QFileInfo(metadata).path() + "/" + page.toObject()["file"].toString();
          if (!discovered.contains(original))
            return fail("图鉴登记的文件缺失：" + original);
        }
        const auto file = allocateAtlas(stage, entryBaseName(QDir(source).dirName()), names);
        names.insert(file.toCaseFolded());
        folder = QFileInfo(file).path();
        roots.insert(key(source), folder);
        if (row.contains("mount")) {
          ++mounts;
          row.remove("mount");
        }
      }
      const auto rel = folder + "/" + QDir(source).relativeFilePath(path);
      if (!portablePath(rel) || !safeParents(book, row["file"].toString()))
        return fail("路径不能跨平台使用：" + path);
      pages.insert(key(path), rel);
      sources.insert(rel, path);
      row["file"] = rel;
      items.append(row);
    }
    return true;
  }

  // Assets can be much larger than Markdown documents. Verify streamed copies
  // without caching their contents in memory or opening devices and pipes.
  QByteArray digest(const QString &path) {
    QFile input(path);
    const QFileInfo info(input);
    QCryptographicHash sha(QCryptographicHash::Sha256);
    if (!info.isFile() || info.isSymLink() || info.isJunction() ||
        !input.open(QIODevice::ReadOnly) || !sha.addData(&input) ||
        input.error() != QFile::NoError || input.pos() != info.size())
      return {};
    return sha.result().toHex();
  }

  bool copyAsset(const QString &path, const QString &rel) {
    const auto id = rel.normalized(QString::NormalizationForm_C).toCaseFolded();
    if (copies.contains(id))
      return copies.value(id) == key(path) || fail("附件文件名冲突：" + rel);
    const QFileInfo info(path);
    const auto target = stage.filePath(rel);
    if (!portablePath(rel) || key(info.canonicalFilePath()) != key(path) ||
        info.isSymLink() || info.isJunction() || !info.isFile() ||
        !stage.mkpath(QFileInfo(rel).path()) || !QFile::copy(path, target))
      return fail("附件缺失、路径不安全或无法复制：" + path);
    const auto revision = digest(target);
    if (revision.isEmpty())
      return fail("无法校验附件：" + rel);
    revisions.insert(path, revision);
    copies.insert(id, key(path));
    return true;
  }

  // Map only registered documents and their linked resources. Never traverse
  // arbitrary directories or include other documents via links to private rows.
  QString mapFile(const QString &path) {
    if (pages.contains(key(path)))
      return pages.value(key(path));
    QString root = path;
    while (!roots.contains(key(root))) {
      if (excluded.contains(key(root)) || QDir(root).isRoot())
        return {};
      const auto up = QFileInfo(root).absolutePath();
      if (up == root)
        return {};
      root = up;
    }
    const auto folder = roots.value(key(root));
    if (key(path) == key(root))
      return folder;
    const auto name = QDir(root).relativeFilePath(path);
    const auto rel = folder + "/" + name;
    const QFileInfo info(path);
    if (info.isDir())
      return stage.exists(rel) ? rel : QString();
    if (name.endsWith(".md", Qt::CaseInsensitive) ||
        name.endsWith(".md.html", Qt::CaseInsensitive) ||
        name.compare("atlas.json", Qt::CaseInsensitive) == 0)
      return {};
    if (!info.exists() && !name.split('/').contains("assets"))
      return {};
    return copyAsset(path, rel) ? rel : QString();
  }

  QString relocate(const QString &href, const QString &from, const QString &to) {
    if (href.isEmpty() || href.startsWith('#') || href.startsWith('?') || href.startsWith("//"))
      return href;
    const auto url = documentLink(href, from);
    if (!url.isLocalFile() || url.toLocalFile().isEmpty())
      return href;
    const auto path = QDir::cleanPath(url.toLocalFile());
    const auto rel = mapFile(path);
    if (rel.isEmpty())
      ++external;
    const auto target = rel.isEmpty() ? path : destination.filePath(rel);
    if (QDir::cleanPath(documentLink(href, to).toLocalFile()) == target &&
        QUrl(href).isRelative() && !href.startsWith('/') && !href.contains('\\'))
      return href;
    QUrl replacement;
    const auto relative = QDir(to).relativeFilePath(target);
    if (QDir::isAbsolutePath(relative))
      replacement = QUrl::fromLocalFile(target);
    else
      replacement.setPath(relative);
    replacement.setQuery(url.query(QUrl::FullyEncoded));
    replacement.setFragment(url.fragment(QUrl::FullyEncoded));
    return replacement.toString(QUrl::EncodeSpaces | QUrl::EncodeDelimiters | QUrl::EncodeReserved)
        .replace('(', "%28").replace(')', "%29");
  }

  void rewrite(QString &text, const QString &from, const QString &to, bool html) {
    static const QRegularExpression links(
        R"rx((?im)^[ \t]*(\x60{3,}|~{3,})[^\n]*\n[\s\S]*?(?:^[ \t]*\1[ \t]*\r?$|\z)|(\x60+)[^\n]*?\2|)rx"
        R"rx(\[[^\]\n]*\]\([ \t]*(?:<([^>\r\n]+)>|((?:[^<>()\r\n]|\([^()\n]*\))+?))(?:[ \t]+["'][^"'\r\n]*["'])?[ \t]*\)|)rx"
        R"rx(^[ \t]*\[[^\]\n]+\]:[ \t]*<?([^\s>]+)|<(?:a|img)\b[^>]*?\b(?:href|src)\s*=\s*["']([^"']+)["'])rx");
    auto matches = links.globalMatch(text);
    QString result;
    qsizetype offset = 0;
    while (matches.hasNext() && error.isEmpty()) {
      const auto match = matches.next();
      const int group = match.lastCapturedIndex();
      if (group < 3 || (html && group != 6))
        continue;
      auto href = match.captured(group);
      if (group == 6)
        href.replace("&amp;", "&");
      if (html && AppCache::legacyFormula(href) && !QFileInfo::exists(QDir(from).filePath(href)))
        continue;
      auto next = relocate(href, from, to);
      if (next == href)
        continue;
      if (group == 6)
        next = next.toHtmlEscaped();
      result += text.mid(offset, match.capturedStart(group) - offset) + next;
      offset = match.capturedEnd(group);
    }
    if (offset)
      text = result + text.mid(offset);
  }

  void rewriteImages(QString &html, const QString &from, const QString &to) {
    const auto start = html.lastIndexOf("\n<!--Guidance:") + 14;
    auto blocks = QJsonDocument::fromJson(
        QByteArray::fromBase64(html.mid(start).chopped(3).toLatin1())).array();
    bool changed = false;
    for (qsizetype i = 0; i < blocks.size(); ++i) {
      auto block = blocks.at(i).toObject();
      auto images = block["images"].toArray();
      for (qsizetype j = 0; j < images.size(); ++j) {
        auto run = images.at(j).toArray();
        const auto href = run.at(1).toString();
        const auto next = relocate(href, from, to);
        if (next == href)
          continue;
        run[1] = next;
        images[j] = run;
        block["images"] = images;
        blocks[i] = block;
        changed = true;
      }
    }
    if (changed)
      html = html.left(start) +
             QString::fromLatin1(QJsonDocument(blocks).toJson(QJsonDocument::Compact).toBase64()) + "-->";
  }

  bool document(const QJsonObject &row) {
    const auto rel = row["file"].toString(), source = sources.value(rel);
    const auto from = QFileInfo(source).absolutePath();
    const auto to = QFileInfo(destination, rel).absolutePath();
    const auto target = stage.filePath(rel);
    const QFileInfo info(source);
    if (!info.exists() && !info.isSymLink() && row["implicit"].toBool() &&
        !QFileInfo::exists(richFile(source))) {
      revisions.insert(source, {});
      return true;
    }
    QByteArray raw;
    if (!readBytes(source, raw))
      return fail("无法读取正文：" + source);
    const auto revision = hash(raw);
    auto style = readFileStyle(source, revision);
    if (!style.problem.isEmpty())
      return fail(style.problem + "：" + richFile(source));
    revisions.insert(source, revision);
    revisions.insert(richFile(source), style.revision);
    QStringDecoder utf8(QStringDecoder::Utf8, QStringDecoder::Flag::Stateless);
    QString body = utf8.decode(raw);
    if (utf8.hasError())
      return fail("正文不是有效 UTF-8：" + source);
    rewrite(body, from, to, false);
    auto bytes = body.toUtf8();
    if (raw.startsWith("\xef\xbb\xbf"))
      bytes.prepend("\xef\xbb\xbf");
    if (!error.isEmpty() || !writeBytes(target, bytes, &error))
      return false;
    if (digest(target) != hash(bytes))
      return fail("正文校验失败：" + rel);
    if (style.html.isEmpty())
      return true;
    rewrite(style.html, from, to, true);
    rewriteImages(style.html, from, to);
    const auto next = hash(bytes);
    if (!error.isEmpty() || !writeBytes(richFile(target), styleHeader(next) + style.html.toUtf8(), &error))
      return false;
    return readFileStyle(target, next).html == style.html || fail("排版校验失败：" + rel);
  }

  bool run(bool includePrivate) {
    const auto index = book.filePath("notebook.json");
    QJsonArray rows;
    QByteArray before;
    QString version;
    if (!readIndex(index, rows, &before, &version) || version != Version)
      return fail("无法读取当前版本的日记本。");
    if (!plan(rows, includePrivate))
      return false;
    for (const auto &v : std::as_const(items)) {
      const auto row = v.toObject();
      const auto rel = row["file"].toString();
      if (!stage.mkpath(row["implicit"].toBool() ? rel.chopped(3) : QFileInfo(rel).path()))
        return fail("无法创建目标目录：" + rel);
    }
    for (const auto &v : std::as_const(items))
      if (!document(v.toObject()))
        return false;
    SaveBatch batch;
    if (!batch.stageIndex(stage, items, {}, error) || !batch.commit(error))
      return false;
    QJsonArray check;
    if (!readIndex(stage.filePath("notebook.json"), check) || check != items)
      return fail("副本的图鉴或词条校验失败。");
    for (auto it = revisions.cbegin(); it != revisions.cend(); ++it)
      if (it.value().isEmpty() ? QFileInfo::exists(it.key()) : digest(it.key()) != it.value())
        return fail("导出期间文件已变化：" + it.key());
    QByteArray after;
    if (!readIndex(index, check, &after) || before != after || rows != check)
      return fail("导出期间日记本已变化，请重试。");
    return true;
  }
};
} // namespace

bool exportPortable(const QDir &book, const QString &destination, bool includePrivate,
                    QString &error, QJsonObject *report) {
  error.clear();
  const QFileInfo target(QDir::cleanPath(QFileInfo(destination).absoluteFilePath()));
  const QDir dir(target.absoluteFilePath());
  const bool existed = target.exists();
  if (destination.trimmed().isEmpty() || !target.absoluteDir().exists() ||
      target.isSymLink() || target.isJunction() || within(book, dir.absolutePath()) ||
      key(target.absoluteDir().canonicalPath()) != key(target.absolutePath()) ||
      (existed && (!target.isDir() || !dir.isEmpty(QDir::AllEntries | QDir::Hidden | QDir::System |
                                                   QDir::NoDotAndDotDot)))) {
    error = "请指定日记本以外的新目录或空目录，且父目录已存在。";
    return false;
  }
  QTemporaryDir temporary(target.absoluteDir().filePath(".guidance-portable-XXXXXX"));
  if (!temporary.isValid()) {
    error = temporary.errorString();
    return false;
  }
  Export copy{book, QDir(temporary.path()), dir, error};
  if (!copy.run(includePrivate))
    return false;
  qint64 bytes = 0, files = 0;
  QDirIterator it(temporary.path(), QDir::Files, QDirIterator::Subdirectories);
  while (it.hasNext()) {
    bytes += it.nextFileInfo().size();
    ++files;
  }
  if (existed && !QDir().rmdir(dir.absolutePath())) {
    error = "目标目录已变化或不可写。";
    return false;
  }
  if (!QDir().rename(temporary.path(), dir.absolutePath())) {
    if (existed)
      QDir().mkdir(dir.absolutePath());
    error = "无法发布副本，请检查目标是否已被占用。";
    return false;
  }
  temporary.setAutoRemove(false);
  if (report)
    *report = {{"path", dir.absolutePath()}, {"entries", copy.items.size()}, {"files", files},
               {"bytes", bytes}, {"mounts", copy.mounts}, {"externalLinks", copy.external}};
  return true;
}
} // namespace MdStore
