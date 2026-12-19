#include "storage/mdstore.h"
#include "storage/filelink.h"

namespace MdStore {
QString mountPath(const QDir &dir, const QString &link) {
  if (link.isEmpty())
    return {};
  const auto url = documentLink(link, dir.absolutePath());
  return url.isLocalFile() ? QDir::cleanPath(url.toLocalFile()) : QString();
}

QString contentPath(const QDir &dir, const QJsonObject &item) {
  return item.contains("mount") ? mountPath(dir, item["mount"].toString())
                                : dir.absoluteFilePath(item["file"].toString());
}

QString folderPage(const QDir &folder) {
  QString body = "## " + folder.dirName() + "\n\n";
  const auto children = folder.entryInfoList(QDir::Dirs | QDir::Files | QDir::NoDotAndDotDot |
                                              QDir::NoSymLinks, QDir::DirsFirst | QDir::Name);
  for (const auto &child : children) {
    if (child.isJunction() || child.fileName() == "assets" || child.fileName().endsWith(".md.html"))
      continue;
    auto name = child.fileName();
    name.replace("[", "\\[").replace("]", "\\]");
    if (child.isDir())
      name += '/';
    body += "- [" + name + "](" + encodeFileLink(folder.absolutePath(), child.absoluteFilePath(), true) + ")\n";
  }
  return body;
}

bool readContent(const QDir &dir, const QJsonObject &item, QString &body, QString &rich,
                 bool &bom, QByteArray &revision) {
  if (item["implicit"].toBool() && !item.contains("mount") && !dir.exists(item["file"].toString())) {
    body.clear();
    rich.clear();
    revision.clear();
    bom = false;
    return true;
  }
  if (!item.contains("mount"))
    return readEntry(dir, item["file"].toString(), body, rich, bom, revision);
  const auto file = contentPath(dir, item);
  const QFileInfo info(file);
  if (file.isEmpty() || info.isSymLink() || info.isJunction() || !notebookForFile(file).isEmpty())
    return false;
  bom = false;
  rich.clear();
  if (info.isDir()) {
    body = folderPage(QDir(file));
    revision = hash(body.toUtf8());
    return true;
  }
  QByteArray bytes;
  if (!QStringList{"md", "markdown", "txt"}.contains(info.suffix().toLower()) ||
      !readBytes(file, bytes) || !bytes.isValidUtf8() || bytes.contains('\0'))
    return false;
  bom = bytes.startsWith("\xef\xbb\xbf");
  body = QString::fromUtf8(bytes);
  revision = hash(bytes);
  rich = readFileStyle(file, revision).html;
  return true;
}

// Keep code samples and local assets intact when moving a page.
void rebaseLinks(QString &text, const QDir &from, const QDir &to, bool html) {
  if (from == to)
    return;
  static const QRegularExpression links(
      R"rx((?m)^[ \t]*(\x60{3,}|~{3,})[^\n]*\n[\s\S]*?(?:^[ \t]*\1[ \t]*\r?$|\z)|(\x60+)[^\n]*?\2|(?<!!)\[[^\]\n]*\]\(<?([^\s)>]+)|<a\b[^>]*?\bhref="([^"]+)")rx");
  auto matches = links.globalMatch(text);
  QString result;
  qsizetype offset = 0;
  while (matches.hasNext()) {
    const auto m = matches.next();
    int group = m.hasCaptured(3) ? 3 : 4;
    if (!m.hasCaptured(group) || (html && group != 4))
      continue;
    auto href = m.captured(group);
    if (group == 4)
      href.replace("&amp;", "&");
    if (href.isEmpty() || href.startsWith('#') || !QUrl(href).isRelative() || href.startsWith('/'))
      continue;
    const auto url = documentLink(href, from.absolutePath());
    if (!url.isLocalFile())
      continue;
    auto replacement = encodeFileLink(to.absolutePath(), url.toLocalFile(), true);
    if (url.hasQuery())
      replacement += "?" + url.query(QUrl::FullyEncoded);
    if (url.hasFragment())
      replacement += "#" + url.fragment(QUrl::FullyEncoded);
    result += text.mid(offset, m.capturedStart(group) - offset);
    result += group == 4 ? replacement.toHtmlEscaped() : replacement;
    offset = m.capturedEnd(group);
  }
  if (offset)
    text = result + text.mid(offset);
}

bool planMount(const QDir &dir, QJsonObject &row, const QString &destination,
               bool createFolder, bool createFile, bool convert, SaveBatch &batch, QString &error) {
  const QFileInfo target(QDir::cleanPath(QFileInfo(destination).absoluteFilePath()));
  const auto file = target.absoluteFilePath();
  const auto relative = dir.relativeFilePath(file);
  if (destination.isEmpty() || target.isSymLink() || target.isJunction() ||
      relative == "." || relative.startsWith("main/") || relative.startsWith("sub/") ||
      relative == "main" || relative == "sub" || !notebookForFile(file).isEmpty() ||
      (createFile && createFolder)) {
    error = "请指定笔记本词条目录之外的文件或文件夹。";
    return false;
  }
  if (createFolder && !QDir().mkpath(file)) {
    error = "无法新建文件夹：" + file;
    return false;
  }
  if (convert || createFile || !QFileInfo(file).isDir()) {
    if (!QStringList{"md", "markdown", "txt"}.contains(target.suffix().toLower())) {
      error = "请选择 Markdown 或 TXT 文件。";
      return false;
    }
    if (createFile || convert) {
      if (!target.absoluteDir().mkpath(".") || target.exists() || QFileInfo::exists(richFile(file))) {
        error = "无法创建目标或文件已经存在：" + file;
        return false;
      }
      QByteArray bytes;
      FileStyle style;
      if (convert) {
        const auto source = dir.filePath(row["file"].toString());
        if (!readBytes(source, bytes) || !bytes.isValidUtf8()) {
          error = "无法读取原页面：" + source;
          return false;
        }
        style = readFileStyle(source, hash(bytes));
        if (!style.problem.isEmpty()) {
          error = style.problem;
          return false;
        }
        style.revision.clear();
        auto body = QString::fromUtf8(bytes);
        const auto from = QFileInfo(source).absoluteDir();
        if (!copyAssets(from, target.absoluteDir(), body, error))
          return false;
        rebaseLinks(body, from, target.absoluteDir());
        rebaseLinks(style.html, from, target.absoluteDir(), true);
        bytes = (bytes.startsWith("\xef\xbb\xbf") ? QByteArray("\xef\xbb\xbf") : QByteArray()) + body.toUtf8();
      }
      const QByteArray absent;
      if (!batch.stage(file, bytes, error, &absent) || !batch.stageFileStyle(file, hash(bytes), style, error))
        return false;
    } else if (!target.isFile() || !target.isReadable()) {
      error = "文件不存在或不可读：" + file;
      return false;
    }
  }
  row["mount"] = encodeFileLink(dir.absolutePath(), file, true);
  return true;
}
} // namespace MdStore
