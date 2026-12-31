#include "document/linktext.h"
#include "document/sourceformat.h"
#include "storage/mdstore.h"
#include "storage/filelink.h"

namespace MdStore {
QString mountPath(const QDir &dir, const QString &link) {
  if (link.isEmpty())
    return {};
  const auto url = documentLink(link, dir.absolutePath());
  return url.isLocalFile() ? QDir::cleanPath(url.toLocalFile()) : QString();
}

static bool containsPath(const QDir &root, const QString &path) {
  const auto rel = root.relativeFilePath(path);
  return !QDir::isAbsolutePath(rel) && rel != ".." && !rel.startsWith("../");
}

QString defaultAtlasFolder(const QDir &book, const QString &title) {
  return book.absoluteFilePath("main/" + entryBaseName(title));
}

bool validRoot(const QDir &book, const QString &path) {
  const QFileInfo info(path);
  if (path.isEmpty() || !info.isDir() || !info.isReadable() || info.isSymLink() ||
      info.isJunction() || info.canonicalFilePath() != info.absoluteFilePath())
    return false;
  const QDir root(path);
  return !root.isRoot() && !root.exists("notebook.json") &&
         !containsPath(root, book.absolutePath()) &&
         !containsPath(QDir(book.filePath("main")), path) &&
         !containsPath(QDir(book.filePath("sub")), path);
}

bool setMount(const QDir &dir, QJsonObject &row, const QString &destination,
              bool create, QString &error) {
  if (row["kind"] != "first" || row.contains("mount")) {
    error = "只能给未挂载的图鉴指定目录。";
    return false;
  }
  const auto path = destination.startsWith("file:", Qt::CaseInsensitive)
                      ? mountPath(dir, destination)
                      : QDir::cleanPath(dir.absoluteFilePath(destination));
  if (destination.isEmpty() || path.isEmpty() || (create && !dir.mkpath(path)) || !validRoot(dir, path)) {
    error = "请指定独立的普通目录。";
    return false;
  }
  row["mount"] = encodeFileLink(dir.absolutePath(), path, true);
  return true;
}

// Entry paths are always relative to the atlas, including when the
// entire folder is moved to another notebook.
bool discoverEntries(const QDir &dir, const QJsonObject &atlas, const QJsonArray &saved,
                     QJsonArray &items, QSet<QString> &ids) {
  const auto owner = atlas["sourcePath"].toString();
  const auto folder = QFileInfo(atlas["file"].toString()).path();
  const QDir root(dir.filePath(folder));
  QHash<QString, QString> byPath;
  QSet<QString> checkedFolders;
  const auto start = items.size();
  auto add = [&](const QString &rel, QJsonObject row) {
    const auto key = rel.toCaseFolded();
    const auto file = folder + "/" + rel;
    const QFileInfo info(root, rel);
    const auto parent = info.path();
    if (!validPath("sub/" + rel) ||
        (!checkedFolders.contains(parent) && !safeParents(dir, file)) ||
        byPath.contains(key) || items.size() >= MaxLibraryNodes ||
        rel.count('/') >= 64 || info.isSymLink() || info.isJunction() ||
        (info.exists() && !info.isFile()) ||
        (row.contains("readOnly") && !row["readOnly"].isBool()) ||
        (row.contains("private") && !row["private"].isBool()))
      return false;
    checkedFolders.insert(parent);
    const auto id = file;
    if (ids.contains(id))
      return false;
    ids.insert(id);
    byPath.insert(key, id);
    row["sourcePath"] = id;
    row["kind"] = "second";
    row["owner"] = owner;
    row["file"] = file;
    if (!row.contains("title"))
      row["title"] = documentTitle(rel);
    if (!info.exists())
      row["implicit"] = true;
    else
      row.remove("implicit");
    items.append(row);
    return true;
  };
  for (const auto &v : saved) {
    const auto row = v.toObject();
    const auto rel = row["file"].toString();
    if (row.contains("mount") || row.contains("owner") || row.contains("kind") ||
        !validPath("sub/" + rel) || rel.compare("README.md", Qt::CaseInsensitive) == 0)
      return false;
    if (!add(rel, row))
      return false;
  }
  // Descend only through a document's matching child directory, never a
  // recursive scan of an arbitrary mounted workspace.
  auto scan = [&](const QString &prefix) {
    const QDir level(root.filePath(prefix));
    const auto files = level.entryList(documentFilters(), QDir::Files | QDir::NoSymLinks, QDir::Name);
    for (const auto &name : files) {
      const auto rel = prefix + name;
      if (rel.compare("README.md", Qt::CaseInsensitive) == 0) {
        if (rel != "README.md")
          return false;
        continue;
      }
      if (validPath("sub/" + rel) && !byPath.contains(rel.toCaseFolded()) && !add(rel, {}))
        return false;
    }
    return true;
  };
  if (!scan({}))
    return false;
  QSet<QString> visited;
  for (auto i = start; i < items.size(); ++i) {
    auto row = items.at(i).toObject();
    const auto sub = childFolder(row["file"].toString(), false);
    const auto child = sub.mid(folder.size() + 1) + "/";
    const QFileInfo subdir(dir, sub);
    if (!visited.contains(child) && subdir.isDir() && !subdir.isSymLink() && !subdir.isJunction() &&
        safeParents(dir, sub + "/page.md")) {
      visited.insert(child);
      if (!scan(child))
        return false;
    }
    const auto parentFolder = QFileInfo(row["file"].toString().mid(folder.size() + 1)).path();
    QString parent;
    if (parentFolder != ".") {
      const auto rel = byPath.contains(parentFolder.toCaseFolded()) ? parentFolder : parentFolder + ".md";
      if (rel.compare("README.md", Qt::CaseInsensitive) == 0)
        return false;
      if (!byPath.contains(rel.toCaseFolded()) && !add(rel, {}))
        return false;
      parent = byPath.value(rel.toCaseFolded());
    }
    if (row.contains("parent") && row["parent"].toString() != parent)
      return false;
    row["parent"] = parent;
    items[i] = row;
  }
  return true;
}

bool readContent(const QDir &dir, const QJsonObject &item, QString &body, QString &rich,
                 bool &bom, QByteArray &revision) {
  if (item["implicit"].toBool() && !dir.exists(item["file"].toString())) {
    body.clear();
    rich.clear();
    revision.clear();
    bom = false;
    return true;
  }
  return readEntry(dir, item["file"].toString(), body, rich, bom, revision);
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
    const auto raw = m.capturedView(group);
    const auto href = group == 4 ? SourceFormat::decodeEntities(raw) : SourceFormat::decodeDestination(raw);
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
    result += group == 4 ? replacement.toHtmlEscaped() : Markdown::LinkText::attribute(replacement,false,false);
    offset = m.capturedEnd(group);
  }
  if (offset)
    text = result + text.mid(offset);
}

} // namespace MdStore
