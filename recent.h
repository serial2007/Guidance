#pragma once
#include "tree.h"

// Entry titles and paths are resolved from the current tree, never copied
// into preferences. New entries have a session-only key until their first save.
class RecentFiles {
  struct Record {
    QString key;
    bool pinned;
  };
  QList<Record> records;
  QStringList persisted;
  QSettings &settings;
  QString group;
  static constexpr int Limit = 100;

  void store() {
    QStringList lines;
    for (const auto &row : records)
      if (!row.key.startsWith("draft:"))
        lines << (row.pinned ? "+" : "-") + row.key;
    settings.setValue(group, lines);
    persisted = lines;
  }
  static QString hash(const QString &text) {
    return QString::fromLatin1(QCryptographicHash::hash(text.toUtf8(), QCryptographicHash::Sha256).toHex());
  }
  static QString label(QString text) {
    text.replace('\n', ' ').replace('\r', ' ').replace('\t', ' ');
    // Keep filenames literal even if they contain Markdown delimiters.
    text.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;");
    text.replace('[', "&#91;").replace(']', "&#93;").replace('$', "&#36;");
    for (auto ch : QStringLiteral("\\`*_~|"))
      text.replace(ch, QString("\\") + ch);
    return text;
  }
public:
  static QString displayPath(const QString &file, const QString &home = QDir::homePath()) {
    auto separators = [](QString value) {
      if (value.size() >= 2 && value[1] == ':')
        value.replace('\\', '/');
      return QDir::fromNativeSeparators(value);
    };
    auto path = separators(file);
    auto root = separators(home);
    while (root.endsWith('/') && root.size() > 1)
      root.chop(1);
    const auto cs = root.size() > 1 && root.at(1) == ':' ? Qt::CaseInsensitive : Qt::CaseSensitive;
    if (!root.isEmpty() && (path.compare(root, cs) == 0 || path.startsWith(root + '/', cs)))
      path = "~" + path.mid(root.size());
    else if (path.compare("C:/User", Qt::CaseInsensitive) == 0 ||
             path.startsWith("C:/User/", Qt::CaseInsensitive))
      path = "~" + path.mid(7);
    return QDir::toNativeSeparators(path);
  }
  explicit RecentFiles(QSettings &prefs, const QString &index)
      : settings(prefs), group("recent/" + hash(QFileInfo(index).absoluteFilePath())) {
    refresh();
  }
  void refresh() {
    // File windows share the same history. Keep unsaved entries local.
    const auto lines = settings.value(group).toStringList();
    if (lines == persisted)
      return;
    persisted = lines;
    records.removeIf([](const Record &r) { return !r.key.startsWith("draft:"); });
    for (const auto &line : lines) {
      if (records.size() == Limit)
        break;
      if (line.size() > 1 && (line.startsWith('+') || line.startsWith('-')))
        records.append({line.mid(1), line.startsWith('+')});
    }
    std::stable_partition(records.begin(), records.end(), [](const Record &r) { return r.pinned; });
  }
  static bool allowed(const Item *item) {
    if (!item || (isSecondLevel(item) && !itemOwner(item)))
      return false;
    for (auto *root : {item, static_cast<const Item *>(itemOwner(item))})
      for (auto *p = root; p; p = p->parent())
        if (Tree::isPrivate(p))
          return false;
    return true;
  }
  static QString entryKey(Item *item, bool create = false) {
    const QString path = item->data(0, EntryFile).toString();
    if (!path.isEmpty())
      return "entry:" + hash(path);
    if (auto *entry = dynamic_cast<Entry *>(item)) {
      if (create && entry->recentKey.isEmpty())
        entry->recentKey = "draft:" + QUuid::createUuid().toString(QUuid::WithoutBraces);
      return entry->recentKey;
    }
    return {};
  }
  void visit(QString key) {
    if (key.isEmpty())
      return;
    refresh();
    const auto it = std::find_if(records.begin(), records.end(),
                                 [&](const Record &row) { return row.key == key; });
    if (it != records.end()) {
      if (it->pinned)
        return;
      records.erase(it);
    }
    if (records.size() == Limit) {
      if (records.last().pinned)
        return;
      records.removeLast();
    }
    auto first = std::find_if(records.begin(), records.end(), [](const Record &r) { return !r.pinned; });
    records.insert(first, Record{key, false});
    store();
  }
  void visitFile(const QString &path, const QString &index) {
    const auto file = QFileInfo(path).canonicalFilePath();
    if (file.isEmpty())
      return;
    // A managed entry must never bypass its privacy flag via File > Open.
    const auto root = QDir(QFileInfo(index).absoluteDir().canonicalPath()).filePath("entries");
    const auto relative = QDir(root).relativeFilePath(file);
    if (relative.startsWith("../") || QDir::isAbsolutePath(relative))
      visit("file:" + file);
  }
  void reconcile(const QHash<QString, Item *> &visible, const QHash<QString, QString> &renamed = {}) {
    refresh();
    for (auto &row : records)
      row.key = renamed.value(row.key, row.key);
    if (records.removeIf([&](const Record &r) {
          return !r.key.startsWith("file:") && !visible.contains(r.key);
        }) || !renamed.isEmpty())
      store();
  }
  QString markdown(const QHash<QString, Item *> &entries, const QJsonArray &index = {}) const {
    // A standalone Markdown window can resolve links from the public index
    // without acquiring the dictionary lock or opening any entry bodies.
    QHash<QString, QJsonObject> byId;
    QHash<QString, QString> byKey;
    for (const auto &value : index) {
      const auto obj = value.toObject();
      const auto id = obj["id"].toString();
      byId.insert(id, obj);
      byKey.insert("entry:" + hash(obj["file"].toString()), id);
    }
    QString result;
    for (const auto &row : records) {
      QString path;
      if (row.key.startsWith("file:")) {
        path = displayPath(row.key.mid(5));
      } else if (!index.isEmpty()) {
        auto id = byKey.value(row.key);
        QStringList parts;
        while (!id.isEmpty() && parts.size() <= 2 * MaxTreeDepth) {
          const auto object = byId.value(id);
          if (object.isEmpty() || object["private"].toBool())
            break;
          parts.prepend(object["title"].toString());
          id = object["parent"].toString();
          if (id.isEmpty())
            id = object["owner"].toString();
        }
        if (!id.isEmpty() || parts.isEmpty())
          continue;
        path = parts.join(" / ");
      } else {
        const auto *item = entries.value(row.key);
        if (!allowed(item))
          continue;
        QStringList parts;
        for (auto *p = item; p; p = p->parent())
          parts.prepend(p->text(0));
        for (auto *p = itemOwner(item); p; p = p->parent())
          parts.prepend(p->text(0));
        path = parts.join(" / ");
      }
      const auto id = hash(row.key);
      const bool first = result.isEmpty();
      result += "| [" + label(path) + "](guidance:open/" + id +
                ") | [[删除]](guidance:delete/" + id + ") | [[" +
                (row.pinned ? "取消固定" : "固定") + "]](guidance:pin/" + id + ") |\n";
      if (first)
        result += "|:---|:---|:---|\n";
    }
    return result.isEmpty() ? QStringLiteral("暂无最近的文件") : result;
  }
  QString activate(const QString &url) {
    refresh();
    const auto id = url.section('/', 1);
    for (int i = 0; i < records.size(); ++i) {
      if (hash(records[i].key) != id)
        continue;
      if (url.startsWith("guidance:open/"))
        return records[i].key;
      if (url.startsWith("guidance:delete/"))
        records.removeAt(i);
      else if (url.startsWith("guidance:pin/")) {
        auto row = records.takeAt(i);
        row.pinned = !row.pinned;
        if (row.pinned)
          records.prepend(row);
        else {
          visit(row.key);
          return {};
        }
      } else
        return {};
      store();
      break;
    }
    return {};
  }
};
