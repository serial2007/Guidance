#pragma once
#include "storage/appcache.h"
#include "storage/preferences.h"
#include "storage/filelink.h"
#include "storage/mdstore.h"
#include "app/tree.h"
#include <chrono>

// Entry titles and paths are resolved from the current tree, never copied
// into preferences. New entries have a session-only key until their first save.
class RecentFiles {
  struct Record {
    QString key;
    bool pinned;
    qint64 order;
  };
  QList<Record> records;
  QStringList persisted;
  PreferenceStore settings;
  QString group;
  QString directory;
  static constexpr int Limit = 100;

  static qint64 nextOrder() {
    using namespace std::chrono;
    static qint64 last = 0;
    const qint64 now = duration_cast<microseconds>(system_clock::now().time_since_epoch()).count();
    return last = qMax(now, last + 1);
  }

  void store() {
    QStringList lines;
    for (const auto &row : records)
      if (!row.key.startsWith("draft:"))
        lines << (row.pinned ? "+" : "-") + QString::number(row.order) + ":" + row.key;
    settings.setValue(group, lines);
    persisted = lines;
  }
  static QString hash(const QString &text) {
    return QString::fromLatin1(QCryptographicHash::hash(text.toUtf8(), QCryptographicHash::Sha256).toHex());
  }
  static QString identity(const QString &key) {
    return key.startsWith("notebook:") || key.startsWith("file:") ? AppCache::pathKey(key) : key;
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
#ifdef Q_OS_WIN
    Q_UNUSED(home);
    return QDir::toNativeSeparators(file);
#else
    auto root = home;
    while (root.endsWith('/') && root.size() > 1)
      root.chop(1);
    if (!root.isEmpty() && (file == root || file.startsWith(root + '/')))
      return "~" + file.mid(root.size());
    return file;
#endif
  }
  explicit RecentFiles(PreferenceStore prefs, const QString &index)
      : settings(prefs) {
    resetIndex(index);
  }
  void resetIndex(const QString &index) {
    directory = QFileInfo(index).absolutePath();
    const auto path = QFileInfo(index).absoluteFilePath();
    group = index.isEmpty() ? "recentNotebooks" : "recent/" + AppCache::pathId(path);
#ifdef Q_OS_WIN
    if (!index.isEmpty())
      settings.adoptGroup("recent/" + hash(path), group);
#endif
    records.clear();
    persisted.clear();
    refresh();
  }
  QString lastEntryKey() const { return group + "/lastEntryFile"; }
  QStringList notebookPaths() const {
    QStringList paths;
    for (const auto &row : records)
      if (row.key.startsWith("notebook:"))
        paths << row.key.mid(9);
    return paths;
  }
  QString expansionKey(const QString &id) const { return group + "/expanded/" + hash(id); }
  void refresh() {
    // File windows share the same history. Keep unsaved entries local.
    const auto lines = settings.value(group).toStringList();
    if (lines == persisted)
      return;
    persisted = lines;
    records.removeIf([](const Record &r) { return !r.key.startsWith("draft:"); });
    QHash<QString, qsizetype> seen;
    for (const auto &line : lines) {
      if (records.size() == Limit)
        break;
      if (line.size() > 1 && (line.startsWith('+') || line.startsWith('-'))) {
        // Older records start directly with the key, e.g. +file:/path.
        const auto colon = line.indexOf(':');
        bool dated = false;
        const auto order = line.mid(1, colon - 1).toLongLong(&dated);
        Record row{line.mid(dated ? colon + 1 : 1), line.startsWith('+'), order};
        const auto id = identity(row.key);
        const auto found = seen.constFind(id);
        if (found != seen.cend()) {
          auto &prior = records[*found];
          if (row.pinned && !prior.pinned)
            prior = row;
          continue;
        }
        seen.insert(id, records.size());
        records.append(row);
      }
    }
    std::stable_partition(records.begin(), records.end(), [](const Record &r) { return r.pinned; });
  }
  static bool allowed(const Item *item) {
    if (!item || (isSecondLevel(item) && !itemOwner(item)))
      return false;
    return !Tree::privateRoot(item);
  }
  static QString pageTitle(const Item *item) {
    QStringList parts;
    for (auto *p = item; p; p = p->parent())
      parts.prepend(p->text(0));
    for (auto *p = itemOwner(item); p; p = p->parent())
      parts.prepend(p->text(0));
    return parts.join('/');
  }
  static QString pageTitle(const QHash<QString, QJsonObject> &byId, QString id) {
    QStringList parts;
    while (!id.isEmpty() && parts.size() <= 2 * MaxTreeDepth) {
      const auto object = byId.value(id);
      if (object.isEmpty() || object["private"].toBool())
        return {};
      parts.prepend(object["title"].toString());
      id = object["parent"].toString();
      if (id.isEmpty())
        id = object["owner"].toString();
    }
    return id.isEmpty() && !parts.isEmpty() ? parts.join('/') : QString();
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
    const auto id = identity(key);
    const auto it = std::find_if(records.begin(), records.end(),
                                 [&](const Record &row) { return identity(row.key) == id; });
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
    records.insert(first, Record{key, false, nextOrder()});
    store();
  }
  void visitFile(const QString &path, const QString &index) {
    const auto file = QFileInfo(path).canonicalFilePath();
    if (file.isEmpty())
      return;
    // A managed entry must never bypass its privacy flag via File > Open.
    if (MdStore::notebookForFile(file, QFileInfo(index).absolutePath()).isEmpty())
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
  struct Location {
    QString label, action;
  };
  QString markdown(const QHash<QString, Item *> &entries, const QJsonArray &index = {},
                   QHash<QUrl, Location> *locations = nullptr, const RecentFiles *notebooks = nullptr) const {
    QString result;
    if (locations)
      locations->clear();
    // A standalone Markdown window can resolve links from the public index
    // without opening any entry bodies.
    QHash<QString, QJsonObject> byId;
    QHash<QString, QString> byKey;
    for (const auto &value : index) {
      const auto obj = value.toObject();
      const auto id = obj["sourcePath"].toString();
      byId.insert(id, obj);
      byKey.insert("entry:" + hash(obj["file"].toString()), id);
    }
    auto rows = records;
    if (notebooks)
      rows.append(notebooks->records);
    std::stable_sort(rows.begin(), rows.end(), [](const Record &a, const Record &b) {
      return a.pinned != b.pinned ? a.pinned : a.order > b.order;
    });
    for (const auto &row : std::as_const(rows)) {
      QString path, target;
      if (row.key.startsWith("notebook:")) {
        target = row.key.mid(9);
        path = "Notebook: " + displayPath(target);
      } else if (row.key.startsWith("file:")) {
        target = row.key.mid(5);
        path = displayPath(target);
      } else if (!index.isEmpty()) {
        path = pageTitle(byId, byKey.value(row.key));
        if (path.isNull())
          continue;
        target = byId.value(byKey.value(row.key))["file"].toString();
      } else {
        const auto *item = entries.value(row.key);
        if (!allowed(item))
          continue;
        path = pageTitle(item);
        target = item->data(0, EntryFile).toString();
      }
      const auto id = hash(row.key);
      const auto action = "guidance:open/" + id;
      const auto href = target.isEmpty() ? action :
          encodeFileLink(directory, QDir(directory).absoluteFilePath(target), true);
      if (locations)
        locations->insert(QUrl(href), {path, action});
      const bool first = result.isEmpty();
      result += "| [" + label(path) + "](" + href +
                ") | [[删除]](guidance:delete/" + id + ") | [[" +
                (row.pinned ? "取消固定" : "固定") + "]](guidance:pin/" + id + ") |\n";
      if (first)
        result += "|:---|:---|:---|\n";
    }
    return result;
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
        if (row.pinned) {
          row.order = nextOrder();
          records.prepend(row);
        } else {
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
