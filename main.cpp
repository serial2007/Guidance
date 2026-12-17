#include "editor.h"
#include "tree.h"
#include <QSet>

static QString resolveDataDirectory() {
  const QString key = preferences().value("dataLocation", "home").toString();
  const QString dir = dataDirForLocationKey(key);
  QDir().mkpath(dir);
  return dir;
}

class Diary : public QMainWindow {
  QSplitter *split = new QSplitter;
  Tree *tree = new Tree;
  Branch *branch = new Branch(tree);
  Item *active = nullptr;
  Editor *text = new Editor;
  const QString path;
  QLockFile lock;
  QTimer timer, layoutTimer;
  bool dirty = false;
  bool autoSave = true;
  bool snapshotValid = false;
  bool updatingDirtyMarkers = false;
  QAction *autoSaveAction = nullptr;
  QAction *rollbackAction = nullptr;
  bool markdownFileMode = false;
  bool markdownUiConfigured = false;
  bool markdownFileDirty = false;
  QString markdownFilePath;
  QString markdownFileContent;

  static Item *create(Item *parent, const QString &title,
                      const QString &body = {}) {
    auto *item = new Entry(parent, title);
    item->setData(0, Body, body);
    return item;
  }
  static QString entryBaseName(const QString &title) {
    QString name = title.trimmed();
    name.remove(QRegularExpression(QStringLiteral("^关于\\s*")));
    name.replace(QRegularExpression(QStringLiteral(R"([/\\:*?"<>|\x00-\x1f])")),
                 "_");
    name.remove(QRegularExpression(QStringLiteral(R"(\.+$)")));
    name = name.trimmed();
    while (name.startsWith('.'))
      name.remove(0, 1);
    if (name.size() > 80)
      name.truncate(80);
    name = name.trimmed();
    return name.isEmpty() ? QStringLiteral("未命名") : name;
  }
  static QString allocateEntryFile(const QString &base, QSet<QString> &used) {
    for (int n = 1;; ++n) {
      const QString stem =
          n == 1 ? base : base + "-" + QString::number(n);
      const QString rel = QStringLiteral("entries/") + stem + ".json";
      if (!used.contains(rel))
        return rel;
    }
  }
  static bool writeJson(const QString &filePath, const QJsonObject &object,
                        QString *error = nullptr) {
    const QByteArray data = QJsonDocument(object).toJson();
    QSaveFile file(filePath);
    if (!file.open(QIODevice::WriteOnly) ||
        !file.setPermissions(QFileDevice::ReadOwner |
                             QFileDevice::WriteOwner) ||
        file.write(data) != data.size() || !file.commit()) {
      if (error)
        *error = file.errorString();
      return false;
    }
    return true;
  }
  static bool writeBytesAtomic(const QString &filePath, const QByteArray &data,
                               QString *error = nullptr) {
    QSaveFile file(filePath);
    if (!file.open(QIODevice::WriteOnly) ||
        !file.setPermissions(QFileDevice::ReadOwner |
                             QFileDevice::WriteOwner) ||
        file.write(data) != data.size() || !file.commit()) {
      if (error)
        *error = file.errorString();
      return false;
    }
    return true;
  }
  static bool copyFileAtomic(const QString &source, const QString &target,
                             QString *error = nullptr) {
    QFile in(source);
    if (!in.open(QIODevice::ReadOnly)) {
      if (error)
        *error = in.errorString();
      return false;
    }
    if (in.size() > 64 * 1024 * 1024) {
      if (error)
        *error = "文件过大";
      return false;
    }
    const QByteArray data = in.readAll();
    return writeBytesAtomic(target, data, error);
  }
  QString snapshotDir() const {
    return QFileInfo(path).absolutePath() + "/.rollback";
  }
  void removeSnapshot() {
    const QString dir = snapshotDir();
    const QFileInfo info(dir);
    if (info.isSymLink())
      QFile::remove(dir);
    else if (info.exists())
      QDir(dir).removeRecursively();
    snapshotValid = false;
    if (rollbackAction)
      rollbackAction->setEnabled(false);
  }
  bool createStartupSnapshot() {
    removeSnapshot();
    if (!QFileInfo::exists(path))
      return false;
    const QString snap = snapshotDir();
    if (!QDir().mkpath(snap + "/entries"))
      return false;
    if (!copyFileAtomic(path, snap + "/diary.json")) {
      removeSnapshot();
      return false;
    }
    const QDir entries(QFileInfo(path).absolutePath() + "/entries");
    if (entries.exists()) {
      const QStringList files = entries.entryList(
          {"*.json"}, QDir::Files | QDir::NoSymLinks);
      for (const QString &name : files) {
        if (!copyFileAtomic(entries.filePath(name),
                            snap + "/entries/" + name)) {
          removeSnapshot();
          return false;
        }
      }
    }
    snapshotValid = true;
    if (rollbackAction)
      rollbackAction->setEnabled(true);
    return true;
  }
  void collectRichAssetRefs(const QString &rich, QSet<QString> &refs) const {
    collectAssetRefs(rich, refs);
    const int marker = rich.lastIndexOf("\n<!--Guidance:");
    if (marker < 0)
      return;
    QByteArray encoded = rich.mid(marker + 14).toUtf8();
    if (encoded.endsWith("-->"))
      encoded.chop(3);
    const auto blocks =
        QJsonDocument::fromJson(QByteArray::fromBase64(encoded)).array();
    for (const auto &block : blocks) {
      for (const auto &image : block.toObject()["images"].toArray()) {
        const auto values = image.toArray();
        if (values.size() >= 2)
          collectAssetRefs(values.at(1).toString(), refs);
      }
    }
  }
  void collectEntryDirAssetRefs(const QString &entriesPath,
                                QSet<QString> &refs) const {
    QDir dir(entriesPath);
    if (!dir.exists())
      return;
    const QStringList files =
        dir.entryList({"*.json"}, QDir::Files | QDir::NoSymLinks);
    for (const QString &name : files) {
      QFile file(dir.filePath(name));
      if (!file.open(QIODevice::ReadOnly) ||
          file.size() > 64 * 1024 * 1024)
        continue;
      const auto doc = QJsonDocument::fromJson(file.readAll());
      if (!doc.isObject())
        continue;
      const auto entry = doc.object();
      collectRichAssetRefs(entry["rich"].toString(), refs);
      collectAssetRefs(entry["body"].toString(), refs);
    }
  }

  QJsonObject saveEntryFile(Item *item, const QString &dir,
                            QSet<QString> &used, bool &ok) {
    if (!ok)
      return {};
    const QString title = item->text(0);
    const QString storedFile = item->data(0, EntryFile).toString();
    const QString storedTitle = item->data(0, EntryTitle).toString();
    QString rel;
    if (!storedFile.isEmpty() && storedTitle == title &&
        !used.contains(storedFile))
      rel = storedFile;
    else
      rel = allocateEntryFile(entryBaseName(title), used);
    used.insert(rel);
    const QString absolute = QDir(dir).filePath(rel);
    if (!QDir().mkpath(QFileInfo(absolute).absolutePath())) {
      QMessageBox::critical(this, "保存失败", "无法创建目录：\n" + absolute);
      ok = false;
      return {};
    }
    const QJsonObject entry{{"title", title},
                            {"body", item->data(0, Body).toString()},
                            {"rich", item->data(0, Rich).toString()}};
    QString error;
    if (!writeJson(absolute, entry, &error)) {
      QMessageBox::critical(this, "保存失败", absolute + "\n" + error);
      ok = false;
      return {};
    }
    item->setData(0, EntryFile, rel);
    item->setData(0, EntryTitle, title);
    return QJsonObject{{"title", title}, {"file", rel}};
  }
  static bool readEntryFile(const QJsonObject &obj, const QString &dir,
                            QString *body, QString *rich, QString *relOut) {
    if (!obj["title"].isString() || !obj["file"].isString())
      return false;
    const QString rel = QDir::cleanPath(obj["file"].toString());
    if (rel.isEmpty() || QDir::isAbsolutePath(rel) || rel == ".." ||
        rel.startsWith("../"))
      return false;
    const QFileInfo fileInfo(QDir(dir).filePath(rel));
    if (fileInfo.isSymLink() || !fileInfo.isFile())
      return false;
    QFile file(fileInfo.absoluteFilePath());
    if (!file.open(QIODevice::ReadOnly) || file.size() > 64 * 1024 * 1024)
      return false;
    const auto doc = QJsonDocument::fromJson(file.readAll());
    if (!doc.isObject())
      return false;
    const auto entry = doc.object();
    if (!entry["body"].isString() ||
        (entry.contains("rich") && !entry["rich"].isString()))
      return false;
    *body = entry["body"].toString();
    *rich = entry["rich"].toString();
    *relOut = rel;
    return true;
  }
  static constexpr int MaxTreeDepth = 64;
  static constexpr int MaxNodes = 100000;
  struct SaveNode {
    Item *item;
    QString id;
    QString parentId;
    int depth;
  };
  void changed() {
    dirty = true;
  }
  void markDirtyItem(Item *item) {
    if (!item || updatingDirtyMarkers)
      return;
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    updatingDirtyMarkers = true;
    QSet<Item *> seen;
    auto mark = [&](Item *current) {
      if (!current || seen.contains(current))
        return;
      seen.insert(current);
      current->setData(0, Dirty, true);
    };
    for (Item *current = item; current; current = current->parent())
      mark(current);
    if (isSecondLevel(item)) {
      for (Item *owner = itemOwner(item); owner; owner = owner->parent())
        mark(owner);
    }
    updatingDirtyMarkers = false;
    tree->viewport()->update();
    branch->viewport()->update();
  }
  void clearDirtyMarks() {
    if (updatingDirtyMarkers)
      return;
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    updatingDirtyMarkers = true;
    auto clear = [](Item *item) {
      if (item)
        item->setData(0, Dirty, false);
    };
    QList<Item *> stack;
    for (int i = 0; i < tree->topLevelItemCount(); ++i)
      stack.append(tree->topLevelItem(i));
    QSet<Item *> seen;
    while (!stack.isEmpty()) {
      Item *item = stack.takeLast();
      if (!item || seen.contains(item))
        continue;
      seen.insert(item);
      clear(item);
      for (int i = item->childCount() - 1; i >= 0; --i)
        stack.append(item->child(i));
    }
    branch->forEachEntry(clear);
    updatingDirtyMarkers = false;
    tree->viewport()->update();
    branch->viewport()->update();
  }
  void updateMarkdownFileTitle() {
    if (!markdownFileMode)
      return;
    QString title = QFileInfo(markdownFilePath).fileName();
    if (title.isEmpty())
      title = markdownFilePath;
    if (markdownFileDirty)
      title += "*";
    setWindowTitle(title + " - Guidance");
  }
  bool saveMarkdownFile() {
    if (!markdownFileMode)
      return true;
    if (!markdownFileDirty)
      return true;
    text->flushContent();
    Formula::flushAssets();
    const QString content = text->currentMarkdown();
    QSaveFile file(markdownFilePath);
    const QByteArray data = content.toUtf8();
    if (!file.open(QIODevice::WriteOnly) ||
        file.write(data) != data.size() || !file.commit()) {
      QMessageBox::critical(this, "保存失败",
                            markdownFilePath + "\n" + file.errorString());
      return false;
    }
    markdownFileContent = content;
    markdownFileDirty = false;
    updateMarkdownFileTitle();
    return true;
  }
  bool confirmLeaveCurrentForOpen() {
    if (!markdownFileMode) {
      if (autoSave)
        return save();
      if (!dirty)
        return true;
      QMessageBox box(QMessageBox::Warning, "未保存的更改",
                      "当前词条存在未保存的更改。是否保存？",
                      QMessageBox::NoButton, this);
      auto *saveBtn = box.addButton("保存", QMessageBox::AcceptRole);
      box.addButton("不保存", QMessageBox::DestructiveRole);
      auto *cancelBtn = box.addButton("取消", QMessageBox::RejectRole);
      box.setDefaultButton(saveBtn);
      box.exec();
      if (box.clickedButton() == cancelBtn)
        return false;
      return box.clickedButton() == saveBtn ? save() : true;
    }
    if (!markdownFileDirty)
      return true;
    QMessageBox box(QMessageBox::Warning, "未保存的更改",
                    "当前 Markdown 文件存在未保存的更改。是否保存？",
                    QMessageBox::NoButton, this);
    auto *saveBtn = box.addButton("保存", QMessageBox::AcceptRole);
    box.addButton("不保存", QMessageBox::DestructiveRole);
    auto *cancelBtn = box.addButton("取消", QMessageBox::RejectRole);
    box.setDefaultButton(saveBtn);
    box.exec();
    if (box.clickedButton() == cancelBtn)
      return false;
    return box.clickedButton() == saveBtn ? saveMarkdownFile() : true;
  }
  bool switchToMarkdownFile(const QString &filePath, bool fromStartup = false) {
    QFile file(filePath);
    if (!file.open(QIODevice::ReadOnly)) {
      QMessageBox::critical(this, "读取失败",
                            filePath + "\n" + file.errorString());
      return false;
    }
    if (file.size() > 64 * 1024 * 1024) {
      QMessageBox::critical(this, "读取失败", "文件过大：\n" + filePath);
      return false;
    }
    const QString content = QString::fromUtf8(file.readAll());
    const bool wasMarkdown = markdownFileMode;
    markdownFileMode = true;
    markdownFilePath = QFileInfo(filePath).absoluteFilePath();
    markdownFileContent = content;
    markdownFileDirty = false;
    timer.stop();
    if (!fromStartup && !wasMarkdown)
      removeSnapshot();
    if (!markdownUiConfigured) {
      if (split->count() >= 3) {
        split->widget(0)->hide();
        split->widget(1)->hide();
        split->setSizes({0, 0, qMax(300, width())});
        split->setHandleWidth(0);
      }
      static const QSet<QString> entryActions{
          "新建词条", "词条", "二级词条", "新建二级词条", "新建子词条",
          "新建一级子词条", "删除词条", "重命名", "自动保存",
          "回滚到启动版本", "数据保存位置", "自动保存间隔…"};
      for (QAction *action : findChildren<QAction *>()) {
        if (entryActions.contains(action->text()) ||
            action->text().contains("数据保存位置")) {
          action->setVisible(false);
          action->setEnabled(false);
        }
      }
      if (autoSaveAction) {
        autoSaveAction->setVisible(false);
        autoSaveAction->setEnabled(false);
      }
      if (rollbackAction) {
        rollbackAction->setVisible(false);
        rollbackAction->setEnabled(false);
      }
      if (auto *page = text->findChild<QTextEdit *>()) {
        page->setFrameShape(QFrame::StyledPanel);
        page->setFrameShadow(QFrame::Sunken);
        page->setStyleSheet(
            "QTextEdit { border: 1px solid #b4b4b4; background: palette(base); }");
      }
      if (auto *source = text->findChild<QPlainTextEdit *>()) {
        source->setFrameShape(QFrame::StyledPanel);
        source->setFrameShadow(QFrame::Sunken);
        source->setStyleSheet(
            "QPlainTextEdit { border: 1px solid #b4b4b4; background: palette(base); }");
      }
      if (auto *editorLayout = text->layout())
        editorLayout->setContentsMargins(10, 8, 10, 10);
      markdownUiConfigured = true;
    }
    if (!fromStartup && !wasMarkdown)
      text->restoreOutlineWidth("markdownOutlineWidth");
    text->load(markdownFileContent, QString());
    text->setPureMarkdownMode(true);
    text->refreshContext();
    text->matchMenuBarStyle();
    text->setOutlinePaneVisible(true);
    updateMarkdownFileTitle();
    return true;
  }
  bool startMarkdownFile() {
    return switchToMarkdownFile(markdownFilePath, true);
  }
  void openMarkdownFromDialog() {
    const QString startDir =
        markdownFileMode ? QFileInfo(markdownFilePath).absolutePath()
                         : QDir::homePath();
    const QString file = QFileDialog::getOpenFileName(
        this, "打开 Markdown 文件", startDir,
        "Markdown 文件 (*.md *.markdown *.mdown *.mkd);;所有文件 (*)");
    if (file.isEmpty())
      return;
    if (!confirmLeaveCurrentForOpen())
      return;
    if (!markdownFileMode) {
      // Save normal-mode window/column layout before switching to file mode.
      saveLayoutState();
      preferences().setValue("window", saveGeometry());
      preferences().sync();
    }
    switchToMarkdownFile(file);
  }
  void newMarkdownFromDialog() {
    QString file = QFileDialog::getSaveFileName(
        this, "新建 Markdown 文件",
        QDir::homePath() + "/未命名.md",
        "Markdown 文件 (*.md *.markdown);;所有文件 (*)");
    if (file.isEmpty())
      return;
    if (QFileInfo(file).suffix().isEmpty())
      file += ".md";
    if (!confirmLeaveCurrentForOpen())
      return;
    if (!markdownFileMode) {
      saveLayoutState();
      preferences().setValue("window", saveGeometry());
      preferences().sync();
    }
    QSaveFile out(file);
    if (!out.open(QIODevice::WriteOnly) || !out.commit()) {
      QMessageBox::critical(this, "创建失败", file + "\n" + out.errorString());
      return;
    }
    switchToMarkdownFile(file);
  }
  void configureAutoSaveInterval() {
    bool ok = false;
    const int current = qBound(
        1, preferences().value("autoSaveIntervalMinutes", 5).toInt(), 1440);
    const int minutes = QInputDialog::getInt(
        this, "自动保存间隔", "自动保存间隔（分钟）：", current, 1, 1440, 1,
        &ok);
    if (!ok)
      return;
    preferences().setValue("autoSaveIntervalMinutes", minutes);
    preferences().sync();
    timer.setInterval(minutes * 60 * 1000);
    if (autoSave)
      timer.start();
  }
  bool save() {
    if (markdownFileMode)
      return saveMarkdownFile();
    text->flushContent();
    if (!dirty)
      return true;
    Formula::flushAssets();
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    const QString dir = QFileInfo(path).absolutePath();
    if (!QDir().mkpath(QDir(dir).filePath("entries"))) {
      QMessageBox::critical(this, "保存失败",
                            "无法创建目录：\n" +
                                QDir(dir).filePath("entries"));
      return false;
    }
    QSet<QString> used;
    bool ok = true;
    QJsonArray items;
    QList<SaveNode> firstOrder;
    QList<SaveNode> firstStack;
    auto *root = tree->invisibleRootItem();
    for (int i = root->childCount() - 1; i >= 0; --i)
      firstStack.append({root->child(i), QString(), QString(), 1});
    QSet<Item *> seenFirst;
    int firstCounter = 0, secondCounter = 0;
    while (!firstStack.isEmpty() && ok) {
      SaveNode node = firstStack.takeLast();
      if (!node.item || seenFirst.contains(node.item) ||
          node.depth > MaxTreeDepth || firstOrder.size() >= MaxNodes) {
        ok = false;
        break;
      }
      seenFirst.insert(node.item);
      node.id = QStringLiteral("f") + QString::number(firstCounter++);
      firstOrder.append(node);
      for (int i = node.item->childCount() - 1; i >= 0; --i)
        firstStack.append(
            {node.item->child(i), QString(), node.id, node.depth + 1});
    }
    if (!ok) {
      QMessageBox::critical(this, "保存失败", "词条层级过深或存在循环引用。");
      return false;
    }
    for (const SaveNode &node : firstOrder) {
      QJsonObject rec = saveEntryFile(node.item, dir, used, ok);
      if (!ok)
        return false;
      rec["kind"] = "first";
      rec["id"] = node.id;
      rec["parent"] = node.parentId;
      if (node.item->data(0, Private).toBool())
        rec["private"] = true;
      items.append(rec);
      QList<SaveNode> secondStack;
      const auto roots = branch->entries(node.item);
      for (int i = roots.size() - 1; i >= 0; --i)
        secondStack.append({roots.at(i), QString(), QString(), 1});
      QSet<Item *> seenSecond;
      while (!secondStack.isEmpty() && ok) {
        SaveNode entry = secondStack.takeLast();
        if (!entry.item || seenSecond.contains(entry.item) ||
            entry.depth > MaxTreeDepth || items.size() >= MaxNodes) {
          ok = false;
          break;
        }
        seenSecond.insert(entry.item);
        entry.id = QStringLiteral("s") + QString::number(secondCounter++);
        QJsonObject rec = saveEntryFile(entry.item, dir, used, ok);
        if (!ok)
          return false;
        rec["kind"] = "second";
        rec["id"] = entry.id;
        rec["owner"] = node.id;
        rec["parent"] = entry.parentId;
        items.append(rec);
        for (int i = entry.item->childCount() - 1; i >= 0; --i)
          secondStack.append(
              {entry.item->child(i), QString(), entry.id, entry.depth + 1});
      }
    }
    if (!ok) {
      QMessageBox::critical(this, "保存失败", "词条层级过深或存在循环引用。");
      return false;
    }
    const QJsonObject index{{"format", 4}, {"items", items}};
    QString error;
    if (!writeJson(path, index, &error)) {
      QMessageBox::critical(this, "保存失败", path + "\n" + error);
      return false;
    }
    QDir entries(QDir(dir).filePath("entries"));
    const QStringList existing =
        entries.entryList({"*.json"}, QDir::Files | QDir::NoSymLinks);
    for (const QString &name : existing) {
      const QString rel = QStringLiteral("entries/") + name;
      if (!used.contains(rel))
        QFile::remove(entries.filePath(name));
    }
    dirty = false;
    clearDirtyMarks();
    return true;
  }
  bool loadItems(const QJsonArray &array, const QString &dir) {
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    struct Record {
      QJsonObject obj;
      QString kind;
      QString id;
      QString parent;
      QString owner;
      Item *item = nullptr;
    };
    if (array.size() > MaxNodes)
      return false;
    QList<Record> records;
    QHash<QString, Item *> firstItems, secondItems;
    QHash<QString, Record *> recordById;
    // Store records in a stable list; pointers used only within this function.
    records.reserve(array.size());
    for (const auto &value : array) {
      if (!value.isObject())
        return false;
      Record rec;
      rec.obj = value.toObject();
      rec.kind = rec.obj["kind"].toString();
      rec.id = rec.obj["id"].toString();
      rec.parent = rec.obj["parent"].toString();
      rec.owner = rec.obj["owner"].toString();
      if (rec.id.isEmpty() || !rec.obj["title"].isString() ||
          !rec.obj["file"].isString())
        return false;
      if (rec.kind != "first" && rec.kind != "second")
        return false;
      if ((rec.kind == "first" && !rec.owner.isEmpty()) ||
          (rec.kind == "second" && rec.owner.isEmpty()))
        return false;
      if (firstItems.contains(rec.id) || secondItems.contains(rec.id))
        return false;
      QString body, rich, rel;
      if (!readEntryFile(rec.obj, dir, &body, &rich, &rel))
        return false;
      rec.item = create(nullptr, rec.obj["title"].toString(), body);
      rec.item->setData(0, Rich, rich);
      rec.item->setData(0, EntryFile, rel);
      rec.item->setData(0, EntryTitle, rec.obj["title"].toString());
      if (rec.kind == "first") {
        if (rec.obj["private"].toBool())
          rec.item->setData(0, Private, true);
        firstItems.insert(rec.id, rec.item);
      } else {
        secondItems.insert(rec.id, rec.item);
      }
      records.append(rec);
    }
    // Build lookup of parent ids without recursion; validate acyclic chains.
    QHash<QString, QString> firstParent, secondParent, secondOwner;
    for (const auto &rec : records) {
      if (rec.kind == "first")
        firstParent.insert(rec.id, rec.parent);
      else {
        secondParent.insert(rec.id, rec.parent);
        secondOwner.insert(rec.id, rec.owner);
      }
    }
    for (const auto &rec : records) {
      QString current = rec.id;
      QSet<QString> visited;
      int depth = 0;
      if (rec.kind == "first") {
        QString parent = firstParent.value(current);
        while (!parent.isEmpty()) {
          if (visited.contains(parent) || !firstItems.contains(parent) ||
              ++depth > MaxTreeDepth)
            return false;
          visited.insert(parent);
          parent = firstParent.value(parent);
        }
      } else {
        if (!firstItems.contains(rec.owner))
          return false;
        QString currentOwner = rec.owner;
        QSet<QString> ownerVisited;
        QString ownerId = currentOwner;
        int ownerDepth = 0;
        while (!ownerId.isEmpty()) {
          if (ownerVisited.contains(ownerId) || !firstItems.contains(ownerId) ||
              ++ownerDepth > MaxTreeDepth)
            return false;
          ownerVisited.insert(ownerId);
          ownerId = firstParent.value(ownerId);
        }
        current = rec.id;
        QString parent = secondParent.value(current);
        while (!parent.isEmpty()) {
          if (visited.contains(parent) || !secondItems.contains(parent) ||
              secondOwner.value(parent) != currentOwner ||
              ++depth > MaxTreeDepth)
            return false;
          visited.insert(parent);
          parent = secondParent.value(parent);
        }
      }
    }
    // Attach first-level nodes to the tree iteratively.
    for (const auto &rec : records) {
      if (rec.kind != "first")
        continue;
      if (rec.parent.isEmpty())
        tree->addTopLevelItem(rec.item);
      else
        firstItems.value(rec.parent)->addChild(rec.item);
    }
    // Attach second-level entries to their owners.
    for (const auto &rec : records) {
      if (rec.kind != "second")
        continue;
      Item *owner = firstItems.value(rec.owner);
      Item *parentEntry = rec.parent.isEmpty()
                              ? nullptr
                              : secondItems.value(rec.parent);
      branch->appendEntry(owner, rec.item, parentEntry);
    }
    return true;
  }
  static void collectPrivateItems(Item *parent, QList<Item *> &items) {
    if (!parent)
      return;
    QList<Item *> stack{parent};
    QSet<Item *> seen;
    while (!stack.isEmpty()) {
      Item *item = stack.takeLast();
      if (!item || seen.contains(item))
        continue;
      seen.insert(item);
      if (item != parent && item->data(0, Private).toBool())
        items.append(item);
      for (int i = item->childCount() - 1; i >= 0; --i)
        stack.append(item->child(i));
    }
  }
  void togglePrivateFolder(Item *item) {
    if (!item || isSecondLevel(item))
      return;
    const bool enable = !item->data(0, Private).toBool();
    {
      QSignalBlocker block(tree);
      item->setData(0, Private, enable);
    }
    if (enable)
      tree->collapseItem(item);
    markDirtyItem(item);
    changed();
    updatePrivateFolders();
  }
  void updatePrivateFolders() {
    QList<Item *> privateItems;
    collectPrivateItems(tree->invisibleRootItem(), privateItems);
    for (Item *privateItem : privateItems) {
      bool inside = false;
      Item *owner = active && isSecondLevel(active) ? itemOwner(active)
                                                     : nullptr;
      if (owner && !isTreeOwner(owner))
        owner = nullptr;
      Item *start = active && isSecondLevel(active) ? owner
                     : active ? active->parent()
                              : nullptr;
      QSet<Item *> seen;
      for (Item *parent = start; parent && !seen.contains(parent);
           parent = parent->parent()) {
        seen.insert(parent);
        if (parent == privateItem) {
          inside = true;
          break;
        }
      }
      const QModelIndex index = tree->indexFromItem(privateItem);
      if (!inside && index.isValid() && tree->isExpanded(index))
        tree->collapseItem(privateItem);
    }
  }
  void select(Item *item) {
    const bool changedItem = active != item;
    if (changedItem)
      text->flushContent();
    active = item;
    if (changedItem) {
      text->setEnabled(item != nullptr);
      text->load(item ? item->data(0, Body).toString() : QString(),
                 item ? item->data(0, Rich).toString() : QString());
    }
    updatePrivateFolders();
  }
  static int ancestorDepth(Item *item) {
    QSet<Item *> seen;
    int depth = 0;
    for (Item *p = item; p && !seen.contains(p); p = p->parent()) {
      seen.insert(p);
      ++depth;
    }
    return depth;
  }
  static int entryDepth(Item *entry) {
    QSet<Item *> seen;
    int depth = 0;
    for (Item *p = entry; p && !seen.contains(p); p = p->parent()) {
      seen.insert(p);
      ++depth;
    }
    return depth;
  }
  bool isTreeOwner(Item *owner) const {
    if (!owner || isSecondLevel(owner))
      return false;
    QList<Item *> stack;
    auto *root = tree->invisibleRootItem();
    for (int i = 0; i < root->childCount(); ++i)
      stack.append(root->child(i));
    QSet<Item *> seen;
    while (!stack.isEmpty()) {
      Item *item = stack.takeLast();
      if (!item || seen.contains(item))
        continue;
      if (item == owner)
        return true;
      seen.insert(item);
      for (int i = 0; i < item->childCount(); ++i)
        stack.append(item->child(i));
    }
    return false;
  }
  void addFirst(Item *parent) {
    if (parent && (isSecondLevel(parent) ||
                   ancestorDepth(parent) >= MaxTreeDepth))
      return;
    auto *item = create(parent ? parent : tree->invisibleRootItem(), "");
    if (parent)
      tree->expandItem(parent);
    tree->setCurrentItem(item);
    tree->scrollToItem(item);
    tree->setFocus();
    tree->editItem(item);
    markDirtyItem(item);
    changed();
  }
  void addSecond(Item *owner, Item *parentEntry = nullptr) {
    if (!isTreeOwner(owner))
      return;
    if (parentEntry &&
        (itemOwner(parentEntry) != owner || entryDepth(parentEntry) >= MaxTreeDepth))
      return;
    auto *item = create(nullptr, "");
    branch->appendEntry(owner, item, parentEntry);
    branch->selectItem(item);
    branch->setFocus();
    branch->editItem(item);
    markDirtyItem(item);
    changed();
  }
  void remove(Item *item) {
    if (!item)
      return;
    const bool second = isSecondLevel(item);
    if (QMessageBox::question(
            this, "删除词条",
            second ? "删除当前二级词条？"
                   : "删除当前词条？子词条将移到上一级。",
            QMessageBox::Yes | QMessageBox::No, QMessageBox::No) !=
        QMessageBox::Yes)
      return;
    if (second) {
      Item *owner = itemOwner(item);
      if (!isTreeOwner(owner)) {
        branch->setCurrentItem(nullptr);
        select(tree->currentItem());
        return;
      }
      const auto list = branch->entries(owner);
      const int index = list.indexOf(item);
      Item *next = list.value(index + 1);
      if (!next && index > 0)
        next = list.value(index - 1);
      branch->removeEntry(owner, item);
      markDirtyItem(owner);
      changed();
      if (next) {
        branch->selectItem(next);
        select(next);
      } else {
        branch->setCurrentItem(nullptr);
        select(tree->currentItem());
      }
      return;
    }
    const bool selectedInTree = (tree->currentItem() == item);
    const bool top = !item->parent();
    auto *parent = top ? tree->invisibleRootItem() : item->parent();
    const int index = parent->indexOfChild(item);
    branch->removeOwner(item);
    if (selectedInTree)
      tree->setCurrentItem(nullptr);
    auto children = item->takeChildren();
    delete item;
    parent->insertChildren(index, children);
    for (Item *child : children)
      markDirtyItem(child);
    if (!top && parent != tree->invisibleRootItem())
      markDirtyItem(parent);
    auto *next = parent->child(qMin(index, parent->childCount() - 1));
    if (top) {
      tree->sortAbout();
      tree->setCurrentItem(next);
    } else if (selectedInTree) {
      if (next) {
        tree->setCurrentItem(next);
      } else if (parent->parent()) {
        tree->setCurrentItem(parent);
      } else {
        tree->setCurrentItem(nullptr);
      }
      tree->expandItem(parent);
    } else if (next) {
      tree->setCurrentItem(next);
    } else if (parent->parent()) {
      tree->setCurrentItem(parent);
    } else {
      select(parent);
    }
    changed();
  }
  void layoutDefaultToolbars() {
    auto bars = text->toolbars();
    auto context = text->contextToolbars();
    for (auto *bar : bars) {
      bar->setMovable(true);
      bar->setFloatable(true);
    }
    if (bars.size() >= 4) {
      addToolBar(Qt::TopToolBarArea, bars[0]);
      addToolBar(Qt::TopToolBarArea, bars[1]);
      addToolBar(Qt::TopToolBarArea, bars[2]);
      addToolBarBreak(Qt::TopToolBarArea);
      addToolBar(Qt::TopToolBarArea, bars[3]);
      for (int i = 4; i < bars.size(); ++i)
        addToolBar(Qt::TopToolBarArea, bars[i]);
    } else {
      for (auto *bar : bars)
        addToolBar(Qt::TopToolBarArea, bar);
    }
    for (auto *bar : bars)
      bar->setVisible(!context.contains(bar));
  }
  void saveLayoutState() {
    if (markdownFileMode)
      return;
    preferences().setValue("toolbars", QMainWindow::saveState());
    preferences().setValue("columns", split->saveState());
    preferences().setValue("outlineWidth", text->outlinePaneWidth());
    preferences().sync();
  }
  void resetDefaultLayout() {
    auto bars = text->toolbars();
    for (auto *bar : bars) {
      removeToolBar(bar);
      bar->hide();
    }
    layoutDefaultToolbars();
    const int totalWidth = qMax(640, split->width());
    split->setSizes({180, 160, qMax(300, totalWidth - 340)});
    text->resetLayoutState();
    text->restoreOutlineWidth(markdownFileMode ? "markdownOutlineWidth"
                                                : "outlineWidth");
    text->syncToolbarChecks();
    text->refreshContext();
    text->matchMenuBarStyle();
    saveLayoutState();
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (event->type() == QEvent::MouseButtonRelease) {
      if (auto *widget = qobject_cast<QWidget *>(watched)) {
        for (QWidget *p = widget; p && p != this; p = p->parentWidget()) {
          if (qobject_cast<QToolBar *>(p)) {
            if (isVisible())
              layoutTimer.start(150);
            break;
          }
        }
      }
    }
    return QMainWindow::eventFilter(watched, event);
  }
  void showEvent(QShowEvent *event) override {
    QMainWindow::showEvent(event);
    text->matchMenuBarStyle();
  }
  bool switchDataLocation(const QString &key) {
    const QString target = dataDirForLocationKey(key);
    if (!save())
      return false;
    preferences().setValue("dataLocation", key);
    preferences().sync();
    QMessageBox::information(
        this, "数据保存位置",
        QString("数据位置已设置为：\n%1\n原目录的数据不会移动或复制。\n重新启动 Guidance 后生效。")
            .arg(target));
    return true;
  }
  static void collectAssetRefs(const QString &text, QSet<QString> &refs) {
    static const QRegularExpression assetRe("assets/[A-Za-z0-9._-]+");
    auto it = assetRe.globalMatch(text);
    while (it.hasNext())
      refs.insert(it.next().captured(0));
  }
  void collectItemAssetRefs(Item *item, QSet<QString> &refs) {
    if (!item)
      return;
    QList<Item *> stack{item};
    QSet<Item *> seen;
    while (!stack.isEmpty()) {
      Item *current = stack.takeLast();
      if (!current || seen.contains(current))
        continue;
      seen.insert(current);
      const QString rich = current->data(0, Rich).toString();
      collectRichAssetRefs(rich, refs);
      collectAssetRefs(current->data(0, Body).toString(), refs);
      for (int i = current->childCount() - 1; i >= 0; --i)
        stack.append(current->child(i));
      for (Item *entry : branch->entries(current))
        if (entry)
          stack.append(entry);
    }
  }
  void cleanupUnusedAssets() {
    const QString assetsPath =
        QDir(QFileInfo(path).absolutePath()).filePath("assets");
    QDir assets(assetsPath);
    if (!assets.exists())
      return;
    QSet<QString> referenced;
    for (int i = 0; i < tree->topLevelItemCount(); ++i)
      collectItemAssetRefs(tree->topLevelItem(i), referenced);
    const QString dir = QFileInfo(path).absolutePath();
    collectEntryDirAssetRefs(dir + "/entries", referenced);
    if (snapshotValid)
      collectEntryDirAssetRefs(snapshotDir() + "/entries", referenced);
    const QStringList files =
        assets.entryList(QDir::Files | QDir::NoSymLinks);
    for (const QString &file : files)
      if (!referenced.contains("assets/" + file))
        QFile::remove(assets.filePath(file));
  }
  void clearAllData() {
    active = nullptr;
    text->setEnabled(false);
    {
      QSignalBlocker blockTree(tree);
      QSignalBlocker blockBranch(branch);
      branch->clearAll();
      tree->clear();
    }
    text->load(QString(), QString());
  }
  bool reloadFromDisk() {
    QFile file(path);
    if (!file.open(QIODevice::ReadOnly))
      return false;
    const QJsonDocument doc = QJsonDocument::fromJson(file.readAll());
    if (!doc.isObject())
      return false;
    const auto obj = doc.object();
    if (obj["format"].toInt() != 4 || !obj["items"].isArray())
      return false;
    clearAllData();
    if (!loadItems(obj["items"].toArray(), QFileInfo(path).absolutePath()))
      return false;
    tree->sortAbout();
    tree->expandAllExceptPrivate();
    QList<Item *> privateItems;
    collectPrivateItems(tree->invisibleRootItem(), privateItems);
    for (Item *privateItem : privateItems)
      tree->collapseItem(privateItem);
    restoreLastEntry();
    dirty = false;
    clearDirtyMarks();
    return true;
  }
  bool rollbackToStartup() {
    if (!snapshotValid || !QFile::exists(snapshotDir() + "/diary.json"))
      return false;
    if (QMessageBox::question(
            this, "回滚",
            "回滚到打开软件时的版本？\n当前更改将丢失。",
            QMessageBox::Yes | QMessageBox::No, QMessageBox::No) !=
        QMessageBox::Yes)
      return false;
    timer.stop();
    const QString snap = snapshotDir();
    const QString dir = QFileInfo(path).absolutePath();
    QString error;
    if (!copyFileAtomic(snap + "/diary.json", path, &error)) {
      QMessageBox::critical(this, "回滚失败", path + "\n" + error);
      return false;
    }
    QDir liveEntries(dir + "/entries");
    if (!QDir().mkpath(liveEntries.absolutePath())) {
      QMessageBox::critical(this, "回滚失败",
                            "无法创建目录：\n" + liveEntries.absolutePath());
      return false;
    }
    QDir snapEntries(snap + "/entries");
    QSet<QString> restored;
    const QStringList files = snapEntries.entryList(
        {"*.json"}, QDir::Files | QDir::NoSymLinks);
    for (const QString &name : files) {
      if (!copyFileAtomic(snapEntries.filePath(name),
                          liveEntries.filePath(name), &error)) {
        QMessageBox::critical(this, "回滚失败", name + "\n" + error);
        return false;
      }
      restored.insert(name);
    }
    const QStringList existing = liveEntries.entryList(
        {"*.json"}, QDir::Files | QDir::NoSymLinks);
    for (const QString &name : existing)
      if (!restored.contains(name))
        QFile::remove(liveEntries.filePath(name));
    if (!reloadFromDisk()) {
      QMessageBox::critical(this, "回滚失败", "无法读取启动时的版本。");
      return false;
    }
    if (autoSave)
      timer.start();
    return true;
  }
  void closeEvent(QCloseEvent *event) override {
    if (markdownFileMode) {
      Formula::flushAssets();
      preferences().setValue("markdownWindow", saveGeometry());
      preferences().setValue("markdownOutlineWidth",
                             text->outlinePaneWidth());
      preferences().setValue("markdownToolbars", QMainWindow::saveState());
      preferences().sync();
      if (markdownFileDirty) {
        QMessageBox box(QMessageBox::Warning, "未保存的更改",
                        "存在未保存的更改。关闭前是否保存？",
                        QMessageBox::NoButton, this);
        auto *saveBtn = box.addButton("保存", QMessageBox::AcceptRole);
        box.addButton("不保存", QMessageBox::DestructiveRole);
        auto *cancelBtn = box.addButton("取消", QMessageBox::RejectRole);
        box.setDefaultButton(saveBtn);
        box.exec();
        if (box.clickedButton() == cancelBtn) {
          event->ignore();
          return;
        }
        if (box.clickedButton() == saveBtn && !saveMarkdownFile()) {
          event->ignore();
          return;
        }
      }
      event->accept();
      return;
    }
    tree->setFocus(); // Commit an in-progress rename before writing.
    preferences().setValue("window", saveGeometry());
    saveLayoutState();
    if (!autoSave && dirty) {
      QMessageBox box(QMessageBox::Warning, "未保存的更改",
                      "存在未保存的更改。关闭前是否保存？",
                      QMessageBox::NoButton, this);
      auto *saveBtn = box.addButton("保存", QMessageBox::AcceptRole);
      auto *discardBtn = box.addButton("不保存", QMessageBox::DestructiveRole);
      auto *cancelBtn = box.addButton("取消", QMessageBox::RejectRole);
      box.setDefaultButton(saveBtn);
      box.exec();
      if (box.clickedButton() == cancelBtn) {
        event->ignore();
        return;
      }
      if (box.clickedButton() == saveBtn) {
        if (!save()) {
          event->ignore();
          return;
        }
      }
      Q_UNUSED(discardBtn);
    } else {
      if (!save()) {
        event->ignore();
        return;
      }
    }
    if (active) {
      const QString entryFile = active->data(0, EntryFile).toString();
      if (!entryFile.isEmpty()) {
        preferences().setValue("lastEntryFile", entryFile);
        preferences().sync();
      }
    } else {
      preferences().remove("lastEntryFile");
      preferences().sync();
    }
    removeSnapshot();
    Formula::flushAssets();
    // Images whose reference count has dropped to zero are kept for the
    // session so Ctrl+Z still works; finally release them on close.
    cleanupUnusedAssets();
  }

public:
  explicit Diary(const QString &dir, const QString &markdownFile = {})
      : path(dir + "/diary.json"), lock(dir + "/diary.lock") {
    if (!markdownFile.isEmpty()) {
      markdownFileMode = true;
      markdownFilePath = QFileInfo(markdownFile).absoluteFilePath();
    }
    timer.setParent(this);
    layoutTimer.setParent(this);
    autoSave = preferences().value("autoSave", true).toBool();
    setWindowTitle("Guidance");
    resize(1150, 680);
    setMenuBar(text->takeMenuBar());
    text->setupResetLayout([this] { resetDefaultLayout(); });
    text->setupDataLocation(
        [this](const QString &key) { return switchDataLocation(key); });
    QMenu *fileMenu = nullptr;
    for (QAction *action : menuBar()->actions()) {
      if (action->menu() && action->text().contains("文件")) {
        fileMenu = action->menu();
        break;
      }
    }
    if (fileMenu) {
      autoSaveAction = new QAction("自动保存", this);
      autoSaveAction->setCheckable(true);
      autoSaveAction->setChecked(autoSave);
      fileMenu->addAction(autoSaveAction);
      connect(autoSaveAction, &QAction::toggled, this, [this](bool on) {
        autoSave = on;
        preferences().setValue("autoSave", on);
        preferences().sync();
        if (on)
          timer.start();
        else
          timer.stop();
      });
      fileMenu->addAction("自动保存间隔…", this,
                          [this] { configureAutoSaveInterval(); });
      rollbackAction = fileMenu->addAction(
          "回滚到启动版本", this, [this] { rollbackToStartup(); });
      rollbackAction->setEnabled(false);
    }
    layoutDefaultToolbars();
    setCentralWidget(split);
    auto *left = new QWidget;
    auto *row = new QHBoxLayout(left);
    row->setContentsMargins(0, 0, 0, 0);
    row->setSpacing(0);
    row->addWidget(new Alphabet(tree));
    row->addWidget(tree);
    auto column = [this](QWidget *content) {
      auto *panel = new QWidget;
      auto *layout = new QVBoxLayout(panel);
      layout->setContentsMargins(0, 0, 0, 0);
      layout->setSpacing(0);
      auto *bar = new QToolBar;
      bar->setIconSize({16, 16});
      bar->setFixedHeight(43);
      bar->setStyleSheet(
          "QToolBar {border:none; padding: 0 1px; spacing:0px;}");
      layout->addWidget(bar);
      layout->addWidget(content, 1);
      split->addWidget(panel);
      return bar;
    };
    auto *rootBar = column(left);
    auto *childBar = column(branch);
    split->addWidget(text);
    split->setSizes({180, 160, 810});
    split->setStretchFactor(2, 1);
    split->setChildrenCollapsible(false);
    restoreGeometry(preferences()
                        .value(markdownFileMode ? "markdownWindow" : "window")
                        .toByteArray());
    const QByteArray toolbarState =
        markdownFileMode
            ? preferences().value("markdownToolbars").toByteArray()
            : preferences().value("toolbars").toByteArray();
    if (!toolbarState.isEmpty())
      QMainWindow::restoreState(toolbarState);
    else if (markdownFileMode)
      QMainWindow::restoreState(preferences().value("toolbars").toByteArray());
    split->restoreState(preferences().value("columns").toByteArray());
    const auto restoredSizes = split->sizes();
    if (restoredSizes.size() == 3 &&
        (qAbs(restoredSizes[0] - 225) <= 8 &&
             qAbs(restoredSizes[1] - 200) <= 8 ||
         restoredSizes[0] < 140 || restoredSizes[1] < 120)) {
      split->setSizes({180, 160,
                       qMax(290, restoredSizes[0] + restoredSizes[1] +
                                     restoredSizes[2] - 340)});
    }
    text->restoreOutlineWidth(markdownFileMode ? "markdownOutlineWidth"
                                                : "outlineWidth");
    text->syncToolbarChecks();
    text->refreshContext();
    layoutTimer.setSingleShot(true);
    connect(&layoutTimer, &QTimer::timeout, this, [this] { saveLayoutState(); });
    for (auto *bar : text->toolbars()) {
      connect(bar, &QToolBar::topLevelChanged, this, [this] {
        if (isVisible())
          layoutTimer.start(120);
      });
      connect(bar, &QToolBar::orientationChanged, this, [this] {
        if (isVisible())
          layoutTimer.start(120);
      });
      connect(bar, &QToolBar::visibilityChanged, this, [this] {
        if (isVisible())
          layoutTimer.start(120);
      });
    }
    qApp->installEventFilter(this);
    branch->moved = [this] {
      if (branch->current())
        select(branch->current());
      markDirtyItem(branch->current() ? branch->current()
                                      : branch->owner());
      changed();
    };
    timer.setSingleShot(false);
    timer.setInterval(
        qBound(1, preferences().value("autoSaveIntervalMinutes", 5).toInt(),
               1440) *
        60 * 1000);
    connect(&timer, &QTimer::timeout, this, [this] {
      if (autoSave && dirty)
        save();
    });
    if (autoSave)
      timer.start();
    connect(tree, &Tree::currentItemChanged, this, [this](Item *item) {
      branch->showOwner(item);
      select(item);
    });
    connect(tree, &Tree::itemClicked, this, [this](Item *item) {
      branch->clearSelection();
      select(item);
    });
    connect(branch, &QTreeWidget::currentItemChanged, this,
            [this](Item *item, Item *) {
              select(item ? item : tree->currentItem());
            });
    connect(tree, &Tree::itemChanged, this,
            [this](Item *item, int) {
              if (updatingDirtyMarkers)
                return;
              markDirtyItem(item);
              changed();
            });
    connect(branch, &QTreeWidget::itemChanged, this,
            [this](Item *item, int) {
              if (updatingDirtyMarkers)
                return;
              markDirtyItem(item);
              changed();
            });
    text->touched = [this] {
      if (markdownFileMode) {
        markdownFileDirty = true;
        timer.stop();
        updateMarkdownFileTitle();
      } else {
        markDirtyItem(active);
        changed();
      }
    };
    text->edited = [this](const QString &body, const QString &rich) {
      if (markdownFileMode) {
        markdownFileContent = body;
        markdownFileDirty = true;
        timer.stop();
        updateMarkdownFileTitle();
        return;
      }
      if (active) {
        active->setData(0, Body, body);
        active->setData(0, Rich, rich);
      }
      markDirtyItem(active);
      changed();
    };
    auto *root = addAction("词条", QKeySequence::New, this,
                           [this] { addFirst(nullptr); });
    root->setToolTip("新建词条");
    text->setupFileActions([this] { addFirst(nullptr); }, [this] { save(); });
    text->setupOpenMarkdown([this] { openMarkdownFromDialog(); });
    text->setupNewMarkdown([this] { newMarkdownFromDialog(); });
    auto *child =
        addAction("二级词条", QKeySequence("Ctrl+Alt+N"), this, [this] {
          if (tree->currentItem())
            addSecond(tree->currentItem());
        });
    child->setToolTip("新建二级词条");
    auto *leftChild = addAction("新建子词条", this, [this] {
      if (tree->currentItem())
        addFirst(tree->currentItem());
    });
    leftChild->setToolTip("新建一级子词条");
    auto *nested = addAction("新建子词条", this, [this] {
      if (Item *owner = branch->owner())
        addSecond(owner, branch->current());
    });
    root->setIcon(text->icon("M4 12h16M12 4v16"));
    child->setIcon(root->icon());
    leftChild->setIcon(text->icon("M5 3v11h8M16 10v9M11 14.5h10"));
    nested->setIcon(leftChild->icon());
    auto refresh = [this, child, leftChild, nested] {
      child->setEnabled(tree->currentItem() != nullptr);
      leftChild->setEnabled(tree->currentItem() != nullptr);
      nested->setEnabled(branch->current() != nullptr);
    };
    connect(tree, &Tree::currentItemChanged, this, refresh);
    connect(branch, &QTreeWidget::currentItemChanged, this, refresh);
    refresh();
    addAction("保存", QKeySequence::Save, this, [this] { save(); });
    for (QTreeView *view : QList<QTreeView *>{tree, branch}) {
      auto *bar = view == tree ? rootBar : childBar;
      auto *createAction = view == tree ? root : child;
      bar->addAction(createAction);
      auto *button =
          qobject_cast<QToolButton *>(bar->widgetForAction(createAction));
      button->setToolButtonStyle(view == tree ? Qt::ToolButtonTextBesideIcon
                                              : Qt::ToolButtonTextOnly);
      if (view == tree) {
        bar->addAction(leftChild);
        if (auto *childButton = qobject_cast<QToolButton *>(
                bar->widgetForAction(leftChild))) {
          childButton->setToolTip("新建一级子词条");
          childButton->setFixedSize(22, 22);
        }
      } else {
        bar->addAction(nested);
        if (auto *nestedButton =
                qobject_cast<QToolButton *>(bar->widgetForAction(nested)))
          nestedButton->setFixedSize(22, 22);
      }
      auto *rename =
          bar->addAction(text->icon("M4 16L16 4l4 4L8 20l-5 1zM13 7l4 4"),
                         "重命名", view, [view] {
                           view->setFocus();
                           view->edit(view->currentIndex());
                         });
      if (auto *renameButton =
              qobject_cast<QToolButton *>(bar->widgetForAction(rename)))
        renameButton->setFixedSize(22, 22);
      auto *del =
          view->addAction("删除词条", QKeySequence::Delete, this, [this, view] {
            Item *item =
                view == tree
                    ? tree->itemFromIndex(view->currentIndex())
                    : static_cast<Item *>(branch->itemFromIndex(
                          view->currentIndex()));
            remove(item);
          });
      del->setShortcutContext(Qt::WidgetShortcut);
      del->setIcon(
          text->icon("M3 6h18M9 6V3h6v3M6 6l1 15h10l1-15M10 10v7M14 10v7"));
      bar->addAction(del);
      if (auto *delButton =
              qobject_cast<QToolButton *>(bar->widgetForAction(del)))
        delButton->setFixedSize(22, 22);
      auto *optionsButton = new QToolButton;
      optionsButton->setAutoRaise(true);
      optionsButton->setText("选项");
      optionsButton->setIcon(text->icon("M4 6h16M4 12h16M4 18h16"));
      optionsButton->setToolButtonStyle(Qt::ToolButtonIconOnly);
      optionsButton->setFixedSize(22, 22);
      optionsButton->setToolTip("选项：全部展开 / 全部折叠");
      auto *optionsMenu = new QMenu(optionsButton);
      auto *expandAllAction = optionsMenu->addAction("全部展开");
      auto *collapseAllAction = optionsMenu->addAction("全部折叠");
      connect(expandAllAction, &QAction::triggered, this, [this, view] {
        if (view == tree)
          tree->expandAllExceptPrivate();
        else
          branch->expandAllExceptPrivate();
      });
      connect(collapseAllAction, &QAction::triggered, this, [this, view] {
        if (view == tree)
          tree->collapseAll();
        else
          branch->collapseAll();
      });
      connect(optionsButton, &QToolButton::clicked, this, [optionsButton, optionsMenu] {
        optionsMenu->exec(optionsButton->mapToGlobal(QPoint(0, optionsButton->height())));
      });
      bar->addWidget(optionsButton);
      auto updateButtons = [view, rename, del] {
        rename->setEnabled(view->currentIndex().isValid());
        del->setEnabled(view->currentIndex().isValid());
      };
      connect(view->selectionModel(), &QItemSelectionModel::currentChanged,
              this, updateButtons);
      connect(tree, &Tree::currentItemChanged, this, updateButtons);
      connect(branch, &QTreeWidget::currentItemChanged, this, updateButtons);
      updateButtons();
      view->setContextMenuPolicy(Qt::CustomContextMenu);
      connect(view, &QTreeView::customContextMenuRequested, this,
              [this, view, root, child, nested, rename, del](QPoint p) {
                auto idx = view->indexAt(p);
                QMenu menu;
                if (idx.isValid())
                  view->setCurrentIndex(idx);
                Item *clicked =
                    view == tree
                        ? tree->itemFromIndex(idx)
                        : static_cast<Item *>(branch->itemFromIndex(idx));
                if (view == tree) {
                  menu.addAction("新建词条", this,
                                 [this] { addFirst(nullptr); });
                  if (tree->currentItem()) {
                    menu.addAction("新建一级子词条", this, [this] {
                      if (tree->currentItem())
                        addFirst(tree->currentItem());
                    });
                    menu.addAction("新建二级词条", this, [this] {
                      if (tree->currentItem())
                        addSecond(tree->currentItem());
                    });
                  }
                } else {
                  if (tree->currentItem())
                    menu.addAction("新建二级词条", this, [this] {
                      if (tree->currentItem())
                        addSecond(tree->currentItem());
                    });
                }
                if (idx.isValid()) {
                  if (view == branch)
                    menu.addAction("新建子词条", this, [this] {
                      if (Item *owner = branch->owner())
                        addSecond(owner, branch->current());
                    });
                  if (view == tree && clicked) {
                    auto *privateAction = menu.addAction("私密文件夹");
                    privateAction->setCheckable(true);
                    privateAction->setChecked(
                        clicked->data(0, Private).toBool());
                    connect(privateAction, &QAction::triggered, this,
                            [this, clicked] { togglePrivateFolder(clicked); });
                  }
                  if (clicked) {
                    menu.addSeparator();
                    if (view == tree) {
                      menu.addAction("复制到……", this,
                                     [this, clicked] { copyFirstEntryTo(clicked); });
                      menu.addAction("移动到……", this,
                                     [this, clicked] { moveFirstEntryTo(clicked); });
                    } else {
                      menu.addAction("复制到……", this,
                                     [this, clicked] { copySecondEntryTo(clicked); });
                      menu.addAction("移动到……", this,
                                     [this, clicked] { moveSecondEntryTo(clicked); });
                    }
                  }
                  menu.addSeparator();
                  menu.addAction(rename);
                  menu.addAction(del);
                }
                menu.addSeparator();
                menu.addAction("全部展开", this, [this, view] {
                  if (view == tree)
                    tree->expandAllExceptPrivate();
                  else
                    branch->expandAllExceptPrivate();
                });
                menu.addAction("全部折叠", this, [this, view] {
                  if (view == tree)
                    tree->collapseAll();
                  else
                    branch->collapseAll();
                });
                menu.exec(view->viewport()->mapToGlobal(p));
              });
    }
  }
  struct EntryDestination {
    Item *owner = nullptr;
    Item *parent = nullptr;
  };
  static bool isDescendantOf(const Item *item, const Item *ancestor) {
    if (!item || !ancestor)
      return false;
    for (const Item *p = item; p; p = p->parent())
      if (p == ancestor)
        return true;
    return false;
  }
  static QString destinationTitle(const Item *item) {
    if (!item)
      return QStringLiteral("未命名");
    const QString title = item->text(0).trimmed();
    return title.isEmpty() ? QStringLiteral("未命名") : title;
  }
  Item *cloneEntryShallow(Item *source, Item *parent) {
    if (!source)
      return nullptr;
    auto *copy = create(parent, source->text(0),
                        source->data(0, Body).toString());
    const QString rich = source->data(0, Rich).toString();
    if (!rich.isEmpty())
      copy->setData(0, Rich, rich);
    if (!isSecondLevel(source) && source->data(0, Private).toBool())
      copy->setData(0, Private, true);
    return copy;
  }
  void copySecondLevelChildren(Item *source, Item *newOwner,
                               Item *newParent) {
    if (!source || !newOwner)
      return;
    for (int i = 0; i < source->childCount(); ++i) {
      Item *oldChild = source->child(i);
      Item *newChild = cloneEntryShallow(oldChild, nullptr);
      branch->appendEntry(newOwner, newChild, newParent);
      copySecondLevelChildren(oldChild, newOwner, newChild);
    }
  }
  Item *copySecondLevelEntry(Item *source, Item *newOwner,
                             Item *newParent) {
    if (!source || !newOwner)
      return nullptr;
    Item *copy = cloneEntryShallow(source, nullptr);
    branch->appendEntry(newOwner, copy, newParent);
    copySecondLevelChildren(source, newOwner, copy);
    return copy;
  }
  Item *copyFirstLevelSubtree(Item *source, Item *destinationParent) {
    if (!source)
      return nullptr;
    Item *copy = cloneEntryShallow(source, destinationParent);
    for (int i = 0; i < source->childCount(); ++i)
      copyFirstLevelSubtree(source->child(i), copy);
    for (Item *oldRoot : branch->entries(source)) {
      if (!oldRoot)
        continue;
      copySecondLevelEntry(oldRoot, copy, nullptr);
    }
    return copy;
  }
  bool chooseEntryDestination(bool firstLevel, Item *source, bool copy,
                              EntryDestination *result) {
    if (!source || !result)
      return false;
    QDialog dialog(this);
    dialog.setWindowTitle(copy ? QStringLiteral("复制到……")
                               : QStringLiteral("移动到……"));
    dialog.resize(440, 380);
    auto *layout = new QVBoxLayout(&dialog);
    layout->addWidget(new QLabel(
        QStringLiteral("将“%1”%2：")
            .arg(destinationTitle(source),
                 copy ? QStringLiteral("复制到") : QStringLiteral("移动到")),
        &dialog));
    auto *list = new QListWidget(&dialog);
    layout->addWidget(list, 1);
    QVector<EntryDestination> destinations;
    auto addRow = [&](const QString &text, Item *owner, Item *parent) {
      list->addItem(text);
      destinations.append(EntryDestination{owner, parent});
    };
    if (firstLevel) {
      addRow(QStringLiteral("根目录（最外层）"), nullptr, nullptr);
      std::function<void(Item *, int)> walk = [&](Item *parent, int depth) {
        for (int i = 0; i < parent->childCount(); ++i) {
          Item *item = parent->child(i);
          if (isDescendantOf(item, source))
            continue;
          addRow(QString(qMax(0, depth), QChar(0x3000)) +
                     destinationTitle(item),
                 nullptr, item);
          walk(item, depth + 1);
        }
      };
      walk(tree->invisibleRootItem(), 0);
    } else {
      std::function<void(Item *, int)> walkOwners = [&](Item *parent,
                                                        int depth) {
        for (int i = 0; i < parent->childCount(); ++i) {
          Item *owner = parent->child(i);
          addRow(QString(qMax(0, depth), QChar(0x3000)) +
                     destinationTitle(owner) + QStringLiteral("（顶层）"),
                 owner, nullptr);
          std::function<void(Item *, int)> walkEntries =
              [&](Item *entry, int entryDepth) {
                if (!entry || isDescendantOf(entry, source))
                  return;
                addRow(QStringLiteral("    ").repeated(entryDepth) +
                           destinationTitle(entry),
                       owner, entry);
                for (int j = 0; j < entry->childCount(); ++j)
                  walkEntries(entry->child(j), entryDepth + 1);
              };
          for (Item *rootEntry : branch->entries(owner)) {
            if (!rootEntry || isDescendantOf(rootEntry, source))
              continue;
            walkEntries(rootEntry, 1);
          }
          walkOwners(owner, depth + 1);
        }
      };
      walkOwners(tree->invisibleRootItem(), 0);
    }
    if (list->count() > 0)
      list->setCurrentRow(0);
    connect(list, &QListWidget::itemDoubleClicked, &dialog,
            [&](QListWidgetItem *) { dialog.accept(); });
    auto *buttons = new QDialogButtonBox(QDialogButtonBox::Ok |
                                         QDialogButtonBox::Cancel);
    buttons->button(QDialogButtonBox::Ok)->setEnabled(list->count() > 0);
    connect(buttons, &QDialogButtonBox::accepted, &dialog, &QDialog::accept);
    connect(buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
    layout->addWidget(buttons);
    if (dialog.exec() != QDialog::Accepted || list->currentRow() < 0 ||
        list->currentRow() >= destinations.size())
      return false;
    *result = destinations.at(list->currentRow());
    return true;
  }
  void selectBranchEntry(Item *owner, Item *entry) {
    if (!owner || !entry)
      return;
    if (tree->currentItem() != owner)
      tree->setCurrentItem(owner);
    if (branch->owner() != owner)
      branch->showOwner(owner);
    branch->expandAllExceptPrivate();
    for (Item *parent = entry->parent(); parent; parent = parent->parent())
      if (isSecondLevel(parent))
        branch->expandItem(parent);
    branch->selectItem(entry);
    if (active != entry)
      select(entry);
  }
  void copyFirstEntryTo(Item *source) {
    text->flushContent();
    if (!source || isSecondLevel(source))
      return;
    EntryDestination dest;
    if (!chooseEntryDestination(true, source, true, &dest))
      return;
    Item *destinationParent =
        dest.parent ? dest.parent : tree->invisibleRootItem();
    if (isDescendantOf(destinationParent, source))
      return;
    Item *copy = copyFirstLevelSubtree(source, destinationParent);
    if (!copy)
      return;
    if (destinationParent != tree->invisibleRootItem())
      tree->expandItem(destinationParent);
    tree->sortAbout();
    tree->setCurrentItem(copy);
    tree->scrollToItem(copy);
    markDirtyItem(copy);
    changed();
    updatePrivateFolders();
  }
  void moveFirstEntryTo(Item *source) {
    text->flushContent();
    if (!source || isSecondLevel(source))
      return;
    EntryDestination dest;
    if (!chooseEntryDestination(true, source, false, &dest))
      return;
    Item *destinationParent =
        dest.parent ? dest.parent : tree->invisibleRootItem();
    if (isDescendantOf(destinationParent, source))
      return;
    Item *oldParent =
        source->parent() ? source->parent() : tree->invisibleRootItem();
    if (oldParent == destinationParent)
      return;
    Item *moved = nullptr;
    if (oldParent == tree->invisibleRootItem()) {
      const int index = tree->indexOfTopLevelItem(source);
      if (index < 0)
        return;
      moved = tree->takeTopLevelItem(index);
    } else {
      const int index = oldParent->indexOfChild(source);
      if (index < 0)
        return;
      moved = oldParent->takeChild(index);
    }
    if (!moved)
      return;
    if (destinationParent == tree->invisibleRootItem())
      tree->addTopLevelItem(moved);
    else {
      destinationParent->addChild(moved);
      tree->expandItem(destinationParent);
    }
    tree->sortAbout();
    tree->setCurrentItem(moved);
    tree->scrollToItem(moved);
    markDirtyItem(moved);
    if (oldParent != tree->invisibleRootItem())
      markDirtyItem(oldParent);
    changed();
    updatePrivateFolders();
  }
  void copySecondEntryTo(Item *source) {
    text->flushContent();
    if (!source || !isSecondLevel(source))
      return;
    EntryDestination dest;
    if (!chooseEntryDestination(false, source, true, &dest))
      return;
    if (!dest.owner || !isTreeOwner(dest.owner))
      return;
    if (dest.parent && isDescendantOf(dest.parent, source))
      return;
    Item *copy = copySecondLevelEntry(source, dest.owner, dest.parent);
    if (!copy)
      return;
    selectBranchEntry(dest.owner, copy);
    markDirtyItem(copy);
    changed();
  }
  void moveSecondEntryTo(Item *source) {
    text->flushContent();
    if (!source || !isSecondLevel(source))
      return;
    Item *oldOwner = itemOwner(source);
    if (!oldOwner)
      return;
    EntryDestination dest;
    if (!chooseEntryDestination(false, source, false, &dest))
      return;
    if (!dest.owner || !isTreeOwner(dest.owner))
      return;
    if (dest.parent && isDescendantOf(dest.parent, source))
      return;
    if (dest.owner == oldOwner && dest.parent == source->parent())
      return;
    Item *moved = branch->takeEntry(oldOwner, source);
    if (!moved)
      return;
    std::function<void(Item *)> updateOwner = [&](Item *item) {
      setItemOwner(item, dest.owner);
      for (int i = 0; i < item->childCount(); ++i)
        updateOwner(item->child(i));
    };
    updateOwner(moved);
    branch->appendEntry(dest.owner, moved, dest.parent);
    selectBranchEntry(dest.owner, moved);
    markDirtyItem(moved);
    changed();
  }
  void restoreLastEntry() {
    const QString saved = preferences().value("lastEntryFile").toString();
    if (!saved.isEmpty()) {
      Item *treeMatch = nullptr;
      QList<Item *> stack;
      auto *root = tree->invisibleRootItem();
      for (int i = 0; i < root->childCount(); ++i)
        stack.append(root->child(i));
      QSet<Item *> seen;
      while (!stack.isEmpty()) {
        Item *item = stack.takeLast();
        if (!item || seen.contains(item))
          continue;
        seen.insert(item);
        if (item->data(0, EntryFile).toString() == saved) {
          treeMatch = item;
          break;
        }
        for (int i = 0; i < item->childCount(); ++i)
          stack.append(item->child(i));
      }
      if (treeMatch) {
        tree->setCurrentItem(treeMatch);
        tree->scrollToItem(treeMatch);
        return;
      }
      Item *branchMatch = nullptr;
      branch->forEachEntry([&](Item *entry) {
        if (!branchMatch && entry &&
            entry->data(0, EntryFile).toString() == saved)
          branchMatch = entry;
      });
      if (branchMatch) {
        Item *owner = itemOwner(branchMatch);
        if (owner) {
          tree->setCurrentItem(owner);
          branch->expandAllExceptPrivate();
          for (Item *parent = branchMatch->parent(); parent;
               parent = parent->parent()) {
            if (isSecondLevel(parent))
              branch->expandItem(parent);
          }
          branch->selectItem(branchMatch);
          if (active != branchMatch)
            select(branchMatch);
          return;
        }
      }
    }
    if (tree->topLevelItemCount()) {
      tree->setCurrentItem(tree->topLevelItem(0));
    } else {
      branch->showOwner(nullptr);
      select(nullptr);
    }
  }
  bool start() {
    if (markdownFileMode)
      return startMarkdownFile();
    lock.setStaleLockTime(30000);
    if (!lock.tryLock()) {
      if (lock.error() == QLockFile::PermissionError) {
        QMessageBox::critical(
            this, "无法打开",
            "数据目录不可写：\n" + QFileInfo(path).absolutePath());
        return false;
      }
      qint64 pid = 0;
      QString hostname, appname;
      const bool hasInfo = lock.getLockInfo(&pid, &hostname, &appname);
      bool stale = !hasInfo;
#ifdef Q_OS_LINUX
      if (hasInfo && pid > 0 && hostname == QSysInfo::machineHostName())
        stale = !QFile::exists(QStringLiteral("/proc/%1").arg(pid));
#endif
      if (stale) {
        lock.removeStaleLockFile();
        if (!lock.tryLock()) {
          QMessageBox::warning(this, "无法打开",
                               "无法取得日记写入锁，请检查数据目录权限。");
          return false;
        }
      } else {
        QMessageBox::warning(
            this, "无法打开",
            QString("日记已在另一个 Guidance 窗口打开（PID %1）。").arg(pid));
        return false;
      }
    }
    QFile file(path);
    if (file.exists()) {
      QJsonDocument doc;
      if (file.open(QIODevice::ReadOnly))
        doc = QJsonDocument::fromJson(file.readAll());
      QSignalBlocker block(tree);
      const auto obj = doc.object();
      const bool ok = doc.isObject() && obj["format"].toInt() == 4 &&
                      obj["items"].isArray() &&
                      loadItems(obj["items"].toArray(),
                                QFileInfo(path).absolutePath());
      if (!ok) {
        QMessageBox::critical(this, "读取失败", path);
        return false;
      }
      if (!createStartupSnapshot())
        QMessageBox::warning(this, "回滚副本",
                             "无法创建打开软件时的回滚副本。");
    } else {
      removeSnapshot();
      create(tree->invisibleRootItem(), "今天");
    }
    tree->sortAbout();
    tree->expandAllExceptPrivate();
    QList<Item *> privateItems;
    collectPrivateItems(tree->invisibleRootItem(), privateItems);
    for (Item *privateItem : privateItems)
      tree->collapseItem(privateItem);
    restoreLastEntry();
    text->setFocus();
    return true;
  }
};

int main(int argc, char **argv) {
  QApplication app(argc, argv);
  systemStyleName() = QApplication::style()->objectName();
  app.setApplicationName("Guidance");
  applyInterfaceStyle(preferences().value("style", "Fusion").toString());
  dataDirectory() = resolveDataDirectory();
  const QString dir = dataDirectory();
  if (!QDir().mkpath(dir)) {
    QMessageBox::critical(nullptr, "无法创建数据目录", dir);
    return 1;
  }
  QString markdownFile;
  const QStringList args = app.arguments();
  for (int i = 1; i < args.size(); ++i) {
    if (args.at(i).startsWith('-'))
      continue;
    const QFileInfo info(args.at(i));
    const QString suffix = info.suffix().toLower();
    if (info.isFile() &&
        (suffix == "md" || suffix == "markdown" || suffix == "mdown" ||
         suffix == "mkd")) {
      markdownFile = info.absoluteFilePath();
      break;
    }
  }
  Diary diary(dir, markdownFile);
  if (!diary.start())
    return 1;
  diary.show();
  Formula::prewarm();
  const int result = app.exec();
  Formula::shutdown();
  return result;
}
