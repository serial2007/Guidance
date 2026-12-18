#include "editor.h"
#include "tree.h"
#include "entryarchive.h"
#include "epub.h"
#include "mdstore.h"
#include "recent.h"
#include <QProcess>
#include <QStringDecoder>
#include <QStringEncoder>
#include <QSet>
#include <vector>

static QString resolveDataDirectory() {
  const QString key = preferences().value("dataLocation", "home").toString();
  return QDir::cleanPath(dataDirForLocationKey(key));
}

static QString documentArgument(const QStringList &args) {
  for (const auto &arg : args.sliced(1)) {
    if (arg.startsWith('-'))
      continue;
    const QFileInfo file(arg);
    if (file.isFile())
      return file.absoluteFilePath();
  }
  return {};
}

static QUrl documentLink(QString href, const QString &directory) {
  href = QDir::fromNativeSeparators(href.trimmed());
  if (href.startsWith('<') && href.endsWith('>'))
    href = href.mid(1, href.size() - 2);
#ifdef Q_OS_WIN
  if (href.size() >= 3 && href.at(1) == ':' && href.at(2) == '/')
    href.prepend("file:///");
#endif
  const QUrl url(href);
  if (!url.isRelative() && !url.isLocalFile())
    return url;
  if (url.isLocalFile() && QDir::isRelativePath(url.toLocalFile())) {
    auto local = QUrl::fromLocalFile(QDir(directory).absoluteFilePath(url.toLocalFile()));
    local.setFragment(url.fragment());
    return local.adjusted(QUrl::NormalizePathSegments);
  }
  return QUrl::fromLocalFile(QDir(directory).absolutePath() + '/').resolved(url);
}

static bool internalDocument(const QFileInfo &file) {
  static const QSet<QString> types{"md", "markdown", "mdown", "mkd", "mkdn", "mdwn",
                                   "txt", "text", "log"};
  return file.isFile() && (types.contains(file.suffix().toLower()) ||
                           file.fileName().compare("README", Qt::CaseInsensitive) == 0);
}

class Diary : public QMainWindow {
  QSplitter *split = new QSplitter;
  Tree *tree = new Tree;
  Branch *branch = new Branch(tree);
  Item *active = nullptr;
  Editor *text = new Editor;
  QString path;
  Entry *const recentPage = new Entry(nullptr, "关于 最近的文件……");
  RecentFiles recent{preferences(), path};
  RecentFiles notebooks{preferences(), {}};
  QHash<QString, QString> recentLocations;
  QList<QPointer<QAction>> libraryActions;
  QHash<QString, QByteArray> revisions;
  QSet<QString> snapshotFiles;
  QByteArray indexRevision, markdownRevision;
  std::unique_ptr<QLockFile> lock;
  QTimer timer, layoutTimer;
  bool dirty = false;
  bool autoSave = true;
  bool snapshotValid = false;
  bool updatingDirtyMarkers = false;
  QAction *autoSaveAction = nullptr;
  QAction *rollbackAction = nullptr;
  QWidget *columnButtons = nullptr;
  QList<QToolButton *> columnToggles;
  bool markdownFileMode = false;
  bool markdownUiConfigured = false;
  bool markdownFileDirty = false;
  QString markdownFilePath;
  std::unique_ptr<QTemporaryDir> markdownDraft;
  std::unique_ptr<QTemporaryDir> recentDraft;
  QString markdownFileContent, markdownFileRich;
  MdStore::FileStyle fileStyle;
  bool filePure = true;
  bool markdownBom = false;
  QStringConverter::Encoding fileEncoding = QStringConverter::Utf8;
  QToolButton *backToFile = nullptr;
  std::unique_ptr<EntryHistory> fileHistory;
  bool fileSource = false;
  QString fileEnding;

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
  static QString allocateEntryFile(const QString &base, QSet<QString> &used) {
    for (int n = 1;; ++n) {
      const QString stem =
          n == 1 ? base : base + "-" + QString::number(n);
      const QString rel = QStringLiteral("entries/") + stem + ".md";
      if (!used.contains(rel.toCaseFolded()))
        return rel;
    }
  }
  QString snapshotDir() const {
    return QFileInfo(path).absolutePath() + "/.rollback";
  }
  void removeSnapshot() {
    const QString dir = snapshotDir();
    const QFileInfo info(dir);
    if (info.isSymLink() || info.isJunction())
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
    QString error;
    snapshotFiles = QSet<QString>(revisions.keyBegin(), revisions.keyEnd());
    if (QFileInfo::exists(snap) ||
        !MdStore::snapshot(QFileInfo(path).absoluteDir(), QDir(snap), snapshotFiles, error)) {
      removeSnapshot();
      return false;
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
        dir.entryList({"*.json", "*.md", "*.html"}, QDir::Files | QDir::NoSymLinks);
    for (const QString &name : files) {
      QFile file(dir.filePath(name));
      if (!file.open(QIODevice::ReadOnly) ||
          file.size() > MdStore::MaxBytes)
        continue;
      if (!name.endsWith(".json")) {
        collectRichAssetRefs(QString::fromUtf8(file.readAll()), refs);
        continue;
      }
      const auto doc = QJsonDocument::fromJson(file.readAll());
      if (!doc.isObject())
        continue;
      const auto entry = doc.object();
      collectRichAssetRefs(entry["rich"].toString(), refs);
      collectAssetRefs(entry["body"].toString(), refs);
    }
  }

  struct PendingSave {
    MdStore::SaveBatch batch;
    QSet<QString> used;
    QHash<QString, QByteArray> revisions;
    QHash<Item *, QString> files;
  };
  QJsonObject saveEntryFile(Item *item, const QString &dir,
                            PendingSave &pending, bool &ok) {
    if (!ok)
      return {};
    const QString title = item->text(0);
    const QString storedFile = item->data(0, EntryFile).toString();
    const QString storedTitle = item->data(0, EntryTitle).toString();
    QString rel;
    if (MdStore::validPath(storedFile, false) && storedTitle == title)
      rel = storedFile;
    else
      rel = allocateEntryFile(entryBaseName(title), pending.used);
    pending.used.insert(rel.toCaseFolded());
    const QString absolute = QDir(dir).filePath(rel);
    auto revision = revisions.value(rel);
    QString error;
    if (!pending.batch.stageEntry(QDir(dir), rel, item->data(0, Body).toString(),
                             item->data(0, Rich).toString(), item->data(0, EntryBom).toBool(),
                             revision, error)) {
      QMessageBox::critical(this, "保存失败", absolute + "\n" + error);
      ok = false;
      return {};
    }
    pending.files.insert(item, rel);
    pending.revisions.insert(rel, revision);
    return QJsonObject{{"title", title}, {"file", rel},
                       {"eol", item->data(0, LineEnding).toString()}};
  }
  static bool readEntryFile(const QJsonObject &obj, const QString &dir,
                            QString *body, QString *rich, QString *relOut, QString *ending,
                            QByteArray &revision) {
    if (!obj["title"].isString() || !obj["file"].isString())
      return false;
    const QString rel = obj["file"].toString();
    const QFileInfo entries(dir + "/entries");
    if (!MdStore::validPath(rel, true) || entries.isSymLink() || entries.isJunction())
      return false;
    const QFileInfo fileInfo(QDir(dir).filePath(rel));
    if (fileInfo.isSymLink() || !fileInfo.isFile())
      return false;
    QFile file(fileInfo.absoluteFilePath());
    if (!file.open(QIODevice::ReadOnly) || file.size() > MdStore::MaxBytes)
      return false;
    const auto bytes = file.readAll();
    if (file.error() != QFile::NoError || bytes.size() != file.size())
      return false;
    revision = MdStore::hash(bytes);
    const auto doc = QJsonDocument::fromJson(bytes);
    if (!doc.isObject())
      return false;
    const auto entry = doc.object();
    if (!entry["body"].isString() ||
        (entry.contains("rich") && !entry["rich"].isString()))
      return false;
    *body = entry["body"].toString();
    *rich = entry["rich"].toString();
    *ending = entry["eol"].toString();
    *relOut = rel;
    return true;
  }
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
      title = "未命名";
    if (markdownFileDirty)
      title += "*";
    setWindowTitle(title + " - Guidance");
  }
  bool saveMarkdownFile(bool saveAs = false) {
    if (!markdownFileMode && !active)
      return false;
    if (!text->flushContent())
      return false;
    if (!saveAs && !markdownFileDirty && !markdownFilePath.isEmpty()) {
      // An explicit save after a mode switch may need to split existing
      // styled spans out of the text, or drop a previous HTML companion.
      const bool splitStyles = !text->isPureMarkdown() && fileStyle.html.isEmpty() &&
                               markdownFileContent.contains("<span ", Qt::CaseInsensitive);
      if (!splitStyles && !(text->isPureMarkdown() && !fileStyle.html.isEmpty()))
        return true;
    }
    const bool savingFile = markdownFileMode && active != recentPage;
    QString target = savingFile ? markdownFilePath : QString();
    if (saveAs || target.isEmpty()) {
      const QFileInfo original(target);
      QFileDialog dialog(this, saveAs ? "另存为" : "保存 Markdown 文件",
                         target.isEmpty() ? QDir::homePath() : original.absolutePath(),
                         "Markdown 文件 (*.md *.markdown);;纯文本 (*.txt);;所有文件 (*)");
      dialog.setAcceptMode(QFileDialog::AcceptSave);
      dialog.setDefaultSuffix("md");
      connect(&dialog, &QFileDialog::filterSelected, &dialog, [&dialog](const QString &filter) {
        dialog.setDefaultSuffix(filter.contains("*.txt") ? "txt" :
                                filter.contains("*.md") ? "md" : "");
      });
      dialog.selectFile(!target.isEmpty() ? original.fileName() : active == recentPage ? "最近的文件.md" :
                        active ? entryBaseName(active->text(0)) + ".md" : "未命名.md");
      if (!dialog.exec() || dialog.selectedFiles().isEmpty())
        return false;
      target = dialog.selectedFiles().first();
    }
    if (active == recentPage && !markdownFilePath.isEmpty() &&
        QFileInfo(target) == QFileInfo(markdownFilePath)) {
      QMessageBox::warning(this, "另存为", "请选择当前文件以外的位置。");
      return false;
    }
    MdStore::FileStyle style;
    const QString content = savingFile ? text->standaloneText(style.html) : text->currentMarkdown();
    Formula::flushAssets();
    const bool bom = savingFile ? markdownBom : active && active->data(0, EntryBom).toBool();
    const auto encoding = savingFile ? fileEncoding : QStringConverter::Utf8;
    auto flags = QStringConverter::Flags(QStringConverter::Flag::Stateless);
    if (bom && encoding != QStringConverter::Utf8)
      flags |= QStringConverter::Flag::WriteBom;
    QStringEncoder encoder(encoding, flags);
    QByteArray data = encoder.encode(content);
    // Qt's stateless UTF-8 encoder can ignore WriteBom. Reproduce the
    // original signature explicitly, including for an otherwise empty file.
    if (bom && encoding == QStringConverter::Utf8)
      data.prepend("\xef\xbb\xbf", 3);
    if (encoder.hasError() || data.size() > MdStore::MaxBytes) {
      QMessageBox::critical(this, "保存失败", encoder.hasError() ? "文本编码失败。" : "文件过大。");
      return false;
    }
    MdStore::SaveBatch batch;
    QString error;
    const bool newTarget = markdownFilePath.isEmpty() || QFileInfo(target) != QFileInfo(markdownFilePath);
    if (newTarget) {
      const QDir source(text->assetDirectory());
      const auto destination = QFileInfo(target).absoluteDir();
      QSet<QString> refs = text->formulaAssets();
      if (savingFile)
        collectRichAssetRefs(style.html, refs);
      for (const auto &match : MdStore::imageLinks(content)) {
        if (!match.hasCaptured(5) || match.hasCaptured(4))
          continue;
        const auto name = QUrl(match.captured(5)).path();
        if (name.startsWith("assets/") && name.lastIndexOf('/') == 6 &&
            !name.contains('\\') && !name.contains(':'))
          refs.insert(name);
      }
      for (const auto &name : refs) {
        QFile image(source.filePath(name));
        if (source == destination || !image.exists())
          continue;
        const QFileInfo assets(destination.filePath("assets"));
        if (assets.isSymLink() || assets.isJunction() ||
            !QFileInfo(image).isFile() || QFileInfo(image).isSymLink() || image.size() > MdStore::MaxBytes ||
            !image.open(QIODevice::ReadOnly) || !destination.mkpath("assets")) {
          QMessageBox::critical(this, "保存失败", "无法保存图片：" + name);
          return false;
        }
        const auto bytes = image.readAll();
        const auto path = destination.filePath(name);
        const auto expected = QFileInfo::exists(path) ? MdStore::hash(bytes) : QByteArray();
        if (image.error() != QFile::NoError || !batch.stage(path, bytes, error, &expected)) {
          QMessageBox::critical(this, "保存失败", error.isEmpty() ? image.errorString() : error);
          return false;
        }
      }
    }
    const auto revision = MdStore::hash(data);
    if (savingFile)
      style.revision = newTarget ? MdStore::readFileStyle(target, {}).revision : fileStyle.revision;
    if (!batch.stage(target, data, error, newTarget ? nullptr : &markdownRevision) ||
        (savingFile && !batch.stageFileStyle(target, revision, style, error)) ||
        !batch.commit(error)) {
      QMessageBox::critical(this, "保存失败", error);
      return false;
    }
    if (markdownFileMode || RecentFiles::allowed(active))
      recent.visitFile(target, path);
    if (!savingFile)
      return true;
    if (newTarget) {
      markdownFilePath = QFileInfo(target).canonicalFilePath();
      text->setAssetDirectory(QFileInfo(target).absolutePath(), true);
      markdownDraft.reset();
    }
    markdownRevision = revision;
    fileStyle = std::move(style);
    markdownFileContent = text->currentMarkdown();
    markdownFileRich = fileStyle.html;
    markdownFileDirty = false;
    updateMarkdownFileTitle();
    return true;
  }
  bool confirmLeaveCurrentForOpen() {
    if (markdownFileMode && active == recentPage && !returnToFile())
      return false;
    if (!text->flushContent())
      return false;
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
  void followLink(const QString &href) {
    if (href.startsWith("guidance:")) {
      recentLink(href);
      return;
    }
    const QUrl url = documentLink(href, text->assetDirectory());
    if (!url.isValid() || href.isEmpty())
      return;
    const auto fragment = url.fragment(QUrl::FullyDecoded);
    const QFileInfo file(url.toLocalFile());
    if (href.startsWith('#')) {
      text->jumpToFragment(fragment);
      return;
    }
    if (url.isLocalFile() && !file.exists()) {
      QMessageBox::warning(this, "打开失败", "文件不存在：\n" + file.absoluteFilePath());
      return;
    }
    if (url.isLocalFile() && internalDocument(file)) {
      const QDir root(QFileInfo(path).absoluteDir().canonicalPath());
      const auto target = file.canonicalFilePath();
      const auto rel = root.relativeFilePath(target);
      if (!QFileInfo(path).absoluteDir().exists() || target.isEmpty() ||
          rel.startsWith("../") || QDir::isAbsolutePath(rel)) {
        openWindow(QFileInfo(path).absolutePath(), file.absoluteFilePath(), fragment);
        return;
      }
      if (rel.startsWith("entries/") && (lock->isLocked() || QFileInfo::exists(path))) {
        if (!returnToLibrary())
          return;
        if (auto *entry = entryForFile(rel)) {
          if (isSecondLevel(entry))
            selectBranchEntry(itemOwner(entry), entry);
          else {
            tree->setCurrentItem(entry);
            select(entry);
          }
          text->jumpToFragment(fragment);
          return;
        }
      }
      if ((markdownFileMode && target == markdownFilePath) || openMarkdownPath(target))
        text->jumpToFragment(fragment);
      return;
    }
#ifdef Q_OS_LINUX
    // Use the desktop MIME default and preserve URL fragments such as #page=3.
    if (url.isLocalFile()) {
      const auto target = url.hasFragment() || url.hasQuery() ? url.toString(QUrl::FullyEncoded)
                                                             : url.toLocalFile();
      if (QProcess::startDetached("gio", {"open", target}))
        return;
    }
#endif
    if (!QDesktopServices::openUrl(url))
      QMessageBox::warning(this, "打开失败", "无法打开链接：\n" + url.toDisplayString());
  }
  bool switchToMarkdownFile(const QString &filePath) {
    std::unique_ptr<QTemporaryDir> draft;
    if (filePath.isEmpty()) {
      draft = std::make_unique<QTemporaryDir>();
      if (!draft->isValid()) {
        QMessageBox::critical(this, "新建失败", draft->errorString());
        return false;
      }
    }
    QFile file(filePath);
    if (!draft && !file.open(QIODevice::ReadOnly)) {
      QMessageBox::critical(this, "读取失败",
                            filePath + "\n" + file.errorString());
      return false;
    }
    if (!draft && file.size() > MdStore::MaxBytes) {
      QMessageBox::critical(this, "读取失败", "文件过大：\n" + filePath);
      return false;
    }
    const auto bytes = draft ? QByteArray() : file.readAll();
    const auto encoding = QStringConverter::encodingForData(bytes);
    QStringDecoder decoder(encoding.value_or(QStringConverter::Utf8), QStringDecoder::Flag::Stateless);
    const QString content = decoder.decode(bytes);
    if (decoder.hasError() || content.contains(QChar::Null) || file.error() != QFile::NoError) {
      QMessageBox::critical(this, "读取失败", "无法按纯文本读取：\n" + filePath);
      return false;
    }
    const auto revision = MdStore::hash(bytes);
    const auto style = draft ? MdStore::FileStyle() :
                       MdStore::readFileStyle(QFileInfo(filePath).canonicalFilePath(), revision);
    markdownBom = encoding.has_value();
    fileEncoding = encoding.value_or(QStringConverter::Utf8);
    markdownRevision = revision;
    const bool wasMarkdown = markdownFileMode;
    if (!wasMarkdown) {
      if (auto *entry = dynamic_cast<Entry *>(active))
        entry->history = text->takeHistory();
      active = nullptr;
      // A still-dirty library means the user chose "不保存". Release it
      // only after the new file has been successfully decoded.
      if (dirty) {
        clearAllData();
        dirty = false;
        removeSnapshot();
        lock->unlock();
      }
    }
    markdownFileMode = true;
    markdownDraft = std::move(draft);
    markdownFilePath = markdownDraft ? QString() : QFileInfo(filePath).canonicalFilePath();
    if (!markdownFilePath.isEmpty())
      recent.visitFile(markdownFilePath, path);
    markdownFileContent = content;
    fileStyle = style;
    markdownFileRich = style.html;
    markdownFileDirty = false;
    timer.stop();
    text->setEnabled(true);
    if (!markdownUiConfigured) {
      restoreSidebars(true);
      static const QSet<QString> entryActions{
          "新建词条", "词条", "二级词条", "新建二级词条", "新建子词条",
          "新建一级子词条", "删除词条", "重命名", "自动保存",
          "导出总词典压缩包…", "加载压缩包…", "导入 EPUB…", "递归删除…",
          "回滚到启动版本", "自动保存间隔…"};
      for (QAction *action : findChildren<QAction *>()) {
        if (entryActions.contains(action->text())) {
          libraryActions.append(action);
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
      text->setFileLayout(true);
      markdownUiConfigured = true;
    }
    text->setAssetDirectory(markdownDraft ? markdownDraft->path()
                                         : QFileInfo(markdownFilePath).absolutePath());
    recentDraft.reset();
    text->setLinkPage(false);
    text->loadFile(markdownFileContent, markdownFileRich);
    text->refreshContext();
    text->matchMenuBarStyle();
    updateMarkdownFileTitle();
    return true;
  }
  void openMarkdownFromDialog() {
    const QString startDir =
        !markdownFilePath.isEmpty() ? QFileInfo(markdownFilePath).absolutePath()
                         : QDir::homePath();
    const QString file = QFileDialog::getOpenFileName(
        this, "打开", startDir,
        "所有文件 (*);;Markdown 文件 (*.md *.markdown *.mdown *.mkd);;纯文本 (*.txt *.text *.log *.ini *.conf *.csv *.tsv)");
    openMarkdownPath(file);
  }
  bool openMarkdownPath(const QString &file) {
    if (file.isEmpty() || !confirmLeaveCurrentForOpen())
      return false;
    if (!markdownFileMode) {
      // Save normal-mode window/column layout before switching to file mode.
      saveLayoutState();
      preferences().setValue("window", saveGeometry());
      preferences().sync();
    }
    return switchToMarkdownFile(file);
  }
  void newMarkdownFromDialog() {
    if (!confirmLeaveCurrentForOpen())
      return;
    if (!markdownFileMode) {
      saveLayoutState();
      preferences().setValue("window", saveGeometry());
      preferences().sync();
    }
    switchToMarkdownFile({});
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
    if (!text->flushContent())
      return false;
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
    PendingSave pending;
    const QDir entries(dir + "/entries");
    for (const auto &file : entries.entryList(QDir::AllEntries | QDir::NoDotAndDotDot | QDir::System))
      pending.used.insert("entries/" + file.toCaseFolded());
    for (auto it = revisions.keyBegin(); it != revisions.keyEnd(); ++it)
      pending.used.insert(it->toCaseFolded());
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
    int total = firstOrder.size();
    branch->forEachEntry([&](Item *) { ++total; });
    if (total > MaxNodes) {
      QMessageBox::critical(this, "保存失败", "词条总数超过限制。");
      return false;
    }
    for (const SaveNode &node : firstOrder) {
      QJsonObject rec = saveEntryFile(node.item, dir, pending, ok);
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
        QJsonObject rec = saveEntryFile(entry.item, dir, pending, ok);
        if (!ok)
          return false;
        rec["kind"] = "second";
        rec["id"] = entry.id;
        rec["owner"] = node.id;
        rec["parent"] = entry.parentId;
        if (Tree::isPrivate(entry.item))
          rec["private"] = true;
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
    QString error;
    const auto index = MdStore::indexText(items);
    if (!pending.batch.stage(path, index, error, &indexRevision) ||
        !pending.batch.commit(error)) {
      QMessageBox::critical(this, "保存失败", error);
      return false;
    }
    indexRevision = MdStore::hash(index);
    QHash<QString, QString> renamed;
    for (auto it = pending.files.cbegin(); it != pending.files.cend(); ++it) {
      const auto before = RecentFiles::entryKey(it.key());
      it.key()->setData(0, EntryFile, it.value());
      it.key()->setData(0, EntryTitle, it.key()->text(0));
      const auto after = RecentFiles::entryKey(it.key());
      if (!before.isEmpty() && before != after)
        renamed.insert(before, after);
    }
    recent.reconcile(publicEntries(), renamed);
    for (auto it = revisions.cbegin(); it != revisions.cend(); ++it)
      if (!pending.revisions.contains(it.key()))
        MdStore::removeEntry(QDir(dir), it.key(), it.value());
    revisions = std::move(pending.revisions);
    dirty = false;
    clearDirtyMarks();
    return true;
  }
  enum class LibraryRead { Full, Legacy, Titles };
  bool loadItems(const QJsonArray &array, const QString &dir, LibraryRead mode = LibraryRead::Full,
                 const std::function<void()> &beforeAttach = {}) {
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    struct Record {
      QJsonObject obj;
      QString kind;
      QString id;
      QString parent;
      QString owner;
      std::unique_ptr<Item> item;
    };
    if (array.size() > MaxNodes)
      return false;
    std::vector<Record> records;
    QHash<QString, QByteArray> loadedRevisions;
    QHash<QString, Item *> firstItems, secondItems;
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
      if (mode == LibraryRead::Titles && rec.kind == "second")
        continue;
      if ((rec.kind == "first" && !rec.owner.isEmpty()) ||
          (rec.kind == "second" && rec.owner.isEmpty()))
        return false;
      if (firstItems.contains(rec.id) || secondItems.contains(rec.id))
        return false;
      QString body, rich, rel = rec.obj["file"].toString(), ending = rec.obj["eol"].toString();
      bool bom = false;
      QByteArray revision;
      if (mode == LibraryRead::Legacy &&
          !readEntryFile(rec.obj, dir, &body, &rich, &rel, &ending, revision))
        return false;
      if (mode == LibraryRead::Full && !MdStore::readEntry(QDir(dir), rel, body, rich, bom, revision))
        return false;
      rec.item.reset(create(nullptr, rec.obj["title"].toString(), body));
      rec.item->setData(0, Rich, rich);
      loadedRevisions.insert(rel, revision);
      rec.item->setData(0, EntryBom, bom);
      rec.item->setData(0, LineEnding, ending);
      rec.item->setData(0, EntryFile, rel);
      rec.item->setData(0, EntryTitle, rec.obj["title"].toString());
      if (rec.obj["private"].toBool())
        rec.item->setData(0, Private, true);
      if (rec.kind == "first") {
        firstItems.insert(rec.id, rec.item.get());
      } else {
        secondItems.insert(rec.id, rec.item.get());
      }
      records.push_back(std::move(rec));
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
      int depth = 1;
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
    if (beforeAttach)
      beforeAttach();
    revisions = std::move(loadedRevisions);
    // Attach first-level nodes to the tree iteratively.
    for (auto &rec : records) {
      if (rec.kind != "first")
        continue;
      if (rec.parent.isEmpty())
        tree->addTopLevelItem(rec.item.release());
      else
        firstItems.value(rec.parent)->addChild(rec.item.release());
    }
    // Attach second-level entries to their owners.
    for (auto &rec : records) {
      if (rec.kind != "second")
        continue;
      Item *owner = firstItems.value(rec.owner);
      Item *parentEntry = rec.parent.isEmpty()
                              ? nullptr
                              : secondItems.value(rec.parent);
      branch->appendEntry(owner, rec.item.release(), parentEntry);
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
    if (!item)
      return;
    const bool enable = !item->data(0, Private).toBool();
    {
      QSignalBlocker block(item->treeWidget());
      item->setData(0, Private, enable);
    }
    if (enable)
      item->setExpanded(false);
    markDirtyItem(item);
    changed();
    if (enable)
      recent.reconcile(publicEntries());
    updatePrivateFolders();
  }
  void updatePrivateFolders() {
    QList<Item *> privateItems;
    collectPrivateItems(tree->invisibleRootItem(), privateItems);
    collectPrivateItems(branch->invisibleRootItem(), privateItems);
    for (Item *privateItem : privateItems) {
      Item *start = active ? active->parent() : nullptr;
      if (isSecondLevel(active) && !isSecondLevel(privateItem))
        start = itemOwner(active);
      if (privateItem->isExpanded() && !isDescendantOf(start, privateItem))
        privateItem->setExpanded(false);
    }
  }
  QHash<QString, Item *> publicEntries() const {
    QHash<QString, Item *> result;
    auto add = [&](Item *item) {
      if (RecentFiles::allowed(item)) {
        const auto key = RecentFiles::entryKey(item);
        if (!key.isEmpty())
          result.insert(key, item);
      }
    };
    for (QTreeWidgetItemIterator it(tree); *it; ++it)
      add(*it);
    branch->forEachEntry(add);
    return result;
  }
  bool returnToLibrary() {
    if (!markdownFileMode)
      return true;
    if (!confirmLeaveCurrentForOpen())
      return false;
    if (!lock->isLocked()) {
      markdownFileMode = false;
      const bool ok = loadLibrary();
      markdownFileMode = true;
      if (!ok) {
        // Migration can fail after attaching the old entries. Keep the file
        // editor intact and start the next attempt with an empty tree.
        clearLibraryItems();
        dirty = false;
        if (lock->isLocked())
          lock->unlock();
        return false;
      }
    }
    restoreLibraryUi();
    return true;
  }
  void restoreLibraryUi() {
    markdownFileMode = markdownUiConfigured = markdownFileDirty = false;
    markdownFilePath.clear();
    markdownDraft.reset();
    text->setAssetDirectory(QFileInfo(path).absolutePath());
    text->setPureMarkdownMode(preferences().value("pureMarkdown", false).toBool());
    text->setFileLayout(false);
    restoreSidebars(false);
    QMainWindow::restoreState(preferences().value("toolbars").toByteArray());
    text->syncToolbarChecks();
    text->refreshContext();
    for (const auto &action : std::as_const(libraryActions))
      if (action) {
        action->setVisible(true);
        action->setEnabled(true);
      }
    libraryActions.clear();
    rollbackAction->setEnabled(snapshotValid);
    if (autoSave)
      timer.start();
  }
  bool returnToFile() {
    if (!markdownFileMode || active != recentPage || !text->flushContent())
      return false;
    preferences().setValue("columns", split->saveState());
    restoreSidebars(true);
    if (!lock->isLocked())
      clearLibraryItems();
    text->showSource(fileSource);
    active = nullptr;
    text->setLinkPage(false);
    text->setAssetDirectory(markdownDraft ? markdownDraft->path()
                                         : QFileInfo(markdownFilePath).absolutePath());
    text->setPureMarkdownMode(filePure);
    text->load(markdownFileContent, markdownFileRich, fileEnding, std::move(fileHistory));
    recentDraft.reset();
    updateMarkdownFileTitle();
    text->setFocus();
    return true;
  }
  void showRecent() {
    if (!text->flushContent())
      return;
    preferences().sync();
    recent.refresh();
    if (!recentDraft) {
      auto draft = std::make_unique<QTemporaryDir>();
      if (!draft->isValid()) {
        QMessageBox::critical(this, "打开失败", draft->errorString());
        return;
      }
      recentDraft = std::move(draft);
    }
    const auto entries = publicEntries();
    QJsonArray index;
    if (lock->isLocked())
      recent.reconcile(entries);
    else if (QFileInfo::exists(path))
      MdStore::readIndex(path, index);
    notebooks.refresh();
    auto body = recent.markdown(entries, index, &recentLocations, &notebooks);
    if (body.isEmpty())
      body = "暂无最近的文件";
    // Like any other entry, this page uses the regular document and undo
    // history. It has no parent in either tree, so it never enters the index.
    recentPage->history.reset();
    recentPage->setData(0, Body, body);
    recentPage->setData(0, Rich, QString());
    if (active == recentPage) {
      text->load(body, {});
      text->showSource(false);
      return;
    }
    if (markdownFileMode) {
      fileSource = text->inSource();
      filePure = text->isPureMarkdown();
      fileEnding = text->lineEndingName();
      fileHistory = text->takeHistory();
      // Preview the public index without reading entry bodies or taking the library lock.
      if (!lock->isLocked()) {
        loadItems(index, {}, LibraryRead::Titles);
        tree->sortAbout();
        tree->expandAllExceptPrivate();
      }
      tree->setCurrentItem(nullptr);
      branch->showOwner(nullptr);
      for (QTreeWidgetItemIterator it(tree); *it; ++it)
        if (Tree::isPrivate(*it))
          (*it)->setHidden(true);
      restoreSidebars(false);
    } else {
      tree->setCurrentItem(nullptr);
    }
    text->setAssetDirectory(recentDraft->path());
    select(recentPage);
    text->showSource(false);
  }
  void recentLink(const QString &href) {
    if (active != recentPage || !text->flushContent())
      return;
    preferences().sync();
    const auto book = notebooks.activate(href);
    if (book.startsWith("notebook:")) {
      openNotebook(book.mid(9), true);
      return;
    }
    const auto key = recent.activate(href);
    if (key.startsWith("file:")) {
      if (markdownFileMode && key.mid(5) == markdownFilePath)
        returnToFile();
      else if (!QFileInfo(key.mid(5)).isFile())
        QMessageBox::warning(this, "读取失败", "文件不存在：\n" + key.mid(5));
      else
        openMarkdownPath(key.mid(5));
    } else if (!key.isEmpty()) {
      openRecentEntry(key);
    } else {
      showRecent();
    }
  }
  void openRecentEntry(const QString &key) {
    if (!returnToLibrary())
      return;
    auto *item = publicEntries().value(key);
    if (!item) {
      showRecent();
      return;
    }
    if (isSecondLevel(item))
      selectBranchEntry(itemOwner(item), item);
    else {
      tree->setCurrentItem(item);
      if (active != item)
        select(item);
      tree->scrollToItem(item);
    }
  }
  void select(Item *item) {
    const bool changedItem = active != item;
    if (changedItem) {
      if (!text->flushContent()) {
        QSignalBlocker blockTree(tree), blockBranch(branch);
        const bool child = active && isSecondLevel(active);
        auto *owner = child ? itemOwner(active) : active == recentPage ? nullptr : active;
        tree->setCurrentItem(owner);
        if (branch->owner() != owner)
          branch->showOwner(owner);
        branch->setCurrentItem(child ? active : nullptr);
        return;
      }
      if (auto *entry = dynamic_cast<Entry *>(active))
        entry->history = text->takeHistory();
      if (active == recentPage) {
        text->setAssetDirectory(QFileInfo(path).absolutePath());
        recentDraft.reset();
      }
    }
    active = item;
    if (changedItem) {
      const bool temporary = item == recentPage;
      tree->highlightPinned(temporary);
      setWindowTitle(temporary ? "最近的文件 - Guidance" : "Guidance");
      if (!temporary && RecentFiles::allowed(item))
        recent.visit(RecentFiles::entryKey(item, true));
      text->setLinkPage(temporary);
      text->setEnabled(item != nullptr);
      auto *entry = dynamic_cast<Entry *>(item);
      text->load(item ? item->data(0, Body).toString() : QString(),
                 item ? item->data(0, Rich).toString() : QString(),
                 item ? item->data(0, LineEnding).toString() : QString(),
                 entry ? std::move(entry->history) : nullptr);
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
    if (!text->flushContent())
      return;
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
    if (!text->flushContent())
      return;
    if (!isTreeOwner(owner))
      return;
    if (parentEntry &&
        (itemOwner(parentEntry) != owner || ancestorDepth(parentEntry) >= MaxTreeDepth))
      return;
    auto *item = create(nullptr, "");
    branch->appendEntry(owner, item, parentEntry);
    branch->selectItem(item);
    branch->setFocus();
    branch->editItem(item);
    markDirtyItem(item);
    changed();
  }
  void remove(Item *item, bool recursive = false) {
    if (!item || markdownFileMode || item == recentPage)
      return;
    const bool second = isSecondLevel(item);
    // A first-level node owns a separate second tree, even when not shown.
    QList<Item *> owners, pending{item};
    int entries = 0;
    while (!pending.isEmpty()) {
      auto *node = pending.takeLast();
      if (isSecondLevel(node)) {
        ++entries;
      } else {
        owners.append(node);
        pending.append(branch->entries(node));
        if (!recursive)
          continue;
      }
      for (int i = 0; i < node->childCount(); ++i)
        pending.append(node->child(i));
    }
    const bool confirmTwice = recursive || owners.size() + entries > 1;
    QString prompt = second ? "删除当前二级词条？" : "删除当前词条？子词条将移到上一级。";
    if (confirmTwice) {
      prompt = QString("将删除「%1」及其下属词条，共 %2 个一级词条、%3 个二级词条。")
                   .arg(item->text(0).toHtmlEscaped()).arg(owners.size()).arg(entries);
      if (!recursive && !second)
        prompt += "\n一级子词条将移到上一级。";
    }
    if (QMessageBox::question(this, recursive ? "递归删除" : "删除词条", prompt,
                              QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
      return;
    if (confirmTwice &&
        QMessageBox::warning(this, "再次确认删除",
                             QString("确定删除以上 %1 个词条及其正文？此操作无法用撤销恢复。")
                                 .arg(owners.size() + entries),
                             QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
      return;
    if (!text->flushContent())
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
      Item *next = item->parent() ? item->parent() : list.value(index + 1);
      if (!next && index > 0)
        next = list.value(index - 1);
      if (isDescendantOf(active, item))
        select(next ? next : tree->currentItem());
      {
        QSignalBlocker block(branch);
        branch->removeEntry(owner, item);
      }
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
    const bool selectedInTree = owners.contains(tree->currentItem());
    const bool top = !item->parent();
    auto *parent = top ? tree->invisibleRootItem() : item->parent();
    const int index = parent->indexOfChild(item);
    if (selectedInTree)
      tree->setCurrentItem(nullptr);
    if (owners.contains(active) || owners.contains(itemOwner(active)))
      select(nullptr);
    for (auto *owner : owners)
      branch->removeOwner(owner);
    auto children = recursive ? QList<Item *>() : item->takeChildren();
    delete item;
    parent->insertChildren(index, children);
    for (Item *child : children)
      markDirtyItem(child);
    if (!top && parent != tree->invisibleRootItem())
      markDirtyItem(parent);
    auto *next = parent->child(qMin(index, parent->childCount() - 1));
    if (recursive) {
      tree->setCurrentItem(next ? next : top ? nullptr : parent);
    } else if (top) {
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
  void layoutDefaultToolbars(bool reset = false) {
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
      bar->setVisible(!context.contains(bar) &&
                      (reset || preferences().value("bar/" + bar->windowTitle(), true).toBool()));
  }
  bool fileSidebars() const { return markdownFileMode && active != recentPage; }
  void showColumn(int i, bool visible) {
    split->widget(i)->setVisible(visible);
    const auto label = QString(visible ? "隐藏" : "显示") +
                       (i == 0 ? "一级词条窗口" : "二级词条窗口");
    columnToggles[i]->setToolTip(label);
    columnToggles[i]->setAccessibleName(label);
  }
  void restoreSidebars(bool file) {
    text->restoreOutline(file);
    tree->setEditTriggers(markdownFileMode ? QAbstractItemView::NoEditTriggers :
                          QAbstractItemView::DoubleClicked | QAbstractItemView::EditKeyPressed);
    if (!markdownFileMode)
      for (QTreeWidgetItemIterator it(tree); *it; ++it)
        if (Tree::isPrivate(*it))
          (*it)->setHidden(false);
    columnButtons->setVisible(!file);
    backToFile->setVisible(!file && markdownFileMode);
    if (!file && !split->restoreState(preferences().value("columns").toByteArray()))
      split->setSizes({180, 160, 810});
    split->setHandleWidth(file ? 0 : style()->pixelMetric(QStyle::PM_SplitterWidth));
    for (int i = 0; i < columnToggles.size(); ++i) {
      auto *button = columnToggles[i];
      QSignalBlocker block(button);
      button->setChecked(!file && preferences().value(button->objectName(), true).toBool());
      showColumn(i, button->isChecked());
    }
  }
  void saveLayoutState() {
    if (markdownFileMode)
      return;
    preferences().setValue("toolbars", QMainWindow::saveState());
    preferences().setValue("columns", split->saveState());
    preferences().sync();
  }
  void resetDefaultLayout() {
    auto bars = text->toolbars();
    for (auto *bar : bars) {
      removeToolBar(bar);
      bar->hide();
    }
    layoutDefaultToolbars(true);
    if (!fileSidebars())
      for (auto *button : columnToggles)
        button->setChecked(true);
    const int totalWidth = qMax(640, split->width());
    split->setSizes({180, 160, qMax(300, totalWidth - 340)});
    text->resetLayoutState();
    text->syncToolbarChecks();
    text->refreshContext();
    text->matchMenuBarStyle();
    saveLayoutState();
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (event->type() == QEvent::MouseButtonRelease) {
      if (auto *widget = qobject_cast<QWidget *>(watched); widget && isAncestorOf(widget)) {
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
  void rememberNotebook() {
    auto &prefs = preferences();
    prefs.sync();
    const auto dir = QFileInfo(path).absolutePath();
    notebooks.visit("notebook:" + dir);
    prefs.setValue("customDataLocation", dir);
    prefs.setValue("dataLocation", "custom");
    prefs.sync();
  }
  bool openNotebook(const QString &directory, bool inPlace = false) {
    const auto dir = QDir(directory).canonicalPath();
    if (dir.isEmpty() || !QFileInfo(dir).isDir()) {
      QMessageBox::warning(this, "打开失败", "目录不存在：\n" + directory);
      return false;
    }
    for (auto *widget : QApplication::topLevelWidgets()) {
      auto *diary = dynamic_cast<Diary *>(widget);
      if (!diary || !diary->lock->isLocked() || QFileInfo(diary->path).absoluteDir() != QDir(dir))
        continue;
      const bool restore = diary->markdownFileMode || diary->active == diary->recentPage;
      if (!diary->returnToLibrary())
        return false;
      diary->rememberNotebook();
      if (restore)
        diary->restoreLastEntry(false);
      if (diary->isMinimized())
        diary->showNormal();
      else
        diary->show();
      diary->raise();
      diary->activateWindow();
      return true;
    }
    if (!inPlace)
      return openWindow(dir, {});
    auto nextLock = std::make_unique<QLockFile>(dir + "/diary.lock");
    if (!nextLock->tryLock()) {
      QMessageBox::warning(this, "无法打开", "无法取得日记写入锁：\n" + dir);
      return false;
    }
    const auto nextPath = dir + "/diary.json";
    QJsonArray items;
    QByteArray revision;
    bool legacy = false;
    const bool existing = QFileInfo::exists(nextPath);
    if (existing && !MdStore::readIndex(nextPath, items, &legacy, &revision)) {
      QMessageBox::critical(this, "读取失败", nextPath);
      return false;
    }
    if (!confirmLeaveCurrentForOpen())
      return false;
    // Retain the current tree and lock until every target entry is validated.
    const auto replace = [&] {
      timer.stop();
      Formula::flushAssets();
      if (lock->isLocked()) {
        if (!markdownFileMode && active != recentPage && !dirty)
          rememberLastEntry(active);
        removeSnapshot();
      }
      clearAllData();
      dirty = false;
      recentDraft.reset();
      lock = std::move(nextLock);
      path = nextPath;
      recent.resetIndex(path);
      indexRevision = revision;
      if (markdownFileMode)
        restoreLibraryUi();
      text->setAssetDirectory(dir);
    };
    if (!loadItems(items, dir, legacy ? LibraryRead::Legacy : LibraryRead::Full, replace)) {
      QMessageBox::critical(this, "读取失败", nextPath);
      return false;
    }
    if (legacy && !migrateJson(QDir(dir), items)) {
      QMessageBox::critical(this, "迁移失败", path);
      clearAllData();
      dirty = false;
      lock->unlock();
      switchToMarkdownFile({});
      showRecent();
      return false;
    }
    finishLibraryLoad(existing);
    restoreLastEntry(false);
    if (autoSave)
      timer.start();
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
    if (!assets.exists() || QFileInfo(assetsPath).isSymLink() ||
        QFileInfo(assetsPath).isJunction())
      return;
    QSet<QString> referenced;
    for (int i = 0; i < tree->topLevelItemCount(); ++i)
      collectItemAssetRefs(tree->topLevelItem(i), referenced);
    const QString dir = QFileInfo(path).absolutePath();
    collectEntryDirAssetRefs(dir + "/entries", referenced);
    collectEntryDirAssetRefs(dir + "/entries/.rich", referenced);
    for (const auto &backup : QDir(dir).entryList({".legacy-json*"},
             QDir::Dirs | QDir::Hidden | QDir::NoSymLinks))
      collectEntryDirAssetRefs(dir + "/" + backup + "/entries", referenced);
    if (snapshotValid)
      collectEntryDirAssetRefs(snapshotDir() + "/entries", referenced);
    const QStringList files =
        assets.entryList(QDir::Files | QDir::NoSymLinks);
    static const QRegularExpression managed(
        R"(^(?:[0-9a-f]{64}(?:-[0-9]+)?\.png|formula-(?:m-|svg-)?[0-9a-f]+(?:-[0-9]+)?\.(?:png|svg))$)");
    for (const QString &file : files)
      if (managed.match(file).hasMatch() && !referenced.contains("assets/" + file))
        QFile::remove(assets.filePath(file));
  }
  void clearLibraryItems() {
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    branch->clearAll();
    tree->clear();
    revisions.clear();
    indexRevision.clear();
  }
  void clearAllData() {
    active = nullptr;
    text->setLinkPage(false);
    text->setEnabled(false);
    clearLibraryItems();
    text->load(QString(), QString());
  }
  bool reloadFromDisk() {
    QJsonArray items;
    QByteArray revision;
    if (!MdStore::readIndex(path, items, nullptr, &revision))
      return false;
    clearAllData();
    if (!loadItems(items, QFileInfo(path).absolutePath()))
      return false;
    indexRevision = revision;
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
    auto expected = revisions;
    expected.insert("diary.json", indexRevision);
    if (!MdStore::snapshot(QDir(snap), QDir(dir), snapshotFiles, error, &expected)) {
      if (autoSave)
        timer.start();
      QMessageBox::critical(this, "回滚失败", path + "\n" + error);
      return false;
    }
    for (auto it = revisions.cbegin(); it != revisions.cend(); ++it)
      if (!snapshotFiles.contains(it.key()))
        MdStore::removeEntry(QDir(dir), it.key(), it.value());
    if (!reloadFromDisk()) {
      QMessageBox::critical(this, "回滚失败", "无法读取启动时的版本。");
      return false;
    }
    if (autoSave)
      timer.start();
    return true;
  }
  void closeEvent(QCloseEvent *event) override {
    if (!text->flushContent()) {
      event->ignore();
      return;
    }
    if (markdownFileMode) {
      const bool wasRecent = active == recentPage;
      if (wasRecent && markdownFileDirty && !returnToFile()) {
        event->ignore();
        return;
      }
      Formula::flushAssets();
      preferences().setValue("markdownWindow", saveGeometry());
      if (active == recentPage)
        preferences().setValue("columns", split->saveState());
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
      if (wasRecent && lock->isLocked())
        preferences().setValue(lastEntryKey(), ":recent");
      if (lock->isLocked())
        removeSnapshot();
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
    rememberLastEntry(active);
    preferences().sync();
    removeSnapshot();
    Formula::flushAssets();
    // Images whose reference count has dropped to zero are kept for the
    // session so Ctrl+Z still works; finally release them on close.
    cleanupUnusedAssets();
  }

public:
  explicit Diary(const QString &dir, const QString &markdownFile = {})
      : path(dir + "/diary.json"), lock(std::make_unique<QLockFile>(dir + "/diary.lock")) {
    if (!markdownFile.isEmpty()) {
      markdownFileMode = true;
      markdownFilePath = QFileInfo(markdownFile).absoluteFilePath();
    } else if (QFileInfo(path).size() > 0) {
      // Build ICU's rules while loading the library and its rollback copy.
      // The local static synchronizes first use; only the UI sorts entries.
      QThreadPool::globalInstance()->start([] { pinyinConverter(); });
    }
    timer.setParent(this);
    layoutTimer.setParent(this);
    autoSave = preferences().value("autoSave", true).toBool();
    setWindowTitle("Guidance");
    resize(1150, 680);
    setMenuBar(text->takeMenuBar());
    text->setupResetLayout([this] { resetDefaultLayout(); });
    text->setAssetDirectory(dir);
    text->setupDataLocation([this](const QString &dir) { return openNotebook(dir); });
    QMenu *fileMenu = nullptr;
    for (QAction *action : menuBar()->actions()) {
      if (action->menu() && action->text().contains("文件")) {
        fileMenu = action->menu();
        break;
      }
    }
    auto *recentAction = new QAction("最近的文件", this);
    connect(recentAction, &QAction::triggered, this, &Diary::showRecent);
    if (fileMenu) {
      fileMenu->insertAction(fileMenu->actions().value(0), recentAction);
      auto *saveAs = new QAction(text->icon("M4 3h13l3 3v7M4 3v18h7M8 3v6h8V3M13 21l1-4 6-6 3 3-6 6z"),
                                 "另存为…", this);
      saveAs->setShortcut(QKeySequence::SaveAs);
      connect(saveAs, &QAction::triggered, this, [this] { saveMarkdownFile(true); });
      for (auto *action : fileMenu->actions())
        if (action->text() == "导出为") {
          fileMenu->insertAction(action, saveAs);
          action->menu()->addAction("EPUB…", this, [this] { exportEpubDialog(); });
          break;
        }
      fileMenu->addSeparator();
      fileMenu->addAction("导出总词典压缩包…", this, [this] { exportArchiveDialog(nullptr); });
      fileMenu->addAction("加载压缩包…", this, [this] { importArchiveDialog(nullptr); });
      fileMenu->addAction("导入 HTML…", this, [this] {
        const auto file = QFileDialog::getOpenFileName(this, "导入 HTML", {},
                                                       "网页 (*.html *.htm *.HTML *.HTM *.xhtml)");
        if (!file.isEmpty())
          importWebPage(QUrl::fromLocalFile(file));
      });
      fileMenu->addAction("从 URL 复制…", this, [this] {
        const auto address = QInputDialog::getText(this, "从 URL 复制", "网页地址").trimmed();
        if (address.isEmpty())
          return;
        auto url = QUrl::fromUserInput(address);
        if (!url.isValid() || (url.scheme() != "https" && url.scheme() != "http")) {
          QMessageBox::warning(this, "导入失败", "请输入 HTTP 或 HTTPS 网页地址。");
          return;
        }
        importWebPage(url);
      });
      fileMenu->addAction("导入 EPUB…", this, [this] {
        const auto file = QFileDialog::getOpenFileName(this, "导入 EPUB", {}, "EPUB 电子书 (*.epub *.EPUB)");
        if (file.isEmpty())
          return;
        QString error;
        if (!importEpub(file, error))
          QMessageBox::warning(this, "导入失败", error);
      });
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
    tree->pin(recentPage);
    connect(tree->header(), &QHeaderView::sectionClicked, recentAction, &QAction::trigger);
    auto *rootBar = column(left);
    auto *childBar = column(branch);
    split->addWidget(text);
    columnButtons = new QWidget(menuBar());
    auto *buttons = new QHBoxLayout(columnButtons);
    buttons->setContentsMargins(0, 0, 4, 0);
    buttons->setSpacing(2);
    menuBar()->setCornerWidget(columnButtons, Qt::TopRightCorner);
    backToFile = new QToolButton(columnButtons);
    backToFile->setText("返回到当前文件");
    backToFile->setAutoRaise(true);
    backToFile->hide();
    buttons->addWidget(backToFile);
    connect(backToFile, &QToolButton::clicked, this, &Diary::returnToFile);
    for (int i = 0; i < 2; ++i) {
      auto *button = new QToolButton(columnButtons);
      columnToggles << button;
      buttons->addWidget(button);
      button->setAutoRaise(true);
      button->setCheckable(true);
      button->setIconSize({16, 16});
      button->setIcon(text->icon(i == 0
          ? "M3 4h18v16H3zM9 4v16M6 8v8"
          : "M3 4h18v16H3zM8 4v16M14 4v16M11 8v8"));
      const QString key = i == 0 ? "firstColumnVisible" : "secondColumnVisible";
      button->setObjectName(key);
      connect(button, &QToolButton::toggled, this, [this, i, key](bool visible) {
        showColumn(i, visible);
        preferences().setValue(key, visible);
      });
    }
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
    if (!markdownFileMode)
      restoreSidebars(false);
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
      if (autoSave && dirty && !text->editingFormula())
        save();
    });
    if (autoSave)
      timer.start();
    connect(tree, &Tree::currentItemChanged, this, [this](Item *item) {
      if (markdownFileMode)
        return;
      branch->showOwner(item);
      select(item);
    });
    connect(tree, &Tree::itemClicked, this, [this](Item *item) {
      if (markdownFileMode) {
        const auto key = RecentFiles::entryKey(item);
        QTimer::singleShot(0, this, [this, key] {
          if (active == recentPage)
            openRecentEntry(key);
        });
        return;
      }
      branch->setCurrentItem(nullptr);
      select(item);
    });
    connect(branch, &QTreeWidget::currentItemChanged, this,
            [this](Item *item, Item *) {
              select(item ? item : tree->currentItem());
            });
    connect(tree, &Tree::itemChanged, this,
            [this](Item *item, int) {
              if (updatingDirtyMarkers || item == recentPage)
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
      if (active == recentPage)
        return;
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
      if (markdownFileMode && active != recentPage) {
        markdownFileContent = body;
        markdownFileRich = rich;
        markdownFileDirty = true;
        timer.stop();
        updateMarkdownFileTitle();
        return;
      }
      if (active) {
        active->setData(0, Body, body);
        active->setData(0, Rich, rich);
        active->setData(0, LineEnding, text->lineEndingName());
      }
      if (active == recentPage)
        return;
      markDirtyItem(active);
      changed();
    };
    auto *root = addAction("词条", QKeySequence::New, this,
                           [this] { addFirst(nullptr); });
    root->setToolTip("新建词条");
    auto manualSave = [this] {
      if (active == recentPage)
        saveMarkdownFile(true);
      else
        save();
    };
    text->activateLink = [this](const QString &href) { followLink(href); };
    text->notebookPages = [this](QComboBox &pages) {
      const auto root = QFileInfo(path).absoluteDir();
      if (lock->isLocked()) {
        for (auto *item : publicEntries()) {
          const auto file = item->data(0, EntryFile).toString();
          if (file.isEmpty())
            continue;
          pages.addItem(RecentFiles::pageTitle(item), root.filePath(file));
        }
      } else {
        QJsonArray items;
        if (!MdStore::readIndex(path, items))
          return;
        QHash<QString, QJsonObject> byId;
        for (const auto &value : items)
          byId.insert(value.toObject()["id"].toString(), value.toObject());
        for (const auto &item : std::as_const(byId)) {
          const auto title = RecentFiles::pageTitle(byId, item["id"].toString());
          if (!title.isNull())
            pages.addItem(title, root.filePath(item["file"].toString()));
        }
      }
      pages.model()->sort(0);
    };
    text->linkLocation = [this](const QString &href) {
      if (href.startsWith("guidance:"))
        return active == recentPage ? recentLocations.value(href) : QString();
      if (href.startsWith('#'))
        return href;
      const auto url = documentLink(href, text->assetDirectory());
      if (!url.isLocalFile())
        return url.toDisplayString();
      auto location = QDir::toNativeSeparators(url.toLocalFile());
      if (url.hasFragment())
        location += '#' + url.fragment(QUrl::FullyDecoded);
      return location;
    };
    text->setupFileActions([this] { addFirst(nullptr); }, manualSave);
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
    addAction("保存", QKeySequence::Save, this, manualSave);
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
      auto *recursive = view->addAction("递归删除…", this, [this, view] {
        remove(view == tree ? tree->currentItem() : branch->current(), true);
      });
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
      auto updateButtons = [this, view, rename, del, recursive] {
        const bool enabled = !markdownFileMode && view->currentIndex().isValid();
        rename->setEnabled(enabled);
        del->setEnabled(enabled);
        recursive->setEnabled(enabled);
      };
      connect(view->selectionModel(), &QItemSelectionModel::currentChanged,
              this, updateButtons);
      connect(tree, &Tree::currentItemChanged, this, updateButtons);
      connect(branch, &QTreeWidget::currentItemChanged, this, updateButtons);
      updateButtons();
      view->setContextMenuPolicy(Qt::CustomContextMenu);
      connect(view, &QTreeView::customContextMenuRequested, this,
              [this, view, root, child, nested, rename, del, recursive](QPoint p) {
                if (markdownFileMode)
                  return;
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
                  if (clicked && (view == tree || Tree::isPrivate(clicked))) {
                    auto *privateAction = menu.addAction("私密文件夹");
                    privateAction->setCheckable(true);
                    privateAction->setChecked(
                        clicked->data(0, Private).toBool());
                    connect(privateAction, &QAction::triggered, this,
                            [this, clicked] { togglePrivateFolder(clicked); });
                  }
                  if (clicked) {
                    menu.addSeparator();
                    if (view == tree)
                      menu.addAction("导出为 EPUB…", this, [this, clicked] { exportEpubDialog(clicked); });
                    menu.addAction("导出为压缩包…", this,
                                   [this, clicked] { exportArchiveDialog(clicked); });
                    menu.addAction("加载压缩包…", this,
                                   [this, clicked] { importArchiveDialog(clicked); });
                    menu.addSeparator();
                    if (view == tree) {
                      menu.addAction("复制到……", this,
                                     [this, clicked] { copyFirstEntryTo(clicked); });
                      menu.addAction("移动到……", this,
                                     [this, clicked] { moveFirstEntryTo(clicked); });
                      auto *lower = menu.addAction("降低为二级词条", this,
                                     [this, clicked] { changeEntryLevel(clicked); });
                      lower->setEnabled(clicked->parent() || tree->topLevelItemCount() > 1);
                    } else {
                      menu.addAction("复制到……", this,
                                     [this, clicked] { copySecondEntryTo(clicked); });
                      menu.addAction("移动到……", this,
                                     [this, clicked] { moveSecondEntryTo(clicked); });
                      menu.addAction("提升为一级词条", this,
                                     [this, clicked] { changeEntryLevel(clicked); });
                    }
                  }
                  menu.addSeparator();
                  menu.addAction(rename);
                  menu.addAction(del);
                  menu.addAction(recursive);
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
  bool importEpub(const QString &file, QString &error) {
    if (markdownFileMode || !text->flushContent()) {
      error = "请先回到词典并完成当前编辑。";
      return false;
    }
    Epub::Book book;
    if (!Epub::read(file, QFileInfo(path).absoluteDir(), book, error))
      return false;
    int total = 1;
    for (QTreeWidgetItemIterator it(tree); *it; ++it)
      ++total;
    branch->forEachEntry([&](Item *) { ++total; });
    if (total + book.chapters.size() > MaxNodes) {
      error = "导入后词条总数将超过限制。";
      return false;
    }
    auto *owner = create(nullptr, book.front.title, book.front.body);
    QList<Item *> items;
    for (const auto &chapter : book.chapters) {
      auto *entry = create(nullptr, chapter.title, chapter.body);
      entry->setData(0, Dirty, true);
      branch->appendEntry(owner, entry, items.value(chapter.parent));
      items.append(entry);
    }
    tree->addTopLevelItem(owner);
    tree->sortAbout();
    tree->setCurrentItem(owner);
    tree->scrollToItem(owner);
    if (book.front.body.isEmpty() && !items.isEmpty())
      selectBranchEntry(owner, items.first());
    markDirtyItem(owner);
    changed();
    return true;
  }
  bool exportEpub(const QString &file, Item *owner, QString &error) {
    if (!text->flushContent()) {
      error = "请先完成公式编辑。";
      return false;
    }
    Formula::flushAssets();
    Epub::Book book;
    auto data = QFileInfo(path).absoluteDir();
    if (markdownFileMode || active == recentPage) {
      data = QDir(text->assetDirectory());
      book.front = {active == recentPage ? "最近的文件" : QFileInfo(markdownFilePath).completeBaseName(),
                    text->currentMarkdown(), {}};
    } else {
      if (!isTreeOwner(owner)) {
        error = "请先选择一级词条。";
        return false;
      }
      auto section = [](Item *node, int parent) {
        return Epub::Section{node->text(0), node->data(0, Body).toString(),
                             node->data(0, Rich).toString(), parent};
      };
      book.front = section(owner, -1);
      std::function<void(Item *, int)> append = [&](Item *item, int parent) {
        const int index = book.chapters.size();
        book.chapters.append(section(item, parent));
        for (int n = 0; n < item->childCount(); ++n)
          append(item->child(n), index);
      };
      for (auto *item : branch->entries(owner))
        append(item, -1);
    }
    return Epub::write(file, data, book, error);
  }
  void exportEpubDialog(Item *owner = nullptr) {
    if (!owner && !markdownFileMode && active != recentPage)
      owner = tree->currentItem();
    auto name = owner ? owner->text(0) : QFileInfo(markdownFilePath).completeBaseName();
    auto file = QFileDialog::getSaveFileName(this, "导出为 EPUB", entryBaseName(name) + ".epub",
                                             "EPUB 电子书 (*.epub)");
    if (file.isEmpty())
      return;
    if (!file.endsWith(".epub", Qt::CaseInsensitive))
      file += ".epub";
    QString error;
    if (!exportEpub(file, owner, error))
      QMessageBox::warning(this, "导出失败", error);
  }
  void importWebPage(const QUrl &url) {
    QString error;
    if (!text->importWebPage(url, error) && !error.isEmpty())
      QMessageBox::warning(this, "导入失败", error);
  }
  bool exportArchive(const QString &file, Item *source, QString &error) {
    if (!text->flushContent()) {
      error = "请先完成公式编辑。";
      return false;
    }
    Formula::flushAssets();
    return EntryArchive::write(file, QFileInfo(path).absoluteDir(), tree, branch, source, error);
  }
  bool importArchive(const QString &file, Item *destination, QString &error) {
    if (!text->flushContent()) {
      error = "请先完成公式编辑。";
      return false;
    }
    Item *selected = nullptr;
    if (!EntryArchive::read(file, QFileInfo(path).absoluteDir(), tree, branch,
                            destination, selected, error))
      return false;
    if (!selected)
      return true;
    tree->sortAbout();
    if (isSecondLevel(selected))
      selectBranchEntry(itemOwner(selected), selected);
    else {
      tree->setCurrentItem(selected);
      tree->scrollToItem(selected);
    }
    markDirtyItem(selected);
    changed();
    updatePrivateFolders();
    return true;
  }
  void exportArchiveDialog(Item *source) {
    const QString stem = source ? entryBaseName(source->text(0)) : QStringLiteral("总词典");
    auto file = QFileDialog::getSaveFileName(this, "导出为压缩包", stem + ".zip",
                                             "Guidance 压缩包 (*.zip)");
    if (file.isEmpty())
      return;
    if (!file.endsWith(".zip", Qt::CaseInsensitive))
      file += ".zip";
    QString error;
    if (!exportArchive(file, source, error))
      QMessageBox::warning(this, "导出失败", error);
  }
  void importArchiveDialog(Item *destination) {
    const auto file = QFileDialog::getOpenFileName(this, "加载压缩包", {},
                                                   "Guidance 压缩包 (*.zip)");
    if (file.isEmpty())
      return;
    QString error;
    if (!importArchive(file, destination, error))
      QMessageBox::warning(this, "加载失败", error);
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
    copy->setData(0, LineEnding, source->data(0, LineEnding));
    copy->setData(0, EntryBom, source->data(0, EntryBom));
    const QString rich = source->data(0, Rich).toString();
    if (!rich.isEmpty())
      copy->setData(0, Rich, rich);
    if (Tree::isPrivate(source))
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
    const bool changingLevel = firstLevel == isSecondLevel(source);
    const QString operation = changingLevel
        ? (firstLevel ? QStringLiteral("提升为一级词条") : QStringLiteral("降低为二级词条"))
        : (copy ? QStringLiteral("复制到……") : QStringLiteral("移动到……"));
    dialog.setWindowTitle(operation);
    dialog.resize(440, 380);
    auto *layout = new QVBoxLayout(&dialog);
    layout->addWidget(new QLabel(
        changingLevel ? QStringLiteral("将“%1”%2，选择存放位置：")
                            .arg(destinationTitle(source), operation)
                      : QStringLiteral("将“%1”%2：").arg(destinationTitle(source),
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
          if (isDescendantOf(owner, source))
            continue;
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
    if (changingLevel && !firstLevel && source->parent())
      for (int i = 0; i < destinations.size(); ++i)
        if (destinations[i].owner == source->parent() && !destinations[i].parent)
          list->setCurrentRow(i);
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
    if (!changingLevel && !subtreeFits(source, ancestorDepth(result->parent) + 1)) {
      QMessageBox::warning(this, operation, "目标位置会使词条层级过深。");
      return false;
    }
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
  static void assignOwner(Item *item, Item *owner) {
    setItemOwner(item, owner);
    for (int i = 0; i < item->childCount(); ++i)
      assignOwner(item->child(i), owner);
  }
  // Lowering joins the two trees. Check the resulting depth before detaching
  // anything, including second-level roots owned by nested first-level items.
  bool fitsBranch(Item *item, int depth) const {
    if (depth > MaxTreeDepth)
      return false;
    for (int i = 0; i < item->childCount(); ++i)
      if (!fitsBranch(item->child(i), depth + 1))
        return false;
    for (Item *entry : branch->entries(item))
      if (!fitsBranch(entry, depth + 1))
        return false;
    return true;
  }
  void joinBranches(Item *item) {
    for (int i = 0; i < item->childCount(); ++i)
      joinBranches(item->child(i));
    item->addChildren(branch->takeEntries(item));
  }
  void changeEntryLevel(Item *item) {
    const bool promote = isSecondLevel(item);
    EntryDestination dest;
    if (!chooseEntryDestination(promote, item, false, &dest))
      return;
    if (!promote && (!isTreeOwner(dest.owner) || isDescendantOf(dest.owner, item)))
      return;
    if (promote ? ancestorDepth(dest.parent) >= MaxTreeDepth
                : !fitsBranch(item, ancestorDepth(dest.parent) + 1)) {
      QMessageBox::warning(this, "无法移动", "目标位置会使词条层级过深。");
      return;
    }
    if (!text->flushContent())
      return;
    Item *oldParent = item->parent();
    if (promote) {
      Item *oldOwner = itemOwner(item);
      {
        QSignalBlocker block(branch);
        branch->takeEntry(oldOwner, item);
        setItemOwner(item, nullptr);
        for (Item *child : item->takeChildren()) {
          assignOwner(child, item);
          branch->appendEntry(item, child);
        }
      }
      (dest.parent ? dest.parent : tree->invisibleRootItem())->addChild(item);
      tree->sortAbout();
      tree->setCurrentItem(item);
      tree->scrollToItem(item);
      tree->setFocus();
      markDirtyItem(oldOwner);
    } else {
      {
        QSignalBlocker block(tree);
        tree->setCurrentItem(nullptr);
        auto *parent = oldParent ? oldParent : tree->invisibleRootItem();
        parent->takeChild(parent->indexOfChild(item));
        joinBranches(item);
        assignOwner(item, dest.owner);
        branch->appendEntry(dest.owner, item, dest.parent);
      }
      selectBranchEntry(dest.owner, item);
      branch->setFocus();
    }
    markDirtyItem(oldParent);
    markDirtyItem(item);
    changed();
    updatePrivateFolders();
  }
  void copyFirstEntryTo(Item *source) {
    if (!text->flushContent())
      return;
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
    if (!text->flushContent())
      return;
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
    if (!text->flushContent())
      return;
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
    if (!text->flushContent())
      return;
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
    assignOwner(moved, dest.owner);
    branch->appendEntry(dest.owner, moved, dest.parent);
    selectBranchEntry(dest.owner, moved);
    markDirtyItem(moved);
    changed();
  }
  QString lastEntryKey() const {
    // Keep the pre-notebook preference associated with the original library.
    return preferences().value("originalNotebook").toString() == path
               ? QStringLiteral("lastEntryFile") : recent.lastEntryKey();
  }
  void rememberLastEntry(Item *item) {
    if (!item)
      preferences().remove(lastEntryKey());
    else if (item == recentPage || !RecentFiles::allowed(item))
      preferences().setValue(lastEntryKey(), ":recent");
    else if (const auto file = item->data(0, EntryFile).toString(); !file.isEmpty())
      preferences().setValue(lastEntryKey(), file);
  }
  Item *entryForFile(const QString &file) const {
    if (file.isEmpty())
      return nullptr;
    for (QTreeWidgetItemIterator it(tree); *it; ++it)
      if ((*it)->data(0, EntryFile).toString() == file)
        return *it;
    Item *match = nullptr;
    branch->forEachEntry([&](Item *item) {
      if (!match && item->data(0, EntryFile).toString() == file)
        match = item;
    });
    return match;
  }
  void restoreLastEntry(bool allowRecent = true) {
    const auto saved = preferences().value(lastEntryKey()).toString();
    if (allowRecent && saved == ":recent") {
      showRecent();
      return;
    }
    Item *item = entryForFile(saved);
    if (!item)
      item = tree->topLevelItem(0);
    // Check the entire chain before selecting or expanding even the owner.
    if (item && !RecentFiles::allowed(item)) {
      rememberLastEntry(recentPage);
      showRecent();
      return;
    }
    recent.reconcile(publicEntries());
    if (!item) {
      branch->showOwner(nullptr);
      select(nullptr);
    } else if (isSecondLevel(item)) {
      selectBranchEntry(itemOwner(item), item);
    } else {
      tree->setCurrentItem(item);
      if (active != item)
        select(item);
      tree->scrollToItem(item);
    }
  }
  bool migrateJson(const QDir &dir, const QJsonArray &items) {
    if (!MdStore::backupLegacy(dir, items))
      return false;
    Item *previous = entryForFile(preferences().value(lastEntryKey()).toString());
    dirty = true;
    if (!save())
      return false;
    if (previous)
      rememberLastEntry(previous);
    return true;
  }
  static bool openWindow(const QString &dir, const QString &file, const QString &fragment = {}) {
    auto *window = new Diary(dir, file);
    if (!window->start()) {
      delete window;
      return false;
    }
    window->setAttribute(Qt::WA_DeleteOnClose);
    window->show();
    window->text->jumpToFragment(fragment);
    return true;
  }
  bool start() {
    if (!preferences().contains("originalNotebook"))
      preferences().setValue("originalNotebook", path);
    if (markdownFileMode)
      return switchToMarkdownFile(markdownFilePath);
    if (!loadLibrary(true)) {
      if (lock->error() != QLockFile::LockFailedError || !switchToMarkdownFile({}))
        return false;
      showRecent();
      return true;
    }
    restoreLastEntry();
    text->setFocus();
    return true;
  }
private:
  bool loadLibrary(bool startup = false) {
    lock->setStaleLockTime(30000);
    if (!lock->tryLock()) {
      if (lock->error() == QLockFile::PermissionError) {
        QMessageBox::critical(
            this, "无法打开",
            "数据目录不可写：\n" + QFileInfo(path).absolutePath());
        return false;
      }
      if (!startup || lock->error() != QLockFile::LockFailedError)
        QMessageBox::warning(this, "无法打开", "无法取得日记写入锁：\n" + path);
      return false;
    }
    const auto dir = QFileInfo(path).absoluteDir();
    if (QFileInfo::exists(path)) {
      QJsonArray items;
      bool legacy = false;
      const bool ok = MdStore::readIndex(path, items, &legacy, &indexRevision) &&
                      loadItems(items, dir.absolutePath(), legacy ? LibraryRead::Legacy : LibraryRead::Full) &&
                      (!legacy || migrateJson(dir, items));
      if (!ok) {
        timer.stop();
        QMessageBox::critical(this, legacy ? "迁移失败" : "读取失败", path);
        return false;
      }
    }
    finishLibraryLoad(QFileInfo::exists(path));
    return true;
  }
  void finishLibraryLoad(bool existing) {
    if (existing) {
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
    rememberNotebook();
  }
};

int main(int argc, char **argv) {
  QApplication app(argc, argv);
#if QT_VERSION >= QT_VERSION_CHECK(6, 8, 0)
  app.styleHints()->setColorScheme(Qt::ColorScheme::Light);
#endif
  systemStyleName() = QApplication::style()->objectName();
  app.setApplicationName("Guidance");
#ifdef Q_OS_WIN
  app.setWindowIcon(QFileIconProvider().icon(QFileInfo(app.applicationFilePath())));
#endif
  initializePreferences(preferences());
  applyInterfaceStyle(preferences().value("style", "Fusion").toString());
  dataDirectory() = resolveDataDirectory();
  const QString dir = dataDirectory();
  if (!QDir().mkpath(dir)) {
    QMessageBox::critical(nullptr, "无法创建数据目录", dir);
    return 1;
  }
  if (!Diary::openWindow(dir, documentArgument(app.arguments())))
    return 1;
  Formula::prewarm();
  const int result = app.exec();
  Formula::shutdown();
  return result;
}
