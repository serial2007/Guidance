#include "editor.h"
#include "tree.h"
#include "entryarchive.h"
#include "epub.h"
#include "mdstore.h"
#include "recent.h"
#include "cli.h"
#include <QProcess>
#include <QStringDecoder>
#include <QStringEncoder>
#include <QSet>
#include <vector>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#include <shellapi.h>
#include <shlwapi.h>
#endif

using MdStore::entryBaseName;
using MdStore::allocateEntryFile;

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

#ifdef Q_OS_WIN
// ShellExecute on a local path loses the URL fragment. Native readers need a
// page argument; browsers instead take the entire escaped file URL.
static QStringList pdfPageArguments(const QString &program, const QUrl &url) {
  const auto path = url.toLocalFile();
  if (!path.endsWith(".pdf", Qt::CaseInsensitive))
    return {};
  static const QRegularExpression fragment("^page=([1-9][0-9]*)(?:&.*)?$");
  const auto page = fragment.match(url.fragment()).captured(1);
  if (page.toInt() <= 0)
    return {};
  const auto name = QFileInfo(program).fileName().toLower();
  if (name == "sumatrapdf.exe")
    return {"-page", page, QDir::toNativeSeparators(path)};
  if (name == "acrord32.exe" || name == "acrobat.exe")
    return {"/A", "page=" + page, QDir::toNativeSeparators(path)};
  if (name == "msedge.exe" || name == "chrome.exe" || name == "firefox.exe" ||
      name == "brave.exe")
    return {url.toString(QUrl::FullyEncoded)};
  return {};
}

static bool openPdfPage(const QUrl &url) {
  if (!url.isLocalFile() || !url.toLocalFile().endsWith(".pdf", Qt::CaseInsensitive) ||
      !url.fragment().startsWith("page="))
    return false;
  const auto launch = [&](const QString &program) {
    const auto args = pdfPageArguments(program, url);
    return !args.isEmpty() && QFileInfo(program).isFile() && QProcess::startDetached(program, args);
  };
  wchar_t executable[32768];
  DWORD size = DWORD(std::size(executable));
  if (AssocQueryStringW(ASSOCF_NONE, ASSOCSTR_EXECUTABLE, L".pdf", L"open", executable, &size)
          == S_OK && launch(QString::fromWCharArray(executable)))
    return true;
  for (const auto *browser : {"msedge.exe", "chrome.exe", "firefox.exe"}) {
    for (const auto *hive : {"HKEY_CURRENT_USER", "HKEY_LOCAL_MACHINE"}) {
      const QSettings app(QString(hive) + "\\Software\\Microsoft\\Windows\\CurrentVersion\\App Paths\\" +
                              browser, QSettings::NativeFormat);
      if (launch(app.value(".").toString()))
        return true;
    }
  }
  return false;
}
#endif

static bool internalDocument(const QFileInfo &file) {
  static const QSet<QString> types{"md", "markdown", "mdown", "mkd", "mkdn", "mdwn",
                                   "txt", "text", "log"};
  return file.isFile() && (types.contains(file.suffix().toLower()) ||
                           file.fileName().compare("README", Qt::CaseInsensitive) == 0);
}

class NavigationCorner final : public QWidget {
  QMenuBar *bar;
  QSize lastHint;

public:
  explicit NavigationCorner(QMenuBar *menu) : QWidget(menu), bar(menu) {}

protected:
  bool event(QEvent *event) override {
    const bool handled = QWidget::event(event);
    if (event->type() == QEvent::LayoutRequest && isVisible() && lastHint != sizeHint()) {
      // QMenuBar tracks the corner's own visibility, but not changes to its
      // children. Recalculate the right edge even when the bar didn't resize.
      lastHint = sizeHint();
      bar->setCornerWidget(this);
    }
    return handled;
  }
};

class Diary : public QMainWindow {
  QSplitter *split = new QSplitter;
  Tree *tree = new Tree;
  Branch *branch = new Branch(tree);
  Item *active = nullptr;
  Editor *text = new Editor;
  QString path;
  Entry *const recentPage = tree->recentPage;
  RecentFiles recent{preferences(), path};
  RecentFiles notebooks{preferences(), {}};
  QHash<QUrl, RecentFiles::Location> recentLocations;
  QList<QPointer<QAction>> libraryActions;
  QHash<QString, QByteArray> revisions;
  QSet<QString> snapshotFiles;
  QHash<QString, QByteArray> cacheRevisions;
  QByteArray indexRevision, markdownRevision;
  QJsonArray baseIndex;
  QHash<QString, MdStore::WriteLock> entryLocks;
  MdStore::WriteLock fileLock;
  bool manualReadOnly = false;
  inline static bool privateView = false;
  bool restoringSelection = false;
  bool libraryLoaded = false;
  std::unique_ptr<QTemporaryDir> snapshot;
  QTimer timer, layoutTimer, refreshTimer;
  QAction *readOnlyAction = text->fileActions().readOnly;
  QToolButton *readOnlyIndicator = nullptr, *privateIndicator = nullptr;
  QList<QAction *> writeActions;
  std::function<void()> refreshActions;
  bool busy = false;
  struct FileStamp {
    QString path;
    qint64 size = -1;
    QDateTime modified, changed;
    bool update(const QString &name) {
      const QFileInfo info(name);
      if (path == name && size == info.size() && modified == info.lastModified() &&
          changed == info.metadataChangeTime())
        return false;
      *this = {name, info.size(), info.lastModified(), info.metadataChangeTime()};
      return true;
    }
  } indexStamp, bodyStamp, styleStamp;
  bool dirty = false;
  bool structureDirty = false;
  bool autoSave = true;
  bool snapshotValid = false;
  bool updatingDirtyMarkers = false;
  QAction *rollbackAction = text->fileActions().rollback;
  QList<QToolButton *> columnToggles;
  bool columnRequested[2] = {true, true};
  int columnWidths[2] = {180, 160};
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
  QAction *previousView = new QAction("上一个界面", this);
  QAction *nextView = new QAction("下一个界面", this);
  struct Location {
    enum Kind { None, Page, File, Draft, Recent } kind = None;
    QString index, target;
    Editor::ViewPosition view{};
    bool wasPrivate = false;
    bool samePage(const Location &other) const {
      return kind == other.kind && index == other.index && target == other.target;
    }
  };
  QList<Location> past, future;
  bool navigating = false;
  bool firstShow = true;
  std::unique_ptr<EntryHistory> fileHistory;
  Editor::ViewPosition fileView{};
  QString fileEnding;

  static Item *create(Item *parent, const QString &title,
                      const QString &body = {}) {
    auto *item = new Entry(parent, title);
    item->setData(0, Body, body);
    return item;
  }
  QString snapshotDir() const {
    return snapshot ? snapshot->path() : QString();
  }
  void removeSnapshot() {
    snapshot.reset();
    cacheRevisions.clear();
    snapshotValid = false;
    if (rollbackAction)
      rollbackAction->setEnabled(false);
  }
  void rememberCache(const QDir &dir, const QString &file) {
    const auto name = MdStore::richFile(file);
    QByteArray bytes;
    if (MdStore::readBytes(dir.filePath(name), bytes))
      cacheRevisions.insert(name, MdStore::hash(bytes));
    else
      cacheRevisions.remove(name);
  }
  bool createStartupSnapshot() {
    removeSnapshot();
    snapshot = std::make_unique<QTemporaryDir>(QFileInfo(path).absolutePath() + "/.rollback-XXXXXX");
    if (!snapshot->isValid())
      return false;
    const QString snap = snapshotDir();
    QString error;
    snapshotFiles = QSet<QString>(revisions.keyBegin(), revisions.keyEnd());
    if (!MdStore::snapshot(QFileInfo(path).absoluteDir(), QDir(snap), snapshotFiles, error)) {
      removeSnapshot();
      return false;
    }
    snapshotValid = true;
    for (const auto &file : std::as_const(snapshotFiles))
      rememberCache(QDir(snap), file);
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
    QHash<QString, MdStore::WriteLock> locks;
    QString error;
  };
  bool reserveFile(PendingSave &pending, const QString &rel) {
    if (pending.locks.contains(rel))
      return true;
    auto handle = entryLocks.value(rel);
    if (!handle)
      handle = MdStore::tryWriteLock(QFileInfo(path).absoluteDir().filePath(rel));
    if (!handle)
      return false;
    pending.locks.insert(rel, handle);
    return true;
  }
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
    const bool write = storedFile != rel || static_cast<Entry *>(item)->bodyDirty;
    if (write && !reserveFile(pending, rel)) {
      pending.error = "文件正在使用或不可写：\n" + absolute;
      ok = false;
      return {};
    }
    if (write && !pending.batch.stageEntry(QDir(dir), rel, item->data(0, Body).toString(),
                             item->data(0, Rich).toString(), item->data(0, EntryBom).toBool(),
                             revision, error)) {
      pending.error = absolute + "\n" + error;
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
  void changed(bool structure = true) {
    dirty = true;
    structureDirty |= structure;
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
    for (int i = 0; i < tree->entryCount(); ++i)
      stack.append(tree->entryAt(i));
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
  bool saveMarkdownFile(bool saveAs = false, QString *failure = nullptr) {
    if (text->isReadOnly() || (!markdownFileMode && !active))
      return false;
    auto fail = [&](const QString &message) {
      if (failure)
        *failure = message;
      else
        QMessageBox::critical(this, "保存失败", message);
      return false;
    };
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
      if (failure)
        return fail("请先为文件指定保存位置。");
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
    if (!canOpenDocument(target))
      return false;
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
    if (encoder.hasError() || data.size() > MdStore::MaxBytes)
      return fail(encoder.hasError() ? "文本编码失败。" : "文件过大。");
    MdStore::SaveBatch batch;
    QString error;
    const bool newTarget = markdownFilePath.isEmpty() || QFileInfo(target) != QFileInfo(markdownFilePath);
    auto targetLock = newTarget ? MdStore::tryWriteLock(target) : fileLock;
    if (!targetLock)
      return fail("文件正在使用或不可写：\n" + target);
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
        !batch.commit(error))
      return fail(error);
    if ((markdownFileMode || RecentFiles::allowed(active)) && !privateDocument(target))
      recent.visitFile(target, path);
    if (!savingFile)
      return true;
    if (newTarget) {
      fileLock = std::move(targetLock);
      markdownFilePath = QFileInfo(target).canonicalFilePath();
      text->setParagraphTarget(markdownFilePath, true);
      text->setAssetDirectory(QFileInfo(target).absolutePath(), true);
      markdownDraft.reset();
    }
    markdownRevision = revision;
    fileStyle = std::move(style);
    markdownFileContent = text->currentMarkdown();
    markdownFileRich = fileStyle.html;
    markdownFileDirty = false;
    updateAccess();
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
  static bool hiddenEntry(const Item *item) {
    return !privateView && Tree::privateRoot(item);
  }
  // File dialogs and relative links can address an entry without selecting
  // its notebook. Resolve the owning index even in a standalone file window.
  bool privateDocument(const QString &file) const {
    if (file.isEmpty())
      return false;
    const auto canonical = QFileInfo(file).canonicalFilePath();
    const QFileInfo info(canonical.isEmpty() ? file : canonical);
    auto dir = info.absoluteDir();
    const bool cache = dir.dirName() == ".rich";
    if (cache && !dir.cdUp())
      return false;
    if (dir.dirName() != "entries" || !dir.cdUp())
      return false;
    const auto rel = "entries/" + (cache ? info.completeBaseName() + ".md" : info.fileName());
    if (libraryLoaded && dir == QFileInfo(path).absoluteDir()) {
      if (auto *entry = entryForFile(rel))
        return Tree::privateRoot(entry);
    }
    QJsonArray items;
    const auto index = dir.filePath("diary.json");
    bool legacy = false;
    if (!MdStore::readIndex(index, items, &legacy))
      return QFileInfo::exists(index);
    QHash<QString, QJsonObject> byId;
    QString id;
    for (const auto &value : items) {
      const auto obj = value.toObject();
      byId.insert(obj["id"].toString(), obj);
      if (obj["file"].toString().compare(rel, Qt::CaseInsensitive) == 0)
        id = obj["id"].toString();
    }
    return !id.isEmpty() && RecentFiles::pageTitle(byId, id).isNull();
  }
  bool canOpenDocument(const QString &file) const {
    return privateView || !privateDocument(file);
  }
  QString documentIdentity() const {
    if (active == recentPage)
      return {};
    if (markdownFileMode)
      return markdownFilePath;
    return active ? path + '\n' + static_cast<Entry *>(active)->id : QString();
  }
  bool currentPrivate() const {
    return markdownFileMode ? privateDocument(markdownFilePath) : Tree::privateRoot(active) != nullptr;
  }
  QString readingKey() const {
    const auto id = documentIdentity();
    if (firstShow || id.isEmpty() || currentPrivate())
      return {};
    return "reading/" + QString::fromLatin1(MdStore::hash(id.toUtf8()));
  }
  void rememberView(const Editor::ViewPosition &v) {
    const auto key = readingKey();
    if (key.isEmpty())
      return;
    if (!v.raw && !v.anchor && !v.position && !v.top && !v.left)
      preferences().remove(key);
    else
      preferences().setValue(key, QVariantList{v.raw, v.anchor, v.position, v.top, v.left, v.first, v.y});
  }
  void rememberView() {
    if (!firstShow && active != recentPage && (markdownFileMode || active))
      rememberView(text->viewPosition());
  }
  void restoreReadingView() {
    const auto key = readingKey();
    if (key.isEmpty())
      return;
    const auto v = preferences().value(key).toList();
    if (v.size() == 7) {
      split->refresh();
      text->restoreView({v[0].toBool(), v[1].toInt(), v[2].toInt(), v[3].toInt(),
                         v[4].toInt(), v[5].toInt(), v[6].toInt()});
    }
  }
  Location location() const {
    if (active == recentPage)
      return {Location::Recent, path, {}, text->viewPosition()};
    if (markdownFileMode) {
      if (markdownDraft)
        return {Location::Draft, path, markdownDraft->path(), text->viewPosition()};
      return {Location::File, path, markdownFilePath, text->viewPosition(),
              privateView && privateDocument(markdownFilePath)};
    }
    if (auto *entry = dynamic_cast<Entry *>(active))
      return {Location::Page, path, entry->id, text->viewPosition(), Tree::privateRoot(entry) != nullptr};
    return {};
  }
  void updateNavigation() {
    previousView->setEnabled(!past.isEmpty());
    nextView->setEnabled(!future.isEmpty());
  }
  void pushLocation(const Location &before) {
    if (before.kind == Location::None)
      return;
    if (past.size() >= 100)
      past.removeFirst();
    past.append(before);
    future.clear();
    updateNavigation();
  }
  void rememberJump(const Location &before) {
    const auto after = location();
    if (after.kind != Location::None && (!before.samePage(after) || !before.view.sameView(after.view)))
      pushLocation(before);
  }
  // A link can switch notebooks, select a parent and then a child, and
  // finally jump to an anchor. Only the user's starting view goes on the stack.
  template<class Open> void visit(Open open) {
    if (navigating || restoringSelection || !isVisible())
      return open();
    QScopedValueRollback<bool> guard(navigating, true);
    const auto before = location();
    open();
    rememberJump(before);
  }
  Item *entryById(const QString &id) const {
    Item *result = nullptr;
    auto match = [&](Item *item) {
      if (static_cast<Entry *>(item)->id == id)
        result = item;
    };
    tree->forEachEntry(match);
    branch->forEachEntry(match);
    return result;
  }
  void revealEntry(Item *entry) {
    if (hiddenEntry(entry))
      return;
    auto *owner = isSecondLevel(entry) ? itemOwner(entry) : entry;
    for (auto *p = owner->parent(); p; p = p->parent())
      tree->expandItem(p);
    if (owner != entry)
      selectBranchEntry(owner, entry);
    else {
      tree->setCurrentItem(entry);
      if (branch->owner() != entry)
        showBranch(entry);
      branch->setCurrentItem(nullptr);
      if (active != entry)
        select(entry);
    }
    tree->scrollToItem(owner);
  }
  void travel(bool forward) {
    if (navigating || !text->flushContent())
      return;
    QScopedValueRollback<bool> guard(navigating, true);
    auto &from = forward ? future : past;
    auto &to = forward ? past : future;
    const auto before = location();
    while (!from.isEmpty()) {
      const auto dest = from.last();
      // History never owns a live tree item or a document. Discard stale
      // destinations without reopening a deleted file as a blank document.
      if ((!privateView && dest.wasPrivate) ||
          (dest.kind == Location::File && (!QFileInfo(dest.target).isFile() || !canOpenDocument(dest.target))) ||
          (dest.kind == Location::Draft && (!markdownDraft || markdownDraft->path() != dest.target)) ||
          (dest.index != path && !QFileInfo(dest.index).isFile())) {
        from.removeLast();
        continue;
      }
      if (dest.index != path && !openNotebook(QFileInfo(dest.index).absolutePath(), true))
        break;
      if (!dest.samePage(location())) {
        if (dest.kind == Location::Recent) {
          showRecent();
        } else if (dest.kind == Location::Page) {
          auto *entry = libraryLoaded ? entryById(dest.target) : nullptr;
          if (libraryLoaded && (!entry || hiddenEntry(entry))) {
            from.removeLast();
            continue;
          }
          if (!returnToLibrary())
            break;
          if (!entry)
            entry = entryById(dest.target);
          if (!entry || hiddenEntry(entry)) {
            restoreLastEntry();
            from.removeLast();
            continue;
          }
          revealEntry(entry);
        } else if (active == recentPage && markdownFileMode &&
                   (dest.kind == Location::Draft || markdownFilePath == dest.target)) {
          if (!returnToFile())
            break;
        } else if (!openMarkdownPath(dest.target)) {
          break;
        }
      }
      if (!dest.samePage(location()))
        break;
      from.removeLast();
      if (before.kind != Location::None)
        to.append(before);
      text->restoreView(dest.view, before.samePage(dest));
      text->setFocus();
      break;
    }
    updateNavigation();
  }
  void followLink(const QString &href) {
    if (active == recentPage) {
      const auto it = recentLocations.constFind(QUrl(href));
      if (it != recentLocations.cend()) {
        recentLink(it->action);
        return;
      }
    }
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
    if (url.isLocalFile() && !canOpenDocument(file.absoluteFilePath()))
      return;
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
        openWindow(QFileInfo(path).absolutePath(), file.absoluteFilePath(), fragment, {}, manualReadOnly);
        return;
      }
      if (rel.startsWith("entries/") && (libraryLoaded || QFileInfo::exists(path))) {
        if (!returnToLibrary())
          return;
        if (auto *entry = entryForFile(rel)) {
          revealEntry(entry);
          if (active == entry)
            text->jumpToFragment(fragment);
          return;
        }
      }
      if ((markdownFileMode && target == markdownFilePath) || openMarkdownPath(target))
        text->jumpToFragment(fragment);
      return;
    }
#ifdef Q_OS_WIN
    if (openPdfPage(url))
      return;
#elif defined(Q_OS_LINUX)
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
  bool readMarkdownFile(const QString &filePath, bool silent = false) {
    const bool draft = filePath.isEmpty();
    auto fail = [&](const QString &message) {
      if (!silent)
        QMessageBox::critical(this, "读取失败", message);
      return false;
    };
    QByteArray bytes;
    if (!draft && QFileInfo(filePath).size() > MdStore::MaxBytes)
      return fail("文件过大：\n" + filePath);
    if (!draft && !MdStore::readBytes(QFileInfo(filePath).canonicalFilePath(), bytes))
      return fail("无法读取文件：\n" + filePath);
    const auto encoding = QStringConverter::encodingForData(bytes);
    QStringDecoder decoder(encoding.value_or(QStringConverter::Utf8), QStringDecoder::Flag::Stateless);
    const QString content = decoder.decode(bytes);
    if (decoder.hasError() || content.contains(QChar::Null))
      return fail("无法按纯文本读取：\n" + filePath);
    const auto revision = MdStore::hash(bytes);
    const auto style = draft ? MdStore::FileStyle() :
                       MdStore::readFileStyle(QFileInfo(filePath).canonicalFilePath(), revision);
    markdownBom = encoding.has_value();
    fileEncoding = encoding.value_or(QStringConverter::Utf8);
    markdownRevision = revision;
    markdownFileContent = content;
    fileStyle = style;
    markdownFileRich = style.html;
    return true;
  }
  bool switchToMarkdownFile(const QString &filePath) {
    if (!canOpenDocument(filePath))
      return false;
    std::unique_ptr<QTemporaryDir> draft;
    if (filePath.isEmpty()) {
      draft = std::make_unique<QTemporaryDir>();
      if (!draft->isValid()) {
        QMessageBox::critical(this, "新建失败", draft->errorString());
        return false;
      }
    }
    const auto target = draft ? QString() : QFileInfo(filePath).canonicalFilePath();
    MdStore::WriteLock next;
    if (!draft && !manualReadOnly) {
      const auto rel = QFileInfo(path).absoluteDir().relativeFilePath(target);
      next = fileLock && target == markdownFilePath ? fileLock : entryLocks.value(rel);
      if (!next)
        next = MdStore::tryWriteLock(filePath);
    }
    if (!readMarkdownFile(filePath))
      return false;
    rememberView();
    fileLock = std::move(next);
    entryLocks.clear();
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
      }
    }
    markdownFileMode = true;
    markdownDraft = std::move(draft);
    markdownFilePath = target;
    if (!markdownFilePath.isEmpty() && !privateDocument(markdownFilePath))
      recent.visitFile(markdownFilePath, path);
    markdownFileDirty = false;
    timer.stop();
    text->setEnabled(true);
    if (!markdownUiConfigured) {
      restoreSidebars(true);
      static const QSet<QString> entryActions{
          "词条", "二级词条", "新建二级词条", "新建子词条",
          "新建一级子词条", "删除词条", "重命名", "递归删除…"};
      const auto &files = text->fileActions();
      libraryActions = {files.newEntry, files.recovery, files.autoSave, files.interval,
                        files.rollback, files.importArchive, files.importEpub, files.exportArchive};
      for (QAction *action : findChildren<QAction *>()) {
        if (entryActions.contains(action->text()))
          libraryActions.append(action);
      }
      for (const auto &action : std::as_const(libraryActions)) {
        action->setVisible(false);
        action->setEnabled(false);
      }
      text->setFileLayout(true);
      markdownUiConfigured = true;
    }
    text->setAssetDirectory(markdownDraft ? markdownDraft->path()
                                         : QFileInfo(markdownFilePath).absolutePath());
    recentDraft.reset();
    text->setLinkPage(false);
    text->setParagraphTarget(documentIdentity());
    text->loadFile(markdownFileContent, markdownFileRich);
    updateAccess();
    text->refreshContext();
    text->matchMenuBarStyle();
    updateMarkdownFileTitle();
    restoreReadingView();
    return true;
  }
  void openMarkdownFromDialog() {
    const QString startDir =
        !markdownFilePath.isEmpty() ? QFileInfo(markdownFilePath).absolutePath()
                         : QDir::homePath();
    const QString file = QFileDialog::getOpenFileName(
        this, "打开", startDir,
        "所有文件 (*);;Markdown 文件 (*.md *.markdown *.mdown *.mkd);;纯文本 (*.txt *.text *.log *.ini *.conf *.csv *.tsv)");
    if (!file.isEmpty())
      visit([&] { openMarkdownPath(file); });
  }
  bool openMarkdownPath(const QString &file) {
    if (file.isEmpty() || !canOpenDocument(file) || !confirmLeaveCurrentForOpen())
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
  bool save(QString *failure = nullptr) {
    if (markdownFileMode)
      return saveMarkdownFile(false, failure);
    if (!text->flushContent())
      return false;
    if (!dirty)
      return true;
    QScopedValueRollback<bool> guard(busy, true);
    Formula::flushAssets();
    QString error;
    if (saveLibrary(error))
      return true;
    // No dialog or nested event loop while the short-lived commit lock is held.
    if (failure)
      *failure = error;
    else
      QMessageBox::critical(this, "保存失败", error);
    return false;
  }
  bool saveLibrary(QString &error) {
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    const QString dir = QFileInfo(path).absolutePath();
    // Ordinary typing only touches the files already locked by this window.
    // It need not serialize with a commit to the notebook's structure.
    if (!structureDirty) {
      MdStore::SaveBatch batch;
      QHash<Entry *, QByteArray> written;
      auto stage = [&](Item *item) {
        auto *entry = static_cast<Entry *>(item);
        if (!entry->bodyDirty || !error.isEmpty())
          return;
        const auto rel = entry->data(0, EntryFile).toString();
        auto revision = revisions.value(rel);
        if (!entryLocks.contains(rel) ||
            !batch.stageEntry(QDir(dir), rel, entry->data(0, Body).toString(),
                              entry->data(0, Rich).toString(), entry->data(0, EntryBom).toBool(),
                              revision, error)) {
          if (error.isEmpty())
            error = "无法写入：" + rel;
          return;
        }
        written.insert(entry, revision);
      };
      tree->forEachEntry(stage);
      branch->forEachEntry(stage);
      if (!error.isEmpty() || !batch.commit(error))
        return false;
      for (auto it = written.cbegin(); it != written.cend(); ++it) {
        it.key()->bodyDirty = false;
        const auto rel = it.key()->data(0, EntryFile).toString();
        revisions.insert(rel, it.value());
        if (snapshotValid)
          rememberCache(QDir(dir), rel);
        if (it.key() != active)
          entryLocks.remove(rel);
      }
      dirty = false;
      clearDirtyMarks();
      return true;
    }
    auto commitLock = MdStore::tryIndexLock(QDir(dir));
    if (!commitLock) {
      error = "暂时无法写入目录，请重试：\n" + path;
      return false;
    }
    QJsonArray disk;
    QByteArray diskRevision;
    bool legacy = false;
    if ((QFileInfo::exists(path) && !MdStore::readIndex(path, disk, &legacy, &diskRevision)) ||
        (diskRevision != indexRevision && (legacy || diskRevision.isEmpty()))) {
      error = "目录已被外部修改，请重新打开：\n" + path;
      return false;
    }
    if (indexRevision.isEmpty() && !diskRevision.isEmpty()) {
      // Another opener initialized an empty directory before us.
      commitLock.reset();
      if (!loadItems(disk, dir, LibraryRead::Full, [this] { clearLibraryItems(); })) {
        error = "无法读取新建的目录：\n" + path;
        return false;
      }
      indexRevision = diskRevision;
      libraryLoaded = true;
      dirty = false;
      return true;
    }
    if (!QDir().mkpath(QDir(dir).filePath("entries"))) {
      error = "无法创建目录：\n" + QDir(dir).filePath("entries");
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
    for (int i = tree->entryCount() - 1; i >= 0; --i)
      firstStack.append({tree->entryAt(i), QString(), QString(), 1});
    QSet<Item *> seenFirst;
    while (!firstStack.isEmpty() && ok) {
      SaveNode node = firstStack.takeLast();
      if (!node.item || seenFirst.contains(node.item) ||
          node.depth > MaxTreeDepth || firstOrder.size() >= MaxNodes) {
        ok = false;
        break;
      }
      seenFirst.insert(node.item);
      node.id = static_cast<Entry *>(node.item)->id;
      firstOrder.append(node);
      for (int i = node.item->childCount() - 1; i >= 0; --i)
        firstStack.append(
            {node.item->child(i), QString(), node.id, node.depth + 1});
    }
    if (!ok) {
      error = "词条层级过深或存在循环引用。";
      return false;
    }
    int total = firstOrder.size();
    branch->forEachEntry([&](Item *) { ++total; });
    if (total > MaxNodes) {
      error = "词条总数超过限制。";
      return false;
    }
    for (const SaveNode &node : firstOrder) {
      QJsonObject rec = saveEntryFile(node.item, dir, pending, ok);
      if (!ok) {
        error = pending.error;
        return false;
      }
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
        entry.id = static_cast<Entry *>(entry.item)->id;
        QJsonObject rec = saveEntryFile(entry.item, dir, pending, ok);
        if (!ok) {
          error = pending.error;
          return false;
        }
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
      error = "词条层级过深或存在循环引用。";
      return false;
    }
    QSet<QString> removed;
    for (auto it = revisions.cbegin(); it != revisions.cend(); ++it) {
      if (pending.revisions.contains(it.key()))
        continue;
      removed.insert(it.key());
      if (!reserveFile(pending, it.key())) {
        error = "无法删除或重命名正在使用的文件：\n" + it.key();
        return false;
      }
    }
    const bool concurrent = diskRevision != indexRevision;
    if (concurrent && (!MdStore::mergeIndex(baseIndex, items, disk) ||
                       !loadItems(items, dir, LibraryRead::Validate))) {
      error = "其他窗口修改了同一处目录结构。当前编辑已保留。";
      return false;
    }
    if (concurrent) {
      // A path can have been reused by a different ID after a remote delete.
      for (const auto &value : std::as_const(items))
        removed.remove(value.toObject()["file"].toString());
    }
    const auto index = MdStore::indexText(items);
    if (!pending.batch.stage(path, index, error, &diskRevision) ||
        !pending.batch.commit(error))
      return false;
    QHash<QString, QString> renamed;
    for (auto it = pending.files.cbegin(); it != pending.files.cend(); ++it) {
      const auto before = RecentFiles::entryKey(it.key());
      it.key()->setData(0, EntryFile, it.value());
      it.key()->setData(0, EntryTitle, it.key()->text(0));
      static_cast<Entry *>(it.key())->bodyDirty = false;
      const auto after = RecentFiles::entryKey(it.key());
      if (!before.isEmpty() && before != after)
        renamed.insert(before, after);
    }
    for (const auto &file : std::as_const(removed)) {
      MdStore::removeEntry(QDir(dir), file, revisions.value(file));
      cacheRevisions.remove(MdStore::richFile(file));
    }
    if (snapshotValid)
      for (auto it = pending.locks.keyBegin(); it != pending.locks.keyEnd(); ++it)
        if (!removed.contains(*it))
          rememberCache(QDir(dir), *it);
    const auto current = activeFile();
    if (!current.isEmpty() && entryLocks.contains(current))
      pending.locks.insert(current, entryLocks.value(current));
    entryLocks.clear();
    if (pending.locks.contains(current))
      entryLocks.insert(current, pending.locks.value(current));
    pending.locks.clear();
    commitLock.reset();
    revisions = std::move(pending.revisions);
    dirty = structureDirty = false;
    clearDirtyMarks();
    if (concurrent) {
      refreshIndex(items, MdStore::hash(index));
    } else {
      indexRevision = MdStore::hash(index);
      baseIndex = items;
    }
    recent.reconcile(publicEntries(), renamed);
    updateAccess();
    return true;
  }
  enum class LibraryRead { Full, Legacy, Titles, Validate };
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
      static_cast<Entry *>(rec.item.get())->id = rec.id;
      rec.item->setData(0, Rich, rich);
      if (loadedRevisions.contains(rel))
        return false;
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
    if (mode == LibraryRead::Validate)
      return true;
    if (beforeAttach)
      beforeAttach();
    baseIndex = array;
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
  void filterRows(Item *item, bool parentHidden = false) {
    const bool hide = parentHidden || ((!privateView || markdownFileMode) && Tree::isPrivate(item));
    item->setHidden(hide);
    for (int i = 0; i < item->childCount(); ++i)
      filterRows(item->child(i), hide);
  }
  void filterTree(QTreeWidget *view) {
    for (int i = 0; i < view->topLevelItemCount(); ++i)
      filterRows(view->topLevelItem(i));
  }
  void watchPrivateRows(QTreeWidget *view) {
    // Detached second-column rows lose Qt's hidden state when reattached.
    connect(view->model(), &QAbstractItemModel::rowsInserted, this,
            [this, view](const QModelIndex &parent, int first, int last) {
      auto *root = parent.isValid() ? view->itemFromIndex(parent) : view->invisibleRootItem();
      for (int i = first; i <= last; ++i)
        filterRows(root->child(i), parent.isValid() && root->isHidden());
    });
    connect(view->model(), &QAbstractItemModel::dataChanged, this,
            [this, view](const QModelIndex &index, const QModelIndex &, const QList<int> &roles) {
      if (roles.contains(Private)) {
        auto *item = view->itemFromIndex(index);
        filterRows(item, item->parent() && item->parent()->isHidden());
      }
    });
    connect(view, &QTreeWidget::currentItemChanged, this, [view](Item *item, Item *previous) {
      if (hiddenEntry(item)) {
        QSignalBlocker block(view);
        view->setCurrentItem(hiddenEntry(previous) ? nullptr : previous);
      }
    });
  }
  void setPrivateView(bool on) {
    if (privateView == on)
      return;
    QList<QPointer<Diary>> windows;
    for (auto *widget : QApplication::topLevelWidgets())
      if (auto *window = dynamic_cast<Diary *>(widget))
        windows.append(window);
    // Commit edits before hiding a page. A failed formula edit or cancelled
    // save must leave the view available in every window.
    if (!on) {
      for (const auto &window : std::as_const(windows)) {
        if (!window)
          continue;
        const bool file = window->markdownFileMode && window->privateDocument(window->markdownFilePath);
        if ((file && !window->returnToLibrary()) ||
            (Tree::privateRoot(window->active) && !window->text->flushContent())) {
          text->fileActions().privateView->setChecked(true);
          return;
        }
        if (file)
          window->showRecent();
      }
    }
    privateView = on;
    for (const auto &window : std::as_const(windows))
      if (window)
        window->applyPrivateView();
  }
  void applyPrivateView() {
    const auto &files = text->fileActions();
    QSignalBlocker block(files.privateView);
    files.privateView->setChecked(privateView);
    privateIndicator->setVisible(privateView);
    files.exportArchive->setToolTip(privateView ? "导出全部词条" : "仅导出公开词条");
    text->setPrivateView(privateView);
    if (!privateView) {
      if (hiddenEntry(active)) {
        showRecent();
        if (hiddenEntry(active)) {
          // Even a failure to create the recent-page draft must hide the note.
          branch->showOwner(nullptr);
          tree->setCurrentItem(nullptr);
          select(nullptr);
        }
      }
      auto expired = [](const Location &loc) { return loc.wasPrivate; };
      past.removeIf(expired);
      future.removeIf(expired);
      updateNavigation();
    }
    filterTree(tree);
    filterTree(branch);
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
  void rememberExpansion(Item *item, bool expanded) {
    if (!restoringSelection && item->childCount() && RecentFiles::allowed(item))
      preferences().setValue(recent.expansionKey(static_cast<Entry *>(item)->id), expanded);
  }
  void restoreExpansion(QTreeWidget *view) {
    QSignalBlocker block(view);
    for (QTreeWidgetItemIterator it(view); *it; ++it) {
      auto *item = static_cast<Entry *>(*it);
      if (item->childCount())
        item->setExpanded(RecentFiles::allowed(item) &&
                          preferences().value(recent.expansionKey(item->id), view == tree).toBool());
    }
  }
  void showBranch(Item *owner) {
    branch->showOwner(owner);
    if (owner)
      restoreExpansion(branch);
  }
  void togglePrivateFolder(Item *item) {
    if (!privateView || !item)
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
    if (enable) {
      recent.reconcile(publicEntries());
      if (active == recentPage)
        showRecent();
    }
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
    tree->forEachEntry(add);
    branch->forEachEntry(add);
    return result;
  }
  bool returnToLibrary() {
    if (!markdownFileMode)
      return true;
    if (!confirmLeaveCurrentForOpen())
      return false;
    if (!libraryLoaded) {
      markdownFileMode = false;
      const bool ok = loadLibrary();
      markdownFileMode = true;
      if (!ok) {
        // Migration can fail after attaching the old entries. Keep the file
        // editor intact and start the next attempt with an empty tree.
        clearLibraryItems();
        dirty = false;
        return false;
      }
    }
    rememberView();
    fileLock.reset();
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
    updateAccess();
    if (autoSave)
      timer.start();
  }
  bool returnToFile() {
    if (!markdownFileMode || active != recentPage || !text->flushContent())
      return false;
    preferences().setValue("columns", split->saveState());
    restoreSidebars(true);
    if (!libraryLoaded)
      clearLibraryItems();
    text->showSource(fileView.raw);
    active = nullptr;
    text->setLinkPage(false);
    text->setAssetDirectory(markdownDraft ? markdownDraft->path()
                                         : QFileInfo(markdownFilePath).absolutePath());
    text->setPureMarkdownMode(filePure);
    text->load(markdownFileContent, markdownFileRich, fileEnding, std::move(fileHistory));
    updateAccess();
    text->restoreView(fileView);
    refreshReadOnly();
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
    if (libraryLoaded)
      recent.reconcile(entries);
    else if (QFileInfo::exists(path))
      MdStore::readIndex(path, index);
    notebooks.refresh();
    auto body = recent.markdown(entries, index, &recentLocations, &notebooks);
    if (body.isEmpty())
      body = "暂无最近的文件";
    // Use the regular document and undo history for this temporary row.
    recentPage->history.reset();
    recentPage->setData(0, Body, body);
    recentPage->setData(0, Rich, QString());
    {
      QSignalBlocker block(tree);
      tree->setCurrentItem(recentPage);
      tree->scrollToItem(recentPage);
    }
    branch->showOwner(nullptr);
    if (active == recentPage) {
      text->load(body, {});
      text->showSource(false);
      return;
    }
    if (markdownFileMode) {
      fileView = text->viewPosition();
      rememberView(fileView);
      filePure = text->isPureMarkdown();
      fileEnding = text->lineEndingName();
      fileHistory = text->takeHistory();
      // Preview the public index without reading entry bodies.
      if (!libraryLoaded) {
        loadItems(index, {}, LibraryRead::Titles);
        tree->sortAbout();
        restoreExpansion(tree);
      }
      restoreSidebars(false);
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
    revealEntry(item);
  }
  QString activeFile() const {
    return active && active != recentPage && !markdownFileMode
               ? active->data(0, EntryFile).toString() : QString();
  }
  void updateAccess() {
    const auto file = activeFile();
    const bool standalone = markdownFileMode && active != recentPage;
    const bool missingLock = standalone ? !markdownFilePath.isEmpty() && !fileLock
                                        : !file.isEmpty() && !entryLocks.contains(file);
    const bool readOnly = manualReadOnly || missingLock;
    if (readOnly != text->isReadOnly())
      bodyStamp = {};
    text->setReadOnly(readOnly);
    readOnlyAction->setChecked(readOnly);
    readOnlyIndicator->setVisible(readOnly);
    readOnlyAction->setEnabled(manualReadOnly || (standalone ? !markdownFilePath.isEmpty()
                                                             : active && active != recentPage));
    readOnlyAction->setToolTip(manualReadOnly ? "退出手动只读模式" :
                               missingLock ? "当前文件只读，点击重新获取写锁" : "保存并开启只读模式");
    if (standalone)
      updateMarkdownFileTitle();
    else
      setWindowTitle(active == recentPage ? "最近的文件 - Guidance" : "Guidance");
    for (auto *action : writeActions)
      action->setEnabled(!readOnly);
    const auto triggers = readOnly || markdownFileMode ? QAbstractItemView::NoEditTriggers :
        QAbstractItemView::DoubleClicked | QAbstractItemView::EditKeyPressed;
    tree->setEditTriggers(triggers);
    branch->setEditTriggers(triggers);
    branch->setDragDropMode(readOnly ? QAbstractItemView::NoDragDrop : QAbstractItemView::InternalMove);
    rollbackAction->setEnabled(!markdownFileMode && !readOnly && snapshotValid);
    refreshActions();
  }
  void invalidateSnapshot() {
    // An external version must never become the expected input for rollback.
    snapshotValid = false;
    rollbackAction->setEnabled(false);
  }
  bool refreshEntry(Item *item, bool *changed = nullptr) {
    const auto file = item->data(0, EntryFile).toString();
    QString body, rich;
    bool bom;
    QByteArray revision;
    if (!MdStore::readEntry(QFileInfo(path).absoluteDir(), file, body, rich, bom, revision))
      return false;
    if (revision == revisions.value(file) && rich == item->data(0, Rich).toString())
      return true;
    invalidateSnapshot();
    revisions.insert(file, revision);
    QSignalBlocker blockTree(tree), blockBranch(branch);
    item->setData(0, Body, body);
    item->setData(0, Rich, rich);
    item->setData(0, EntryBom, bom);
    static_cast<Entry *>(item)->history.reset();
    if (changed)
      *changed = true;
    return true;
  }
  bool refreshReadOnly() {
    if (!text->isReadOnly() || active == recentPage || (markdownFileMode && markdownFilePath.isEmpty()))
      return true;
    if (markdownFileMode) {
      const auto before = markdownRevision, style = fileStyle.revision;
      if (!readMarkdownFile(markdownFilePath, true))
        return false;
      if (before != markdownRevision || style != fileStyle.revision)
        text->reloadView(markdownFileContent, markdownFileRich, {}, true);
    } else if (active) {
      bool changed = false;
      if (!refreshEntry(active, &changed))
        return false;
      if (changed)
        text->reloadView(active->data(0, Body).toString(), active->data(0, Rich).toString(),
                         active->data(0, LineEnding).toString());
    }
    return true;
  }
  void toggleReadOnly() {
    QScopedValueRollback<bool> guard(busy, true);
    if (!text->isReadOnly()) {
      if (save()) {
        manualReadOnly = true;
        fileLock.reset();
        entryLocks.clear();
      }
    } else {
      // A failed lock attempt only restricts the current file.
      manualReadOnly = false;
      const auto file = activeFile();
      if (active == recentPage || (markdownFileMode ? markdownFilePath.isEmpty() : file.isEmpty())) {
        updateAccess();
        return;
      }
      const auto target = markdownFileMode ? markdownFilePath : QFileInfo(path).absoluteDir().filePath(file);
      auto handle = MdStore::tryWriteLock(target);
      if (handle && refreshReadOnly()) {
        if (markdownFileMode)
          fileLock = std::move(handle);
        else
          entryLocks.insert(file, handle);
      } else {
        QToolTip::showText(mapToGlobal(QPoint(width() / 2, 40)), "文件正在使用或无法读写，仍为只读模式。", this);
      }
    }
    updateAccess();
  }
  void refreshIndex(const QJsonArray &items, const QByteArray &revision) {
    const auto file = activeFile();
    const auto id = active ? static_cast<Entry *>(active)->id : QString();
    const bool recentVisible = active == recentPage;
    const auto before = revisions.value(file);
    const auto rich = active ? active->data(0, Rich).toString() : QString();
    const auto ending = active ? active->data(0, LineEnding).toString() : QString();
    QSignalBlocker blockTree(tree), blockBranch(branch);
    auto locks = entryLocks;
    if (!loadItems(items, QFileInfo(path).absolutePath(), LibraryRead::Full, [this] {
          active = nullptr;
          clearLibraryItems();
        }))
      return;
    invalidateSnapshot();
    libraryLoaded = true;
    indexRevision = revision;
    tree->sortAbout();
    if (recentVisible) {
      active = recentPage;
      tree->setCurrentItem(recentPage);
    } else {
      auto match = [&](Item *node) {
        if (static_cast<Entry *>(node)->id == id)
          active = node;
      };
      tree->forEachEntry(match);
      branch->forEachEntry(match);
      if (hiddenEntry(active)) {
        active = nullptr;
        text->load({}, {});
        showRecent();
      } else if (active) {
        const bool second = isSecondLevel(active);
        auto *owner = second ? itemOwner(active) : active;
        tree->setCurrentItem(owner);
        branch->showOwner(owner);
        if (second)
          branch->selectItem(active);
        if (activeFile() == file && locks.contains(file))
          entryLocks.insert(file, locks.value(file));
        if (file != activeFile() || before != revisions.value(file) || rich != active->data(0, Rich).toString() ||
            ending != active->data(0, LineEnding).toString())
          text->reloadView(active->data(0, Body).toString(), active->data(0, Rich).toString(),
                           active->data(0, LineEnding).toString());
      } else {
        text->load({}, {});
        text->setEnabled(false);
      }
    }
    // Setting the current row can open its parents, even with signals blocked.
    restoreExpansion(tree);
    restoreExpansion(branch);
    updateAccess();
  }
  void refreshFromDisk() {
    if (busy || QApplication::activeModalWidget() || QApplication::activePopupWidget() ||
        QApplication::mouseButtons() || text->editingFormula() ||
        tree->findChild<QLineEdit *>() || branch->findChild<QLineEdit *>())
      return;
    QScopedValueRollback<bool> guard(busy, true);
    if (libraryLoaded && !markdownFileMode && !dirty && indexStamp.update(path)) {
      QJsonArray items;
      QByteArray revision;
      if (!MdStore::readIndex(path, items, nullptr, &revision))
        indexStamp = {};
      else if (revision != indexRevision) {
        refreshIndex(items, revision);
        if (revision != indexRevision)
          indexStamp = {};
      }
    }
    if (!text->isReadOnly())
      return;
    const auto dir = QFileInfo(path).absoluteDir();
    const auto body = markdownFileMode ? markdownFilePath : dir.filePath(activeFile());
    const auto style = markdownFileMode ? body + ".html" : dir.filePath(MdStore::richFile(activeFile()));
    const bool bodyChanged = bodyStamp.update(body);
    if ((styleStamp.update(style) || bodyChanged) && !refreshReadOnly())
      bodyStamp = {};
  }
  void select(Item *item, Item *batchOrigin = nullptr, bool resume = true) {
    if (hiddenEntry(item))
      return;
    const bool changedItem = active != item;
    if (changedItem) {
      if (!text->flushContent()) {
        QSignalBlocker blockTree(tree), blockBranch(branch);
        const bool child = active && isSecondLevel(active);
        auto *owner = child ? itemOwner(active) : active;
        tree->setCurrentItem(owner);
        if (owner == recentPage)
          owner = nullptr;
        if (branch->owner() != owner)
          showBranch(owner);
        branch->setCurrentItem(child ? active : nullptr);
        return;
      }
      if (!batchOrigin && !markdownFileMode)
        rememberView();
      if (auto *entry = dynamic_cast<Entry *>(active)) {
        entry->history = text->takeHistory();
        if (active != batchOrigin && !entry->bodyDirty && entry->text(0) == entry->data(0, EntryTitle).toString())
          entryLocks.remove(activeFile());
      }
      if (active == recentPage) {
        text->setAssetDirectory(QFileInfo(path).absolutePath());
        recentDraft.reset();
      }
    }
    active = item;
    if (changedItem) {
      const bool temporary = item == recentPage;
      const auto file = activeFile();
      if (!file.isEmpty() && !entryLocks.contains(file)) {
        auto handle = manualReadOnly ? MdStore::WriteLock{} :
                                      MdStore::tryWriteLock(QFileInfo(path).absoluteDir().filePath(file));
        if (refreshEntry(item) && handle)
          entryLocks.insert(file, handle);
      }
      updateAccess();
      if (!batchOrigin && !temporary && RecentFiles::allowed(item))
        recent.visit(RecentFiles::entryKey(item, true));
      text->setLinkPage(temporary);
      text->setEnabled(item != nullptr);
      auto *entry = dynamic_cast<Entry *>(item);
      if (entry && !temporary)
        text->setParagraphTarget(documentIdentity());
      text->load(item ? item->data(0, Body).toString() : QString(),
                 item ? item->data(0, Rich).toString() : QString(),
                 item ? item->data(0, LineEnding).toString() : QString(),
                 entry ? std::move(entry->history) : nullptr);
      if (!batchOrigin && resume)
        restoreReadingView();
    }
    if (!batchOrigin)
      updatePrivateFolders();
  }
  QList<Item *> searchOrder(const QString &rootId, bool includePrivate) const {
    QList<Item *> order;
    const auto *excluded = includePrivate ? nullptr : Tree::privateRoot(active);
    // The second column is a detached forest, appended after the owner's
    // first-column children. Inorder visits the first child before its parent.
    auto walk = [&](auto &&self, Item *node) -> bool {
      if (!includePrivate && Tree::isPrivate(node)) {
        // Keep the starting position for next/previous after unchecking
        // private entries, without visiting the excluded branch.
        if (node == excluded)
          order.append(active);
        return false;
      }
      bool visited = false;
      auto child = [&](Item *next) {
        if (self(self, next) && !visited) {
          order.append(node);
          visited = true;
        }
      };
      for (int i = 0; i < node->childCount(); ++i)
        child(node->child(i));
      for (auto *next : branch->entries(node))
        child(next);
      if (!visited)
        order.append(node);
      return true;
    };
    // A subtree stays anchored at the original entry as matches change.
    if (rootId.isEmpty()) {
      for (int i = 0; i < tree->entryCount(); ++i)
        walk(walk, tree->entryAt(i));
    } else {
      for (auto *p = active; p; p = p->parent() ? p->parent() : itemOwner(p))
        if (static_cast<Entry *>(p)->id == rootId) {
          if (includePrivate || !Tree::privateRoot(p))
            walk(walk, p);
          break;
        }
    }
    return order;
  }
  Office::FileResult searchFiles(const Office::FileSearch &query) {
    Office::FileResult result;
    if (markdownFileMode || !active || active == recentPage || text->editingFormula())
      return result;
    QScopedValueRollback<bool> guard(busy, true);
    const auto order = searchOrder(query.rootId, privateView && query.includePrivate);
    auto *origin = active;
    int index = order.indexOf(origin);
    if (index < 0)
      return result;
    const bool backwards = query.backwards;
    for (int step = 1; step < order.size(); ++step) {
      index += backwards ? -1 : 1;
      if (index < 0 || index >= order.size()) {
        index = backwards ? order.size() - 1 : 0;
        result.wrapped = true;
      }
      auto *item = order.at(index);
      const bool title = query.target != Office::FileSearch::BodyOnly && query.pattern.contains(item->text(0));
      if (query.target == Office::FileSearch::TitlesOnly && !title)
        continue;
      const auto file = item->data(0, EntryFile).toString();
      if (!file.isEmpty() && !entryLocks.contains(file) && !refreshEntry(item)) {
        ++result.skipped;
        continue;
      }
      const bool body = (!title || backwards) &&
          text->containsMatch(item->data(0, Body).toString(), item->data(0, Rich).toString(), query);
      if (!body && !title)
        continue;
      if (query.replaceAll) {
        // Use the normal editor, lock, history and save path. Do not select
        // intermediate entries in the tree or add them to recent files.
        select(item, origin);
        if (active != item || text->isReadOnly()) {
          ++result.skipped;
          continue;
        }
        const int count = query.replaceAll();
        result.replacements += count;
        result.files += count > 0;
        continue;
      }
      const auto before = location();
      select(item, nullptr, false);
      if (active != item)
        break;
      QSignalBlocker blockTree(tree), blockBranch(branch);
      revealEntry(item);
      rememberJump(before);
      result.titleHit = title && !body;
      result.title = RecentFiles::pageTitle(item);
      if (result.title.isEmpty())
        result.title = "未命名";
      return result;
    }
    if (active != origin)
      select(origin, origin);
    return result;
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
    if (!owner || owner == recentPage || isSecondLevel(owner))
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
    if (text->isReadOnly() || !text->flushContent())
      return;
    if (parent && (parent == recentPage || isSecondLevel(parent) ||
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
    if (text->isReadOnly() || !text->flushContent())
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
    if (!item || markdownFileMode || text->isReadOnly() || item == recentPage || hiddenEntry(item))
      return;
    const bool second = isSecondLevel(item);
    // A first-level node owns a separate second tree, even when not shown.
    QList<Item *> owners, pending{item};
    QStringList files;
    int entries = 0;
    while (!pending.isEmpty()) {
      auto *node = pending.takeLast();
      if (!privateView && Tree::isPrivate(node)) {
        statusBar()->showMessage("请先开启私密视图，再删除包含私密词条的目录。", 4000);
        return;
      }
      const auto file = node->data(0, EntryFile).toString();
      if (!file.isEmpty())
        files.append(file);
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
    // Check every affected body before detaching anything, including hidden
    // branches. Keep reservations until this deletion is saved or discarded.
    PendingSave deletion;
    for (const auto &file : std::as_const(files))
      if (!reserveFile(deletion, file)) {
        deletion.locks.clear();
        QMessageBox::warning(this, "删除失败", "文件正在使用或不可写：\n" + file);
        return;
      }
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
      if ((!next || hiddenEntry(next)) && index > 0)
        next = list.value(index - 1);
      if (hiddenEntry(next))
        next = nullptr;
      if (isDescendantOf(active, item))
        select(next ? next : tree->currentItem());
      entryLocks.insert(deletion.locks);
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
    entryLocks.insert(deletion.locks);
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
    if (next == recentPage || hiddenEntry(next))
      next = nullptr;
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
    QSignalBlocker block(columnToggles[i]);
    columnToggles[i]->setChecked(visible);
    split->widget(i)->setVisible(visible);
    const auto label = QString(visible ? "隐藏" : "显示") +
                       (i == 0 ? "一级词条窗口" : "二级词条窗口");
    columnToggles[i]->setToolTip(label);
    columnToggles[i]->setAccessibleName(label);
  }
  void rememberColumnWidths() {
    const auto widths = split->sizes();
    for (int i = 0; i < 2; ++i)
      if (widths[i] > 0)
        columnWidths[i] = widths[i];
  }
  void fitSidebars(int reveal = -1) {
    // Use the requested widths, not the space freed by the previous collapse.
    // An explicit click can temporarily bring a pane back even in a narrow window.
    constexpr int editorWidth = 460;
    int available = split->contentsRect().width() - editorWidth;
    int widths[] = {0, 0, text->requestedOutlineWidth()};
    for (int i = 0; i < 2; ++i)
      if (columnRequested[i])
        widths[i] = columnWidths[i] + split->handleWidth();
    for (int width : widths)
      available -= width;
    for (int i = 0; i < 3 && available < 0; ++i) {
      if (i == reveal)
        continue;
      available += widths[i];
      widths[i] = 0;
    }
    for (int i = 0; i < 2; ++i) {
      const bool hidden = widths[i] == 0;
      if (split->widget(i)->isHidden() != hidden)
        showColumn(i, !hidden);
    }
    if (text->outlineVisible() != (widths[2] > 0))
      text->setOutlinePaneVisible(widths[2] > 0);
  }
  void restoreSidebars(bool file) {
    text->restoreOutline(file);
    tree->setEditTriggers(markdownFileMode ? QAbstractItemView::NoEditTriggers :
                          QAbstractItemView::DoubleClicked | QAbstractItemView::EditKeyPressed);
    filterTree(tree);
    backToFile->setVisible(!file && markdownFileMode);
    for (int i = 0; i < columnToggles.size(); ++i) {
      columnToggles[i]->setVisible(!file);
      columnRequested[i] = !file && preferences().value(columnToggles[i]->objectName(), true).toBool();
      showColumn(i, columnRequested[i]);
    }
    if (!file && !split->restoreState(preferences().value("columns").toByteArray()))
      split->setSizes({180, 160, 810});
    split->setHandleWidth(file ? 0 : style()->pixelMetric(QStyle::PM_SplitterWidth));
    if (isVisible()) {
      rememberColumnWidths();
      fitSidebars();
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
    if (!fileSidebars()) {
      for (int i = 0; i < 2; ++i) {
        columnRequested[i] = true;
        preferences().setValue(columnToggles[i]->objectName(), true);
      }
    }
    columnWidths[0] = 180;
    columnWidths[1] = 160;
    const int totalWidth = qMax(640, split->width());
    split->setSizes({180, 160, qMax(300, totalWidth - 340)});
    text->resetLayoutState();
    fitSidebars();
    text->syncToolbarChecks();
    text->refreshContext();
    text->matchMenuBarStyle();
    saveLayoutState();
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (watched == split && event->type() == QEvent::Resize) {
      auto *resize = static_cast<QResizeEvent *>(event);
      if (resize->oldSize().isValid() && resize->oldSize().width() != resize->size().width())
        fitSidebars();
    }
    // The context menu can open a different entry without moving our cursor
    // or taking its file lock in this window first.
    if (event->type() == QEvent::MouseButtonPress &&
        (watched == tree->viewport() || watched == branch->viewport()) &&
        static_cast<QMouseEvent *>(event)->button() == Qt::RightButton)
      return true;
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
    rememberColumnWidths();
    fitSidebars();
    text->matchMenuBarStyle();
    // The first visible layout determines line wrapping and scroll ranges.
    // Explicit fragment jumps run after show(), so they take precedence.
    if (std::exchange(firstShow, false))
      restoreReadingView();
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
    if (!inPlace)
      return openWindow(dir, {}, {}, {}, manualReadOnly);
    if (QFileInfo(path).absoluteDir() == QDir(dir)) {
      if (!returnToLibrary())
        return false;
      rememberNotebook();
      restoreLastEntry(false);
      return true;
    }
    if (!confirmLeaveCurrentForOpen())
      return false;
    const auto nextPath = dir + "/diary.json";
    QJsonArray items;
    QByteArray revision;
    bool legacy = false;
    const bool existing = QFileInfo::exists(nextPath);
    if (existing && !MdStore::readIndex(nextPath, items, &legacy, &revision)) {
      QMessageBox::critical(this, "读取失败", nextPath);
      return false;
    }
    // Retain the current tree and lock until every target entry is validated.
    const auto replace = [&] {
      timer.stop();
      Formula::flushAssets();
      rememberView();
      if (libraryLoaded) {
        if (!markdownFileMode && active != recentPage && !dirty)
          rememberLastEntry(active);
        removeSnapshot();
      }
      clearAllData();
      dirty = false;
      recentDraft.reset();
      fileLock.reset();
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
      switchToMarkdownFile({});
      showRecent();
      return false;
    }
    if (!finishLibraryLoad(existing))
      return false;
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
    // Other sessions may still have unsaved or undoable image references.
    const auto dirInfo = QFileInfo(path).absoluteDir();
    if (!dirInfo.entryList({".rollback-*"}, QDir::Dirs | QDir::Hidden).isEmpty())
      return;
    const QString assetsPath =
        QDir(QFileInfo(path).absolutePath()).filePath("assets");
    QDir assets(assetsPath);
    if (!assets.exists() || QFileInfo(assetsPath).isSymLink() ||
        QFileInfo(assetsPath).isJunction())
      return;
    QSet<QString> referenced;
    for (int i = 0; i < tree->entryCount(); ++i)
      collectItemAssetRefs(tree->entryAt(i), referenced);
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
    tree->clearEntries();
    revisions.clear();
    indexRevision.clear();
    baseIndex = {};
    entryLocks.clear();
    libraryLoaded = false;
    structureDirty = false;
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
    libraryLoaded = true;
    tree->sortAbout();
    restoreExpansion(tree);
    restoreLastEntry();
    dirty = false;
    clearDirtyMarks();
    return true;
  }
  bool rollbackToStartup() {
    if (text->isReadOnly() || !snapshotValid || !QFile::exists(snapshotDir() + "/diary.json"))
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
    expected.insert(cacheRevisions);
    expected.insert("diary.json", indexRevision);
    auto commitLock = MdStore::tryIndexLock(QDir(dir));
    if (!commitLock)
      error = "暂时无法写入目录，请重试。";
    PendingSave pending;
    auto affected = snapshotFiles;
    affected.unite(QSet<QString>(revisions.keyBegin(), revisions.keyEnd()));
    for (const auto &file : std::as_const(affected))
      if (!reserveFile(pending, file)) {
        error = "文件正在使用或不可写：" + file;
        break;
      }
    if (!commitLock || !error.isEmpty() ||
        !MdStore::snapshot(QDir(snap), QDir(dir), snapshotFiles, error, &expected)) {
      commitLock.reset();
      pending.locks.clear();
      if (autoSave)
        timer.start();
      QMessageBox::critical(this, "回滚失败", path + "\n" + error);
      return false;
    }
    for (auto it = revisions.cbegin(); it != revisions.cend(); ++it)
      if (!snapshotFiles.contains(it.key()))
        MdStore::removeEntry(QDir(dir), it.key(), it.value());
    pending.locks.clear();
    commitLock.reset();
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
      if (wasRecent && libraryLoaded)
        preferences().setValue(lastEntryKey(), ":recent");
      rememberView();
      preferences().sync();
      removeSnapshot();
      fileLock.reset();
      refreshTimer.stop();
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
    rememberView();
    preferences().sync();
    removeSnapshot();
    entryLocks.clear();
    refreshTimer.stop();
    Formula::flushAssets();
    // Images whose reference count has dropped to zero are kept for the
    // session so Ctrl+Z still works; finally release them on close.
    if (!text->isReadOnly())
      cleanupUnusedAssets();
  }

public:
  explicit Diary(const QString &dir, const QString &markdownFile = {})
      : path(dir + "/diary.json") {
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
    {
      const auto &files = text->fileActions();
      connect(files.recent, &QAction::triggered, this, [this] { visit([&] { showRecent(); }); });
      connect(files.privateView, &QAction::toggled, this, &Diary::setPrivateView);
      connect(files.newEntry, &QAction::triggered, this, [this] { addFirst(nullptr); });
      connect(files.save, &QAction::triggered, this, [this] {
        if (text->isReadOnly())
          return;
        if (active == recentPage)
          saveMarkdownFile(true);
        else
          save();
      });
      files.saveAs->setIcon(text->icon("M4 3h13l3 3v7M4 3v18h7M8 3v6h8V3M13 21l1-4 6-6 3 3-6 6z"));
      connect(files.saveAs, &QAction::triggered, this, [this] { saveMarkdownFile(true); });
      writeActions = {files.newEntry, files.save, files.saveAs, files.importArchive,
                      files.importHtml, files.importUrl, files.importEpub};
      readOnlyAction->setEnabled(false);
      connect(readOnlyAction, &QAction::triggered, this, &Diary::toggleReadOnly);
      connect(files.exportEpub, &QAction::triggered, this, [this] { exportEpubDialog(); });
      connect(files.exportArchive, &QAction::triggered, this, [this] { exportArchiveDialog(nullptr); });
      connect(files.importArchive, &QAction::triggered, this, [this] { importArchiveDialog(nullptr); });
      connect(files.importHtml, &QAction::triggered, this, [this] {
        const auto file = QFileDialog::getOpenFileName(this, "导入 HTML", {},
                                                       "网页 (*.html *.htm *.HTML *.HTM *.xhtml)");
        if (!file.isEmpty())
          importWebPage(QUrl::fromLocalFile(file));
      });
      connect(files.importUrl, &QAction::triggered, this, [this] {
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
      connect(files.importEpub, &QAction::triggered, this, [this] {
        const auto file = QFileDialog::getOpenFileName(this, "导入 EPUB", {}, "EPUB 电子书 (*.epub *.EPUB)");
        if (file.isEmpty())
          return;
        QString error;
        if (!importEpub(file, error))
          QMessageBox::warning(this, "导入失败", error);
      });
      files.autoSave->setChecked(autoSave);
      connect(files.autoSave, &QAction::toggled, this, [this](bool on) {
        autoSave = on;
        preferences().setValue("autoSave", on);
        preferences().sync();
        if (on)
          timer.start();
        else
          timer.stop();
      });
      connect(files.interval, &QAction::triggered, this, &Diary::configureAutoSaveInterval);
      connect(rollbackAction, &QAction::triggered, this, [this] { rollbackToStartup(); });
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
    auto column = [this](QWidget *content, int index) {
      auto *panel = new QWidget;
      auto *layout = new QVBoxLayout(panel);
      layout->setContentsMargins(0, 0, 0, 0);
      layout->setSpacing(0);
      auto *bar = new QToolBar;
      bar->setIconSize({16, 16});
      bar->setFixedHeight(43);
      bar->setStyleSheet(
          "QToolBar {border:none; padding: 0 1px; spacing:0px;}");
      auto *header = new QHBoxLayout;
      header->setSpacing(0);
      header->addWidget(bar, 1);
      auto *close = new QToolButton;
      close->setIcon(text->icon("M6 6l12 12M18 6L6 18"));
      close->setIconSize({16, 16});
      close->setAutoRaise(true);
      close->setToolTip(index == 0 ? "关闭词条" : "关闭二级词条");
      close->setAccessibleName(close->toolTip());
      header->addWidget(close);
      connect(close, &QToolButton::clicked, this, [this, index] { columnToggles[index]->setChecked(false); });
      layout->addLayout(header);
      layout->addWidget(content, 1);
      split->addWidget(panel);
      return bar;
    };
    auto *rootBar = column(left, 0);
    auto *childBar = column(branch, 1);
    split->addWidget(text);
    auto *format = text->toolbars().at(3);
    auto *columnButtons = new QWidget(format);
    auto *buttons = new QHBoxLayout(columnButtons);
    buttons->setContentsMargins(0, 0, 4, 0);
    buttons->setSpacing(2);
    format->insertWidget(format->actions().first(), columnButtons);
    auto *corner = new NavigationCorner(menuBar());
    auto *navigation = new QHBoxLayout(corner);
    navigation->setContentsMargins(0, 0, 0, 0);
    navigation->setSpacing(2);
    navigation->addStretch();
    backToFile = new QToolButton(corner);
    backToFile->setText("返回到当前文件");
    backToFile->setAutoRaise(true);
    backToFile->hide();
    navigation->addWidget(backToFile);
    connect(backToFile, &QToolButton::clicked, this, [this] { visit([&] { returnToFile(); }); });
    auto modeButton = [corner, navigation](QAction *action) {
      auto *button = new QToolButton(corner);
      button->setDefaultAction(action);
      button->setToolButtonStyle(Qt::ToolButtonTextOnly);
      button->setFocusPolicy(Qt::NoFocus);
      button->setAutoRaise(true);
      button->hide();
      navigation->addWidget(button);
      return button;
    };
    privateIndicator = modeButton(text->fileActions().privateView);
    readOnlyIndicator = modeButton(readOnlyAction);
    text->addModeIndicators(navigation);
    // Let the arrows set the row height. Mode labels need their natural
    // width, but not the extra vertical padding of a text tool button.
    for (auto *button : corner->findChildren<QToolButton *>(Qt::FindDirectChildrenOnly))
      button->setSizePolicy(QSizePolicy::Fixed, QSizePolicy::Ignored);
    for (auto *action : {previousView, nextView}) {
      const bool forward = action == nextView;
      action->setShortcut(QKeySequence(forward ? "Alt+Right" : "Alt+Left"));
      action->setToolTip(action->text() + " (" + action->shortcut().toString(QKeySequence::NativeText) + ")");
      action->setIcon(text->icon(forward ? "M4 12h16M13 5l7 7-7 7" : "M20 12H4M11 5l-7 7 7 7"));
      addAction(action);
      connect(action, &QAction::triggered, this, [this, forward] { travel(forward); });
      auto *button = new QToolButton(corner);
      button->setDefaultAction(action);
      button->setAutoRaise(true);
      button->setIconSize({16, 16});
      button->setFocusPolicy(Qt::NoFocus);
      navigation->addWidget(button);
    }
    menuBar()->setCornerWidget(corner, Qt::TopRightCorner);
    updateNavigation();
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
        columnRequested[i] = visible;
        preferences().setValue(key, visible);
        fitSidebars(visible ? i : -1);
      });
    }
    auto *outline = new QToolButton(columnButtons);
    outline->setObjectName("outlineVisible");
    outline->setAutoRaise(true);
    outline->setIconSize({16, 16});
    text->outlineAction()->setIcon(text->icon("M3 5h3m4 0h11M5 12h3m4 0h9M5 19h3m4 0h9"));
    outline->setDefaultAction(text->outlineAction());
    buttons->addWidget(outline);
    text->outlineToggled = [this](bool visible) { fitSidebars(visible ? 2 : -1); };
    connect(split, &QSplitter::splitterMoved, this, [this] { rememberColumnWidths(); });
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
      if (autoSave && dirty && !busy && !text->editingFormula() &&
          !QApplication::activeModalWidget() && !QApplication::activePopupWidget())
        save();
    });
    connect(&refreshTimer, &QTimer::timeout, this, &Diary::refreshFromDisk);
    for (auto *view : QList<QTreeWidget *>{tree, branch}) {
      connect(view, &QTreeWidget::itemExpanded, this, [this](Item *item) { rememberExpansion(item, true); });
      connect(view, &QTreeWidget::itemCollapsed, this, [this](Item *item) { rememberExpansion(item, false); });
    }
    if (autoSave)
      timer.start();
    watchPrivateRows(tree);
    watchPrivateRows(branch);
    connect(tree, &Tree::currentItemChanged, this, [this](Item *item) {
      if (markdownFileMode || hiddenEntry(item))
        return;
      visit([&] {
        if (item == recentPage)
          return showRecent();
        showBranch(item);
        select(item);
      });
    });
    connect(tree, &Tree::itemClicked, this, [this](Item *item) {
      if (item == recentPage || (QApplication::mouseButtons() & Qt::RightButton))
        return;
      if (markdownFileMode) {
        const auto key = RecentFiles::entryKey(item);
        QTimer::singleShot(0, this, [this, key] {
          if (active == recentPage)
            visit([&] { openRecentEntry(key); });
        });
        return;
      }
      branch->setCurrentItem(nullptr);
      select(item);
    });
    connect(branch, &QTreeWidget::currentItemChanged, this,
            [this](Item *item, Item *) {
              if (!hiddenEntry(item))
                visit([&] { select(item ? item : tree->currentItem()); });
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
    text->setupFileSearch([this] {
      return !markdownFileMode && active && active != recentPage
                 ? static_cast<Entry *>(active)->id : QString();
    }, [this] { return active ? active->text(0) : QString(); },
    [this] { return Tree::privateRoot(active) != nullptr; },
    [this](const Office::FileSearch &query) { return searchFiles(query); });
    applyPrivateView();
    text->touched = [this] {
      if (active == recentPage || text->isReadOnly())
        return;
      if (markdownFileMode) {
        markdownFileDirty = true;
        timer.stop();
        updateMarkdownFileTitle();
      } else {
        markDirtyItem(active);
        changed(false);
      }
    };
    text->edited = [this](const QString &body, const QString &rich) {
      if (text->isReadOnly())
        return;
      if (markdownFileMode && active != recentPage) {
        markdownFileContent = body;
        markdownFileRich = rich;
        markdownFileDirty = true;
        timer.stop();
        updateMarkdownFileTitle();
        return;
      }
      if (active) {
        QSignalBlocker blockTree(tree), blockBranch(branch);
        const auto ending = text->lineEndingName();
        const auto stored = active->data(0, LineEnding).toString();
        if (active != recentPage && (activeFile().isEmpty() || (stored == "CRLF") != (ending == "CRLF")))
          structureDirty = true;
        static_cast<Entry *>(active)->bodyDirty = true;
        active->setData(0, Body, body);
        active->setData(0, Rich, rich);
        active->setData(0, LineEnding, ending);
      }
      if (active == recentPage)
        return;
      markDirtyItem(active);
      changed(false);
    };
    auto *root = addAction("词条", QKeySequence::New, this, [this] { addFirst(nullptr); });
    root->setToolTip("新建词条");
    writeActions << root;
    text->activateLink = [this](const QString &href) { visit([&] { followLink(href); }); };
    text->cursorJumped = [this](const Editor::ViewPosition &view) {
      if (navigating || restoringSelection || !isVisible())
        return;
      auto before = location();
      if (before.view.sameView(view))
        return;
      before.view = view;
      pushLocation(before);
    };
    text->notebookPages = [this](QComboBox &pages) {
      const auto root = QFileInfo(path).absoluteDir();
      if (libraryLoaded) {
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
      if (active == recentPage) {
        const auto it = recentLocations.constFind(QUrl(href));
        if (it != recentLocations.cend())
          return it->label;
      }
      if (href.startsWith("guidance:"))
        return QString();
      if (href.startsWith('#'))
        return href;
      const auto url = documentLink(href, text->assetDirectory());
      if (!url.isLocalFile())
        return url.toDisplayString();
      if (!canOpenDocument(url.toLocalFile()))
        return QString();
      auto location = QDir::toNativeSeparators(url.toLocalFile());
      if (url.hasFragment())
        location += '#' + url.fragment(QUrl::FullyDecoded);
      return location;
    };
    text->setupOpenMarkdown([this] { openMarkdownFromDialog(); },
                            [this](const QString &name) { return canOpenDocument(name); });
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
    refreshActions = [this, child, leftChild, nested] {
      const bool writable = !markdownFileMode && !text->isReadOnly();
      child->setEnabled(writable && tree->currentEntry());
      leftChild->setEnabled(writable && tree->currentEntry());
      nested->setEnabled(writable && branch->current());
    };
    connect(tree, &Tree::currentItemChanged, this, [this] { refreshActions(); });
    connect(branch, &QTreeWidget::currentItemChanged, this, [this] { refreshActions(); });
    refreshActions();
    writeActions << addAction("保存", QKeySequence::Save, text->fileActions().save, &QAction::trigger);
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
                          "重命名", view, [this, view] {
                            if (view == tree && isSecondLevel(active))
                              branch->setCurrentItem(nullptr);
                            if (text->isReadOnly())
                              return;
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
        const bool enabled = !markdownFileMode && !text->isReadOnly() &&
                             (view == tree ? tree->currentEntry() : branch->current());
        rename->setEnabled(enabled);
        del->setEnabled(enabled);
        recursive->setEnabled(enabled);
      };
      connect(view->selectionModel(), &QItemSelectionModel::currentChanged,
              this, updateButtons);
      connect(tree, &Tree::currentItemChanged, this, updateButtons);
      connect(branch, &QTreeWidget::currentItemChanged, this, updateButtons);
      updateButtons();
      refreshActions = [previous = refreshActions, updateButtons] {
        previous();
        updateButtons();
      };
      view->setContextMenuPolicy(Qt::CustomContextMenu);
      connect(view, &QTreeView::customContextMenuRequested, this,
              [this, view, rename, del, recursive](QPoint p) {
                auto idx = view->indexAt(p);
                QMenu menu;
                Item *clicked =
                    view == tree
                        ? tree->itemFromIndex(idx)
                        : static_cast<Item *>(branch->itemFromIndex(idx));
                if (clicked == recentPage) {
                  menu.addAction("在新窗口中打开", this, [this] {
                    openWindow(QFileInfo(path).absolutePath(), {}, {}, ":recent", manualReadOnly);
                  });
                  menu.exec(view->viewport()->mapToGlobal(p));
                  return;
                }
                if (clicked) {
                  const auto id = static_cast<Entry *>(clicked)->id;
                  menu.addAction("在新窗口中打开", this, [this, id, clicked] {
                    if (!markdownFileMode && (clicked->data(0, Dirty).toBool() ||
                        clicked->data(0, EntryFile).toString().isEmpty()) && !save())
                      return;
                    openWindow(QFileInfo(path).absolutePath(), {}, {}, id, manualReadOnly);
                  });
                  menu.addSeparator();
                }
                if (markdownFileMode) {
                  if (clicked)
                    menu.exec(view->viewport()->mapToGlobal(p));
                  return;
                }
                const auto browse = menu.actions();
                const auto owner = view == tree ? clicked : tree->currentItem();
                if (view == tree) {
                  menu.addAction("新建词条", this,
                                 [this] { addFirst(nullptr); });
                  if (owner) {
                    menu.addAction("新建一级子词条", this, [this, owner] {
                      addFirst(owner);
                    });
                    menu.addAction("新建二级词条", this, [this, owner] {
                      tree->setCurrentItem(owner);
                      if (!text->isReadOnly())
                        addSecond(owner);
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
                    menu.addAction("新建子词条", this, [this, clicked] {
                      if (Item *owner = branch->owner())
                        addSecond(owner, clicked);
                    });
                  if (clicked) {
                    auto *privateAction = menu.addAction("私密文件夹");
                    privateAction->setEnabled(privateView);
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
                      lower->setEnabled(clicked->parent() || tree->entryCount() > 1);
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
                  for (auto *action : {rename, del, recursive})
                    menu.addAction(action->icon(), action->text(), this, [view, idx, action] {
                      view->setCurrentIndex(idx);
                      action->trigger();
                    });
                }
                if (text->isReadOnly())
                  for (auto *action : menu.actions())
                    if (!browse.contains(action) && !action->text().startsWith("导出"))
                      action->setEnabled(false);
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
    if (markdownFileMode || text->isReadOnly() || !text->flushContent()) {
      error = "请先回到词典并完成当前编辑。";
      return false;
    }
    Epub::Book book;
    if (!Epub::read(file, QFileInfo(path).absoluteDir(), book, error))
      return false;
    int total = 1;
    tree->forEachEntry([&](Item *) { ++total; });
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
      if (!isTreeOwner(owner) || hiddenEntry(owner)) {
        error = "请先选择一级词条。";
        return false;
      }
      auto section = [](Item *node, int parent) {
        return Epub::Section{node->text(0), node->data(0, Body).toString(),
                             node->data(0, Rich).toString(), parent};
      };
      book.front = section(owner, -1);
      std::function<void(Item *, int)> append = [&](Item *item, int parent) {
        if (hiddenEntry(item))
          return;
        const int index = book.chapters.size();
        book.chapters.append(section(item, parent));
        for (int n = 0; n < item->childCount(); ++n)
          append(item->child(n), index);
      };
      for (auto *item : branch->entries(owner))
        append(item, -1);
    }
    auto lock = MdStore::tryWriteLock(file);
    if (!lock) {
      error = "文件正在使用或不可写：\n" + file;
      return false;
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
    if (url.isLocalFile() && !canOpenDocument(url.toLocalFile()))
      return;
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
    auto lock = MdStore::tryWriteLock(file);
    if (!lock) {
      error = "文件正在使用或不可写：\n" + file;
      return false;
    }
    return EntryArchive::write(file, QFileInfo(path).absoluteDir(), tree, branch, source, privateView, error);
  }
  bool importArchive(const QString &file, Item *destination, QString &error) {
    if (text->isReadOnly()) {
      error = "只读模式";
      return false;
    }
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
    if (!hiddenEntry(selected))
      revealEntry(selected);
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
      if (hiddenEntry(oldChild))
        continue;
      Item *newChild = cloneEntryShallow(oldChild, nullptr);
      branch->appendEntry(newOwner, newChild, newParent);
      copySecondLevelChildren(oldChild, newOwner, newChild);
    }
  }
  Item *copySecondLevelEntry(Item *source, Item *newOwner,
                             Item *newParent) {
    if (!source || !newOwner || hiddenEntry(source))
      return nullptr;
    Item *copy = cloneEntryShallow(source, nullptr);
    branch->appendEntry(newOwner, copy, newParent);
    copySecondLevelChildren(source, newOwner, copy);
    return copy;
  }
  Item *copyFirstLevelSubtree(Item *source, Item *destinationParent) {
    if (!source || hiddenEntry(source))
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
          if (item == recentPage || hiddenEntry(item) || isDescendantOf(item, source))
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
          if (owner == recentPage || hiddenEntry(owner) || isDescendantOf(owner, source))
            continue;
          addRow(QString(qMax(0, depth), QChar(0x3000)) +
                     destinationTitle(owner) + QStringLiteral("（顶层）"),
                 owner, nullptr);
          std::function<void(Item *, int)> walkEntries =
              [&](Item *entry, int entryDepth) {
                if (!entry || hiddenEntry(entry) || isDescendantOf(entry, source))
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
    if (!owner || !entry || hiddenEntry(entry))
      return;
    if (tree->currentItem() != owner)
      tree->setCurrentItem(owner);
    if (branch->owner() != owner)
      showBranch(owner);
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
    QScopedValueRollback<bool> guard(restoringSelection, true);
    const auto saved = preferences().value(lastEntryKey()).toString();
    if (allowRecent && saved == ":recent") {
      showRecent();
      return;
    }
    Item *item = entryForFile(saved);
    if (!item)
      item = tree->entryAt(0);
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
    // Selecting a descendant can expand its ancestors in QTreeView.
    restoreExpansion(tree);
    restoreExpansion(branch);
  }
  bool migrateJson(const QDir &dir, const QJsonArray &items) {
    if (!MdStore::backupLegacy(dir, items))
      return false;
    Item *previous = entryForFile(preferences().value(lastEntryKey()).toString());
    changed();
    if (!save())
      return false;
    if (previous)
      rememberLastEntry(previous);
    return true;
  }
  static QJsonObject exportCommand(const QJsonObject &request, const QJsonArray &rows) {
    const auto dir = request["notebook"].toString();
    const auto file = QFileInfo(request["arg"].toString()).absoluteFilePath();
    const auto id = request["root"].toString();
    const bool epub = file.endsWith(".epub", Qt::CaseInsensitive);
    if ((!epub && !file.endsWith(".zip", Qt::CaseInsensitive)) || (epub && id.isEmpty()))
      return Cli::fail("请指定 ZIP 文件，或指定 EPUB 文件和 --root 一级词条ID。", 2);
    QScopedValueRollback<bool> view(privateView, request["private"].toBool());
    Diary book(dir);
    if (!book.loadItems(rows, dir))
      return Cli::fail("无法读取要导出的词条。");
    book.tree->sortAbout();
    auto *root = id.isEmpty() ? nullptr : book.entryById(id);
    if (!id.isEmpty() && (!root || hiddenEntry(root)))
      return Cli::missing();
    if (epub && isSecondLevel(root))
      return Cli::fail("EPUB 需要一级词条。", 2);
    QString error;
    if (!(epub ? book.exportEpub(file, root, error) : book.exportArchive(file, root, error)))
      return Cli::fail(error);
    return Cli::success({{"file", file}});
  }
  QJsonObject windowCommand(const QJsonObject &r) {
    const auto cmd = r["command"].toString(), arg = r["arg"].toString();
    const bool privacy = privateView && r["private"].toBool();
    const bool secret = currentPrivate();
    if (secret && !privacy)
      return cmd == "status" ? Cli::success({{"hidden", true}}) : Cli::missing();
    auto status = [this] {
      QJsonObject result{{"source", text->inSource()}, {"readOnly", text->isReadOnly()},
                         {"dirty", markdownFileMode ? markdownFileDirty : dirty}};
      if (markdownFileMode)
        result["file"] = markdownFilePath;
      else
        result["notebook"] = QFileInfo(path).absolutePath();
      if (active == recentPage)
        result["recent"] = true;
      else if (active) {
        result["id"] = static_cast<Entry *>(active)->id;
        result["title"] = active->text(0);
      }
      return Cli::success(result);
    };
    if (cmd == "status")
      return status();
    if (busy || navigating || QApplication::activeModalWidget() || QApplication::activePopupWidget() ||
        text->editingFormula() || tree->findChild<QLineEdit *>() || branch->findChild<QLineEdit *>())
      return Cli::fail("窗口正在编辑公式、标题或处理其他操作。", 4);
    QScopedValueRollback<bool> guard(busy, true);
    if (cmd == "open") {
      if (markdownFileMode)
        return Cli::fail("请指定日记本窗口。", 2);
      auto *target = entryById(arg);
      if (!target || (!privacy && Tree::privateRoot(target)))
        return Cli::missing();
      bool found = true;
      visit([&] {
        revealEntry(target);
        if (active == target && r.contains("anchor"))
          found = text->jumpToFragment(r["anchor"].toString());
      });
      if (active != target)
        return Cli::fail("无法切换词条。", 4);
      return found ? status() : Cli::fail("已打开词条，未找到锚点。", 3);
    }
    if (active == recentPage || (!markdownFileMode && !active))
      return Cli::fail("请先打开词条或文件。", 3);
    if (cmd == "source" || cmd == "render") {
      text->showSource(cmd == "source");
      return status();
    }
    auto cursor = text->editingCursor();
    if (cmd == "find") {
      SearchPattern pattern;
      pattern.set(arg, !r["exact"].toBool(), r["case-sensitive"].toBool());
      auto hit = pattern.find(cursor.document(), cursor.selectionEnd());
      if (hit.isNull())
        hit = pattern.find(cursor.document(), 0);
      if (hit.isNull())
        return Cli::fail("未找到文本。", 3);
      text->setEditingCursor(hit);
      return Cli::success({{"start", hit.selectionStart()}, {"end", hit.selectionEnd()},
                           {"selection", hit.selectedText()}});
    }
    if (cmd == "read" || r.contains("if-match")) {
      const auto body = text->currentMarkdown();
      const auto key = documentIdentity();
      const auto revision = QString::fromLatin1(MdStore::hash(key.toUtf8() + '\0' + body.toUtf8()));
      if (cmd == "read") {
        auto result = status();
        result["markdown"] = body;
        result["revision"] = revision;
        result["start"] = cursor.selectionStart();
        result["end"] = cursor.selectionEnd();
        result["selection"] = cursor.selectedText().replace(QChar::ParagraphSeparator, '\n');
        return result;
      }
      if (revision != r["if-match"].toString())
        return Cli::fail("窗口文档或正文版本已改变。", 4);
    }
    if (text->isReadOnly())
      return Cli::fail("当前文档只读。", 4);
    if (cmd == "save") {
      QString error;
      if (!save(&error))
        return Cli::fail(error.isEmpty() ? "无法保存。" : error, 4);
    } else if (cmd == "undo" || cmd == "redo") {
      if (!text->stepHistory(cmd == "redo"))
        return Cli::fail("没有可撤销或重做的编辑。", 3);
    } else if ((cmd == "insert" || cmd == "append") && r["text"].isString()) {
      if (cmd == "append")
        cursor.movePosition(QTextCursor::End);
      cursor.beginEditBlock();
      cursor.insertText(RawCode::normalized(r["text"].toString()));
      cursor.endEditBlock();
      text->setEditingCursor(cursor);
    } else {
      return Cli::fail("窗口命令无效。", 2);
    }
    return status();
  }
  static bool openWindow(const QString &dir, const QString &file, const QString &fragment = {},
                         const QString &entryId = {}, bool manualReadOnly = false) {
    auto *window = new Diary(dir, file);
    window->manualReadOnly = manualReadOnly;
    if (!window->start(entryId)) {
      delete window;
      return false;
    }
    window->setAttribute(Qt::WA_DeleteOnClose);
    window->show();
    window->text->jumpToFragment(fragment);
    Cli::listen(window, [window](const QJsonObject &r) { return window->windowCommand(r); });
    return true;
  }
  bool start(const QString &entryId = {}) {
    refreshTimer.start(750);
    if (!preferences().contains("originalNotebook"))
      preferences().setValue("originalNotebook", path);
    if (markdownFileMode)
      return switchToMarkdownFile(markdownFilePath);
    if (!loadLibrary())
      return false;
    if (entryId == ":recent") {
      showRecent();
    } else if (entryId.isEmpty()) {
      restoreLastEntry();
    } else {
      auto *target = entryById(entryId);
      if (hiddenEntry(target))
        return false;
      if (!target) {
        QMessageBox::warning(this, "打开失败", "该词条已不存在。");
        return false;
      }
      if (isSecondLevel(target))
        selectBranchEntry(itemOwner(target), target);
      else {
        tree->setCurrentItem(target);
        tree->scrollToItem(target);
      }
    }
    text->setFocus();
    return true;
  }
private:
  bool loadLibrary() {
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
    return finishLibraryLoad(QFileInfo::exists(path));
  }
  bool finishLibraryLoad(bool existing) {
    libraryLoaded = true;
    if (!existing) {
      create(tree->invisibleRootItem(), "今天");
      changed();
      if (!save())
        return false;
    }
    createStartupSnapshot();
    tree->sortAbout();
    restoreExpansion(tree);
    rememberNotebook();
    return true;
  }
};

int main(int argc, char **argv) {
  const bool cli = argc > 1 && QByteArrayView(argv[1]) == "--cli";
  // Keep Qt from interpreting literal input such as "--text -style" as a
  // toolkit option. CLI commands never connect to the desktop on Linux.
#ifdef Q_OS_LINUX
  if (cli)
    qputenv("QT_QPA_PLATFORM", "offscreen");
#endif
  int qtArgc = cli ? 1 : argc;
  QApplication app(qtArgc, argv);
  app.setApplicationName("Guidance");
  if (cli) {
    QStringList args;
#ifdef Q_OS_WIN
    int count = 0;
    auto **wide = CommandLineToArgvW(GetCommandLineW(), &count);
    for (int i = 1; i < count; ++i)
      args << QString::fromWCharArray(wide[i]);
    LocalFree(wide);
#else
    for (int i = 1; i < argc; ++i)
      args << QString::fromLocal8Bit(argv[i]);
#endif
    const auto code = Cli::run(args, resolveDataDirectory(), [](const QJsonObject &request) {
      dataDirectory() = request["notebook"].toString();
      return Cli::notebook(request, [](QString &body, const SourceFormat::Origins &origins) {
        body = SourceStyles::remapObjects(body, origins);
        if (origins.rich.isEmpty() || origins.runs.isEmpty())
          return QString();
        Editor editor;
        editor.setAssetDirectory(dataDirectory());
        return editor.sourceCache(body, origins);
      }, Diary::exportCommand);
    });
    Formula::shutdown();
    return code;
  }
#if QT_VERSION >= QT_VERSION_CHECK(6, 8, 0)
  app.styleHints()->setColorScheme(Qt::ColorScheme::Light);
#endif
  systemStyleName() = QApplication::style()->objectName();
#ifdef Q_OS_WIN
  app.setWindowIcon(QFileIconProvider().icon(QFileInfo(app.applicationFilePath())));
#endif
  initializePreferences(preferences());
  applyInterfaceStyle(preferences().value("style", "Fusion").toString());
  applyCursorBlink(preferences().value("cursorBlink", true).toBool());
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
