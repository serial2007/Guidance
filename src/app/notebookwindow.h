#pragma once
#include "storage/appcache.h"
#include "editor/editor.h"
#include "editor/documentprogress.h"
#include "app/tree.h"
#include "app/librarysearch.h"
#include "cli/query.h"
#include <QtConcurrent/QtConcurrentRun>
#include "storage/entryarchive.h"
#include "storage/epub.h"
#include "storage/mdstore.h"
#include "storage/durability.h"
#include "storage/fulltext.h"
#include "storage/portable.h"
#include "app/recent.h"
#include "app/filemanager.h"
#include "cli/cli.h"
#include "cli/documentcli.h"
#include <QProcess>
#include <QStringDecoder>
#include <QStringEncoder>
#include <QSet>
#include <vector>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#include <dwmapi.h>
#include <shellapi.h>
#include <shlwapi.h>
#endif

using MdStore::entryBaseName;
using MdStore::allocateEntryFile;

namespace FileChanges {
enum class State { Clean, Modified, ReadOnly, Conflict };
constexpr State state(bool readOnly, bool modified, bool conflict) {
  if (modified && conflict) return State::Conflict;
  if (readOnly) return State::ReadOnly;
  return modified ? State::Modified : State::Clean;
}
static_assert(state(false, true, true) == State::Conflict &&
              state(false, true, false) == State::Modified &&
              state(false, false, true) == State::Clean &&
              state(true, false, false) == State::ReadOnly);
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
  return file.isFile() && MdStore::supportedDocument(file.fileName());
}

class FolderFiles final : public QFileSystemModel {
public:
  using QFileSystemModel::QFileSystemModel;
  QVariant data(const QModelIndex &index, int role) const override {
    if (index.column() == 0 && role == Qt::DisplayRole && !isDir(index))
      return MdStore::documentTitle(fileName(index));
    return QFileSystemModel::data(index, role);
  }
};

class NavigationCorner final : public QWidget {
  QMenuBar *bar;
  QSize lastHint;

public:
  explicit NavigationCorner(QMenuBar *menu) : QWidget(menu), bar(menu) {}

protected:
  bool event(QEvent *event) override {
    const bool handled = QWidget::event(event);
    if (event->type() == QEvent::LayoutRequest && isVisible() &&
        (lastHint != sizeHint() || width() != sizeHint().width())) {
      // The bar can resize us while an indicator is briefly hidden, then
      // coalesce both visibility changes into a request with the old hint.
      lastHint = sizeHint();
      bar->setCornerWidget(this);
    }
    return handled;
  }
};

class NotebookWindow : public QMainWindow {
  LibrarySearch *librarySearch = nullptr;
  bool followingSearchHit = false;
  QWidget *sidebarEdge = nullptr;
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
  // Real revisions are always hex digests. Missing implicit pages have an empty revision.
  inline static const QByteArray Unloaded = "?";
  static constexpr int LazyThreshold = 512;
  QSet<QString> snapshotFiles, untouchedFiles;
  QHash<QString, QByteArray> cacheRevisions;
  QByteArray indexRevision, markdownRevision;
  QJsonArray baseIndex;
  QSet<QString> movedEntries;
  QString pendingActivePath;
  QHash<QString, MdStore::WriteLock> entryLocks;
  MdStore::WriteLock fileLock;
  bool manualReadOnly = false;
  inline static bool privateView = false;
  bool restoringSelection = false;
  bool restoreFailed = false;
  bool libraryLoaded = false;
  std::unique_ptr<AppCache::Snapshot> snapshot;
  QTimer timer, layoutTimer, refreshTimer;
  QAction *readOnlyAction = text->fileActions().readOnly;
  QToolButton *readOnlyIndicator = nullptr;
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
  } indexStamp, bodyStamp, styleStamp, directoryStamp;
  QHash<QString, FileStamp> atlasStamps;
  QFileSystemWatcher atlasWatcher;
  bool directoryChanged = false;
  QTimer directoryTimer;
  void scheduleDirectoryRefresh() {
    directoryChanged = true;
    directoryTimer.start();
  }
  void watchVisibleDirectory() {
    QString folder;
    if (libraryLoaded && !markdownFileMode && branch->owner() && !split->widget(1)->isHidden()) {
      const auto file = branch->owner()->data(0, EntryFile).toString();
      if (!file.isEmpty())
        folder = QFileInfo(QFileInfo(path).absoluteDir(), file).absolutePath();
    }
    const auto current = atlasWatcher.directories();
    for (const auto &name : current)
      if (name != folder)
        atlasWatcher.removePath(name);
    if (folder.isEmpty()) {
      directoryStamp = {};
      directoryChanged = false;
    } else {
      if (!current.contains(folder))
        atlasWatcher.addPath(folder);
      if (directoryStamp.update(folder))
        scheduleDirectoryRefresh();
    }
  }
  bool structureChanged() {
    bool changed = indexStamp.update(path);
    const auto dir = QFileInfo(path).absoluteDir();
    for (const auto &folder : {"main", MdStore::MetadataDir}) {
      const auto name = dir.filePath(folder);
      changed |= atlasStamps[name].update(name);
    }
    // The selected atlas inherits access flags from its ancestors.
    for (auto *owner = branch->owner(); owner; owner = owner->parent()) {
      const auto root = QFileInfo(dir, owner->data(0, EntryFile).toString()).absoluteDir();
      for (const auto &name : {MdStore::MetadataDir, "assets/guidance/README.md.json"}) {
        const auto file = root.filePath(name);
        changed |= atlasStamps[file].update(file);
      }
    }
    // An in-place WebDAV update need not change the directory timestamp.
    // Watch only the selected document and the chain it inherits from.
    if (active && isSecondLevel(active)) {
      const auto root = QFileInfo(dir, itemOwner(active)->data(0, EntryFile).toString()).absoluteDir();
      for (auto *node = active; node; node = node->parent()) {
        const auto rel = root.relativeFilePath(dir.absoluteFilePath(node->data(0, EntryFile).toString()));
        const auto file = root.filePath(QString(MdStore::MetadataDir) + "/" + rel + ".json");
        changed |= atlasStamps[file].update(file);
      }
    }
    return changed;
  }
  bool dirty = false;
  bool structureDirty = false;
  bool autoSave = true;
  QString styleWarning;
  QLabel *styleNotice = nullptr;
  bool snapshotValid = false;
  bool updatingDirtyMarkers = false;
  QAction *rollbackAction = text->fileActions().rollback;
  QList<QToolButton *> columnToggles;
  bool columnRequested[2] = {true, true};
  int columnWidths[2] = {180, 160};
  bool markdownFileMode = false;
  QString folderRoot;
  QTreeView *folderView = nullptr;
  QFileSystemModel *folderModel = nullptr;

  void selectFolderFile() {
    if (!folderView)
      return;
    const auto relative = QDir(folderRoot).relativeFilePath(markdownFilePath);
    if (markdownFilePath.isEmpty() || relative.startsWith("../") || QDir::isAbsolutePath(relative)) {
      folderView->setCurrentIndex({});
      return;
    }
    const auto index = folderModel->index(markdownFilePath);
    folderView->setCurrentIndex(index);
    folderView->scrollTo(index);
  }
  void setupFolder(QToolBar *bar) {
    auto *label = new QLabel("文件");
    label->setToolTip(QDir::toNativeSeparators(folderRoot));
    bar->addWidget(label);
    auto *create = bar->addAction(text->icon("M4 12h16M12 4v16"), "新建文件", this,
                                  [this] { newMarkdownFromDialog(); });
    create->setToolTip("新建文件");
    folderView->setRootIsDecorated(false);
    folderView->setItemsExpandable(false);
    folderView->setObjectName("folderFiles");
    folderView->setAccessibleName("文件");
    folderView->setHeaderHidden(true);
    folderView->setEditTriggers(QAbstractItemView::NoEditTriggers);
    folderView->setUniformRowHeights(true);
    folderModel = new FolderFiles(folderView);
    folderModel->setFilter(QDir::Files | QDir::NoDotAndDotDot | QDir::NoSymLinks);
    folderModel->setNameFilterDisables(false);
    folderModel->setNameFilters(MdStore::documentFilters());
    folderView->setModel(folderModel);
    folderView->setRootIndex(folderModel->setRootPath(folderRoot));
    for (int col = 1; col < folderModel->columnCount(); ++col)
      folderView->hideColumn(col);
    folderView->setSortingEnabled(true);
    folderView->sortByColumn(0, Qt::AscendingOrder);
    auto open = [this](const QModelIndex &index) {
      const auto info = folderModel->fileInfo(index);
      if (!internalDocument(info) || info.isSymLink() || info.isJunction())
        return;
      const auto file = info.canonicalFilePath();
      if (!AppCache::samePath(file, markdownFilePath) || active == recentPage)
        visit([&] { openMarkdownPath(file); });
      selectFolderFile();
    };
    connect(folderView, &QTreeView::clicked, this, open);
    connect(folderView, &QTreeView::activated, this, open);
    folderView->setContextMenuPolicy(Qt::CustomContextMenu);
    connect(folderView, &QTreeView::customContextMenuRequested, this, [this](QPoint pos) {
      const auto index = folderView->indexAt(pos);
      if (!index.isValid())
        return;
      QMenu menu;
      FileManager::addRevealAction(menu, this, folderModel->filePath(index));
      menu.exec(folderView->viewport()->mapToGlobal(pos));
    });
  }
  bool markdownUiConfigured = false;
  bool markdownFileDirty = false, dirtyBeforeInput = false;
  bool markdownConflict = false;
  QString markdownFilePath;
  std::unique_ptr<QTemporaryDir> markdownDraft;
  std::unique_ptr<QTemporaryDir> recentDraft;
  QString markdownFileContent, markdownFileRich;
  // A view cache can change before Save. Keep the actual disk snapshot separate.
  QString savedSource, savedEnding;
  QByteArray savedBytes;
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
      return kind == other.kind && AppCache::samePath(index, other.index) &&
             AppCache::samePath(target, other.target);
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
    snapshotFiles.clear();
    untouchedFiles.clear();
    cacheRevisions.clear();
    snapshotValid = false;
    if (rollbackAction)
      rollbackAction->setEnabled(false);
  }
  void rememberCache(const QDir &dir, const QString &file, bool fromSnapshot = false) {
    const auto name = MdStore::richFile(file);
    QByteArray bytes;
    if (MdStore::readBytes(dir.filePath(fromSnapshot ? MdStore::richFile(MdStore::snapshotName(file)) : name), bytes))
      cacheRevisions.insert(name, MdStore::hash(bytes));
    else
      cacheRevisions.remove(name);
  }
  bool createStartupSnapshot() {
    removeSnapshot();
    const auto root = AppCache::directory("rollback");
    if (root.isEmpty())
      return false;
    AppCache::reapSnapshots(QDir(root));
    snapshot = std::make_unique<AppCache::Snapshot>(QDir(root), QFileInfo(path).absoluteDir());
    const QString snap = snapshotDir();
    if (snap.isEmpty()) {
      removeSnapshot();
      return false;
    }
    QString error;
    snapshotFiles = QSet<QString>(revisions.keyBegin(), revisions.keyEnd());
    for (auto it = revisions.cbegin(); it != revisions.cend(); ++it)
      if (it.value().isEmpty() || it.value() == Unloaded) {
        snapshotFiles.remove(it.key());
        if (it.value() == Unloaded)
          untouchedFiles.insert(it.key());
      }
    snapshotFiles.unite(MdStore::metadataFiles(QFileInfo(path).absoluteDir(), baseIndex));
    if (!MdStore::snapshot(QFileInfo(path).absoluteDir(), QDir(snap), snapshotFiles, error)) {
      removeSnapshot();
      return false;
    }
    snapshotValid = true;
    for (const auto &file : std::as_const(snapshotFiles))
      rememberCache(QDir(snap), file, true);
    if (rollbackAction)
      rollbackAction->setEnabled(true);
    return true;
  }
  // Capture large-library bodies only on the first write, while holding their locks.
  void snapshotBeforeWrite(const QString &file) {
    if (!snapshotValid || !untouchedFiles.contains(file))
      return;
    QString error;
    const auto dir = QFileInfo(path).absoluteDir();
    if (!MdStore::snapshot(dir, QDir(snapshotDir()), {file}, error, nullptr, true)) {
      invalidateSnapshot();
      return;
    }
    untouchedFiles.remove(file);
    snapshotFiles.insert(file);
    rememberCache(QDir(snapshotDir()), file, true);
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
        dir.entryList(MdStore::documentFilters() + QStringList{"*.html"}, QDir::Files | QDir::NoSymLinks);
    for (const QString &name : files) {
      QFile file(dir.filePath(name));
      if (!file.open(QIODevice::ReadOnly))
        continue;
      collectRichAssetRefs(QString::fromUtf8(file.readAll()), refs);
    }
  }

  struct PendingSave {
    MdStore::SaveBatch batch;
    QSet<QString> used;
    QHash<QString, QByteArray> revisions;
    QHash<Item *, QString> files;
    QHash<QString, MdStore::WriteLock> locks;
    QString error;
    bool currentOnly = false;
    QSet<Item *> deferred;
    QHash<Item *, QPair<QString, QString>> relocated;
    QSet<QString> folders;
    QHash<QString, QByteArray> renamedStyles;
    QSet<QString> movedFrom;
    QHash<QString, QByteArray> overwrites;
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
    auto *parent = item->parent() ? item->parent() : itemOwner(item);
    const bool atlas = !isSecondLevel(item);
    QString home;
    if (atlas) {
      const bool keep = storedFile.endsWith("/README.md") &&
                        (storedTitle == title || !item->data(0, Mount).toString().isEmpty());
      home = keep ? storedFile : MdStore::allocateAtlas(QDir(dir), entryBaseName(title), pending.used);
    }
    const auto folder = atlas ? QFileInfo(home).path()
                              : MdStore::childFolder(pending.files.value(parent), !item->parent());
    if (!pending.folders.contains(folder)) {
      if (!pending.batch.prepareDirectory(QDir(dir), folder)) {
        pending.error = "无法创建目录：" + folder;
        ok = false;
        return {};
      }
      pending.folders.insert(folder);
      for (const auto &name : QDir(QDir(dir).filePath(folder)).entryList(QDir::AllEntries | QDir::Hidden))
        pending.used.insert((folder + "/" + name).toCaseFolded());
    }
    const bool same = storedTitle == title && QFileInfo(storedFile).path() == folder;
    const bool ownPath = !atlas && QFileInfo(storedFile).path() == folder;
    if (ownPath)
      pending.used.remove(storedFile.toCaseFolded());
    const auto rel = atlas ? home : same ? storedFile : allocateEntryFile(entryBaseName(title), pending.used, folder, storedFile);
    if (ownPath)
      pending.used.insert(storedFile.toCaseFolded());
    pending.used.insert(rel.toCaseFolded());
    const QString absolute = QDir(dir).filePath(rel);
    if (storedFile != rel && !ensureLoaded(item)) {
      ok = false;
      pending.error = "无法读取待移动的正文：" + storedFile;
      return {};
    }
    auto revision = pending.overwrites.value(rel, revisions.value(rel));
    QString error;
    const auto *entry = static_cast<Entry *>(item);
    const bool conflict = entry->externalConflict && !pending.overwrites.contains(storedFile);
    const bool defer = entry->bodyDirty && (conflict || (pending.currentOnly && item != active));
    if (defer)
      pending.deferred.insert(item);
    const bool implicit = !atlas && !storedFile.isEmpty() && revisions.value(storedFile).isEmpty() &&
                          !static_cast<Entry *>(item)->bodyDirty;
    const bool write = !implicit && (storedFile != rel || revision.isEmpty() ||
                                     (!defer && static_cast<Entry *>(item)->bodyDirty));
    if (conflict && write) {
      pending.error = "请先处理文件冲突再移动该词条：" + storedFile;
      ok = false;
      return {};
    }
    QString body = item->data(0, Body).toString(), rich = item->data(0, Rich).toString();
    bool bom = item->data(0, EntryBom).toBool();
    if (defer && write) {
      body.clear();
      rich.clear();
      QByteArray old;
      if (!storedFile.isEmpty() && !revisions.value(storedFile).isEmpty() &&
          !MdStore::readEntry(QDir(dir), storedFile, body, rich, bom, old)) {
        pending.error = "无法保留未保存的正文：" + storedFile;
        ok = false;
        return {};
      }
    }
    // Renaming in place needs no link rebasing or legacy style migration.
    // The stored source, including its original line endings, is authoritative.
    const bool renameOnly = write && storedFile != rel && !revisions.value(storedFile).isEmpty() &&
                            QFileInfo(storedFile).path() == folder &&
                            (defer || !static_cast<Entry *>(item)->bodyDirty);
    if (write && storedFile != rel && !renameOnly) {
      if (!revisions.value(storedFile).isEmpty() && static_cast<Entry *>(item)->bodyDirty) {
        QByteArray old;
        if (!MdStore::readBytes(QDir(dir).filePath(storedFile), old) ||
            MdStore::hash(old) != pending.overwrites.value(storedFile, revisions.value(storedFile))) {
          pending.error = "正文已被外部修改：" + storedFile;
          ok = false;
          return {};
        }
      }
      const QDir from(entryBase(item)), to = QFileInfo(absolute).absoluteDir();
      auto draft = item->data(0, Body).toString();
      auto styled = item->data(0, Rich).toString();
      if (!storedFile.isEmpty() && !static_cast<Entry *>(item)->bodyDirty && !styled.isEmpty() &&
          !MdStore::readFileStyle(QDir(dir).filePath(storedFile), revisions.value(storedFile)).html.isEmpty() &&
          !MdStore::mergeLegacy(draft, styled, pending.error)) {
        ok = false;
        return {};
      }
      if (!MdStore::copyAssets(from, to, draft, pending.error) ||
          (defer && !MdStore::copyAssets(from, to, body, pending.error))) {
        ok = false;
        return {};
      }
      MdStore::rebaseLinks(draft, from, to);
      MdStore::rebaseLinks(styled, from, to, true);
      if (draft != item->data(0, Body).toString() || styled != item->data(0, Rich).toString())
        pending.relocated.insert(item, {draft, styled});
      if (defer) {
        MdStore::rebaseLinks(body, from, to);
        MdStore::rebaseLinks(rich, from, to, true);
      } else {
        body = draft;
        rich = styled;
      }
    }
    if (write && !reserveFile(pending, rel)) {
      pending.error = "文件正在使用或不可写：\n" + absolute;
      ok = false;
      return {};
    }
    if (write)
      snapshotBeforeWrite(rel);
    const auto &published = static_cast<Entry *>(item)->pendingVersion;
    if (write && !defer && storedFile == rel && static_cast<Entry *>(item)->bodyDirty &&
        (!published || published->text() != body)) {
      pending.error = "正文与提交版本不一致：" + absolute;
      ok = false;
      return {};
    }
    if (write && !pending.batch.stageEntry(QDir(dir), rel,
                             published && published->text() == body ? *published : SourceEdit::Edit::imported(body), bom,
                             revision, error)) {
      pending.error = absolute + "\n" + error;
      ok = false;
      return {};
    }
    if (renameOnly) {
      const QDir book(dir);
      const auto source = book.filePath(storedFile);
      if (!reserveFile(pending, storedFile) || !MdStore::safeParents(book, storedFile) ||
          revision != revisions.value(storedFile)) {
        pending.error = "原词条正在使用或内容已变化：" + source;
        ok = false;
        return {};
      }
      // Carry only a validated, matching companion. Reserve the absence
      // of the destination even when no style is moved, to catch races.
      QByteArray bytes;
      const auto name = MdStore::richFile(storedFile);
      const auto style = MdStore::readBytes(book.filePath(name), bytes)
                           ? MdStore::decodeFileStyle(bytes, revision) : MdStore::FileStyle{};
      const bool valid = !style.html.isEmpty();
      const QByteArray absent;
      if (snapshotValid && (snapshotFiles.contains(storedFile) || cacheRevisions.contains(name)) &&
          cacheRevisions.value(name) != style.revision) {
        pending.error = "配套 HTML 已被外部修改：" + name;
        ok = false;
        return {};
      }
      if (!pending.batch.stageAuxiliary(MdStore::richFile(absolute), valid ? std::optional<QByteArray>(bytes) : std::nullopt,
                               pending.error, &absent)) {
        ok = false;
        return {};
      }
      pending.renamedStyles.insert(storedFile, style.revision);
    }
    if (!storedFile.isEmpty() && storedFile != rel) pending.movedFrom.insert(storedFile);
    pending.files.insert(item, rel);
    pending.revisions.insert(rel, revision);
    QJsonObject record{{"title", title}, {"file", rel}};
    if (implicit)
      record["implicit"] = true;
    if (item->data(0, EntryReadOnly).toBool())
      record["readOnly"] = true;
    if (!item->data(0, Mount).toString().isEmpty())
      record["mount"] = item->data(0, Mount).toString();
    return record;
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
    if (librarySearch)
      librarySearch->invalidate();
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
  Entry *currentEntry() const {
    return !markdownFileMode && active && active != recentPage ? static_cast<Entry *>(active) : nullptr;
  }
  bool currentConflict() const {
    if (active == recentPage)
      return false;
    return markdownFileMode ? markdownConflict : currentEntry() && currentEntry()->externalConflict;
  }
  QString currentBodyPath() const {
    if (active == recentPage) return {};
    if (markdownFileMode) return markdownFilePath;
    const auto rel = activeFile();
    return rel.isEmpty() ? QString() : QFileInfo(path).absoluteDir().absoluteFilePath(rel);
  }
  void updateRevealAction(bool checkDisk = false) {
    auto *action = text->fileActions().revealCurrent;
    const auto file = currentBodyPath();
    const auto tip = QDir::toNativeSeparators(file);
    // Do not poll the filesystem during typing. Recheck when opening the
    // menu, including after Save As or an external move.
    if (!checkDisk && action->statusTip() == tip) return;
    action->setStatusTip(tip);
    action->setEnabled(!file.isEmpty() && QFileInfo(file).isFile());
  }
  void updateContentTitle(bool editing = false) {
    updateRevealAction();
    text->fileActions().resolveConflict->setVisible(currentConflict());
    if (active == recentPage) {
      setWindowTitle("最近的文件 - Guidance");
      return;
    }
    if (!markdownFileMode && !active) {
      setWindowTitle("Guidance");
      return;
    }
    QString title = markdownFileMode ? QFileInfo(markdownFilePath).fileName() : currentDocumentTitle();
    if (title.isEmpty())
      title = "未命名";
    const bool modified = markdownFileMode ? markdownFileDirty :
        editing || text->hasPendingEdits() || currentEntry()->bodyDirty ||
        active->text(0) != active->data(0, EntryTitle).toString();
    switch (FileChanges::state(text->isReadOnly(), modified, currentConflict())) {
    case FileChanges::State::ReadOnly: title += " (只读)"; break;
    case FileChanges::State::Conflict: title += " (冲突)"; break;
    case FileChanges::State::Modified: title += "*"; break;
    case FileChanges::State::Clean: break;
    }
    setWindowTitle(title + " - Guidance");
  }
  // The application lock only coordinates Guidance writers. The version
  // checked here also protects against other programs replacing the file.
  struct ExternalChange {
    QString file;
    QByteArray revision;
    bool readable;
  };
  std::optional<ExternalChange> externalChange(Entry *entry) {
    const auto rel = entry ? entry->data(0, EntryFile).toString() : markdownFilePath;
    if (rel.isEmpty())
      return {};
    const auto file = entry ? QFileInfo(path).absoluteDir().filePath(rel) : rel;
    const auto expected = entry ? revisions.value(rel) : markdownRevision;
    const QFileInfo info(file);
    QByteArray bytes;
    const bool missing = !info.exists() && !info.isSymLink() && !info.isJunction();
    const bool readable = !missing && MdStore::readBytes(file, bytes);
    const auto actual = readable ? MdStore::hash(bytes) : QByteArray();
    auto &conflict = entry ? entry->externalConflict : markdownConflict;
    conflict = actual != expected || (!readable && !missing);
    if (!entry || entry == active)
      updateContentTitle();
    if (!conflict)
      return {};
    return ExternalChange{file, actual, readable || missing};
  }
  enum class Resolution { Reload, Overwrite, Cancel };
  Resolution askConflict(const ExternalChange &change) {
    QMessageBox box(QMessageBox::Warning, "文件冲突",
        "文件已被外部修改，当前编辑尚未保存。\n" + QDir::toNativeSeparators(change.file),
        QMessageBox::NoButton, this);
    box.setTextFormat(Qt::PlainText);
    box.setInformativeText("重新加载将放弃本地编辑。覆盖将用当前内容替换磁盘版本。");
    auto *reload = box.addButton("重新加载", QMessageBox::ActionRole);
    auto *overwrite = box.addButton("覆盖", QMessageBox::DestructiveRole);
    auto *cancel = box.addButton("取消", QMessageBox::RejectRole);
    box.setDefaultButton(cancel);
    box.setEscapeButton(cancel);
    reload->setEnabled(change.readable && !change.revision.isEmpty());
    overwrite->setEnabled(change.readable);
    box.exec();
    if (box.clickedButton() == reload) return Resolution::Reload;
    if (box.clickedButton() == overwrite) return Resolution::Overwrite;
    return Resolution::Cancel;
  }
  bool commitDocuments(MdStore::SaveBatch &batch, QString &error) {
    DocumentProgress::Scope progress("正在保存文档…", 0, this);
    return batch.commit(error, progress.bytes("正在写入文档…"), progress.bytes("正在核对磁盘版本…"));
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
    text->flushContent();
    // Viewing or switching modes alone must not migrate inline styles or
    // replace a companion file, even on an explicit Save.
    if (!saveAs && !markdownFileDirty && !markdownFilePath.isEmpty())
      return reloadFile() || fail("无法刷新文件，已保留当前内容。");
    const bool savingFile = markdownFileMode && active != recentPage;
    QString target = savingFile ? markdownFilePath : QString();
    if (saveAs || target.isEmpty()) {
      if (failure)
        return fail("请先为文件指定保存位置。");
      const QFileInfo original(target);
      QFileDialog dialog(this, saveAs ? "另存为" : "保存 Markdown 文件",
                         target.isEmpty() ? (folderView ? folderRoot : QDir::homePath()) : original.absolutePath(),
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
    DocumentProgress::Scope encode("正在编码文档…", 3, this);
    auto version = text->fileVersion();
    auto content = version.text();
    if (savingFile && !fileStyle.html.isEmpty() && (!markdownFileDirty || text->inSource())) {
      QString reason;
      if (!MdStore::mergeLegacy(content, markdownFileRich, reason))
        return fail(reason);
    }
    encode.set(1);
    Formula::flushAssets();
    encode.set(2);
    const bool bom = savingFile ? markdownBom : active && active->data(0, EntryBom).toBool();
    const auto encoding = savingFile ? fileEncoding : QStringConverter::Utf8;
    if (content != version.text())
      version = SourceEdit::Edit::imported(content); // Explicit legacy format migration.
    const auto payload = version.encode(encoding, bom,
        savingFile && content == savedSource ? &savedBytes : nullptr);
    encode.close();
    if (!payload)
      return fail("文本编码失败。");
    const auto &data = payload->bytes();
    MdStore::SaveBatch batch;
    QString error;
    const bool newTarget = markdownFilePath.isEmpty() || QFileInfo(target) != QFileInfo(markdownFilePath);
    if (documentFlag(target, EntryReadOnly))
      return fail("词条已设为只读。请在笔记本中解除保护。");
    auto targetLock = newTarget ? MdStore::tryWriteLock(target) : fileLock;
    if (!targetLock)
      return fail("文件正在使用或不可写：\n" + target);
    auto expected = markdownRevision;
    if (!newTarget) {
      if (const auto change = externalChange(nullptr)) {
        if (failure)
          return fail("文件已被外部修改，请在窗口中处理冲突。");
        switch (askConflict(*change)) {
        case Resolution::Cancel: return false;
        case Resolution::Reload:
          return reloadFile(true) || fail("无法重新加载，已保留当前编辑。");
        case Resolution::Overwrite:
          // Approval applies only to the exact version shown by the prompt.
          expected = change->revision;
          break;
        }
      }
    }
    if (newTarget) {
      const QDir source(text->assetDirectory());
      const auto destination = QFileInfo(target).absoluteDir();
      QSet<QString> refs;
      if (savingFile) {
        collectRichAssetRefs(markdownFileRich, refs);
        refs.removeIf(AppCache::legacyFormula);
      }
      for (const auto &asset : MdStore::imageAssets(content)) {
        const auto name = QUrl(asset).path();
        if (name.startsWith("assets/") && name.lastIndexOf('/') == 6 &&
            !name.contains('\\') && !name.contains(':'))
          refs.insert(name);
      }
      DocumentProgress::Scope assets("正在复制文档图片…", refs.size(), this);
      int copied = 0;
      for (const auto &name : refs) {
        assets.set(copied++);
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
        if (image.error() != QFile::NoError || !batch.stageAuxiliary(path, bytes, error, &expected)) {
          QMessageBox::critical(this, "保存失败", error.isEmpty() ? image.errorString() : error);
          return false;
        }
      }
    }
    const auto revision = MdStore::hash(data);
    auto prior = newTarget ? MdStore::FileStyle{} : fileStyle;
    if (newTarget && QFileInfo::exists(MdStore::richFile(target))) {
      QByteArray old;
      if (MdStore::readBytes(target, old))
        prior = MdStore::readFileStyle(target, MdStore::hash(old));
    }
    if (!batch.stage(target, *payload, error, newTarget ? nullptr : &expected) ||
        (savingFile && !batch.retireStyle(target, prior, error)) ||
        !commitDocuments(batch, error))
      return fail(error);
    AppCache::rememberEnding(target, revision, content, text->lineEndingName());
    if ((markdownFileMode || RecentFiles::allowed(active)) && !privateDocument(target))
      recent.visitFile(target, path);
    if (!savingFile)
      return true;
    if (newTarget) {
      fileLock = std::move(targetLock);
      markdownFilePath = QFileInfo(target).canonicalFilePath();
      selectFolderFile();
      text->setAssetDirectory(QFileInfo(target).absolutePath(), true);
      markdownDraft.reset();
    }
    markdownRevision = revision;
    savedSource = content;
    savedEnding = text->lineEndingName();
    savedBytes = data;
    fileStyle = prior.problem.isEmpty() ? MdStore::FileStyle{} : prior;
    markdownFileContent = content;
    markdownFileRich.clear();
    markdownConflict = markdownFileDirty = false;
    updateAccess();
    updateContentTitle();
    return true;
  }
  bool confirmLeaveCurrentForOpen() {
    if (markdownFileMode && active == recentPage && !returnToFile())
      return false;
    text->flushContent();
    if (!markdownFileMode && autoSave)
      return save();
    if (!(markdownFileMode ? markdownFileDirty : dirty))
      return true;
    return confirmSave(markdownFileMode ? "当前 Markdown 文件存在未保存的更改。是否保存？"
                                        : "当前词条存在未保存的更改。是否保存？");
  }
  bool confirmSave(const QString &message) {
    if (markdownFileMode && markdownFileDirty && externalChange(nullptr))
      return save();
    if (auto *entry = currentEntry(); entry && entry->bodyDirty && externalChange(entry)) {
      if (!save(nullptr, true))
        return false;
      if (!dirty)
        return true;
    }
    QMessageBox box(QMessageBox::Warning, "未保存的更改", message, QMessageBox::NoButton, this);
    auto *saveBtn = box.addButton("保存", QMessageBox::AcceptRole);
    box.addButton("不保存", QMessageBox::DestructiveRole);
    auto *cancelBtn = box.addButton("取消", QMessageBox::RejectRole);
    box.setDefaultButton(saveBtn);
    box.exec();
    if (box.clickedButton() == cancelBtn)
      return false;
    return box.clickedButton() != saveBtn || save();
  }
  static bool hiddenEntry(const Item *item) {
    return !privateView && Tree::privateRoot(item);
  }
  // File dialogs and relative links can address an entry without selecting
  // its notebook. Resolve the owning index even in a standalone file window.
  bool documentFlag(const QString &file, int role) const {
    if (file.isEmpty())
      return false;
    const auto canonical = QFileInfo(file).canonicalFilePath();
    const QFileInfo info(canonical.isEmpty() ? file : canonical);
    const bool cache = info.fileName().endsWith(".md.html", Qt::CaseInsensitive);
    const auto body = cache ? info.absoluteFilePath().chopped(5) : info.absoluteFilePath();
    const auto book = MdStore::notebookForFile(body, QFileInfo(path).absolutePath());
    if (book.isEmpty())
      return false;
    const QDir dir(book);
    const auto local = dir.relativeFilePath(body);
    const auto rel = MdStore::validPath(AppCache::pathKey(local)) ? local : body;
    if (role == Private && libraryLoaded && dir == QFileInfo(path).absoluteDir()) {
      if (auto *entry = entryForFile(rel))
        return Tree::privateRoot(entry);
    }
    QJsonArray items;
    const auto index = dir.filePath("notebook.json");
    if (!MdStore::readIndex(index, items))
      return QFileInfo::exists(index);
    QHash<QString, QJsonObject> byId;
    QString id;
    for (const auto &value : items) {
      const auto obj = value.toObject();
      byId.insert(obj["sourcePath"].toString(), obj);
      if (obj["file"].toString().compare(rel, Qt::CaseInsensitive) == 0)
        id = obj["sourcePath"].toString();
    }
    QSet<QString> seen;
    while (!id.isEmpty()) {
      if (seen.contains(id) || !byId.contains(id))
        return true;
      seen.insert(id);
      const auto row = byId.value(id);
      if (row[role == Private ? "private" : "readOnly"].toBool())
        return true;
      id = row["parent"].toString();
      if (id.isEmpty())
        id = row["owner"].toString();
    }
    return false;
  }
  bool privateDocument(const QString &file) const {
    return documentFlag(file, Private);
  }
  bool canOpenDocument(const QString &file) const {
    return privateView || !privateDocument(file);
  }
  QString currentDocumentTitle() const {
    if (markdownFileMode && active != recentPage)
      return QFileInfo(markdownFilePath).completeBaseName();
    return active ? active->text(0) : QString();
  }
  QString documentIdentity() const {
    if (active == recentPage)
      return {};
    if (markdownFileMode)
      return markdownFilePath;
    return active ? path + '\n' + static_cast<Entry *>(active)->sourcePath : QString();
  }
  bool currentPrivate() const {
    return markdownFileMode ? privateDocument(markdownFilePath) : Tree::privateRoot(active) != nullptr;
  }
  QString readingKey() const {
    const auto id = documentIdentity();
    if (firstShow || id.isEmpty() || currentPrivate())
      return {};
    const auto key = "reading/" + AppCache::pathId(id);
#ifdef Q_OS_WIN
    preferences().adoptGroup("reading/" + QString::fromLatin1(MdStore::hash(id.toUtf8())), key);
#endif
    return key;
  }
  QByteArray readingRevision() const {
    if (markdownFileMode)
      return markdownFileDirty ? QByteArray{} : markdownRevision + fileStyle.revision;
    if (!currentEntry() || currentEntry()->bodyDirty) return {};
    const auto file = activeFile();
    const auto revision = revisions.value(file);
    if (revision.isEmpty() || revision == Unloaded) return {};
    return revision + cacheRevisions.value(MdStore::richFile(file));
  }
  void rememberView(const Editor::ViewPosition &v) {
    const auto key = readingKey();
    if (key.isEmpty())
      return;
    if (!v.raw && !v.anchor && !v.position && !v.top && !v.left)
      preferences().remove(key);
    else
      preferences().setValue(key, QVariantList{v.raw, v.anchor, v.position, v.top, v.left, v.first, v.y});
    if (!v.raw) {
      const auto columns = text->columnSnapshot(readingRevision());
      if (!columns.isEmpty())
        preferences().setValue(key + "/columns", columns);
      else if (preferences().contains(key + "/columns"))
        preferences().remove(key + "/columns");
    }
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
    const auto columns = preferences().value(key + "/columns").toByteArray();
    if (v.size() == 7 || !columns.isEmpty())
      split->refresh();
    if (!columns.isEmpty())
      text->restoreColumns(readingRevision(), columns);
    if (v.size() == 7) {
      text->restoreView({v[0].toBool(), v[1].toInt(), v[2].toInt(), v[3].toInt(),
                         v[4].toInt(), v[5].toInt(), v[6].toDouble()});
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
      return {Location::Page, path, entry->sourcePath, text->viewPosition(), Tree::privateRoot(entry) != nullptr};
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
  Item *entryByPath(const QString &id) const {
    Item *result = nullptr;
    auto match = [&](Item *item) {
      if (AppCache::samePath(static_cast<Entry *>(item)->sourcePath, id))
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
      if (active != entry && tree->currentItem() == entry)
        select(entry);
    }
    tree->scrollToItem(owner);
  }
  void travel(bool forward, bool skipRecent = false) {
    if (navigating)
      return;
    text->flushContent();
    QScopedValueRollback<bool> guard(navigating, true);
    auto &from = forward ? future : past;
    auto &to = forward ? past : future;
    const auto before = location();
    while (!from.isEmpty()) {
      const auto dest = from.last();
      // History never owns a live tree item or a document. Discard stale
      // destinations without reopening a deleted file as a blank document.
      if ((skipRecent && dest.kind == Location::Recent) ||
          (!privateView && dest.wasPrivate) ||
          (dest.kind == Location::File && (!QFileInfo(dest.target).isFile() || !canOpenDocument(dest.target))) ||
          (dest.kind == Location::Draft && (!markdownDraft || markdownDraft->path() != dest.target)) ||
          (!AppCache::samePath(dest.index, path) && !QFileInfo(dest.index).isFile())) {
        from.removeLast();
        continue;
      }
      if (!AppCache::samePath(dest.index, path) && !openNotebook(QFileInfo(dest.index).absolutePath(), true))
        break;
      if (!dest.samePage(location())) {
        if (dest.kind == Location::Recent) {
          showRecent();
        } else if (dest.kind == Location::Page) {
          auto *entry = libraryLoaded ? entryByPath(dest.target) : nullptr;
          if (libraryLoaded && (!entry || hiddenEntry(entry))) {
            from.removeLast();
            continue;
          }
          if (!returnToLibrary())
            break;
          if (!entry)
            entry = entryByPath(dest.target);
          if (!entry || hiddenEntry(entry)) {
            restoreLastEntry();
            from.removeLast();
            continue;
          }
          revealEntry(entry);
        } else if (active == recentPage && markdownFileMode &&
                   (dest.kind == Location::Draft || AppCache::samePath(markdownFilePath, dest.target))) {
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
    const QUrl url = documentLink(href, text->linkDirectory());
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
      if (!folderView && libraryLoaded && entryForFile(target)) {
        if (returnToLibrary()) {
          if (auto *entry = entryForFile(target); entry && !hiddenEntry(entry)) {
            revealEntry(entry);
            if (active == entry)
              text->jumpToFragment(fragment);
          }
        }
        return;
      }
      if (!QFileInfo(path).absoluteDir().exists() || target.isEmpty() ||
          rel.startsWith("../") || QDir::isAbsolutePath(rel)) {
        openWindow(QFileInfo(path).absolutePath(), file.absoluteFilePath(), fragment, {}, manualReadOnly);
        return;
      }
      if (!folderView && MdStore::validPath(AppCache::pathKey(rel)) && (libraryLoaded || QFileInfo::exists(path))) {
        if (!returnToLibrary())
          return;
        if (auto *entry = entryForFile(rel)) {
          revealEntry(entry);
          if (active == entry)
            text->jumpToFragment(fragment);
          return;
        }
      }
      if ((markdownFileMode && AppCache::samePath(target, markdownFilePath)) || openMarkdownPath(target))
        text->jumpToFragment(fragment);
      return;
    }
#ifdef Q_OS_WIN
    if (openPdfPage(url))
      return;
#endif
    if (!DesktopLaunch::open(url))
      QMessageBox::warning(this, "打开失败", "无法打开链接：\n" + url.toDisplayString());
  }
  bool readMarkdownFile(const QString &filePath, bool silent = false) {
    const bool draft = filePath.isEmpty();
    DocumentProgress::Scope progress("正在读取文件…", 0, this);
    auto fail = [&](const QString &message) {
      progress.close();
      if (!silent)
        QMessageBox::critical(this, "读取失败", message);
      return false;
    };
    QByteArray bytes;
    QString recoveryError;
    if (!draft && !silent && !MdStore::recover(QFileInfo(filePath).absoluteDir(), recoveryError))
      return fail(recoveryError);
    if (!draft && !MdStore::readBytes(QFileInfo(filePath).canonicalFilePath(), bytes,
                                      progress.bytes("正在读取文件…")))
      return fail("无法读取文件：\n" + filePath);
    progress.phase("正在解码文件…", 3);
    const auto encoding = QStringConverter::encodingForData(bytes);
    QStringDecoder decoder(encoding.value_or(QStringConverter::Utf8), QStringDecoder::Flag::Stateless);
    const QString content = decoder.decode(bytes);
    if (decoder.hasError() || content.contains(QChar::Null))
      return fail("无法按纯文本读取：\n" + filePath);
    progress.set(1);
    const auto revision = MdStore::hash(bytes);
    progress.set(2);
    const auto style = draft ? MdStore::FileStyle() :
                       MdStore::readFileStyle(QFileInfo(filePath).canonicalFilePath(), revision);
    markdownBom = encoding.has_value();
    fileEncoding = encoding.value_or(QStringConverter::Utf8);
    markdownRevision = revision;
    savedSource = content;
    savedBytes = bytes;
    markdownFileContent = content;
    fileStyle = style;
    markdownFileRich = style.html;
    progress.set(3);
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
    if (!draft && !manualReadOnly && !documentFlag(target, EntryReadOnly)) {
      if (fileLock && AppCache::samePath(target, markdownFilePath))
        next = fileLock;
      else {
        const auto root = QFileInfo(path).absoluteDir();
        for (auto it = entryLocks.cbegin(); it != entryLocks.cend(); ++it)
          if (AppCache::samePath(root.absoluteFilePath(it.key()), target)) {
            next = it.value();
            break;
          }
      }
      if (!next)
        next = MdStore::tryWriteLock(filePath);
    }
    FileStamp openingBody, openingStyle;
    if (!target.isEmpty()) {
      openingBody.update(target);
      openingStyle.update(MdStore::richFile(target));
    }
    DocumentProgress::Scope opening("正在打开文件…", 0, this);
    // Reading replaces the current file revision used by the view cache.
    rememberView();
    if (!readMarkdownFile(filePath))
      return false;
    opening.phase("正在准备文档…", 0);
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
    selectFolderFile();
    if (!markdownFilePath.isEmpty() && !privateDocument(markdownFilePath))
      recent.visitFile(markdownFilePath, path);
    markdownConflict = markdownFileDirty = false;
    timer.stop();
    text->setEnabled(true);
    if (!markdownUiConfigured) {
      restoreSidebars(true);
      static const QSet<QString> entryActions{
          "图鉴", "词条", "新建词条", "新建子词条",
          "新建子图鉴", "删除图鉴", "删除词条", "重命名", "递归删除…"};
      const auto &files = text->fileActions();
      libraryActions = {files.newEntry, files.mounts->menuAction(), files.recovery, files.autoSave, files.interval,
                        files.rollback, files.importArchive, files.importEpub, files.exportArchive,
                        files.batchSearch, files.portable, files.history, files.verify};
      if (librarySearch)
        librarySearch->hide();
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
    // Only the initial view changes. The editor always owns the entire file,
    // so selection, search, history, export and save share one coordinate space.
    const bool literal = markdownFileRich.isEmpty() && markdownFileContent.size() >= 4*1024*1024 &&
                         QFileInfo(target).suffix().compare("txt", Qt::CaseInsensitive) == 0;
    text->loadFile(markdownFileContent, markdownFileRich,
                   AppCache::ending(markdownFilePath, markdownRevision), literal);
    savedEnding = text->lineEndingName();
    updateAccess();
    refreshSharedView();
    text->refreshContext();
    updateContentTitle();
    // Use pre-read stamps so a concurrent change is still detected on the next tick.
    bodyStamp = openingBody;
    styleStamp = openingStyle;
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
    return !file.isEmpty() && canOpenDocument(file) && openMarkdownOrDraft(file);
  }
  bool openMarkdownOrDraft(const QString &file) {
    if (!confirmLeaveCurrentForOpen())
      return false;
    if (!markdownFileMode) {
      saveLayoutState();
      preferences().setValue("window", saveGeometry());
    }
    return switchToMarkdownFile(file);
  }
  void newMarkdownFromDialog() {
    openMarkdownOrDraft({});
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
    timer.setInterval(minutes * 60 * 1000);
    if (autoSave)
      timer.start();
  }
  bool save(QString *failure = nullptr, bool currentOnly = false, bool automatic = false) {
    if (markdownFileMode)
      return saveMarkdownFile(false, failure);
    text->flushContent();
    if (!dirty)
      return true;
    QScopedValueRollback<bool> guard(busy, true);
    Formula::flushAssets();
    QString error;
    QHash<QString, QByteArray> overwrites;
    bool cancelled = false;
    auto inspect = [&](Item *item) {
      auto *entry = static_cast<Entry *>(item);
      if (!entry->bodyDirty || cancelled || !error.isEmpty())
        return;
      const auto change = externalChange(entry);
      if (!change)
        return;
      if (automatic || (currentOnly && item != active))
        return;
      if (failure) {
        error = "正文已被外部修改，请在窗口中处理冲突：" + change->file;
        return;
      }
      switch (askConflict(*change)) {
      case Resolution::Cancel:
        cancelled = true;
        return;
      case Resolution::Reload:
        if (!reloadEntry(entry, true))
          error = "无法重新加载，已保留当前编辑：" + change->file;
        return;
      case Resolution::Overwrite:
        overwrites.insert(entry->data(0, EntryFile).toString(), change->revision);
        return;
      }
    };
    if (currentOnly && !structureDirty) {
      if (auto *entry = currentEntry())
        inspect(entry);
    } else {
      tree->forEachEntry(inspect);
      branch->forEachEntry(inspect);
    }
    if (cancelled)
      return false;
    if (automatic) {
      checkActiveStyle();
      if (!autoSave)
        return false;
    }
    if (error.isEmpty() && saveLibrary(error, currentOnly, overwrites))
      return true;
    // No dialog or nested event loop while the short-lived commit lock is held.
    if (failure)
      *failure = error;
    else if (automatic)
      statusBar()->showMessage(error, 6000);
    else
      QMessageBox::critical(this, "保存失败", error);
    return false;
  }
  void updateDirtyMarks() {
    dirty = structureDirty;
    clearDirtyMarks();
    auto check = [&](Item *item) {
      if (static_cast<Entry *>(item)->bodyDirty) {
        dirty = true;
        markDirtyItem(item);
      }
    };
    tree->forEachEntry(check);
    branch->forEachEntry(check);
    updateContentTitle();
  }
  bool saveLibrary(QString &error, bool currentOnly, const QHash<QString, QByteArray> &overwrites) {
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    const QString dir = QFileInfo(path).absolutePath();
    // Ordinary typing only touches the files already locked by this window.
    // It need not serialize with a commit to the notebook's structure.
    if (!structureDirty) {
      MdStore::SaveBatch batch;
      batch.setNotebook(QDir(dir));
      QHash<Entry *, QByteArray> written;
      auto stage = [&](Item *item) {
        auto *entry = static_cast<Entry *>(item);
        if (!entry->bodyDirty || (currentOnly && item != active) || !error.isEmpty())
          return;
        const auto rel = entry->data(0, EntryFile).toString();
        if (entry->externalConflict && !overwrites.contains(rel))
          return;
        auto revision = overwrites.value(rel, revisions.value(rel));
        if (!entryLocks.contains(rel) || !entry->pendingVersion ||
            entry->pendingVersion->text() != entry->data(0, Body).toString() ||
            !batch.stageEntry(QDir(dir), rel, *entry->pendingVersion,
                              entry->data(0, EntryBom).toBool(),
                              revision, error)) {
          if (error.isEmpty())
            error = "无法写入：" + rel;
          return;
        }
        snapshotBeforeWrite(rel);
        written.insert(entry, revision);
      };
      if (currentOnly) {
        if (active && active != recentPage)
          stage(active);
      } else {
        tree->forEachEntry(stage);
        branch->forEachEntry(stage);
      }
      if (!error.isEmpty() || !commitDocuments(batch, error))
        return false;
      for (auto it = written.cbegin(); it != written.cend(); ++it) {
        it.key()->bodyDirty = false;
        it.key()->externalConflict = false;
        it.key()->pendingVersion.reset();
        const auto rel = it.key()->data(0, EntryFile).toString();
        revisions.insert(rel, it.value());
        AppCache::rememberEnding(QDir(dir).filePath(rel), it.value(), it.key()->data(0, Body).toString(),
                                 it.key()->data(0, LineEnding).toString());
        if (snapshotValid)
          rememberCache(QDir(dir), rel);
        if (it.key() != active)
          entryLocks.remove(rel);
      }
      updateDirtyMarks();
      return true;
    }
    auto commitLock = MdStore::tryIndexLock(QDir(dir));
    if (!commitLock) {
      error = "暂时无法写入目录，请重试：\n" + path;
      return false;
    }
    QJsonArray disk;
    QByteArray diskRevision;
    if ((QFileInfo::exists(path) && !MdStore::readIndex(path, disk, &diskRevision)) ||
        (diskRevision != indexRevision && diskRevision.isEmpty())) {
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
    if (!MdStore::prepareFolder(QDir(dir), "main")) {
      error = "无法创建目录：\n" + dir;
      return false;
    }
    PendingSave pending;
    pending.overwrites = overwrites;
    pending.batch.setNotebook(QDir(dir));
    pending.currentOnly = currentOnly;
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
          node.depth > MaxTreeDepth || firstOrder.size() >= MdStore::MaxLibraryNodes) {
        ok = false;
        break;
      }
      seenFirst.insert(node.item);
      node.id = static_cast<Entry *>(node.item)->sourcePath;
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
    if (total > MdStore::MaxLibraryNodes) {
      error = "词条总数超过限制。";
      return false;
    }
    DocumentProgress::Scope progress("正在保存词条…", total, this);
    QHash<Item *, QString> references;
    for (auto node : firstOrder) {
      progress.set(items.size());
      QJsonObject rec = saveEntryFile(node.item, dir, pending, ok);
      if (!ok) {
        error = pending.error;
        return false;
      }
      if (node.id.isEmpty())
        node.id = rec.value("file").toString();
      references.insert(node.item, node.id);
      rec["kind"] = "first";
      rec["sourcePath"] = node.id;
      rec["parent"] = references.value(node.item->parent());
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
            entry.depth > MaxTreeDepth || items.size() >= MdStore::MaxLibraryNodes) {
          ok = false;
          break;
        }
        seenSecond.insert(entry.item);
        entry.id = static_cast<Entry *>(entry.item)->sourcePath;
        progress.set(items.size());
        QJsonObject rec = saveEntryFile(entry.item, dir, pending, ok);
        if (!ok) {
          error = pending.error;
          return false;
        }
        if (entry.id.isEmpty())
          entry.id = rec.value("file").toString();
        rec["kind"] = "second";
        rec["sourcePath"] = entry.id;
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
    QHash<QString, QByteArray> removedRevisions;
    QSet<QString> removed;
    for (auto it = revisions.cbegin(); it != revisions.cend(); ++it) {
      if (pending.revisions.contains(it.key()))
        continue;
      removed.insert(it.key());
      if (!reserveFile(pending, it.key())) {
        error = "无法删除或重命名正在使用的文件：\n" + it.key();
        return false;
      }
      if (it.value() == Unloaded) {
        QByteArray bytes;
        if (!MdStore::safeParents(QDir(dir), it.key()) ||
            !MdStore::readBytes(QDir(dir).filePath(it.key()), bytes)) {
          error = "无法读取待移除的正文：" + it.key();
          return false;
        }
        removedRevisions.insert(it.key(), MdStore::hash(bytes));
      }
      snapshotBeforeWrite(it.key());
    }
    const bool concurrent = diskRevision != indexRevision;
    if (concurrent && !pending.deferred.isEmpty()) {
      error = "目录已变化，请使用全部保存合并更改。";
      return false;
    }
    if (concurrent && (!MdStore::mergeIndex(baseIndex, items, disk) ||
                       !loadItems(items, dir, LibraryRead::Validate))) {
      error = "其他窗口修改了同一处目录结构。当前编辑已保留。";
      return false;
    }
    if (concurrent) {
      // A remote delete may have been followed by a new document at the same path.
      for (const auto &value : std::as_const(items))
        removed.remove(value.toObject()["file"].toString());
    }
    // Retire old paths in the same journal as the new bodies and catalog.
    for (const auto &file : std::as_const(removed)) {
      const auto revision = overwrites.value(file, removedRevisions.value(file, revisions.value(file)));
      if (revision.isEmpty())
        continue;
      const auto full = QDir(dir).filePath(file);
      // Preserve any external replacement of the old name during a rename.
      QByteArray old;
      if (!MdStore::safeParents(QDir(dir), file) ||
          !MdStore::readBytes(full, old) || MdStore::hash(old) != revision)
        continue;
      const auto style = MdStore::readFileStyle(full, revision);
      if (pending.renamedStyles.contains(file) && style.revision != pending.renamedStyles.value(file)) {
        error = "配套 HTML 已被外部修改：" + file;
        return false;
      }
      const auto removal = pending.movedFrom.contains(file) ? MdStore::Removal::Relocated : MdStore::Removal::Trash;
      if (!pending.batch.remove(full, std::nullopt, error, &revision, removal) ||
          (style.problem.isEmpty() &&
           !pending.batch.remove(MdStore::richFile(full), std::nullopt, error, &style.revision, removal)))
        return false;
    }
    QByteArray nextRevision;
    if (!pending.batch.stageIndex(QDir(dir), items, diskRevision, error, &nextRevision, movedEntries) ||
        !commitDocuments(pending.batch, error))
      return false;
    movedEntries.clear();
    MdStore::resolvePaths(items);
    // A peer can follow a move that we committed here. Do not guess at an
    // external rename by matching titles, timestamps or file contents.
    for (auto *widget : QApplication::topLevelWidgets()) {
      auto *peer = dynamic_cast<NotebookWindow *>(widget);
      if (!peer || peer == this || !AppCache::samePath(peer->path, path) || peer->markdownFileMode)
        continue;
      const auto old = peer->pendingActivePath.isEmpty() ? peer->activeFile() : peer->pendingActivePath;
      if (old.isEmpty() || !removed.contains(old))
        continue;
      for (auto it = pending.files.cbegin(); it != pending.files.cend(); ++it)
        if (it.key()->data(0, EntryFile).toString() == old)
          peer->pendingActivePath = it.value();
    }
    QHash<QString, QString> renamed;
    for (auto it = pending.files.cbegin(); it != pending.files.cend(); ++it) {
      const auto before = RecentFiles::entryKey(it.key());
      if (!pending.deferred.contains(it.key()) &&
          (static_cast<Entry *>(it.key())->bodyDirty || it.key()->data(0, EntryFile).toString() != it.value()))
        AppCache::rememberEnding(QDir(dir).filePath(it.value()), pending.revisions.value(it.value()),
                                 it.key()->data(0, Body).toString(), it.key()->data(0, LineEnding).toString());
      if (pending.relocated.contains(it.key())) {
        const auto content = pending.relocated.value(it.key());
        it.key()->setData(0, Body, content.first);
        it.key()->setData(0, Rich, content.second);
      }
      auto *saved = static_cast<Entry *>(it.key());
      const bool pathChanged = saved->sourcePath != it.value();
      saved->sourcePath = it.value();
      if (pathChanged && saved->treeWidget())
        rememberExpansion(saved, saved->isExpanded());
      it.key()->setData(0, EntryFile, it.value());
      it.key()->setData(0, EntryTitle, it.key()->text(0));
      saved->bodyDirty = pending.deferred.contains(it.key());
      if (!saved->bodyDirty) {
        saved->externalConflict = false;
        saved->pendingVersion.reset();
      } else if (pending.relocated.contains(saved))
        saved->pendingVersion = SourceEdit::Edit::imported(saved->data(0, Body).toString());
      const auto after = RecentFiles::entryKey(it.key());
      if (!before.isEmpty() && before != after)
        renamed.insert(before, after);
    }
    for (const auto &file : std::as_const(removed)) {
      cacheRevisions.remove(MdStore::richFile(file));
    }
    if (snapshotValid)
      for (auto it = pending.locks.keyBegin(); it != pending.locks.keyEnd(); ++it)
        if (!removed.contains(*it))
          rememberCache(QDir(dir), *it);
    const auto current = activeFile();
    if (!current.isEmpty() && entryLocks.contains(current))
      pending.locks.insert(current, entryLocks.value(current));
    for (auto *item : pending.deferred) {
      const auto file = pending.files.value(item);
      if (entryLocks.contains(file))
        pending.locks.insert(file, entryLocks.value(file));
    }
    entryLocks.clear();
    if (pending.locks.contains(current))
      entryLocks.insert(current, pending.locks.value(current));
    for (auto *item : pending.deferred) {
      const auto file = pending.files.value(item);
      if (pending.locks.contains(file))
        entryLocks.insert(file, pending.locks.value(file));
    }
    pending.locks.clear();
    commitLock.reset();
    revisions = std::move(pending.revisions);
    structureDirty = false;
    updateDirtyMarks();
    if (active && !current.isEmpty())
      text->setAssetDirectory(QFileInfo(QDir(dir), current).absolutePath(), true);
    if (active && pending.relocated.contains(active))
      text->reloadView(active->data(0, Body).toString(), active->data(0, Rich).toString(),
                       active->data(0, LineEnding).toString(), false, false, false);
    if (concurrent) {
      refreshIndex(items, nextRevision);
    } else {
      indexRevision = nextRevision;
      baseIndex = items;
      watchVisibleDirectory();
    }
    recent.reconcile(publicEntries(), renamed);
    updateAccess();
    return true;
  }
  enum class LibraryRead { Full, Titles, Validate };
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
    if (array.size() > MdStore::MaxLibraryNodes)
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
      rec.id = rec.obj["sourcePath"].toString();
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
      QString body, rich, rel = rec.obj["file"].toString();
      bool bom = false;
      QByteArray revision;
      if (mode == LibraryRead::Full && !rec.obj["implicit"].toBool() &&
          (array.size() > LazyThreshold || !rel.endsWith(".md", Qt::CaseInsensitive)))
        revision = Unloaded;
      else if (mode == LibraryRead::Full &&
          (!rec.obj["implicit"].toBool() || QFileInfo::exists(QDir(dir).filePath(rel))) &&
          !MdStore::readEntry(QDir(dir), rel, body, rich, bom, revision))
        return false;
      rec.item.reset(new Entry(nullptr, rec.obj["title"].toString(), Item::Type, rec.id));
      if (!body.isEmpty())
        rec.item->setData(0, Body, body);
      if (!rich.isEmpty())
        rec.item->setData(0, Rich, rich);
      if (loadedRevisions.contains(rel))
        return false;
      loadedRevisions.insert(rel, revision);
      if (bom)
        rec.item->setData(0, EntryBom, true);
      if (revision != Unloaded && !body.contains('\n'))
        rec.item->setData(0, LineEnding, AppCache::ending(QDir(dir).filePath(rel), revision));
      rec.item->setData(0, EntryFile, rel);
      rec.item->setData(0, EntryTitle, rec.obj["title"].toString());
      if (rec.obj.contains("mount"))
        rec.item->setData(0, Mount, rec.obj["mount"].toString());
      if (rec.obj["readOnly"].toBool())
        rec.item->setData(0, EntryReadOnly, true);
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
    if (librarySearch)
      librarySearch->invalidate();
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
    QList<QPointer<NotebookWindow>> windows;
    for (auto *widget : QApplication::topLevelWidgets())
      if (auto *window = dynamic_cast<NotebookWindow *>(widget))
        windows.append(window);
    // Commit edits before hiding a page. A failed formula edit or cancelled
    // save must leave the view available in every window.
    if (!on) {
      for (const auto &window : std::as_const(windows)) {
        if (!window)
          continue;
        const bool file = window->markdownFileMode && window->privateDocument(window->markdownFilePath);
        if (file && !window->returnToLibrary()) {
          text->fileActions().privateView->setChecked(true);
          return;
        }
        if (Tree::privateRoot(window->active))
          window->text->flushContent();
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
    files.exportArchive->setToolTip(privateView ? "导出全部词条" : "仅导出公开词条");
    text->setPrivateView(privateView);
    if (librarySearch && librarySearch->isVisible()) {
      librarySearch->resetResults();
      showLibrarySearch();
    }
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
  QString expansionSetting(const QTreeWidget *view) const {
    return view == tree ? "atlasExpanded" : "entryExpanded";
  }
  void rememberExpansion(Item *item, bool expanded) {
    if (!restoringSelection && item->childCount() && RecentFiles::allowed(item) &&
        !static_cast<Entry *>(item)->sourcePath.isEmpty() &&
        !preferences().contains(expansionSetting(item->treeWidget())))
      preferences().setValue(recent.expansionKey(static_cast<Entry *>(item)->sourcePath), expanded);
  }
  void restoreExpansion(QTreeWidget *view) {
    QSignalBlocker block(view);
    // Preserve individual folds until the user chooses a fixed default for this pane.
    const auto preset = preferences().value(expansionSetting(view));
    for (QTreeWidgetItemIterator it(view); *it; ++it) {
      auto *item = static_cast<Entry *>(*it);
      if (item->childCount())
        item->setExpanded(RecentFiles::allowed(item) &&
                          (preset.isValid() ? preset.toBool() :
                           preferences().value(recent.expansionKey(item->sourcePath), view == tree).toBool()));
    }
  }
  void showBranch(Item *owner) {
    branch->showOwner(owner);
    // The shelf does not draw formulas. Only the document renderer can
    // request a missing SVG, after checking the memory and disk caches.
    watchVisibleDirectory();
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
    if (folderView)
      return openMarkdownOrDraft({});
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
    markdownFileMode = markdownUiConfigured = markdownFileDirty = markdownConflict = false;
    markdownFilePath.clear();
    savedSource.clear();
    savedBytes.clear();
    markdownDraft.reset();
    text->setNotebookDirectory(QFileInfo(path).absolutePath());
    text->setPureMarkdownMode(preferences().value("pureMarkdown", false).toBool());
    text->setFileLayout(false);
    restoreSidebars(false);
    restoreToolbarLayout(preferences().value("toolbars").toByteArray());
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
    if (!markdownFileMode || active != recentPage)
      return false;
    text->flushContent();
    if (!folderView)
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
    refreshDocument();
    recentDraft.reset();
    updateContentTitle();
    text->setFocus();
    return true;
  }
  void showRecent() {
    text->flushContent();
    preferences().refresh();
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
      text->reloadListing(body);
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
    if (active != recentPage)
      return;
    text->flushContent();
    preferences().refresh();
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
    if (folderView) {
      openWindow(folderRoot, {}, {}, ":recent", manualReadOnly);
      return;
    }
    if (!returnToLibrary())
      return;
    auto *item = publicEntries().value(key);
    if (!item) {
      showRecent();
      return;
    }
    revealEntry(item);
  }
  QString entryBase(Item *item) const {
    const QDir root = QFileInfo(path).absoluteDir();
    const auto file = item->data(0, EntryFile).toString();
    if (!file.isEmpty())
      return QFileInfo(root, file).absolutePath();
    auto base = item->data(0, OriginDirectory).toString();
    if (base.isEmpty()) {
      auto *owner = itemOwner(item);
      base = owner ? entryBase(owner) : root.filePath("main");
      QSignalBlocker block(item->treeWidget());
      item->setData(0, OriginDirectory, base);
    }
    return base;
  }
  QString activeFile() const {
    return active && active != recentPage && !markdownFileMode
               ? active->data(0, EntryFile).toString() : QString();
  }
  void checkStyle(const QString &file, const QByteArray &revision) {
    const auto style = file.isEmpty() ? MdStore::FileStyle{} : MdStore::readFileStyle(file, revision);
    const bool disabled = !style.problem.isEmpty();
    if (!disabled && styleWarning.isEmpty())
      return;
    if (disabled) {
      autoSave = false;
      timer.stop();
      auto *action = text->fileActions().autoSave;
      QSignalBlocker block(action);
      action->setChecked(false);
      styleWarning = style.problem + "，已停用 HTML 和自动保存。手动保存仅更新正文。";
      if (!styleNotice) {
        styleNotice = new QLabel;
        styleNotice->setWordWrap(true);
        styleNotice->setObjectName("styleWarning");
        statusBar()->addPermanentWidget(styleNotice, 1);
      }
      styleNotice->setText(styleWarning);
      styleNotice->setToolTip(MdStore::richFile(file));
      styleNotice->show();
      statusBar()->show();
      if (markdownFileMode) {
        fileStyle = style;
        markdownFileRich.clear();
      } else if (active && active != recentPage) {
        QSignalBlocker blockTree(tree), blockBranch(branch);
        active->setData(0, Rich, QString());
      }
    } else {
      styleWarning.clear();
      styleNotice->hide();
      if (statusBar()->currentMessage().isEmpty())
        statusBar()->hide();
    }
    text->protectMarkdown(disabled);
    text->fileActions().autoSave->setEnabled(!disabled && !markdownFileMode);
  }
  void checkActiveStyle() {
    if (currentConflict())
      return;
    const auto rel = activeFile();
    if (markdownFileMode && active != recentPage)
      checkStyle(markdownFilePath, markdownRevision);
    else
      checkStyle(rel.isEmpty() ? QString() : QFileInfo(path).absoluteDir().filePath(rel), revisions.value(rel));
  }
  bool entryProtected() const {
    return active != recentPage && (markdownFileMode ? documentFlag(markdownFilePath, EntryReadOnly)
                                                     : Tree::readOnlyRoot(active) != nullptr);
  }
  void toggleEntryReadOnly(Item *item) {
    if (!item || item == recentPage || markdownFileMode || manualReadOnly)
      return;
    // Saving can rebuild both trees when another window has changed the index.
    const auto id = static_cast<Entry *>(item)->sourcePath;
    const bool wasSet = item->data(0, EntryReadOnly).toBool();
    if (!save())
      return;
    item = entryByPath(id);
    if (!item || item->data(0, EntryReadOnly).toBool() != wasSet)
      return;
    const bool wasProtected = entryProtected();
    {
      QSignalBlocker block(item->treeWidget());
      item->setData(0, EntryReadOnly, !wasSet);
    }
    changed();
    QString error;
    if (!save(&error)) {
      {
        QSignalBlocker block(item->treeWidget());
        item->setData(0, EntryReadOnly, wasSet);
      }
      dirty = structureDirty = false;
      if (!error.isEmpty())
        QMessageBox::warning(this, "无法设置只读", error);
      return;
    }
    if (wasProtected && !entryProtected()) {
      acquireEntryLock(true);
    }
    updateAccess();
  }
  void acquireEntryLock(bool refreshView = false) {
    const auto file = activeFile();
    if (file.isEmpty() || entryLocks.contains(file))
      return;
    MdStore::WriteLock handle;
    if (!manualReadOnly && !entryProtected())
      handle = MdStore::tryWriteLock(QFileInfo(path).absoluteDir().filePath(file));
    if ((refreshView ? refreshDocument() : refreshEntry(active)) && handle)
      entryLocks.insert(file, handle);
  }
  void updateAccess() {
    const auto file = activeFile();
    const bool standalone = markdownFileMode && active != recentPage;
    const bool protectedEntry = entryProtected();
    if (protectedEntry) {
      if (standalone)
        fileLock.reset();
      else
        entryLocks.remove(file);
    }
    const bool missingLock = standalone ? !markdownFilePath.isEmpty() && !fileLock
                                        : !file.isEmpty() && !entryLocks.contains(file);
    const bool readOnly = manualReadOnly || protectedEntry || missingLock;
    if (readOnly != text->isReadOnly())
      bodyStamp = {};
    text->setReadOnly(readOnly, manualReadOnly);
    text->fileActions().newMarkdown->setEnabled(markdownFileMode || active == recentPage || !readOnly);
    readOnlyAction->setChecked(readOnly);
    readOnlyIndicator->setVisible(readOnly);
    readOnlyAction->setEnabled(manualReadOnly || (!protectedEntry &&
        (standalone ? !markdownFilePath.isEmpty() : active && active != recentPage)));
    readOnlyAction->setToolTip(manualReadOnly ? "退出手动只读模式" :
                               protectedEntry ? "词条受只读保护，请在设置只读的词条上右键取消" :
                               missingLock ? "当前文件只读，点击重新获取写锁" : "保存并开启只读模式");
    readOnlyIndicator->setEnabled(readOnlyAction->isEnabled());
    readOnlyIndicator->setToolTip(readOnlyAction->toolTip());
    updateContentTitle();
    for (auto *action : writeActions)
      action->setEnabled(!readOnly);
    const auto triggers = readOnly || markdownFileMode ? QAbstractItemView::NoEditTriggers :
        QAbstractItemView::DoubleClicked | QAbstractItemView::EditKeyPressed;
    tree->setEditTriggers(triggers);
    branch->setEditTriggers(triggers);
    branch->setDragDropMode(readOnly ? QAbstractItemView::NoDragDrop : QAbstractItemView::InternalMove);
    rollbackAction->setEnabled(!markdownFileMode && !readOnly && snapshotValid);
    refreshActions();
    checkActiveStyle();
  }
  void invalidateSnapshot() {
    // An external version must never become the expected input for rollback.
    snapshotValid = false;
    rollbackAction->setEnabled(false);
  }
  // A change of selection merely updates recency. Only pressure on the
  // byte budget parks an inactive entry. No disk revision or lock changes.
  struct InactiveView { std::weak_ptr<Entry *> ticket; qint64 bytes; };
  QList<InactiveView> recentViews;
  void parkInactive(Entry *entry, Item *next) {
    qint64 total = 0;
    recentViews.removeIf([&](const InactiveView &view) {
      const auto handle = view.ticket.lock();
      if (!handle || *handle == entry || *handle == next) return true;
      total += view.bytes;
      return false;
    });
    if (entry && entry != recentPage) {
      const auto bytes = entry->inactiveBytes();
      if (bytes) recentViews.prepend({entry->inactiveTicket(),bytes});
      total += bytes;
    }
    while (total > SessionCache::inactiveBudget && !recentViews.isEmpty()) {
      const auto view = recentViews.takeLast();
      if (auto handle = view.ticket.lock()) (*handle)->park();
      total -= view.bytes;
    }
  }
  bool ensureLoaded(Item *item) {
    return !item || revisions.value(item->data(0, EntryFile).toString()) != Unloaded || refreshEntry(item);
  }
  bool loadSubtree(Item *root, QString &error, bool includeHidden = false, bool atlasOnly = false) {
    if (revisions.size() <= LazyThreshold && std::find(revisions.cbegin(), revisions.cend(), Unloaded) == revisions.cend())
      return true;
    QList<Item *> stack;
    if (root)
      stack << root;
    else
      for (int i = 0; i < tree->entryCount(); ++i)
        stack << tree->entryAt(i);
    while (!stack.isEmpty()) {
      auto *item = stack.takeLast();
      if (!includeHidden && hiddenEntry(item))
        continue;
      if (!ensureLoaded(item)) {
        error = "无法读取：" + item->data(0, EntryFile).toString();
        return false;
      }
      if (!atlasOnly || item != root)
        for (int i = 0; i < item->childCount(); ++i)
          stack << item->child(i);
      stack.append(branch->entries(item));
    }
    return true;
  }
  struct EntryUpdate {
    QString body, rich;
    QByteArray revision;
    bool bom = false;
  };
  // A read may discover an external version. Only a refresh is allowed to
  // publish it, invalidate rollback or discard the entry's undo history.
  bool readEntryUpdate(const Item *item, std::optional<EntryUpdate> &update, bool force = false) const {
    const auto file = item->data(0, EntryFile).toString();
    update.reset();
    if (revisions.value(file).isEmpty() && !QFileInfo::exists(QFileInfo(path).absoluteDir().filePath(file)))
      return true;
    EntryUpdate next;
    DocumentProgress::Scope progress("正在读取词条…", 0, text);
    if (!MdStore::readEntry(QFileInfo(path).absoluteDir(), file, next.body, next.rich,
                            next.bom, next.revision, progress.bytes("正在读取词条…")))
      return false;
    if (!force && next.revision == revisions.value(file) &&
        (next.rich == item->data(0, Rich).toString() ||
         (next.rich.isEmpty() && !cacheRevisions.contains(MdStore::richFile(file)))))
      return true;
    update = std::move(next);
    return true;
  }
  bool refreshEntry(Item *item, bool *changed = nullptr, bool force = false) {
    std::optional<EntryUpdate> update;
    if (!readEntryUpdate(item, update, force))
      return false;
    if (!update)
      return true;
    const auto file = item->data(0, EntryFile).toString();
    if (revisions.value(file) != Unloaded)
      invalidateSnapshot();
    revisions.insert(file, update->revision);
    QSignalBlocker blockTree(tree), blockBranch(branch);
    item->setData(0, Body, update->body);
    item->setData(0, Rich, update->rich);
    item->setData(0, EntryBom, update->bom);
    item->setData(0, LineEnding, AppCache::ending(QFileInfo(path).absoluteDir().filePath(file), update->revision));
    static_cast<Entry *>(item)->history.reset();
    if (changed)
      *changed = true;
    return true;
  }
  bool reloadFile(bool discard = false) {
    if (!AppCache::samePath(QFileInfo(markdownFilePath).canonicalFilePath(), markdownFilePath))
      return false;
    const auto before = markdownRevision, style = fileStyle.revision;
    if (!readMarkdownFile(markdownFilePath, true))
      return false;
    if (discard || before != markdownRevision || style != fileStyle.revision) {
      markdownConflict = markdownFileDirty = dirtyBeforeInput = false;
      text->reloadView(markdownFileContent, markdownFileRich,
                       AppCache::ending(markdownFilePath, markdownRevision), true);
      savedEnding = text->lineEndingName();
      updateAccess();
    }
    return true;
  }
  bool reloadEntry(Entry *entry, bool discard = false) {
    bool changed = false;
    if (!refreshEntry(entry, &changed, discard))
      return false;
    if (discard) {
      entry->externalConflict = entry->bodyDirty = false;
      entry->pendingVersion.reset();
      if (entry != active)
        entryLocks.remove(entry->data(0, EntryFile).toString());
      updateDirtyMarks();
    }
    if (changed && entry == active)
      text->reloadView(entry->data(0, Body).toString(), entry->data(0, Rich).toString(),
                       entry->data(0, LineEnding).toString());
    if (changed && librarySearch)
      librarySearch->invalidate();
    return true;
  }
  bool refreshDocument() {
    if (active == recentPage || (markdownFileMode ? markdownFilePath.isEmpty() : !active))
      return true;
    auto *entry = currentEntry();
    if (text->hasPendingEdits() || (entry ? entry->bodyDirty : markdownFileDirty)) {
      externalChange(entry);
      return true;
    }
    return entry ? reloadEntry(entry) : reloadFile();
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
      if (entryProtected() || active == recentPage || (markdownFileMode ? markdownFilePath.isEmpty() : file.isEmpty())) {
        updateAccess();
        return;
      }
      const auto target = markdownFileMode ? markdownFilePath : QFileInfo(path).absoluteDir().filePath(file);
      auto handle = MdStore::tryWriteLock(target);
      if (handle && refreshDocument()) {
        // The newly acquired lock and reloaded disk version supersede
        // every previously displayed peer, including a closed window.
        if (!followedFile.isEmpty() && AppCache::samePath(followedFile,target)) {
          followedFile.clear();
          if (auto *entry=currentEntry())
            text->reloadView(entry->data(0,Body).toString(),entry->data(0,Rich).toString(),
                             entry->data(0,LineEnding).toString());
          else text->reloadView(markdownFileContent,markdownFileRich,savedEnding,true);
        }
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
  bool refreshIndex(const QJsonArray &items, const QByteArray &revision) {
    const auto file = activeFile();
    const auto id = pendingActivePath.isEmpty() ? file : std::exchange(pendingActivePath, {});
    const bool recentVisible = active == recentPage;
    const auto before = revisions.value(file);
    const auto rich = active ? active->data(0, Rich).toString() : QString();
    const auto ending = active ? active->data(0, LineEnding).toString() : QString();
    QSignalBlocker blockTree(tree), blockBranch(branch);
    const bool wasProtected = entryProtected();
    auto locks = entryLocks;
    if (!loadItems(items, QFileInfo(path).absolutePath(), LibraryRead::Full, [this] {
          active = nullptr;
          clearLibraryItems();
        }))
      return false;
    invalidateSnapshot();
    libraryLoaded = true;
    indexRevision = revision;
    tree->sortAbout();
    if (recentVisible) {
      active = recentPage;
      tree->setCurrentItem(recentPage);
    } else {
      auto match = [&](Item *node) {
        if (static_cast<Entry *>(node)->sourcePath == id)
          active = node;
      };
      tree->forEachEntry(match);
      branch->forEachEntry(match);
      if (hiddenEntry(active) || !ensureLoaded(active)) {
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
        if (activeFile() == file && !entryProtected()) {
          if (locks.contains(file))
            entryLocks.insert(file, locks.value(file));
          else if (wasProtected && !manualReadOnly)
            acquireEntryLock();
        }
        text->setAssetDirectory(entryBase(active));
        if (file != activeFile() || before != revisions.value(file) || rich != active->data(0, Rich).toString() ||
            ending != active->data(0, LineEnding).toString())
          text->reloadView(active->data(0, Body).toString(), active->data(0, Rich).toString(),
                           active->data(0, LineEnding).toString(), false, file == activeFile(), file == activeFile());
      } else {
        text->load({}, {});
        text->setEnabled(false);
      }
    }
    // Setting the current row can open its parents, even with signals blocked.
    restoreExpansion(tree);
    restoreExpansion(branch);
    updateAccess();
    return true;
  }
  // A file added by another editor should not force a reload of the document,
  // other atlases, or their undo histories. Only reconcile this directory.
  bool refreshVisibleFiles() {
    auto *owner = branch->owner();
    if (!owner || directoryStamp.path.isEmpty())
      return true;
    const auto home = owner->data(0, EntryFile).toString();
    const auto mount = owner->data(0, Mount).toString();
    QJsonObject ref;
    if (mount.isEmpty())
      ref["directory"] = QFileInfo(home).path();
    else
      ref["mount"] = mount;
    QSet<QString> ids;
    QJsonArray rows;
    if (!MdStore::readAtlas(QFileInfo(path).absoluteDir(), ref, rows, ids) ||
        rows.first().toObject()["sourcePath"].toString() != static_cast<Entry *>(owner)->sourcePath)
      return false;
    QHash<QString, Item *> existing;
    for (auto *item : branch->entries(owner)) {
      const auto file = item->data(0, EntryFile).toString();
      if (!file.isEmpty())
        existing.insert(file, item);
    }
    QJsonArray added;
    for (const auto &value : std::as_const(rows)) {
      const auto row = value.toObject();
      if (row["kind"] != "second" || !row["parent"].toString().isEmpty())
        continue;
      const auto file = row["file"].toString();
      if (!existing.take(file) && !revisions.contains(file))
        added.append(row);
    }
    if (added.isEmpty() && existing.isEmpty())
      return true;
    QSet<QString> removed;
    for (auto *item : std::as_const(existing)) {
      // Defer conflicts involving local edits to the ordinary save/merge path.
      if (item->childCount() || item->data(0, Dirty).toBool() ||
          static_cast<Entry *>(item)->bodyDirty)
        continue;
      removed.insert(item->data(0, EntryFile).toString());
    }
    if (removed.isEmpty() && added.isEmpty())
      return false;
    QSignalBlocker guard(branch);
    if (removed.contains(activeFile())) {
      branch->setCurrentItem(nullptr);
      select(owner);
      if (active != owner)
        return false;
    }
    invalidateSnapshot();
    if (librarySearch)
      librarySearch->invalidate();
    if (!removed.isEmpty()) {
      QJsonArray kept;
      for (const auto &value : std::as_const(baseIndex))
        if (!removed.contains(value.toObject()["file"].toString()))
          kept.append(value);
      baseIndex = kept;
      for (const auto &file : std::as_const(removed)) {
        revisions.remove(file);
        entryLocks.remove(file);
        branch->removeEntry(owner, existing.value(file));
      }
    }
    for (const auto &value : std::as_const(added)) {
      const auto row = value.toObject();
      auto *entry = new Entry(nullptr, row["title"].toString(), Item::Type, row["sourcePath"].toString());
      const auto file = row["file"].toString();
      entry->setData(0, EntryFile, file);
      entry->setData(0, EntryTitle, entry->text(0));
      entry->setData(0, EntryReadOnly, row["readOnly"].toBool());
      entry->setData(0, Private, row["private"].toBool());
      branch->appendEntry(owner, entry);
      filterRows(entry);
      revisions.insert(file, row["implicit"].toBool() ? QByteArray() : Unloaded);
      baseIndex.append(row);
    }
    return removed.size() == existing.size();
  }
  // The normal write lock still selects the sole author. A viewer may
  // share that author's version only for the same accessible file, never
  // by matching a title, file contents or a block number.
  QString followedFile;
  void refreshSharedView() {
    const auto file=currentBodyPath();
    const auto *entry=currentEntry();
    if (file.isEmpty() || !text->isReadOnly() || currentConflict() ||
        (entry ? entry->bodyDirty : markdownFileDirty)) {
      followedFile.clear();
      return;
    }
    for (auto *widget:QApplication::topLevelWidgets()) {
      auto *owner=dynamic_cast<NotebookWindow *>(widget);
      if (!owner || owner==this || !owner->isVisible() || owner->text->isReadOnly() ||
          !AppCache::samePath(owner->currentBodyPath(),file)) continue;
      const bool ownsFile=owner->markdownFileMode ? bool(owner->fileLock)
          : owner->entryLocks.contains(owner->activeFile());
      if (!ownsFile) continue;
      if (owner->busy || owner->currentConflict() || (!privateView && owner->currentPrivate())) return;
      if (text->followPublished(*owner->text,markdownFileMode)) followedFile=file;
      return;
    }
    // A closed author may have discarded its draft without touching disk.
    if (!followedFile.isEmpty() && AppCache::samePath(followedFile,file)) {
      followedFile.clear();
      if (entry)
        text->reloadView(entry->data(0,Body).toString(),entry->data(0,Rich).toString(),
                         entry->data(0,LineEnding).toString(),false,false);
      else
        text->reloadView(markdownFileContent,markdownFileRich,savedEnding,true,false);
    }
  }
  void refreshFromDisk() {
    if (isMinimized() || busy || QApplication::activeModalWidget() || QApplication::activePopupWidget() ||
        QApplication::mouseButtons() || text->editingInlineContent() ||
        tree->findChild<QLineEdit *>() || branch->findChild<QLineEdit *>())
      return;
    QScopedValueRollback<bool> guard(busy, true);
    watchVisibleDirectory();
    if (markdownFileMode && active != recentPage && !markdownFileDirty && !markdownFilePath.isEmpty()) {
      const auto book = MdStore::notebookForFile(markdownFilePath, QFileInfo(path).absolutePath());
      if (!book.isEmpty())
        updateAccess();
    }
    if (libraryLoaded && !markdownFileMode && std::exchange(directoryChanged, false) &&
        !refreshVisibleFiles())
      indexStamp = {};
    if (libraryLoaded && !markdownFileMode && !dirty && structureChanged()) {
      QJsonArray items;
      QByteArray revision = indexRevision;
      if (!MdStore::readIndex(path, items, &revision, nullptr, &baseIndex, directoryStamp.path))
        indexStamp = {};
      else if (revision != indexRevision || items.size() != baseIndex.size() || [&] {
        QSet<QString> known;
        for (const auto &v : std::as_const(baseIndex))
          known.insert(v.toObject()["file"].toString());
        for (const auto &v : std::as_const(items))
          if (!known.contains(v.toObject()["file"].toString()))
            return true;
        return false;
      }()) {
        refreshIndex(items, revision);
        if (revision != indexRevision)
          indexStamp = {};
      }
    }
    const auto body = currentBodyPath();
    if (body.isEmpty()) return;
    const auto style = MdStore::richFile(body);
    const bool bodyChanged = bodyStamp.update(body);
    if (styleStamp.update(style) || bodyChanged) {
      if (!refreshDocument())
        bodyStamp = {};
      if (!currentConflict())
        checkActiveStyle();
    }
    refreshSharedView();
  }
  void select(Item *item, Item *batchOrigin = nullptr, bool resume = true) {
    if (hiddenEntry(item))
      return;
    const bool changedItem = active != item;
    if (changedItem) {
      const bool readable = ensureLoaded(item);
      if (!readable) {
        if (restoringSelection)
          restoreFailed = true;
        QMessageBox::warning(this, "读取失败", item->data(0, EntryFile).toString());
        QSignalBlocker blockTree(tree), blockBranch(branch);
        const bool child = active && isSecondLevel(active);
        auto *owner = child ? itemOwner(active) : active;
        tree->setCurrentItem(owner);
        if (owner == recentPage)
          owner = nullptr;
        if (branch->owner() != owner)
          showBranch(owner);
        branch->setCurrentItem(child ? active : nullptr);
        if (!active)
          text->setEnabled(false);
        return;
      }
      text->flushContent();
      if (!batchOrigin && !markdownFileMode)
        rememberView();
      if (auto *entry = dynamic_cast<Entry *>(active)) {
        entry->history = text->takeHistory();
        if (active != batchOrigin && !entry->bodyDirty && entry->text(0) == entry->data(0, EntryTitle).toString())
          entryLocks.remove(activeFile());
        if (!batchOrigin && !markdownFileMode) parkInactive(entry, item);
      }
      if (active == recentPage) {
        text->setNotebookDirectory(QFileInfo(path).absolutePath());
        recentDraft.reset();
      }
    }
    restoreFailed = false;
    active = item;
    if (changedItem) {
      const bool temporary = item == recentPage;
      if (item && !temporary)
        text->setAssetDirectory(entryBase(item));
      acquireEntryLock();
      updateAccess();
      if (!batchOrigin && !temporary && RecentFiles::allowed(item))
        recent.visit(RecentFiles::entryKey(item, true));
      text->setLinkPage(temporary);
      text->setEnabled(item != nullptr);
      auto *entry = dynamic_cast<Entry *>(item);
      if (entry) entry->visit();
      text->load(item ? item->data(0, Body).toString() : QString(),
                 item ? item->data(0, Rich).toString() : QString(),
                 item ? item->data(0, LineEnding).toString() : QString(),
                 entry ? std::move(entry->history) : nullptr);
      if (!temporary && entry) refreshSharedView();
      // An open cross-file search operates on one representation throughout.
      if (!batchOrigin && resume && !followingSearchHit && !text->crossFileSearchOpen())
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
        if (static_cast<Entry *>(p)->sourcePath == rootId) {
          if (includePrivate || !Tree::privateRoot(p))
            walk(walk, p);
          break;
        }
    }
    return order;
  }
  void showLibrarySearch() {
    if (markdownFileMode || !libraryLoaded)
      return;
    const auto dir = QFileInfo(path).absoluteDir();
    const auto key = "search/privateIndex/" + AppCache::pathId(dir.canonicalPath());
    if (!librarySearch) {
      librarySearch = new LibrarySearch(this, &Editor::searchText);
      text->attachSearch(librarySearch, librarySearch->options);
      librarySearch->visibilityChanged = [this] {
        text->syncSearchLayout();
        if (!markdownFileMode && isVisible())
          fitSidebars();
        sidebarEdge->setHidden(text->outlineVisible() || text->requestedSearchWidth());
      };
      librarySearch->scopeTarget = [this](LibrarySearch::Scope scope) -> QPair<QString, QString> {
        if (scope == LibrarySearch::Notebook || !active || active == recentPage)
          return {};
        auto *root = active;
        if (scope == LibrarySearch::Atlas && isSecondLevel(root))
          root = itemOwner(root);
        if (!root || (scope == LibrarySearch::Subtree && !isSecondLevel(root)))
          return {};
        return {static_cast<Entry *>(root)->sourcePath, root->text(0)};
      };
      librarySearch->snapshot = [this](LibrarySearch::Pages &pages, const QString &rootId, bool exact) {
        if (markdownFileMode)
          return false;
        text->flushContent();
        if (rootId.isEmpty())
          pages.reserve(baseIndex.size());
        auto append = [&](Item *item) {
          auto *entry = static_cast<Entry *>(item);
          const auto file = item->data(0, EntryFile).toString();
          const bool draft = file.isEmpty() || entry->bodyDirty;
          pages.append({entry->sourcePath, file, item->text(0), bool(Tree::privateRoot(item)),
                        revisions.value(file).isEmpty(),
                        draft ? std::optional<QString>(item->data(0, Body).toString()) : std::nullopt});
        };
        if (rootId.isEmpty()) {
          tree->forEachEntry(append);
          branch->forEachEntry(append);
        } else {
          auto *root = entryByPath(rootId);
          if (!root || hiddenEntry(root))
            return false;
          QList<Item *> pending{root};
          while (!pending.isEmpty()) {
            auto *node = pending.takeLast();
            append(node);
            if (exact)
              break;
            const auto attached = branch->entries(node);
            for (auto it = attached.crbegin(); it != attached.crend(); ++it)
              pending << *it;
            for (int i = node->childCount() - 1; i >= 0; --i)
              pending << node->child(i);
          }
        }
        return true;
      };
      librarySearch->navigate = [this](const LibrarySearch::Hit &hit) {
        auto *entry = entryByPath(hit.id);
        if (!entry || hiddenEntry(entry) || markdownFileMode)
          return;
        visit([&] {
          QScopedValueRollback<bool> guard(followingSearchHit, true);
          revealEntry(entry);
          if (active != entry || hit.line == 0)
            return;
          const auto cursor = librarySearch->locate(hit, text->editingCursor().document(), text->inSource());
          if (!cursor.isNull()) {
            text->locateActive(cursor);
          }
        });
      };
    }
    librarySearch->privateChanged = [key](bool on) {
      preferences().setValue(key, on);
    };
    librarySearch->openBook(dir, privateView, preferences().value(key, false).toBool());
  }
  void showHistory() {
    if (!active || active == recentPage || markdownFileMode || activeFile().isEmpty())
      return;
    const auto dir = QFileInfo(path).absoluteDir();
    const auto rel = activeFile();
    const auto file = dir.absoluteFilePath(rel);
    QString error;
    const auto versions = MdStore::history(dir, file, error);
    if (versions.isEmpty()) {
      QMessageBox::information(this, "历史版本", error.isEmpty() ? "还没有历史版本。" : error);
      return;
    }
    QStringList labels;
    for (const auto &v : versions) {
      const auto version = v.toObject();
      const auto date = QDateTime::fromString(version["time"].toString(), Qt::ISODateWithMs);
      labels << QString("%1. %2    %3").arg(labels.size() + 1)
                    .arg(date.toLocalTime().toString("yyyy-MM-dd HH:mm:ss"),
                         QLocale().formattedDataSize(version["bytes"].toInteger()));
    }
    const auto chosen = QInputDialog::getItem(this, "历史版本", "选择要还原的版本", labels, 0, false);
    if (chosen.isEmpty() || rel != activeFile())
      return;
    if (!text->isReadOnly() && entryLocks.contains(rel))
      text->flushContent();
    if (text->isReadOnly() || !entryLocks.contains(rel) ||
        static_cast<Entry *>(active)->bodyDirty || structureDirty) {
      QMessageBox::warning(this, "无法还原", "请先保存更改，并确认当前词条可写。");
      return;
    }
    if (QMessageBox::question(this, "还原历史版本", "还原所选版本？当前保存的版本也会保留在历史中。",
                              QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
      return;
    const auto rev = revisions.value(rel);
    const auto style = MdStore::readFileStyle(file, rev);
    const auto id = versions.at(labels.indexOf(chosen)).toObject()["id"].toString();
    if (!MdStore::restoreVersion(dir, file, id, rev, style.revision, error) || !refreshEntry(active)) {
      QMessageBox::warning(this, "还原失败", error.isEmpty() ? "请重新打开词条。" : error);
      return;
    }
    text->reloadView(active->data(0, Body).toString(), active->data(0, Rich).toString(),
                     active->data(0, LineEnding).toString());
    checkActiveStyle();
    if (librarySearch)
      librarySearch->invalidate();
  }
  enum class MountAction { Create, Attach, Detach, Move, Restore };
  void changeMount(MountAction action, const QString &id) {
    if (markdownFileMode || !libraryLoaded || manualReadOnly || busy || text->editingFormula())
      return;
    QScopedValueRollback<bool> guard(busy, true);
    const auto dir = QFileInfo(path).absoluteDir();
    const bool create = action == MountAction::Create, detach = action == MountAction::Detach;
    const bool restore = action == MountAction::Restore;
    const bool relocate = restore || action == MountAction::Move;
    auto *owner = id.isEmpty() ? nullptr : entryByPath(id);
    if ((!owner && (!id.isEmpty() || !create)) || hiddenEntry(owner) ||
        (owner && isSecondLevel(owner)) || (!detach && Tree::readOnlyRoot(owner)))
      return;
    const auto title = owner ? owner->text(0) : QString();
    const auto mount = owner ? owner->data(0, Mount).toString() : QString();
    QJsonObject request{{"notebook", dir.absolutePath()}, {"private", privateView}, {"arg", id}};
    if (relocate) {
      const auto home = owner->data(0, EntryFile).toString();
      if (home.isEmpty() || (restore && mount.isEmpty()))
        return;
      const auto source = QFileInfo(dir, home).absolutePath();
      const auto target = restore ? MdStore::defaultAtlasFolder(dir, title)
                                  : QFileDialog::getExistingDirectory(this, "选择图鉴根目录", QFileInfo(source).absolutePath());
      if (target.isEmpty())
        return;
      if (QMessageBox::question(this, restore ? "恢复为默认位置" : "移动文件夹位置",
              QString("移动图鉴「%1」的整个文件夹？\n\n原位置：%2\n目标位置：%3\n\n"
                      "包括未收录文件。目标已有文件将合并，冲突时移入文件改名，首页则保留移入版本的原名。\n"
                      "两边的相关链接将同步更新。子图鉴目录保持原位。")
                  .arg(title, QDir::toNativeSeparators(source), QDir::toNativeSeparators(target)),
              QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
        return;
      request["command"] = restore ? "restore-folder" : "move-folder";
      request["second"] = target;
      request["sourceFolder"] = source;
      request["targetFolder"] = target;
    } else if (detach) {
      if (QMessageBox::question(this, "解除挂载",
              QString("从日记本移除图鉴「%1」及其词条？\n保留外部目录和所有文件。\n%2")
                  .arg(title, MdStore::mountPath(dir, mount)),
              QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
        return;
      request["command"] = "unmount";
    } else {
      const auto folder = QFileDialog::getExistingDirectory(this, "选择或新建挂载目录", dir.absolutePath());
      if (folder.isEmpty())
        return;
      if (create) {
        request["command"] = "create";
        request["arg"] = QFileInfo(folder).fileName();
        request["mount"] = folder;
        if (!id.isEmpty())
          request["parent"] = id;
      } else {
        if (QMessageBox::question(this, "挂载当前图鉴",
                QString("将图鉴「%1」的首页移到以下目录并关联其中的词条？\n%2").arg(title, folder),
                QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
          return;
        request["command"] = "mount";
        request["second"] = folder;
      }
    }
    if (!save())
      return;
    // Saving may rebuild both trees. Only release our own lock when the
    // transaction needs that exact atlas or one of its pages.
    owner = id.isEmpty() ? nullptr : entryByPath(id);
    if (!id.isEmpty() && (!owner || hiddenEntry(owner) || owner->data(0, Mount).toString() != mount))
      return;
    const bool affected = !create && (active == owner || (isSecondLevel(active) && itemOwner(active) == owner));
    if (affected)
      entryLocks.remove(activeFile());
    const auto result = Cli::notebook(request, {}, {});
    if (!result["ok"].toBool()) {
      if (affected) {
        acquireEntryLock(true);
        updateAccess();
      }
      QMessageBox::warning(this, "挂载", result["error"].toString());
      return;
    }
    if (affected && relocate) {
      const auto relative = QDir(request["sourceFolder"].toString()).relativeFilePath(dir.absoluteFilePath(activeFile()));
      pendingActivePath = QFileInfo(result["file"].toString()).path() + "/" + relative;
    }
    QJsonArray rows;
    QByteArray revision;
    if (!MdStore::readIndex(path, rows, &revision) || !refreshIndex(rows, revision)) {
      invalidateSnapshot();
      indexStamp = {};
      updateAccess();
      QMessageBox::warning(this, "挂载", "目录已更新，但无法重新读取。请重新打开日记本。");
      return;
    }
    if (!detach) {
      if (!relocate) {
        if (auto *node = entryByPath(result["file"].toString()))
          revealEntry(node);
      }
      acquireEntryLock(true);
      updateAccess();
    } else if (!active) {
      showRecent();
    }
    watchVisibleDirectory();
    recent.reconcile(publicEntries());
    if (relocate)
      statusBar()->showMessage("图鉴位置已更新：" + result["directory"].toString(), 5000);
    else
      statusBar()->showMessage(detach ? "已解除挂载，外部文件已保留。" : "已挂载目录。", 4000);
  }
  void populateMountMenu(QMenu *menu, Item *owner) {
    menu->clear();
    const auto id = owner ? static_cast<Entry *>(owner)->sourcePath : QString();
    auto add = [this, menu](const QString &title, MountAction action, const QString &target, bool enabled) {
      auto *item = menu->addAction(title, this, [this, action, target] { changeMount(action, target); });
      item->setEnabled(enabled && !manualReadOnly && !markdownFileMode);
      return item;
    };
    add("挂载目录为新图鉴…", MountAction::Create, {}, true);
    if (!owner)
      return;
    const bool writable = !Tree::readOnlyRoot(owner);
    add("挂载目录为子图鉴…", MountAction::Create, id, writable && ancestorDepth(owner) < MaxTreeDepth);
    menu->addSeparator();
    const auto mount = owner->data(0, Mount).toString();
    const auto home = owner->data(0, EntryFile).toString();
    const auto book = QFileInfo(path).absoluteDir();
    const bool movable = writable && !home.isEmpty();
    add("移动文件夹位置到…", MountAction::Move, id, movable)
        ->setToolTip(home.isEmpty() ? "请先保存图鉴。" : QFileInfo(book, home).absolutePath());
    add("恢复为默认位置…", MountAction::Restore, id, movable && !mount.isEmpty())
        ->setToolTip(mount.isEmpty() ? "图鉴已在默认位置。" :
                     MdStore::defaultAtlasFolder(book, owner->text(0)));
    menu->addSeparator();
    if (mount.isEmpty()) {
      const bool empty = branch->entries(owner).isEmpty();
      auto *attach = add("挂载当前图鉴到目录…", MountAction::Attach, id, writable && empty);
      if (!empty)
        attach->setToolTip("请先移出当前图鉴的词条。");
    } else {
      const auto folder = MdStore::mountPath(QFileInfo(path).absoluteDir(), mount);
      FileManager::addRevealAction(*menu, this, folder);
      auto *detach = add("解除挂载…", MountAction::Detach, id, !owner->childCount());
      detach->setToolTip(owner->childCount() ? "请先移出子图鉴。" : folder);
    }
    menu->setToolTipsVisible(true);
  }
  void libraryOperation(bool portable) {
    if (markdownFileMode || !libraryLoaded)
      return;
    if (dirty && (QMessageBox::question(this, "保存更改", "操作需要已保存的笔记本。先全部保存？") !=
                  QMessageBox::Yes || !save()))
      return;
    const auto dir = QFileInfo(path).absoluteDir();
    const auto title = portable ? "导出便携笔记本" : "检查笔记本完整性";
    const auto dest = portable ? QFileDialog::getExistingDirectory(this, "选择空目录") : QString();
    if (portable && dest.isEmpty())
      return;
    const bool include = privateView && QMessageBox::question(this, title, "包含私密词条及其子项？",
        QMessageBox::Yes | QMessageBox::No, QMessageBox::No) == QMessageBox::Yes;
    auto *watch = new QFutureWatcher<QJsonObject>(this);
    auto *progress = new QProgressDialog(title, {}, 0, 0, this);
    progress->setWindowModality(Qt::WindowModal);
    progress->setCancelButton(nullptr);
    progress->setMinimumDuration(250);
    progress->setValue(0);
    connect(watch, &QFutureWatcher<QJsonObject>::finished, this, [this, watch, progress, portable, title] {
      const auto result = watch->result();
      watch->deleteLater();
      progress->deleteLater();
      if (!result["ok"].toBool()) {
        QMessageBox::warning(this, title, result["error"].toString());
        return;
      }
      if (portable) {
        QMessageBox::information(this, title, QString("已导出到 %1\n仍指向外部的链接数为 %2")
            .arg(result["path"].toString()).arg(result["externalLinks"].toInt()));
        return;
      }
      QStringList issues;
      for (const auto &value : result["items"].toArray()) {
        const auto row = value.toObject();
        issues << row["file"].toString() + "  " + row["warning"].toString(row["issue"].toString());
      }
      QMessageBox message(QMessageBox::Information, title,
          issues.isEmpty() ? "检查完成，未发现问题。" : "发现问题，请展开详细信息查看前 100 条。",
          QMessageBox::Ok, this);
      message.setDetailedText(issues.join('\n'));
      message.exec();
    });
    watch->setFuture(QtConcurrent::run([dir, include, portable, dest] {
      QJsonObject request{{"notebook",dir.absolutePath()}, {"private",include},
                          {"command",portable ? "portable" : "check"}, {"arg",dest}};
      return Cli::notebook(request, {}, {});
    }));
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
    FullText::Reader reader(QFileInfo(path).absoluteDir(), query.pattern.needle(), false, privateView);
    const bool backwards = query.backwards;
    struct Pending {
      Item *item = nullptr;
      QString body, rich;
      QByteArray revision;
      Office::Matches hits;
      int characters = 0;
    };
    QList<Pending> pending;
    const int files = order.size()-1;
    BatchProgress progress(this, "正在检查替换范围…", 10000, bool(query.replaceAll) && files > 0);
    for (int step = 1; step <= files; ++step) {
      const int done = int(qint64(step-1)*10000/files);
      if (!progress.advance(done, step == 1) || active != origin) {
        result.canceled = true;
        return result;
      }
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
      const bool fromDisk = !file.isEmpty() && !entryLocks.contains(file) && !static_cast<Entry *>(item)->bodyDirty;
      if (!title && fromDisk &&
          !reader.mayContain({{"sourcePath",static_cast<Entry *>(item)->sourcePath},{"file",file}}, true))
        continue;
      std::optional<EntryUpdate> diskUpdate;
      if (fromDisk && !(query.replaceAll ? readEntryUpdate(item, diskUpdate) : refreshEntry(item))) {
        ++result.skipped;
        continue;
      }
      const auto markdown = diskUpdate ? diskUpdate->body : item->data(0, Body).toString();
      const auto rich = diskUpdate ? diskUpdate->rich : item->data(0, Rich).toString();
      if (query.replaceAll) {
        Pending candidate{item, markdown, rich, diskUpdate ? diskUpdate->revision : revisions.value(file)};
        auto check = query;
        check.prepare = [&](QTextDocument *preview) {
          candidate.characters = preview->characterCount();
          const int end = candidate.characters-1;
          const int span = int(qint64(step)*10000/files)-done;
          const bool complete = Office::collectMatches(preview, query.pattern, 0, end, candidate.hits, [&](int at) {
            return progress.advance(done+int(qint64(at)*span/qMax(1, end))) && active == origin;
          });
          result.canceled = !complete;
          return complete && !candidate.hits.isEmpty();
        };
        if (text->containsMatch(markdown, rich, check))
          pending.append(std::move(candidate));
        if (result.canceled)
          return result;
        continue;
      }
      const bool body = (!title || backwards) && text->containsMatch(markdown, rich, query);
      if (!body && !title)
        continue;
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
    if (query.replaceAll) {
      if (!progress.finish() || active != origin ||
          (query.beginCommit && !query.beginCommit())) {
        result.canceled = true;
        return result;
      }
      // No event delivery or cancellation after the first write. Retain
      // the normal per-file lock, edit history and serialization checks.
      for (auto &candidate : pending) {
        auto *item = candidate.item;
        select(item, origin);
        // Acquiring the lock can reload an externally changed entry. A
        // stale preview never grants permission to replace the new text.
        if (active != item || text->isReadOnly() ||
            revisions.value(item->data(0, EntryFile).toString()) != candidate.revision ||
            item->data(0, Body).toString() != candidate.body ||
            item->data(0, Rich).toString() != candidate.rich) {
          ++result.skipped;
          continue;
        }
        const int count = query.replaceAll(std::move(candidate.hits), candidate.characters);
        if (count < 0) {
          ++result.skipped;
          continue;
        }
        result.replacements += count;
        result.files += count > 0;
      }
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
    if (text->isReadOnly())
      return;
    text->flushContent();
    if (parent && (parent == recentPage || Tree::readOnlyRoot(parent) || isSecondLevel(parent) ||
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
    if (text->isReadOnly())
      return;
    text->flushContent();
    if (!isTreeOwner(owner) || Tree::readOnlyRoot(owner) || Tree::readOnlyRoot(parentEntry))
      return;
    if (parentEntry &&
        (itemOwner(parentEntry) != owner || ancestorDepth(parentEntry) >= MaxTreeDepth))
      return;
    auto *item = create(nullptr, "");
    branch->appendNew(owner, item, parentEntry);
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
      if (!node->data(0, Mount).toString().isEmpty()) {
        statusBar()->showMessage("请先解除图鉴的目录挂载。", 4000);
        return;
      }
      if (Tree::readOnlyRoot(node)) {
        statusBar()->showMessage("请先解除词条的只读保护，再删除。", 4000);
        return;
      }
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
    QString prompt = second ? "删除当前词条？" : "删除当前图鉴？子图鉴将移到上一级。";
    if (confirmTwice) {
      prompt = QString("将删除「%1」及其下属词条，共 %2 个图鉴、%3 个词条。")
                   .arg(item->text(0).toHtmlEscaped()).arg(owners.size()).arg(entries);
      if (!recursive && !second)
        prompt += "\n子图鉴将移到上一级。";
    }
    prompt += "\n保存后，已存盘的正文和配套文件将移入系统回收站。";
    if (QMessageBox::question(this, recursive ? "递归删除" : second ? "删除词条" : "删除图鉴", prompt,
                              QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
      return;
    if (confirmTwice &&
        QMessageBox::warning(this, "再次确认删除",
                             QString("确定删除以上 %1 项？保存后可从系统回收站找回文件，软件内无法撤销。")
                                 .arg(owners.size() + entries),
                             QMessageBox::Yes | QMessageBox::No, QMessageBox::No) != QMessageBox::Yes)
      return;
    text->flushContent();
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
  // Qt normally squeezes only the middle toolbar between the standard
  // commands and zoom controls. Wrap the dock row at group boundaries
  // before asking any one group to overflow its commands.
  QList<FlowToolBar *> automaticBreaks;
  void setToolbarBreaks(const QList<FlowToolBar *> &wanted) {
    for (auto *bar : std::as_const(automaticBreaks))
      if (!wanted.contains(bar))
        removeToolBarBreak(bar);
    for (auto *bar : wanted)
      if (!automaticBreaks.contains(bar))
        insertToolBarBreak(bar);
    automaticBreaks = wanted;
  }
  QByteArray toolbarLayout() {
    const auto breaks = automaticBreaks;
    setToolbarBreaks({});
    const auto state = QMainWindow::saveState();
    setToolbarBreaks(breaks);
    return state;
  }
  void restoreToolbarLayout(const QByteArray &state) {
    setToolbarBreaks({});
    QMainWindow::restoreState(state);
  }
  void reflowToolbars() {
    const auto bars = text->toolbars().sliced(0, 3);
    const int limit = bars.first()->maximumRows();
    QList<FlowToolBar *> breaks;
    int used = 0;
    for (auto *bar : bars) {
      if (bar->isHidden())
        continue;
      // Respect manually separated rows and floating or vertical toolbars.
      if (bar->isFloating() || toolBarArea(bar) != Qt::TopToolBarArea ||
          (used && toolBarBreak(bar) && !automaticBreaks.contains(bar))) {
        breaks.clear();
        break;
      }
      const int extent = bar->sizeHint().width();
      if (used && used + extent > contentsRect().width() && breaks.size() + 1 < limit) {
        breaks.append(bar);
        used = 0;
      }
      used += extent;
    }
    setToolbarBreaks(breaks);
    QRect background;
    if (!breaks.isEmpty())
      for (auto *bar : bars)
        if (!bar->isHidden())
          background |= bar->geometry();
    for (auto *bar : bars) {
      bar->setRowLimit(limit, limit - breaks.size());
      bar->setRowBackground(background);
    }
  }
  void setToolbarRows(bool format, int rows) {
    for (auto *bar : text->toolbars())
      if ((bar->objectName() == "formatToolbar") == format)
        bar->setRowLimit(rows);
    if (!format && isVisible())
      reflowToolbars();
  }
  void layoutDefaultToolbars(bool reset = false) {
    auto bars = text->toolbars();
    for (bool format : {false, true}) {
      const auto key = format ? "bar/formatRows" : "bar/fileRows";
      if (reset)
        preferences().remove(key);
      setToolbarRows(format, preferences().value(key, format ? 2 : 1).toInt());
    }
    for (auto *bar : bars) {
      bar->setMovable(true);
      bar->setFloatable(true);
    }
    addToolBar(Qt::TopToolBarArea, bars[0]);
    addToolBar(Qt::TopToolBarArea, bars[1]);
    addToolBar(Qt::TopToolBarArea, bars[2]);
    addToolBarBreak(Qt::TopToolBarArea);
    addToolBar(Qt::TopToolBarArea, bars[3]);
    for (auto *bar : bars)
      bar->setVisible(reset || preferences().value("bar/" + bar->windowTitle(), true).toBool());
  }
  bool fileSidebars() const { return markdownFileMode && active != recentPage; }
  void showColumn(int i, bool visible) {
    QSignalBlocker block(columnToggles[i]);
    columnToggles[i]->setChecked(visible);
    split->widget(i)->setVisible(visible);
    if (i == 1)
      watchVisibleDirectory();
    const auto label = QString(visible ? "隐藏" : "显示") +
                       (folderView ? "文件窗口" : i == 0 ? "图鉴窗口" : "词条窗口");
    columnToggles[i]->setToolTip(label + (i == 0 ? " (F1)" : " (F4)"));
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
    int available = split->contentsRect().width() - editorWidth - text->requestedSearchWidth();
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
    if (folderView) {
      columnToggles[0]->hide();
      columnRequested[0] = false;
      showColumn(0, false);
      columnRequested[1] = preferences().value("folderColumnVisible", true).toBool();
      columnToggles[1]->show();
      showColumn(1, columnRequested[1]);
      split->setSizes({0, 240, qMax(460, width() - 240)});
      return;
    }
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
    preferences().setValue("toolbars", toolbarLayout());
    preferences().setValue("columns", split->saveState());
  }
  void resetDefaultLayout() {
    setToolbarBreaks({});
    auto bars = text->toolbars();
    for (auto *bar : bars) {
      removeToolBar(bar);
      bar->hide();
    }
    layoutDefaultToolbars(true);
    if (!fileSidebars() && !folderView) {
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
    saveLayoutState();
  }
  void updateMenuSeparator() {
    // At fractional scales Windows style clips the separator under menu
    // actions differently from the empty area. Draw one border for the bar.
#ifdef Q_OS_WIN
    // The Vista style paints a system menu brush even with a custom palette.
    if (style()->objectName() == "windowsvista") {
      menuBar()->setStyleSheet("QMenuBar { background-color: palette(window); }");
      return;
    }
#endif
    menuBar()->setStyleSheet(style()->objectName() == "windows"
                                 ? "QMenuBar { border-bottom: 1px solid palette(dark); }"
                                 : "");
  }
#ifdef Q_OS_WIN
  void syncWindowsCaption() {
    // Never create a native handle during construction or teardown.
    const auto hwnd = reinterpret_cast<HWND>(internalWinId());
    if (!hwnd || QGuiApplication::platformName() != "windows")
      return;
    const auto colors = palette();
    const auto nativeColor = [](QColor c) { return RGB(c.red(), c.green(), c.blue()); };
    const COLORREF background = nativeColor(colors.window().color());
    const COLORREF foreground = nativeColor(colors.windowText().color());
    // Older Windows versions reject caption colors and retain their native frame.
    if (SUCCEEDED(DwmSetWindowAttribute(hwnd, DWMWA_CAPTION_COLOR, &background, sizeof background)))
      DwmSetWindowAttribute(hwnd, DWMWA_TEXT_COLOR, &foreground, sizeof foreground);
  }
#endif
  bool event(QEvent *event) override {
    const bool handled = QMainWindow::event(event);
    if (event->type()==QEvent::WindowDeactivate && isVisible() && !busy && text->hasPendingEdits() &&
        !text->isReadOnly() && !text->editingInlineContent()) {
      const auto file=currentBodyPath();
      if (!file.isEmpty())
        for (auto *widget:QApplication::topLevelWidgets()) {
          auto *viewer=dynamic_cast<NotebookWindow *>(widget);
          if (viewer && viewer!=this && viewer->text->isReadOnly() &&
              AppCache::samePath(file,viewer->currentBodyPath())) {
            text->flushContent(false);
            break;
          }
        }
    }
    if (isVisible() && (event->type() == QEvent::Resize || event->type() == QEvent::Show ||
                        event->type() == QEvent::LayoutRequest))
      reflowToolbars();
    if (event->type() == QEvent::StyleChange)
      updateMenuSeparator();
    if (event->type() == QEvent::ApplicationPaletteChange) {
      // Qt caches inherited colors below stylesheet roots, even for rules
      // that only set borders or spacing. Refresh after desktop propagation.
      for (auto *widget : findChildren<QWidget *>())
        if (!widget->styleSheet().isEmpty())
          widget->setStyleSheet(widget->styleSheet());
    }
#ifdef Q_OS_WIN
    switch (event->type()) {
    case QEvent::WinIdChange:
    case QEvent::Show:
    case QEvent::ActivationChange:
    case QEvent::StyleChange:
    case QEvent::PaletteChange:
    case QEvent::ApplicationPaletteChange:
    case QEvent::ThemeChange:
      syncWindowsCaption();
      break;
    default:
      break;
    }
#endif
    return handled;
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (event->type() == QEvent::KeyPress && (watched == tree || watched == branch || watched == this) &&
        text->scrollDocument(static_cast<QKeyEvent *>(event)))
      return true;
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
    reflowToolbars();
    layout()->activate();
    rememberColumnWidths();
    fitSidebars();
    // The first visible layout determines line wrapping and scroll ranges.
    // Explicit fragment jumps run after show(), so they take precedence.
    if (std::exchange(firstShow, false))
      restoreReadingView();
  }
  void rememberNotebook() {
    auto &prefs = preferences();
    prefs.refresh();
    const auto dir = QFileInfo(path).absolutePath();
    notebooks.visit("notebook:" + dir);
    prefs.setValue("customDataLocation", dir);
    prefs.setValue("dataLocation", "custom");
  }
  bool openNotebook(const QString &directory, bool inPlace = false) {
    const auto dir = QDir(directory).canonicalPath();
    if (dir.isEmpty() || !QFileInfo(dir).isDir()) {
      QMessageBox::warning(this, "打开失败", "目录不存在：\n" + directory);
      return false;
    }
    if (!inPlace || folderView)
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
    const auto nextPath = dir + "/notebook.json";
    QJsonArray items;
    QByteArray revision;
    QString recoveryError;
    if (!MdStore::recover(QDir(dir), recoveryError)) {
      QMessageBox::critical(this, "恢复失败", recoveryError);
      return false;
    }
    const bool existing = QFileInfo::exists(nextPath);
    if (existing ? !MdStore::readIndex(nextPath, items, &revision)
                 : !MdStore::discover(QDir(dir), items)) {
      QMessageBox::critical(this, "读取失败", nextPath + "\n请检查同步是否完整、元数据是否冲突。");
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
      text->setNotebookDirectory(dir);
    };
    if (!loadItems(items, dir, LibraryRead::Full, replace)) {
      QMessageBox::critical(this, "读取失败", nextPath);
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
    if (revisions.size() > LazyThreshold || revisions.values().contains(Unloaded))
      return;
    // Other sessions may still have unsaved or undoable image references.
    const auto dirInfo = QFileInfo(path).absoluteDir();
    const auto root = AppCache::directory("rollback");
    if (root.isEmpty() ||
        !QDir(root).entryList({AppCache::snapshotPrefix(dirInfo) + "*"}, QDir::Dirs | QDir::Files).isEmpty())
      return;
    const QString assetsPath = dirInfo.filePath("main/assets");
    QDir assets(assetsPath);
    if (!assets.exists() || QFileInfo(assetsPath).isSymLink() ||
        QFileInfo(assetsPath).isJunction())
      return;
    QSet<QString> referenced;
    for (int i = 0; i < tree->entryCount(); ++i)
      collectItemAssetRefs(tree->entryAt(i), referenced);
    const QString dir = QFileInfo(path).absolutePath();
    collectEntryDirAssetRefs(dir + "/main", referenced);
    if (snapshotValid)
      collectEntryDirAssetRefs(snapshotDir() + "/main", referenced);
    const QStringList files =
        assets.entryList(QDir::Files | QDir::NoSymLinks);
    static const QRegularExpression managed(
        R"(^[0-9a-f]{64}(?:-[0-9]+)?\.png$)");
    for (const QString &file : files)
      if (managed.match(file).hasMatch() && !referenced.contains("assets/" + file))
        (void)MdStore::recycle(assets.filePath(file));
  }
  void clearLibraryItems() {
    recentViews.clear();
    restoreFailed = false;
    QSignalBlocker blockTree(tree);
    QSignalBlocker blockBranch(branch);
    if (librarySearch)
      librarySearch->hide();
    branch->clearAll();
    tree->clearEntries();
    revisions.clear();
    indexRevision.clear();
    atlasStamps.clear();
    directoryStamp = {};
    if (!atlasWatcher.directories().isEmpty())
      atlasWatcher.removePaths(atlasWatcher.directories());
    baseIndex = {};
    movedEntries.clear();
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
    if (!MdStore::readIndex(path, items, &revision))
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
    if (text->isReadOnly() || !snapshotValid || !QFile::exists(snapshotDir() + "/notebook.json"))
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
    // After a first rollback, entries reloaded lazily still have a known
    // revision in the snapshot. Never adopt a later external disk revision.
    for (const auto &name : std::as_const(snapshotFiles)) {
      if (expected.value(name) != Unloaded)
        continue;
      QByteArray bytes;
      if (!MdStore::readBytes(QDir(snap).filePath(MdStore::snapshotName(name)), bytes))
        return false;
      expected.insert(name, MdStore::hash(bytes));
    }
    for (const auto &name : std::as_const(untouchedFiles))
      expected.remove(name);
    expected.insert(cacheRevisions);
    expected.insert("notebook.json", indexRevision.left(64));
    auto commitLock = MdStore::tryIndexLock(QDir(dir));
    if (!commitLock)
      error = "暂时无法写入目录，请重试。";
    PendingSave pending;
    auto affected = snapshotFiles;
    affected.unite(QSet<QString>(revisions.keyBegin(), revisions.keyEnd()));
    affected.subtract(untouchedFiles);
    affected.unite(MdStore::metadataFiles(QDir(dir), baseIndex));
    for (const auto &file : std::as_const(affected))
      if (!reserveFile(pending, file)) {
        error = "文件正在使用或不可写：" + file;
        break;
      }
    QJsonArray disk;
    QByteArray current;
    if (commitLock && error.isEmpty() &&
        (!MdStore::readIndex(path, disk, &current) || current != indexRevision))
      error = "图鉴目录已被外部修改，无法回滚。";
    for (const auto &name : std::as_const(affected)) {
      if (!MdStore::isMetadata(name))
        continue;
      QByteArray bytes;
      if (MdStore::readBytes(QDir(dir).filePath(name), bytes))
        expected.insert(name, MdStore::hash(bytes));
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
      if (!snapshotFiles.contains(it.key()) && !untouchedFiles.contains(it.key()))
        MdStore::removeEntry(QDir(dir), it.key(), it.value());
    pending.locks.clear();
    commitLock.reset();
    if (!reloadFromDisk()) {
      QMessageBox::critical(this, "回滚失败", "无法读取启动时的版本。");
      return false;
    }
    cacheRevisions.clear();
    for (const auto &file : std::as_const(snapshotFiles))
      rememberCache(QDir(dir), file);
    if (autoSave)
      timer.start();
    return true;
  }
  void closeEvent(QCloseEvent *event) override {
    text->flushContent();
    const QString prompt = "存在未保存的更改。关闭前是否保存？";
    if (markdownFileMode) {
      const bool wasRecent = active == recentPage;
      if (wasRecent && markdownFileDirty && !returnToFile()) {
        event->ignore();
        return;
      }
      Formula::flushAssets();
      preferences().setValue("markdownWindow", saveGeometry());
      if (active == recentPage && !folderView)
        preferences().setValue("columns", split->saveState());
      preferences().setValue("markdownToolbars", toolbarLayout());
      if (markdownFileDirty && !confirmSave(prompt)) {
        event->ignore();
        return;
      }
      if (wasRecent && libraryLoaded)
        preferences().setValue(lastEntryKey(), ":recent");
      rememberView();
      removeSnapshot();
      fileLock.reset();
      refreshTimer.stop();
      event->accept();
      return;
    }
    tree->setFocus(); // Commit an in-progress rename before writing.
    preferences().setValue("window", saveGeometry());
    saveLayoutState();
    const bool canClose = !autoSave && dirty ? confirmSave(prompt) : save();
    if (!canClose) {
      event->ignore();
      return;
    }
    rememberLastEntry(active);
    rememberView();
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
  explicit NotebookWindow(const QString &dir, const QString &markdownFile = {}, bool draft = false)
      : path(dir + "/notebook.json") {
    if (draft) {
      markdownFileMode = true;
    } else if (!markdownFile.isEmpty()) {
      markdownFileMode = true;
      if (QFileInfo(markdownFile).isDir()) {
        folderRoot = QFileInfo(markdownFile).canonicalFilePath();
        folderView = new QTreeView;
        branch->setParent(this);
        branch->hide();
      } else {
        markdownFilePath = QFileInfo(markdownFile).absoluteFilePath();
      }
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
    updateMenuSeparator();
    text->setupResetLayout([this] { resetDefaultLayout(); });
    text->setNotebookDirectory(dir);
    text->setupDataLocation([this](const QString &dir) { return openNotebook(dir); });
    {
      const auto &files = text->fileActions();
      if (auto *fileMenu = qobject_cast<QMenu *>(files.revealCurrent->parent()))
        connect(fileMenu, &QMenu::aboutToShow, this, [this] { updateRevealAction(true); });
      connect(files.revealCurrent, &QAction::triggered, this, [this] {
        const auto file = currentBodyPath();
        if (!file.isEmpty()) FileManager::reveal(this, file);
      });
      connect(files.openFolder, &QAction::triggered, this, [this] {
        const auto dir = QFileDialog::getExistingDirectory(this, "打开文件夹",
            folderView ? folderRoot : QFileInfo(path).absolutePath());
        if (!dir.isEmpty())
          openWindow(dir, dir, {}, {}, manualReadOnly);
      });
      connect(files.recent, &QAction::triggered, this, [this] { visit([&] { showRecent(); }); });
      connect(files.privateView, &QAction::toggled, this, &NotebookWindow::setPrivateView);
      connect(files.newEntry, &QAction::triggered, this, [this] { addFirst(nullptr); });
      connect(files.mounts, &QMenu::aboutToShow, this, [this, menu = files.mounts] {
        populateMountMenu(menu, tree->currentEntry());
      });
      connect(files.save, &QAction::triggered, this, [this] {
        if (text->isReadOnly())
          return;
        if (active == recentPage)
          saveMarkdownFile(true);
        else
          save(nullptr, true);
      });
      connect(files.saveAll, &QAction::triggered, this, [this] { save(); });
      connect(files.resolveConflict, &QAction::triggered, this, [this] { save(nullptr, true); });
      connect(files.batchSearch, &QAction::triggered, this, &NotebookWindow::showLibrarySearch);
      connect(files.history, &QAction::triggered, this, &NotebookWindow::showHistory);
      connect(files.portable, &QAction::triggered, this, [this] { libraryOperation(true); });
      connect(files.verify, &QAction::triggered, this, [this] { libraryOperation(false); });
      files.saveAs->setIcon(text->icon("M4 3h13l3 3v7M4 3v18h7M8 3v6h8V3M13 21l1-4 6-6 3 3-6 6z"));
      connect(files.saveAs, &QAction::triggered, this, [this] { saveMarkdownFile(true); });
      writeActions = {files.newEntry, files.save, files.saveAs, files.importArchive,
                      files.importHtml, files.importUrl, files.importEpub};
      readOnlyAction->setEnabled(false);
      connect(readOnlyAction, &QAction::triggered, this, &NotebookWindow::toggleReadOnly);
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
        if (on)
          timer.start();
        else
          timer.stop();
      });
      connect(files.interval, &QAction::triggered, this, &NotebookWindow::configureAutoSaveInterval);
      connect(rollbackAction, &QAction::triggered, this, [this] { rollbackToStartup(); });
      rollbackAction->setEnabled(false);
    }
    layoutDefaultToolbars();
    setCentralWidget(split);
    tree->setFrameShape(QFrame::NoFrame);
    branch->setFrameShape(QFrame::NoFrame);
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
      auto *bar = text->addSidebarHeader(layout, index == 0 ? "关闭图鉴" : folderView ? "关闭文件" : "关闭词条",
                                         [this, index] { columnToggles[index]->setChecked(false); });
      layout->addWidget(content, 1);
      split->addWidget(panel);
      return bar;
    };
    auto *rootBar = column(left, 0);
    auto *childBar = column(folderView ? folderView : branch, 1);
    if (folderView) {
      folderView->setFrameShape(QFrame::NoFrame);
      text->watchFolderPane(split->widget(1));
      setupFolder(childBar);
    }
    split->addWidget(text);
    // Handle 2 precedes the editor whenever either entry pane is visible.
    // When the outline is open its own handle already borders the document.
    auto *edge = new QHBoxLayout(split->handle(2));
    edge->setContentsMargins(0, 0, 0, 0);
    auto *line = sidebarEdge = new QWidget;
    line->setFixedWidth(1);
    line->setStyleSheet("background: #b4b4b4;");
    line->setAttribute(Qt::WA_TransparentForMouseEvents);
    edge->addWidget(line, 0, Qt::AlignRight);
    line->setHidden(text->outlineVisible());
    connect(text->outlineAction(), &QAction::toggled, line, [this, line](bool visible) {
      line->setHidden(visible || text->requestedSearchWidth());
    });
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
    readOnlyIndicator = new QToolButton(corner);
    readOnlyIndicator->setText(readOnlyAction->text());
    connect(readOnlyIndicator, &QToolButton::clicked, readOnlyAction, &QAction::trigger);
    readOnlyIndicator->setToolButtonStyle(Qt::ToolButtonTextOnly);
    readOnlyIndicator->setFocusPolicy(Qt::NoFocus);
    readOnlyIndicator->setAutoRaise(true);
    readOnlyIndicator->hide();
    navigation->addWidget(readOnlyIndicator);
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
    auto *clock = new QToolButton(columnButtons);
    clock->setObjectName("recentFilesButton");
    clock->setAutoRaise(true);
    clock->setFocusPolicy(Qt::NoFocus);
    clock->setToolButtonStyle(Qt::ToolButtonIconOnly);
    clock->setIconSize({16, 16});
    auto *recentAction = text->fileActions().recent;
    recentAction->setIcon(text->icon("M12 2a10 10 0 1 0 0 20a10 10 0 1 0 0-20M12 6v6l4 2"));
    clock->setIcon(recentAction->icon());
    clock->setAccessibleName(recentAction->text());
    clock->setToolTip("最近的文件，再次点击返回原位置");
    connect(clock, &QToolButton::clicked, this, [this, recentAction] {
      if (active == recentPage)
        travel(false, true);
      else
        recentAction->trigger();
    });
    buttons->addWidget(clock);
    for (int i = 0; i < 2; ++i) {
      auto *button = new QToolButton(columnButtons);
      columnToggles << button;
      buttons->addWidget(button);
      button->setAutoRaise(true);
      button->setCheckable(true);
      button->setIconSize({16, 16});
      button->setIcon(folderView ? text->icon("M2 6V4h7l3 3h10v13H2z") :
                      i == 0 ? InterfaceIcon::atlas() : InterfaceIcon::entry());
      const QString key = i == 0 ? "firstColumnVisible" : "secondColumnVisible";
      button->setObjectName(key);
      auto *toggle = new QShortcut(QKeySequence(i == 0 ? Qt::Key_F1 : Qt::Key_F4), this);
      toggle->setAutoRepeat(false);
      connect(toggle, &QShortcut::activated, button, [button] {
        // A hidden toolbar still has usable commands. Standalone documents
        // explicitly hide the unavailable column buttons themselves.
        if (!button->isHidden())
          button->click();
      });
      connect(button, &QToolButton::toggled, this, [this, i, key](bool visible) {
        columnRequested[i] = visible;
        preferences().setValue(folderView ? "folderColumnVisible" : key, visible);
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
      restoreToolbarLayout(toolbarState);
    else if (markdownFileMode)
      restoreToolbarLayout(preferences().value("toolbars").toByteArray());
    if (!markdownFileMode)
      restoreSidebars(false);
    text->syncToolbarChecks();
    text->refreshContext();
    layoutTimer.setSingleShot(true);
    connect(&layoutTimer, &QTimer::timeout, this, [this] { saveLayoutState(); });
    for (auto *bar : text->toolbars()) {
      bar->setContextMenuPolicy(Qt::CustomContextMenu);
      connect(bar, &QWidget::customContextMenuRequested, this, [this, bar](QPoint point) {
        auto *menu = createPopupMenu();
        if (!menu)
          menu = new QMenu(this);
        menu->setAttribute(Qt::WA_DeleteOnClose);
        if (!menu->isEmpty())
          menu->addSeparator();
        auto *rows = menu->addMenu("最多显示的排数");
        const bool format = bar->objectName() == "formatToolbar";
        auto *choices = new QActionGroup(rows);
        for (int i = 1; i <= 3; ++i) {
          auto *a = rows->addAction(QString::number(i), this, [this, format, i] {
            preferences().setValue(format ? "bar/formatRows" : "bar/fileRows", i);
            setToolbarRows(format, i);
          });
          choices->addAction(a);
          a->setCheckable(true);
          a->setChecked(i == bar->maximumRows());
        }
        menu->popup(bar->mapToGlobal(point));
      });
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
      if (branch->current()) {
        movedEntries.insert(static_cast<Entry *>(branch->current())->sourcePath);
        select(branch->current());
      }
      markDirtyItem(branch->current() ? branch->current()
                                      : branch->owner());
      changed();
    };
    timer.setObjectName("notebookAutoSave");
    timer.setSingleShot(false);
    timer.setInterval(
        qBound(1, preferences().value("autoSaveIntervalMinutes", 5).toInt(),
               1440) *
        60 * 1000);
    connect(&timer, &QTimer::timeout, this, [this] {
      if (autoSave && dirty && !busy && !text->editingFormula() &&
          !QApplication::activeModalWidget() && !QApplication::activePopupWidget()) {
        save(nullptr, false, true);
      }
    });
    connect(&refreshTimer, &QTimer::timeout, this, &NotebookWindow::refreshFromDisk);
    directoryTimer.setSingleShot(true);
    directoryTimer.setInterval(150);
    connect(&directoryTimer, &QTimer::timeout, this, &NotebookWindow::refreshFromDisk);
    connect(&atlasWatcher, &QFileSystemWatcher::directoryChanged, this, &NotebookWindow::scheduleDirectoryRefresh);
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
              if (item == active)
                updateContentTitle();
              markDirtyItem(item);
              changed();
            });
    connect(branch, &QTreeWidget::itemChanged, this,
            [this](Item *item, int) {
              if (updatingDirtyMarkers)
                return;
              if (item == active)
                updateContentTitle();
              markDirtyItem(item);
              changed();
            });
    text->setupFileSearch([this] {
      return !markdownFileMode && active && active != recentPage
                 ? static_cast<Entry *>(active)->sourcePath : QString();
    }, [this] { return currentDocumentTitle(); },
    [this] { return active && !isSecondLevel(active); },
    [this] { return Tree::privateRoot(active) != nullptr; },
    [this](const Office::FileSearch &query) { return searchFiles(query); });
    applyPrivateView();
    text->reverted = [this] {
      if (active == recentPage)
        return;
      if (markdownFileMode) {
        markdownFileDirty = dirtyBeforeInput;
        if (!markdownFileDirty && markdownConflict) {
          markdownConflict = false;
          bodyStamp = {};
        }
        updateContentTitle();
      } else {
        if (auto *entry = currentEntry(); entry && !entry->bodyDirty && entry->externalConflict) {
          entry->externalConflict = false;
          bodyStamp = {};
        }
        updateDirtyMarks();
      }
    };
    text->touched = [this] {
      if (active == recentPage || text->isReadOnly())
        return;
      if (markdownFileMode) {
        dirtyBeforeInput = markdownFileDirty;
        markdownFileDirty = true;
        timer.stop();
        updateContentTitle();
      } else {
        markDirtyItem(active);
        changed(false);
        updateContentTitle(true);
      }
    };
    text->edited = [this](const QString &body, const QString &rich) {
      if (text->isReadOnly())
        return;
      if (markdownFileMode && active != recentPage) {
        markdownFileContent = body;
        markdownFileRich = styleWarning.isEmpty() ? rich : QString();
        // Replaying history can land exactly on the disk version even if
        // the hidden pane still needs projection. Compare the serialized
        // spelling, companion and ending. Keep conflicts and drafts guarded.
        markdownFileDirty = markdownFilePath.isEmpty() || markdownConflict ||
            text->lineEndingName() != savedEnding || rich != fileStyle.html || body != savedSource;
        timer.stop();
        updateContentTitle();
        return;
      }
      if (active) {
        QSignalBlocker blockTree(tree), blockBranch(branch);
        const auto ending = text->lineEndingName();
        if (active != recentPage && activeFile().isEmpty())
          structureDirty = true;
        static_cast<Entry *>(active)->pendingVersion = text->fileVersion();
        static_cast<Entry *>(active)->bodyDirty = true;
        active->setData(0, Body, body);
        active->setData(0, Rich, styleWarning.isEmpty() ? rich : QString());
        active->setData(0, LineEnding, ending);
      }
      if (active == recentPage)
        return;
      markDirtyItem(active);
      changed(false);
      updateContentTitle();
    };
    auto *root = addAction("图鉴", QKeySequence::New, this, [this] { addFirst(nullptr); });
    root->setToolTip("新建图鉴");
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
          byId.insert(value.toObject()["sourcePath"].toString(), value.toObject());
        for (const auto &item : std::as_const(byId)) {
          const auto title = RecentFiles::pageTitle(byId, item["sourcePath"].toString());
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
      const auto url = documentLink(href, text->linkDirectory());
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
    connect(text->fileActions().newDraft, &QAction::triggered, this, &NotebookWindow::newMarkdownFromDialog);
    text->setupNewMarkdown([this] {
      if (markdownFileMode || active == recentPage || !active) {
        openWindow(QFileInfo(path).absolutePath(), {}, {}, {}, false, true);
        return;
      }
      if (isSecondLevel(active))
        addSecond(itemOwner(active), active);
      else
        addSecond(active);
    });
    auto *child =
        addAction("词条", QKeySequence("Ctrl+Alt+N"), this, [this] {
          if (tree->currentItem())
            addSecond(tree->currentItem());
        });
    child->setToolTip("新建词条");
    auto *leftChild = addAction("新建子图鉴", this, [this] {
      if (tree->currentItem())
        addFirst(tree->currentItem());
    });
    leftChild->setToolTip("新建子图鉴");
    auto *nested = addAction("新建子词条", this, [this] {
      if (Item *owner = branch->owner())
        addSecond(owner, branch->current());
    });
    root->setIcon(InterfaceIcon::atlas());
    child->setIcon(InterfaceIcon::entry());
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
    for (QTreeWidget *view : QList<QTreeWidget *>{tree, branch}) {
      if (folderView && view == branch)
        continue;
      auto *bar = view == tree ? rootBar : childBar;
      auto *createAction = view == tree ? root : child;
      bar->addAction(createAction);
      auto *button =
          qobject_cast<QToolButton *>(bar->widgetForAction(createAction));
      button->setToolButtonStyle(Qt::ToolButtonTextBesideIcon);
      auto *childAction = view == tree ? leftChild : nested;
      bar->addAction(childAction);
      auto *childButton = bar->widgetForAction(childAction);
      childButton->setFixedSize(Editor::sidebarButtonSize);
      if (view == tree)
        childButton->setToolTip("新建子图鉴");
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
      bar->widgetForAction(rename)->setFixedSize(Editor::sidebarButtonSize);
      auto *del =
          view->addAction(view == tree ? "删除图鉴" : "删除词条", QKeySequence::Delete, this, [this, view] {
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
      bar->widgetForAction(del)->setFixedSize(Editor::sidebarButtonSize);
      auto *optionsButton = new QToolButton;
      optionsButton->setAutoRaise(true);
      optionsButton->setText("选项");
      optionsButton->setIcon(text->icon("M4 6h16M4 12h16M4 18h16"));
      optionsButton->setToolButtonStyle(Qt::ToolButtonIconOnly);
      optionsButton->setFixedSize(Editor::sidebarButtonSize);
      optionsButton->setToolTip(view == tree ? "图鉴选项" : "词条选项");
      auto *optionsMenu = new QMenu(optionsButton);
      if (view == tree)
        optionsMenu->addMenu(text->fileActions().mounts);
      text->addExpansionOptions(optionsMenu, expansionSetting(view), view == tree, [this, view](bool open) {
        if (!open)
          view->collapseAll();
        else if (view == tree || !Tree::privateRoot(branch->owner()))
          Tree::expandPublicItems(view);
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
              [this, view, rename, del, recursive, optionsMenu](QPoint p) {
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
                  const auto id = static_cast<Entry *>(clicked)->sourcePath;
                  menu.addAction("在新窗口中打开", this, [this, id, clicked] {
                    if (!markdownFileMode && (clicked->data(0, Dirty).toBool() ||
                        clicked->data(0, EntryFile).toString().isEmpty()) && !save())
                      return;
                    openWindow(QFileInfo(path).absolutePath(), {}, {}, id, manualReadOnly);
                  });
                  const auto dir = QFileInfo(path).absoluteDir();
                  const auto file = clicked->data(0, EntryFile).toString();
                  const auto mount = clicked->data(0, Mount).toString();
                  QString target;
                  if (!mount.isEmpty())
                    target = MdStore::mountPath(dir, mount);
                  else if (!file.isEmpty()) {
                    target = dir.absoluteFilePath(file);
                    // An inferred parent can have a directory but no page yet.
                    if (!QFileInfo::exists(target) && QFileInfo(target.chopped(3)).isDir())
                      target.chop(3);
                  }
                  FileManager::addRevealAction(menu, this, target);
                  menu.addSeparator();
                }
                if (markdownFileMode) {
                  if (clicked)
                    menu.exec(view->viewport()->mapToGlobal(p));
                  return;
                }
                if (clicked) {
                  const bool local = clicked->data(0, EntryReadOnly).toBool();
                  auto *parent = clicked->parent() ? clicked->parent() : itemOwner(clicked);
                  auto *protect = menu.addAction(Tree::readOnlyRoot(parent) ? "只读（上级已设为只读）" : "只读");
                  protect->setCheckable(true);
                  protect->setChecked(local);
                  protect->setEnabled(!manualReadOnly && (!text->isReadOnly() || entryProtected()));
                  connect(protect, &QAction::triggered, this, [this, clicked] { toggleEntryReadOnly(clicked); });
                  menu.addSeparator();
                }
                if (view == tree)
                  populateMountMenu(menu.addMenu("挂载"), clicked);
                const auto browse = menu.actions();
                const auto owner = view == tree ? clicked : tree->currentItem();
                if (view == tree) {
                  menu.addAction(InterfaceIcon::atlas(), "新建图鉴", this,
                                 [this] { addFirst(nullptr); });
                  if (owner) {
                    menu.addAction("新建子图鉴", this, [this, owner] {
                      addFirst(owner);
                    });
                    menu.addAction(InterfaceIcon::entry(), "新建词条", this, [this, owner] {
                      tree->setCurrentItem(owner);
                      if (!text->isReadOnly())
                        addSecond(owner);
                    });
                  }
                } else {
                  if (tree->currentItem())
                    menu.addAction(InterfaceIcon::entry(), "新建词条", this, [this] {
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
                      auto *lower = menu.addAction("降低为词条", this,
                                     [this, clicked] { changeEntryLevel(clicked); });
                      lower->setEnabled(clicked->parent() || tree->entryCount() > 1);
                    } else {
                      menu.addAction("复制到……", this,
                                     [this, clicked] { copySecondEntryTo(clicked); });
                      menu.addAction("移动到……", this,
                                     [this, clicked] { moveSecondEntryTo(clicked); });
                      menu.addAction("提升为图鉴", this,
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
                if (text->isReadOnly() || Tree::readOnlyRoot(clicked))
                  for (auto *action : menu.actions())
                    if (!browse.contains(action) && !action->text().startsWith("导出"))
                      action->setEnabled(false);
                menu.addSeparator();
                auto options = optionsMenu->actions();
                options.removeOne(text->fileActions().mounts->menuAction());
                menu.addActions(options);
                menu.exec(view->viewport()->mapToGlobal(p));
              });
    }
  }
  bool importEpub(const QString &file, QString &error) {
    if (markdownFileMode || text->isReadOnly()) {
      error = "请先回到词典并完成当前编辑。";
      return false;
    }
    text->flushContent();
    Epub::Book book;
    if (!Epub::read(file, entryDirectory(), book, error))
      return false;
    int total = 1;
    tree->forEachEntry([&](Item *) { ++total; });
    branch->forEachEntry([&](Item *) { ++total; });
    if (total + book.chapters.size() > MaxNodes) {
      error = "导入后词条总数将超过限制。";
      return false;
    }
    auto *owner = create(nullptr, childTitle(tree->invisibleRootItem(), book.front.title), book.front.body);
    QList<Item *> items;
    for (const auto &chapter : book.chapters) {
      auto *entry = create(nullptr, chapter.title, chapter.body);
      entry->setData(0, Dirty, true);
      branch->appendNew(owner, entry, items.value(chapter.parent));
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
    text->flushContent();
    Formula::flushAssets();
    Epub::Book book;
    auto data = entryDirectory();
    if (markdownFileMode || active == recentPage) {
      data = QDir(text->assetDirectory());
      book.front = {currentDocumentTitle(), text->currentMarkdown(), {}};
    } else {
      if (!isTreeOwner(owner) || hiddenEntry(owner)) {
        error = "请先选择图鉴。";
        return false;
      }
      if (!loadSubtree(owner, error, false, true))
        return false;
      auto section = [this](Item *node, int parent) {
        return Epub::Section{node->text(0), node->data(0, Body).toString(),
                             node->data(0, Rich).toString(), parent, entryBase(node)};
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
    DocumentProgress::Scope progress("正在导出 EPUB…", book.chapters.size()+2, this);
    return Epub::write(file, data, book, error, [&](int done) { progress.set(done); });
  }
  void exportEpubDialog(Item *owner = nullptr) {
    if (!owner && !markdownFileMode && active != recentPage)
      owner = tree->currentItem();
    const auto name = owner ? owner->text(0) : currentDocumentTitle();
    auto file = QFileDialog::getSaveFileName(this, "导出为 EPUB", MdStore::exportBaseName(name) + ".epub",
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
    text->flushContent();
    Formula::flushAssets();
    auto lock = MdStore::tryWriteLock(file);
    if (!lock) {
      error = "文件正在使用或不可写：\n" + file;
      return false;
    }
    if (!loadSubtree(source, error))
      return false;
    return EntryArchive::write(file, entryDirectory(), tree, branch, source, privateView, error);
  }
  bool importArchive(const QString &file, Item *destination, QString &error) {
    if (text->isReadOnly() || Tree::readOnlyRoot(destination)) {
      error = "只读模式";
      return false;
    }
    text->flushContent();
    Item *selected = nullptr;
    if (!EntryArchive::read(file, entryDirectory(), tree, branch,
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
    copy->setData(0, OriginDirectory, entryBase(source));
    const QString rich = source->data(0, Rich).toString();
    if (!rich.isEmpty())
      copy->setData(0, Rich, rich);
    if (Tree::isPrivate(source))
      copy->setData(0, Private, true);
    if (source->data(0, EntryReadOnly).toBool())
      copy->setData(0, EntryReadOnly, true);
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
      branch->appendNew(newOwner, newChild, newParent);
      copySecondLevelChildren(oldChild, newOwner, newChild);
    }
  }
  Item *copySecondLevelEntry(Item *source, Item *newOwner,
                             Item *newParent) {
    if (!source || !newOwner || hiddenEntry(source))
      return nullptr;
    Item *copy = cloneEntryShallow(source, nullptr);
    branch->appendNew(newOwner, copy, newParent);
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
    if (!source || !result || Tree::readOnlyRoot(source))
      return false;
    QDialog dialog(this);
    const bool changingLevel = firstLevel == isSecondLevel(source);
    const QString operation = changingLevel
        ? (firstLevel ? QStringLiteral("提升为图鉴") : QStringLiteral("降低为词条"))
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
          if (item == recentPage || hiddenEntry(item) || Tree::readOnlyRoot(item) || isDescendantOf(item, source))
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
          if (owner == recentPage || hiddenEntry(owner) || Tree::readOnlyRoot(owner) || isDescendantOf(owner, source))
            continue;
          addRow(QString(qMax(0, depth), QChar(0x3000)) +
                     destinationTitle(owner) + QStringLiteral("（顶层）"),
                 owner, nullptr);
          std::function<void(Item *, int)> walkEntries =
              [&](Item *entry, int entryDepth) {
                if (!entry || hiddenEntry(entry) || Tree::readOnlyRoot(entry) || isDescendantOf(entry, source))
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
    if (active != entry && branch->currentItem() == entry)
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
    if (!promote) {
      QList<Item *> pending{item};
      while (!pending.isEmpty()) {
        const auto *node = pending.takeLast();
        if (!node->data(0, Mount).toString().isEmpty()) {
          statusBar()->showMessage("请先解除图鉴的目录挂载。", 4000);
          return;
        }
        for (int i = 0; i < node->childCount(); ++i)
          pending.append(node->child(i));
      }
    }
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
    text->flushContent();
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
      auto *target = dest.parent ? dest.parent : tree->invisibleRootItem();
      item->setText(0, childTitle(target, item->text(0)));
      target->addChild(item);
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
        branch->appendNew(dest.owner, item, dest.parent);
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
    QString error;
    if (!loadSubtree(source, error, true)) {
      QMessageBox::warning(this, "复制失败", error);
      return;
    }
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
    moved->setText(0, childTitle(destinationParent, moved->text(0)));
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
    QString error;
    if (!loadSubtree(source, error, true)) {
      QMessageBox::warning(this, "复制失败", error);
      return;
    }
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
    assignOwner(moved, dest.owner);
    branch->appendNew(dest.owner, moved, dest.parent);
    selectBranchEntry(dest.owner, moved);
    markDirtyItem(moved);
    changed();
  }
  QString lastEntryKey() const {
    // Keep the pre-notebook preference associated with the original library.
    return AppCache::samePath(preferences().value("originalNotebook").toString(), path)
               ? QStringLiteral("lastEntryFile") : recent.lastEntryKey();
  }
  void rememberLastEntry(Item *item) {
    // A failed lazy read leaves the previous selection (often the owner)
    // on screen. It must not replace the target on close or notebook switch.
    if (restoreFailed)
      return;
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
      if (AppCache::samePath((*it)->data(0, EntryFile).toString(), file))
        return *it;
    Item *match = nullptr;
    branch->forEachEntry([&](Item *item) {
      if (!match && AppCache::samePath(item->data(0, EntryFile).toString(), file))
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
      if (active != item && tree->currentItem() == item)
        select(item);
      tree->scrollToItem(item);
    }
    // Selecting a descendant can expand its ancestors in QTreeView.
    restoreExpansion(tree);
    restoreExpansion(branch);
  }
  QDir entryDirectory() const {
    return QDir(QFileInfo(path).absoluteDir().filePath("main"));
  }
  static QJsonObject exportCommand(const QJsonObject &request, const QJsonArray &rows) {
    const auto dir = request["notebook"].toString();
    const auto file = QFileInfo(request["arg"].toString()).absoluteFilePath();
    const auto id = request["root"].toString();
    const bool epub = file.endsWith(".epub", Qt::CaseInsensitive);
    if ((!epub && !file.endsWith(".zip", Qt::CaseInsensitive)) || (epub && id.isEmpty()))
      return Cli::fail("请指定 ZIP 文件，或指定 EPUB 文件和 --root 图鉴首页路径。", 2);
    QScopedValueRollback<bool> view(privateView, request["private"].toBool());
    NotebookWindow book(dir);
    if (!book.loadItems(rows, dir))
      return Cli::fail("无法读取要导出的词条。");
    book.tree->sortAbout();
    auto *root = id.isEmpty() ? nullptr : book.entryByPath(id);
    if (!id.isEmpty() && (!root || hiddenEntry(root)))
      return Cli::missing();
    if (epub && isSecondLevel(root))
      return Cli::fail("EPUB 需要图鉴。", 2);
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
      if (qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_READ") == 1 ||
          qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1) {
        result["layout"] = text->readWindowStatus();
        result[text->isReadOnly() ? "windowedRead" : "windowedEdit"] = text->readWindowStatus() == "active";
      }
      if (folderView)
        result["folder"] = folderRoot;
      if (markdownFileMode)
        result["file"] = markdownFilePath;
      else {
        result["notebook"] = QFileInfo(path).absolutePath();
        if (!activeFile().isEmpty())
          result["file"] = QFileInfo(path).absoluteDir().filePath(activeFile());
      }
      result["conflict"] = currentConflict();
      result["autoSave"] = !markdownFileMode && autoSave && !currentConflict();
      const auto file = result.value("file").toString();
      if (!file.isEmpty() && active != recentPage) {
        const auto revision = markdownFileMode ? markdownRevision : revisions.value(activeFile());
        Cli::describeStyle(result, file, MdStore::readFileStyle(file, revision));
        result["html"] = result.value("htmlPath");
      }
      if (active == recentPage)
        result["recent"] = true;
      else if (active) {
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
      auto *target = entryByPath(arg);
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
      text->locateActive(hit);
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
    if (cmd == "select") {
      const int start = r["start"].toString().toInt();
      const int end = r.contains("end") ? r["end"].toString().toInt() : start;
      auto valid = [&](int pos) {
        return pos >= 0 && pos < cursor.document()->characterCount() &&
               !cursor.document()->characterAt(pos).isLowSurrogate();
      };
      if (start > end || !valid(start) || !valid(end))
        return Cli::fail("选区超出文档或截断字符。", 2);
      cursor.setPosition(start);
      cursor.setPosition(end, QTextCursor::KeepAnchor);
      text->setEditingCursor(cursor);
      return Cli::success({{"start",start},{"end",end},
                           {"selection",cursor.selectedText().replace(QChar::ParagraphSeparator, '\n')}});
    }
    if (cmd == "actions" || cmd == "action") {
      // Only synchronous, non-dialog actions are suitable for IPC.
      static const QStringList names{"全选","加粗","斜体","下划线","删除线","清除选中格式",
          "增大字号","减小字号","左对齐","居中","右对齐","两端对齐","正文","标题 1","标题 2",
          "标题 3","标题 4","标题 5","标题 6","有序列表","无序列表","引用","代码块","行内代码","分隔线"};
      QJsonArray actions;
      const auto available = findChildren<QAction *>();
      for (const auto &name : names) {
        auto it = std::find_if(available.begin(), available.end(),
                               [&](QAction *action) { return action->text() == name; });
        if (it == available.end())
          continue;
        auto *action = *it;
        const bool enabled = action->isEnabled() &&
            (name == "全选" || (!text->isReadOnly() && !text->inSource()));
        if (cmd == "action" && arg == name) {
          if (!enabled)
            return Cli::fail("当前模式下操作不可用。", 4);
          action->trigger();
          return status();
        }
        actions.append(QJsonObject{{"name",name},{"enabled",enabled},{"checked",action->isChecked()},
                                   {"shortcut",action->shortcut().toString(QKeySequence::PortableText)}});
      }
      return cmd == "actions" ? Cli::success({{"actions",actions}}) : Cli::fail("未找到操作。", 3);
    }
    if (text->isReadOnly() && (markdownFileMode || manualReadOnly ||
        (cmd != "save-all" && !(cmd == "save" && r["all"].toBool()))))
      return Cli::fail("当前文档只读。", 4);
    if (cmd == "save" || cmd == "save-all") {
      QString error;
      if (!save(&error, cmd == "save" && !r["all"].toBool()))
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
                         const QString &entryId = {}, bool manualReadOnly = false, bool draft = false) {
    auto *window = new NotebookWindow(dir, file, draft);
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
    refreshTimer.setTimerType(Qt::CoarseTimer);
    refreshTimer.start(2500);
    if (!folderView && !preferences().contains("originalNotebook"))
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
      auto *target = entryByPath(entryId);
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
    QString recoveryError;
    if (!MdStore::recover(dir, recoveryError)) {
      QMessageBox::critical(this, "恢复失败", recoveryError);
      return false;
    }
    QJsonArray items;
    const bool existing = QFileInfo::exists(path);
    if (!(existing ? MdStore::readIndex(path, items, &indexRevision) : MdStore::discover(dir, items)) ||
        !loadItems(items, dir.absolutePath())) {
      timer.stop();
      QMessageBox::critical(this, "读取失败", path + "\n请检查同步是否完整、元数据是否冲突。");
      return false;
    }
    return finishLibraryLoad(existing);
  }
  bool finishLibraryLoad(bool existing) {
    libraryLoaded = true;
    if (!existing) {
      if (!tree->entryCount())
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
