#include "tests/probe.h"
#include <QtTest/QTest>

namespace mount_menu_probe {
static void check(bool value, const char *what) {
  if (!value)
    qFatal("%s", what);
}
static QAction *find(QMenu *menu, const QString &label) {
  for (auto *a : menu->actions())
    if (a->text() == label)
      return a;
  qFatal("missing menu item %s", qPrintable(label));
  Q_UNREACHABLE();
}
// Use real menu actions, the non-native directory chooser and confirmation
// dialogs. A failed move must leave both the page and its write lock intact.
static void invoke(QAction *action, const QString &folder = {}, bool confirm = true, bool error = false) {
  check(action->isEnabled(), "action disabled");
  bool picked = false, answered = false, warned = false;
  QTimer timer;
  QObject::connect(&timer, &QTimer::timeout, [&] {
    auto *modal = QApplication::activeModalWidget();
    if (!modal)
      return;
    if (auto *dialog = qobject_cast<QFileDialog *>(modal)) {
      check(!folder.isEmpty() && !picked, "unexpected folder chooser");
      dialog->setDirectory(QFileInfo(folder).absolutePath());
      dialog->selectFile(folder);
      dialog->findChild<QLineEdit *>("fileNameEdit")->setText(QFileInfo(folder).fileName());
      check(dialog->selectedFiles().value(0) == folder, "wrong target");
      picked = true;
      QMetaObject::invokeMethod(dialog, "accept");
    } else if (auto *box = qobject_cast<QMessageBox *>(modal)) {
      if (box->icon() == QMessageBox::Question) {
        answered = true;
        box->button(confirm ? QMessageBox::Yes : QMessageBox::No)->click();
      } else {
        if (!error)
          qFatal("unexpected warning: %s", qPrintable(box->text()));
        warned = true;
        box->accept();
      }
    } else
      qFatal("unexpected modal");
  });
  timer.start(10);
  action->trigger();
  timer.stop();
  check(picked == !folder.isEmpty() && warned == error, "dialog flow");
  if (folder.isEmpty() || action->text().contains("当前图鉴") || action->text().startsWith("移动"))
    check(answered, "missing confirmation");
  QApplication::processEvents();
}

int run(int argc, char **argv) {
  QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc, argv);
  QTemporaryDir tmp;
  const QDir root(tmp.path());
  const auto book = root.filePath("book"), folder = root.filePath("外部 #1");
  dataDirectory() = book;
  initializePreferences(preferences());
  check(root.mkpath(folder) && root.mkpath("conflict") && root.mkpath("child") &&
        root.mkpath("book/main/home"), "create directories");
  const auto source = root.filePath("book/main/home/README.md");
  const auto homepage = root.filePath("外部 #1/README.md");
  const auto target = root.filePath("外部 #1/page.md");
  check(MdStore::writeBytes(source, "local") && MdStore::writeBytes(target, "page") &&
        MdStore::writeBytes(root.filePath("conflict/README.md"), "untouched"), "write fixture");
  createTestIndex(QDir(book), {QJsonObject{{"kind","first"},{"title","home"},{"sourcePath","atlas"},
                                         {"file","main/home/README.md"}}});
  NotebookWindow window(book);
  check(window.start("main/home/README.md"), "open notebook");
  window.resize(1350, 800);
  window.show();
  app.processEvents();
  Tree *tree = nullptr;
  Branch *branch = nullptr;
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>()) {
    if (auto *t = dynamic_cast<Tree *>(widget)) tree = t;
    if (auto *b = dynamic_cast<Branch *>(widget)) branch = b;
    if (auto *e = dynamic_cast<Editor *>(widget)) editor = e;
  }
  check(tree && branch && editor, "missing controls");
  auto *menu = editor->fileActions().mounts;
  auto command = [&](const QString &label) {
    menu->aboutToShow();
    return find(menu, label);
  };
  auto *page = window.findChild<QTextEdit *>();
  check(!command("恢复为默认位置…")->isEnabled(), "local atlas already at default");
  page->moveCursor(QTextCursor::End);
  page->insertPlainText(" edited");
  invoke(command("挂载当前图鉴到目录…"), root.filePath("conflict"), true, true);
  QByteArray bytes;
  check(!page->isReadOnly() && !MdStore::tryWriteLock(source) &&
        MdStore::readBytes(root.filePath("conflict/README.md"), bytes) && bytes == "untouched" &&
        MdStore::readBytes(source, bytes) && bytes == "local edited", "failed mount lost data or write lock");
  invoke(command("挂载当前图鉴到目录…"), folder);
  check(!page->isReadOnly() && !MdStore::tryWriteLock(homepage) && !QFile::exists(source) &&
        MdStore::readBytes(homepage, bytes) && bytes == "local edited" &&
        branch->topLevelItemCount() == 1, "mounted page unavailable");
  branch->setCurrentItem(branch->topLevelItem(0));
  check(page->toPlainText() == "page" && !MdStore::tryWriteLock(target), "page of mounted atlas");
  const auto destination = root.filePath("移动 #2");
  const auto moved = destination + "/page.md";
  const auto local = root.filePath("book/main/home/page.md");
  check(root.mkpath(destination) && root.mkpath(folder + "/assets") &&
        MdStore::writeBytes(folder + "/assets/picture.png", "picture"), "create attachment");
  invoke(command("移动文件夹位置到…"), destination, false);
  check(QFile::exists(target) && !QFile::exists(moved) && !MdStore::tryWriteLock(target),
        "cancel must leave source and lock intact");
  {
    const auto otherLock = MdStore::tryWriteLock(homepage);
    check(bool(otherLock), "lock homepage in another editor");
    invoke(command("移动文件夹位置到…"), destination, true, true);
    check(QFile::exists(target) && !QFile::exists(moved) && !MdStore::tryWriteLock(target),
          "failed move lost page or active lock");
  }
  auto currentPage = [&](const QString &file) {
    check(branch->current() && QDir(book).absoluteFilePath(branch->current()->data(0, EntryFile).toString()) == file &&
          !page->isReadOnly() && !MdStore::tryWriteLock(file) &&
          page->toPlainText() == "page!" && MdStore::readBytes(file, bytes) && bytes == "page!",
          "move lost active page, content or lock");
    check(MdStore::readBytes(QFileInfo(file).absolutePath() + "/assets/picture.png", bytes) &&
          bytes == "picture", "attachment missing");
  };
  page->moveCursor(QTextCursor::End);
  page->insertPlainText("!");
  invoke(command("移动文件夹位置到…"), destination);
  check(!QDir(folder).exists(), "old folder left behind");
  currentPage(moved);
  invoke(command("恢复为默认位置…"), {}, false);
  currentPage(moved);
  invoke(command("恢复为默认位置…"));
  currentPage(local);
  check(!command("恢复为默认位置…")->isEnabled() && !QFile::exists(moved), "default still mounted");
  check(root.mkpath(destination), "recreate destination");
  invoke(command("移动文件夹位置到…"), destination);
  currentPage(moved);
  const auto newRoot = destination;
  invoke(command("解除挂载…"), {}, false);
  currentPage(newRoot + "/page.md");
  invoke(command("解除挂载…"));
  check(tree->entryCount() == 0 && MdStore::tryWriteLock(newRoot + "/page.md") &&
        MdStore::readBytes(newRoot + "/page.md", bytes) && bytes == "page!" &&
        MdStore::readBytes(newRoot + "/README.md", bytes) && bytes == "local edited", "external files lost");
  invoke(command("挂载目录为新图鉴…"), newRoot);
  check(tree->entryCount() == 1 && static_cast<Entry *>(tree->currentEntry())->sourcePath == newRoot + "/README.md" &&
        branch->topLevelItemCount() == 1, "relink must retain identity");
  auto *parent = tree->currentEntry();
  QTimer::singleShot(0, tree, [&] {
    auto *popup = qobject_cast<QMenu *>(QApplication::activePopupWidget());
    check(popup, "missing tree popup");
    auto *links = find(popup, "挂载")->menu();
    check(find(links, "移动文件夹位置到…")->isEnabled() &&
          find(links, "恢复为默认位置…")->isEnabled(), "missing folder actions on tree");
    popup->close();
    invoke(find(links, "挂载目录为子图鉴…"), root.filePath("child"));
  });
  tree->customContextMenuRequested(tree->visualItemRect(parent).center());
  check(tree->entryCount() == 1 && tree->currentEntry()->parent() &&
        static_cast<Entry *>(tree->currentEntry()->parent())->sourcePath == newRoot + "/README.md", "wrong parent");
  tree->setCurrentItem(tree->currentEntry()->parent());
  check(!command("解除挂载…")->isEnabled(), "detach would orphan a child atlas");
  check(window.close(), "close notebook");
  NotebookWindow reopened(book);
  check(reopened.start(newRoot + "/README.md") && reopened.findChild<QTextEdit *>()->toPlainText() == "local edited",
        "mounted atlas survives reopen");
  return 0;
}
} // namespace mount_menu_probe
