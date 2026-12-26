#include "tests/probe.h"
#include <QtTest/QTest>

namespace multi_window_probe {
static void check(bool ok, const char *message) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", message);
    std::exit(1);
  }
}
static QAction *action(QObject &parent, const QString &name) {
  for (auto *a : parent.findChildren<QAction *>())
    if (a->text() == name)
      return a;
  qFatal("missing %s", qPrintable(name));
  Q_UNREACHABLE();
}
template <typename T> static T *view(NotebookWindow &d) {
  for (auto *w : d.findChildren<QTreeWidget *>())
    if (auto *v = dynamic_cast<T *>(w))
      return v;
  qFatal("missing view");
  Q_UNREACHABLE();
}
static NotebookWindow *openEntry(QTreeWidget *tree, Item *item) {
  QApplication::processEvents();
  auto windows = QApplication::topLevelWidgets();
  QTimer::singleShot(0, [] {
    auto *menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
    check(menu, "context menu");
    auto *open = action(*menu, "在新窗口中打开");
    menu->close();
    open->trigger();
  });
  const QPoint p = tree->visualItemRect(item).center();
  QContextMenuEvent event(QContextMenuEvent::Mouse, p, tree->viewport()->mapToGlobal(p));
  QApplication::sendEvent(tree->viewport(), &event);
  for (auto *w : QApplication::topLevelWidgets())
    if (auto *d = dynamic_cast<NotebookWindow *>(w); d && !windows.contains(w))
      return d;
  qFatal("missing new window");
  Q_UNREACHABLE();
}
int run(int argc, char **argv) {
  QTemporaryDir data, config;
  qputenv("XDG_CONFIG_HOME", config.path().toUtf8());
  QApplication app(argc, argv);
  dataDirectory() = data.path();
  preferences().setValue("autoSave", true);
  NotebookWindow a(data.path());
  check(a.start(), "start");
  a.show();
  auto *first = view<Tree>(a);
  auto *second = view<Branch>(a);
  auto *owner = first->currentItem();
  owner->setText(0, "Root");
  auto *child = new Entry(nullptr, "Chapter");
  second->appendEntry(owner, child);
  auto *page = a.findChild<QTextEdit *>();
  page->insertPlainText("original");
  action(a, "保存")->trigger();
  auto *reader = openEntry(first, owner);
  auto *other = openEntry(second, child);
  auto *preview = reader->findChild<QTextEdit *>();
  auto *source = reader->findChild<QMarkdownTextEdit *>();
  check(preview->isReadOnly() && source->isReadOnly() && !reader->windowTitle().contains("只读模式"),
        "second open is read only");
  check(!other->findChild<QTextEdit *>()->isReadOnly() && !second->current() &&
        view<Branch>(*other)->current()->text(0) == "Chapter", "right click keeps original selection");
  for (const auto &name : {"保存", "剪切", "粘贴", "加粗", "替换", "撤销", "重命名", "图鉴", "格式化全部"})
    check(!action(*reader, name)->isEnabled(), qPrintable(name));
  auto checkBrowsing = [](NotebookWindow &window) {
    auto *split = qobject_cast<QSplitter *>(window.centralWidget());
    for (int i = 0; i < 2; ++i) {
      auto *button = window.findChild<QToolButton *>(i ? "secondColumnVisible" : "firstColumnVisible");
      check(split && button && button->isEnabled(), "read-only pane button enabled");
      if (button->isChecked())
        button->click();
      check(split->widget(i)->isHidden(), "close read-only pane");
      button->click();
      check(!split->widget(i)->isHidden(), "reopen read-only pane");
    }
    auto *outline = window.findChild<QToolButton *>("outlineVisible");
    check(outline && outline->isEnabled(), "read-only outline button enabled");
    for (const auto *name : {"复制", "查找", "字数统计", "定位到段落…", "源码"})
      check(action(window, name)->isEnabled(), name);
    check(!action(window, "加粗")->isEnabled() && !action(window, "链接")->isEnabled(),
          "navigation does not enable editing");
  };
  checkBrowsing(*reader);
  auto *markdown = action(*reader, "Markdown");
  auto *mode = reader->findChild<QToolButton *>("markdownModeButton");
  const bool originalMode = markdown->isChecked();
  auto selectByKeyboard = [](auto *edit) {
    auto cursor = edit->textCursor();
    cursor.setPosition(3);
    edit->setTextCursor(cursor);
    QTest::keyClick(edit, Qt::Key_Left, Qt::ShiftModifier);
    QTest::keyClick(edit, Qt::Key_Left, Qt::ShiftModifier);
    check(edit->textCursor().anchor() == 3 && edit->textCursor().selectedText() == "ri",
          "Shift+Left extends a read-only selection");
    for (int i = 0; i < 4; ++i)
      QTest::keyClick(edit, Qt::Key_Right, Qt::ShiftModifier);
    check(edit->textCursor().anchor() == 3 && edit->textCursor().selectedText() == "gi",
          "Shift+Right crosses the anchor and extends the other end");
  };
  auto switchView = [&] {
    check(markdown->isEnabled() && mode && mode->isEnabled(), "readers can switch Markdown views");
    mode->click();
    check(markdown->isChecked() != originalMode &&
          static_cast<WritingPage *>(preview)->pureMarkdown == !originalMode, "status button changes view");
    markdown->trigger();
    check(markdown->isChecked() == originalMode && preview->isReadOnly() && source->isReadOnly() &&
          !action(*reader, "保存")->isEnabled() && !action(*reader, "加粗")->isEnabled(),
          "switching back preserves read-only access");
  };
  switchView();
  selectByKeyboard(preview);
  preview->selectAll();
  QTest::keyClicks(preview, "write");
  QTest::keyClick(preview, Qt::Key_Delete);
  check(preview->toPlainText() == "original", "no rich mutations");
  action(*reader, "源码")->trigger();
  switchView();
  checkBrowsing(*reader);
  reader->activateWindow();
  source->setFocus();
  check(QTest::qWaitFor([&] { return source->hasFocus(); }), "source has focus");
  selectByKeyboard(source);
  source->selectAll();
  QTest::keyClick(source, Qt::Key_Tab);
  QTest::keyClick(source, Qt::Key_X, Qt::ControlModifier);
  check(source->toPlainText() == "original", "no source mutations");
  auto *toggle = action(*reader, "只读模式");
  auto indicatorVisible = [](NotebookWindow &window) {
    auto *toggle = action(window, "只读模式");
    for (auto *button : window.menuBar()->cornerWidget()->findChildren<QToolButton *>())
      if (button->text() == toggle->text()) {
        check(!button->isCheckable() && !button->isDown(), "read-only label stays flat");
        check(button->isEnabled() == toggle->isEnabled() && button->toolTip() == toggle->toolTip(),
              "read-only label reflects access permissions");
        return button->isVisible();
      }
    return false;
  };
  reader->resize(1800, 800);
  a.resize(1800, 800);
  app.processEvents();
  check(!indicatorVisible(a) && action(a,"只读模式")->isVisible() && indicatorVisible(*reader),
         "only readers show the corner button, writable window keeps the menu action");
  const auto shots = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  if (!shots.isEmpty())
    reader->menuBar()->cornerWidget()->grab().save(QDir(shots).filePath("read-only-source.png"));
  toggle->trigger();
  check(toggle->isChecked() && source->isReadOnly(), "cannot steal lock");
  other->findChild<QTextEdit *>()->insertPlainText("independent");
  page->insertPlainText(" update");
  const auto indexLock = AppCache::lockPath(data.filePath("notebook.json"));
  QLockFile committing(indexLock);
  check(committing.tryLock(), "open windows do not monopolize notebook");
  AppCache::reapLocks();
  check(QFile::exists(indexLock) && !MdStore::tryWriteLock(data.filePath("notebook.json")) &&
        !QDirIterator(data.path(), {"*.lock"}, QDir::Files | QDir::Hidden, QDirIterator::Subdirectories).hasNext(),
        "live locks survive cleanup outside the notebook");
  action(a, "保存")->trigger();
  action(*other, "保存")->trigger();
  committing.unlock();
  check(QTest::qWaitFor([&] { return source->toPlainText() == "original update"; }, 4000),
        "reader follows atomic save in source view");
  action(a, "只读模式")->trigger();
  checkBrowsing(a);
  toggle->trigger();
  check(page->isReadOnly() && !source->isReadOnly() && action(*reader, "保存")->isEnabled(), "transfer");
  app.processEvents();
  check(indicatorVisible(a) && !indicatorVisible(*reader), "indicator follows lock transfer");
  reader->activateWindow();
  source->setFocus();
  check(QTest::qWaitFor([&] { return source->hasFocus(); }), "focus after transfer");
  source->moveCursor(QTextCursor::End);
  QTest::keyClicks(source, " newest");
  check(source->toPlainText().endsWith(" newest"), "source resumes editing");
  toggle->trigger();
  check(source->isReadOnly() && QTest::qWaitFor([&] { return page->toPlainText().endsWith(" newest"); }, 4000),
        "release saves and updates rendered reader");
  action(a, "只读模式")->trigger();
  auto *left = new Entry(view<Tree>(a)->invisibleRootItem(), "Left");
  auto *right = new Entry(view<Tree>(*other)->invisibleRootItem(), "Right");
  left->setText(0, "Left addition");
  right->setText(0, "Right addition");
  action(a, "保存")->trigger();
  action(*other, "保存")->trigger();
  check(QTest::qWaitFor([&] { return view<Tree>(a)->entryCount() == 3 &&
                                    view<Tree>(*reader)->entryCount() == 3; }, 4000),
        "concurrent additions merged and refreshed");
  check(view<Branch>(*other)->current() && other->findChild<QTextEdit *>()->toPlainText() == "independent",
        "merge keeps branch selection and body");
  // Renaming the owner now also moves the chapter on disk.
  action(*other, "只读模式")->trigger();
  first->currentItem()->setText(0, "Renamed");
  action(a, "保存")->trigger();
  check(QTest::qWaitFor([&] {
    auto *selected = view<Tree>(*reader)->currentItem();
    return selected && selected->text(0) == "Renamed";
  }, 4000), "read-only selection follows rename by ID");
  check(source->isReadOnly() && !page->isReadOnly() &&
        !MdStore::tryWriteLock(data.filePath("main/Renamed/README.md")), "writer owns renamed file");
  check(QTest::qWaitFor([&] {
    return view<Branch>(*other)->current()->data(0, EntryFile).toString() == "main/Renamed/Chapter.md";
  }, 4000), "chapter follows renamed folder");
  action(*other, "只读模式")->trigger();
  auto *del = action(*first, "递归删除…");
  int prompts = 0;
  QTimer confirm;
  QObject::connect(&confirm, &QTimer::timeout, [&] {
    if (auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget())) {
      ++prompts;
      if (auto *yes = box->button(QMessageBox::Yes))
        yes->click();
      else
        box->accept();
    }
  });
  confirm.start(10);
  del->trigger();
  confirm.stop();
  check(prompts == 3 && first->entryCount() == 3 && second->topLevelItemCount() == 1,
        "occupied descendant prevents partial deletion");
  check(!QFileInfo::exists(indexLock), "no persistent index lock");
  reader->close();
  other->close();
  check(a.close(), "close writer");
  const auto path = data.filePath("main/Renamed/Chapter.md");
  NotebookWindow x(data.path(), path), y(data.path(), path);
  check(x.start() && y.start(), "standalone opens");
  auto *p = dynamic_cast<WritingPage *>(y.findChild<QTextEdit *>());
  check(p->isReadOnly() && p->toPlainText() == "independent", "standalone reader");
  x.findChild<QTextEdit *>()->insertPlainText("updated ");
  action(x, "保存")->trigger();
  check(QTest::qWaitFor([&] { return p->toPlainText() == "updated independent"; }, 4000),
        "standalone reader refreshes while locked");
  y.show();
  auto *writer = x.findChild<QTextEdit *>();
  QString lines;
  for (int i = 0; i < 180; ++i)
    lines += QString("paragraph %1\n").arg(i);
  writer->setPlainText(lines);
  action(x, "保存")->trigger();
  auto checkReadingPosition = [&](auto *view) {
    check(QTest::qWaitFor([&] { return view->toPlainText().contains("paragraph 179"); }, 4000),
          "long document refreshed");
    auto selected = view->document()->find("paragraph 85");
    view->setTextCursor(selected);
    auto *bar = view->verticalScrollBar();
    view->viewpoint().scrollTo(bar->maximum() / 2);
    app.processEvents();
    const QPoint edge(10, 10);
    const auto top = view->cursorForPosition(edge);
    const auto line = top.block().text();
    const int y = view->cursorRect(top).top();
    check((line.startsWith("paragraph ") || line.isEmpty()) && bar->value() > 0,
          "scrolled into document");
    for (bool insert : {true, false}) {
      writer->setPlainText(insert ? "inserted above\nanother line\n" + lines : lines);
      action(x, "保存")->trigger();
      check(QTest::qWaitFor([&] { return view->toPlainText().startsWith("inserted above") == insert; }, 4000),
            "reader received preceding edits");
      app.processEvents();
      const auto now = view->cursorForPosition(edge);
      check(now.block().text() == line && view->cursorRect(now).top() == y,
            "refresh preserves visible paragraph and offset");
      check(view->textCursor().selectedText() == "paragraph 85", "refresh keeps selection on text");
    }
  };
  checkReadingPosition(p);
  action(y, "源码")->trigger();
  checkReadingPosition(dynamic_cast<MarkdownSourceEdit *>(y.findChild<QMarkdownTextEdit *>()));
  action(y, "源码")->trigger();
  check(x.close() && QFile::rename(path, path + ".old"), "reader does not pin file");
  check(MdStore::writeBytes(path, "new file"), "replace while reader is open");
  action(y, "只读模式")->trigger();
  check(!p->isReadOnly() && p->toPlainText() == "new file", "acquire reloads before editing");
  check(y.close(), "standalone close");
  return 0;
}
} // namespace multi_window_probe
