#include "tests/probe.h"
#include <QtTest/QTest>

namespace entry_read_only_probe {
static void check(bool value, const char *message) {
  if (!value)
    qFatal("%s", message);
}
static void externalEntryRefresh() {
  QTemporaryDir root;
  QDir dir(root.path());
  const QString home = "main/Book/README.md", entry = "main/Book/Page.md";
  const auto file = dir.filePath(entry);
  const auto gap = QStringLiteral("保留原文  CPU  和空格。\n\n").repeated(300);
  const auto body = "**Start**\n\nBefore change\n\n" + gap +
                    "Viewport anchor\n\nSelected word\n\n" + gap + "After change\n\n**End**\n";
  check(root.isValid() && dir.mkpath("main/Book") && MdStore::writeBytes(dir.filePath(home), "Book") &&
        MdStore::writeBytes(file, body.toUtf8()), "create monitored entry");
  createTestIndex(dir, {QJsonObject{{"sourcePath", home}, {"file", home}, {"title", "Book"}, {"kind", "first"}},
                        QJsonObject{{"sourcePath", entry}, {"file", entry}, {"title", "Page"},
                                    {"kind", "second"}, {"owner", home}}});
  NotebookWindow window(root.path());
  check(window.start(entry), "open monitored entry");
  window.resize(1080, 720);
  window.show();
  QApplication::processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page && page->viewpoint().windowed() && !page->isReadOnly(), "editable entry window");
  auto *doc = page->document();
  const auto selected = doc->find("Selected");
  const auto top = doc->find("Viewport anchor");
  check(!selected.isNull() && !top.isNull(), "missing monitored entry anchors");
  const int revision = selected.block().revision();
  QTextCursor reverse(doc);
  reverse.setPosition(selected.selectionEnd());
  reverse.setPosition(selected.selectionStart(), QTextCursor::KeepAnchor);
  page->setTextCursor(reverse);
  page->alignToViewportTop(QTextCursor(top.block()), 0);
  QApplication::processEvents();
  const auto before = editor->viewPosition();
  check(before.top > 0 && before.anchor > before.position, "missing reverse selection in the middle");
  auto update = [](QString s) { return s.replace("Before", "LongerBefore").replace("After", "NewAfter"); };
  const auto expected = update(page->toPlainText()), changed = update(body);
  {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    check(MdStore::writeBytes(file, changed.toUtf8()), "replace entry on disk");
    check(QTest::qWaitFor([&] { return !page->document()->find("LongerBefore").isNull(); }, 5500),
          "external change did not reach the active entry");
    page->viewport()->grab();
    if (work.navigationBuilds || work.clones || work.partitions || page->document() != doc ||
        !page->viewpoint().windowed())
      qFatal("external changes rebuilt navigation %d, clones %d, partitions %d",
             work.navigationBuilds, work.clones, work.partitions);
  }
  const auto after = editor->viewPosition();
  check(after.first == before.first+6 && after.y == before.y && after.anchor == before.anchor+6 &&
        after.position == before.position+6 && page->textCursor().selectedText() == "Selected" &&
        page->textCursor().block().revision() == revision,
        "external changes lost the viewport anchor or selection direction");
  check(!editor->hasPendingEdits() && page->toPlainText() == expected && editor->currentMarkdown() == changed &&
        !editor->fileActions().resolveConflict->isVisible() && !page->history.canUndo(),
        "refresh normalized untouched text or created a local edit");
  page->insertPlainText("LOCAL");
  const auto local = page->toPlainText();
  const auto disk = changed.toUtf8() + "\nExternal replacement\n";
  check(editor->hasPendingEdits() && local.contains("LOCAL") && MdStore::writeBytes(file, disk),
        "write conflicting entry");
  QByteArray bytes;
  check(QTest::qWaitFor([&] { return editor->fileActions().resolveConflict->isVisible(); }, 5500) &&
        page->toPlainText() == local && MdStore::readBytes(file, bytes) && bytes == disk,
        "external refresh overwrote unsaved edits or the disk version");
}
static void toggle(QTreeWidget *view, Item *item, bool checked) {
  view->scrollToItem(item);
  QApplication::processEvents();
  bool triggered = false;
  QTimer::singleShot(0, view, [&] {
    auto *menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
    check(menu, "missing context menu");
    bool canReveal = false;
    for (auto *action : menu->actions())
      if (action->text() == "打开所在文件夹") {
        const auto target = QDir::fromNativeSeparators(action->statusTip());
        canReveal = action->isEnabled() && target.endsWith("/" + item->data(0, EntryFile).toString())
                    && QFileInfo(target).isFile();
      }
    check(canReveal, "reveal must target the clicked entry even under inherited protection");
    for (auto *action : menu->actions()) {
      check(action->text() != "软链接", "unexpected mount menu");
      if (!action->text().startsWith("只读"))
        continue;
      check(action->isEnabled() && action->isChecked() == checked, "wrong local protection state");
      menu->close();
      action->trigger();
      triggered = true;
      break;
    }
    check(triggered, "missing read-only action");
  });
  view->customContextMenuRequested(view->visualItemRect(item).center());
  check(triggered, "menu did not run");
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("fontSize", 11);
  preferences().setValue("pureMarkdown", false);
  QDir dir(root.path());
  dir.mkpath("main");
  QJsonArray rows;
  const QByteArray body = "## Title\n\nProtected text\n";
  auto add = [&](QString id, QString parent = {}, QString owner = {}) {
    const QString folder = id == "section" ? "main/part/chapter" :
                           id == "chapter" ? "main/part" : "main/" + id;
    dir.mkpath(folder);
    const auto file = folder + "/" + (owner.isEmpty() ? "README" : id) + ".md";
    check(MdStore::writeBytes(dir.filePath(file), body), "create fixture");
    rows.append(QJsonObject{{"sourcePath", id}, {"title", id}, {"parent", parent}, {"owner", owner},
                            {"kind", owner.isEmpty() ? "first" : "second"}, {"file", file}});
  };
  add("book");
  add("part", "book");
  add("chapter", {}, "part");
  add("section", "chapter", "part");
  add("other");
  createTestIndex(dir, rows);
  const auto file = dir.filePath("main/part/chapter/section.md");
  {
    NotebookWindow window(root.path());
    check(window.start("main/part/chapter/section.md"), "open section");
    window.resize(1450, 900);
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
    check(tree && branch && editor && !editor->isReadOnly(), "start writable");
    for (auto *view : {static_cast<QTreeWidget *>(branch), static_cast<QTreeWidget *>(tree)}) {
      view->setFocus();
      QTest::keyClick(view, Qt::Key_F2);
      auto *rename = view->findChild<QLineEdit *>();
      check(rename && rename->isVisible() && branch->isVisible(), "F2 must rename without hiding the entries");
      QTest::keyClick(rename, Qt::Key_Escape);
      app.processEvents();
    }
    auto *page = window.findChild<QTextEdit *>();
    auto *book = tree->currentItem()->parent();
    auto *section = branch->current();
    auto *chapter = section->parent();
    NotebookWindow reader(root.path(), file);
    check(reader.start() && reader.findChild<QTextEdit *>()->isReadOnly(), "second window must respect lock");
    toggle(tree, book, false);
    auto *mode = editor->fileActions().readOnly;
    check(page->isReadOnly() && mode->isChecked() && !mode->isEnabled() && MdStore::tryWriteLock(file),
          "inherited protection must release the writer and prevent retries");
    page->selectAll();
    auto *bar = window.findChild<QToolBar *>("formatToolbar");
    auto *spacing = bar->findChild<QComboBox *>("lineSpacingPercent");
    auto *family = bar->findChild<QComboBox *>("fontFamily");
    auto *size = bar->findChild<QComboBox *>("fontSize");
    check(family && size && spacing && family->isEnabled() && size->isEnabled() && spacing->isEnabled(),
          "read-only view controls disabled");
    check(size->currentText() == "11", "selection size leaked into defaults");
    spacing->activated(spacing->findText("137.5%"));
    size->activated(size->findText("16"));
    const auto font = QFontDatabase::families().first();
    family->setEditText(font);
    family->lineEdit()->returnPressed();
    app.processEvents();
    check(preferences().value("paragraph/global").toList() == QVariantList{137.5}, "global spacing");
    check(preferences().value("fontSize").toDouble() == 16, "global size");
    check(preferences().value("fontQueue").toStringList() == QStringList{font}, "global family");
    for (auto *choice : {family, size, spacing}) {
      const auto reset = choice->findText("<默认>");
      check(reset >= 0, "missing reset");
      choice->activated(reset);
    }
    app.processEvents();
    check(preferences().value("paragraph/global").toList() == QVariantList{137.5} &&
          preferences().value("fontSize").toDouble() == 16 &&
          preferences().value("fontQueue").toStringList() == QStringList{font},
          "read-only reset must not clear defaults");
    check(editor->currentMarkdown().toUtf8() == body && page->textCursor().hasSelection(), "selection changed");
    for (auto *action : window.findChildren<QAction *>()) {
      if (action->text() == "增大字号") {
        check(action->isEnabled(), "read-only size step disabled");
        action->trigger();
        break;
      }
    }
    check(preferences().value("fontSize").toDouble() == 18 && size->currentText() == "18", "size step");
    auto *otherPage = reader.findChild<QTextEdit *>();
    check(otherPage->document()->defaultFont().pointSizeF() == 18, "second window did not reflow");
    auto *otherMode = [&]() -> QAction * {
      for (auto *a : reader.findChildren<QAction *>())
        if (a->text() == "只读模式")
          return a;
      return nullptr;
    }();
    check(otherMode && QTest::qWaitFor([&] { return !otherMode->isEnabled(); }), "protection not synced");
    toggle(branch, chapter, false);
    toggle(tree, book, true);
    check(page->isReadOnly(), "local protection lost on unlocking ancestor");
    branch->setCurrentItem(chapter);
    toggle(branch, chapter, true);
    check(!page->isReadOnly(), "unlock did not reacquire write lock");
    check(QTest::qWaitFor([&] { return otherMode->isEnabled(); }), "unlock not synced");
    check(reader.close(), "close second window");
    toggle(tree, book, false);
    tree->setCurrentItem(tree->findItems("other", Qt::MatchExactly).first());
    check(!page->isReadOnly(), "entry protection leaked to sibling");
    check(window.close(), "close fixture");
  }
  {
    check(dir.mkpath("external"), "create external directory");
    const auto target = dir.filePath("external/page.md");
    check(MdStore::writeBytes(target, "Mounted page"), "write target");
    const QJsonObject request{{"notebook",root.path()},{"command","mount"},{"arg","main/other/README.md"},{"second","external"}};
    check(Cli::notebook(request, {}, {})["ok"].toBool(), "mount directory");
    NotebookWindow linked(root.path());
    check(linked.start(dir.filePath("external/README.md")), "start mounted album");
    linked.resize(1450, 900);
    linked.show();
    app.processEvents();
    auto *page = linked.findChild<QTextEdit *>();
    check(page->toPlainText().contains("Protected text"), "album retains local body");
    Branch *branch = nullptr;
    for (auto *widget : linked.findChildren<QWidget *>())
      if (auto *b = dynamic_cast<Branch *>(widget))
        branch = b;
    check(branch && branch->topLevelItemCount() == 1, "ordinary entry tree");
    check(dir.mkpath("external/skip") && MdStore::writeBytes(dir.filePath("external/skip/hidden.md"), "hidden") &&
          MdStore::writeBytes(dir.filePath("main/book/deferred.md"), "inactive") &&
          MdStore::writeBytes(dir.filePath("external/added.md"), "added"), "external change");
    check(QTest::qWaitFor([&] {
      return branch->topLevelItemCount() == 2 && !branch->findItems("added", Qt::MatchExactly).isEmpty();
    }), "detect new file without descending into folders");
    check(dir.rename("external/added.md", "external/moved.md") && QTest::qWaitFor([&] {
      return branch->topLevelItemCount() == 2 && !branch->findItems("moved", Qt::MatchExactly).isEmpty();
    }), "detect external rename");
    check(dir.remove("external/moved.md") && QTest::qWaitFor([&] {
      return branch->topLevelItemCount() == 1;
    }), "detect removal");
    auto *book = branch->owner()->treeWidget()->findItems("book", Qt::MatchExactly).value(0);
    check(book && branch->entries(book).isEmpty(), "inactive atlas is not scanned");
    auto *tree = book->treeWidget();
    tree->setCurrentItem(book);
    check(QTest::qWaitFor([&] {
      return !branch->findItems("deferred", Qt::MatchExactly).isEmpty();
    }), "discover on selection");
    tree->setCurrentItem(tree->findItems("other", Qt::MatchExactly).value(0));
    branch->setCurrentItem(branch->topLevelItem(0));
    check(!page->isReadOnly() && page->toPlainText() == "Mounted page", "load mounted content");
    check(!MdStore::tryWriteLock(target), "lock physical target");
    page->insertPlainText("edited ");
    for (auto *a : linked.findChildren<QAction *>())
      if (a->text() == "保存")
        a->trigger();
    QByteArray raw;
    check(MdStore::readBytes(target, raw) && raw.contains("edited"), "write linked content");
    branch->current()->setText(0, "renamed");
    for (auto *a : linked.findChildren<QAction *>())
      if (a->text() == "保存")
        a->trigger();
    check(!dir.exists("external/sub") && !dir.exists(target) && dir.exists("external/renamed.md"),
          "rename directly in the external directory");
    check(MdStore::readBytes(dir.filePath("external/README.md"), raw) && raw == body, "preserve local page");
    check(linked.close() && MdStore::tryWriteLock(dir.filePath("external/renamed.md")), "release mount");
  }
  externalEntryRefresh();
  NotebookWindow reopened(root.path());
  check(reopened.start("main/part/chapter/section.md") && reopened.findChild<QTextEdit *>()->isReadOnly(), "protection lost on reopen");
  NotebookWindow direct(root.path(), file);
  check(direct.start() && direct.findChild<QTextEdit *>()->isReadOnly(), "direct file bypassed protection");
  QByteArray after;
  check(MdStore::readBytes(file, after) && after == body && !QFile::exists(file + ".html"), "view wrote the entry");
  return 0;
}
} // namespace entry_read_only_probe
