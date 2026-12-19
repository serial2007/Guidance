#include "tests/probe.h"
#include <QtTest/QTest>

namespace entry_read_only_probe {
static void check(bool value, const char *message) {
  if (!value)
    qFatal("%s", message);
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
    const QString folder = id == "section" ? "sub/book/part/chapter" :
                           id == "chapter" ? "sub/book/part" : id == "part" ? "main/book" : "main";
    dir.mkpath(folder);
    const auto file = folder + "/" + id + ".md";
    check(MdStore::writeBytes(dir.filePath(file), body), "create fixture");
    rows.append(QJsonObject{{"id", id}, {"title", id}, {"parent", parent}, {"owner", owner},
                            {"kind", owner.isEmpty() ? "first" : "second"}, {"file", file}});
  };
  add("book");
  add("part", "book");
  add("chapter", {}, "part");
  add("section", "chapter", "part");
  add("other");
  check(MdStore::writeBytes(dir.filePath("notebook.json"), MdStore::indexText(rows)), "create index");
  const auto file = dir.filePath("sub/book/part/chapter/section.md");
  {
    NotebookWindow window(root.path());
    check(window.start("section"), "open section");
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
    auto *spacing = bar->findChild<QDoubleSpinBox *>("lineSpacingPercent");
    QComboBox *family = nullptr, *size = nullptr;
    for (auto *box : bar->findChildren<QComboBox *>()) {
      if (box->findText("字体选项…") >= 0) family = box;
      if (box->findText("10.5") >= 0) size = box;
    }
    check(family && size && spacing && family->isEnabled() && size->isEnabled() && spacing->isEnabled(),
          "read-only view controls disabled");
    check(size->currentText() == "11", "selection size leaked into defaults");
    spacing->setValue(137.5);
    size->activated(size->findText("16"));
    const auto font = QFontDatabase::families().first();
    family->setEditText(font);
    family->lineEdit()->returnPressed();
    app.processEvents();
    check(preferences().value("paragraph/global").toList() == QVariantList{137.5}, "global spacing");
    check(preferences().value("fontSize").toDouble() == 16, "global size");
    check(preferences().value("fontQueue").toStringList() == QStringList{font}, "global family");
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
    QJsonArray saved;
    const auto index = dir.filePath("notebook.json");
    check(MdStore::readIndex(index, saved), "read index");
    const auto target = dir.filePath("external.md");
    check(MdStore::writeBytes(target, "Mounted page"), "write target");
    for (int i = 0; i < saved.size(); ++i) {
      auto row = saved.at(i).toObject();
      if (row["id"] == "other") {
        row["mount"] = "external.md";
        saved[i] = row;
      }
    }
    check(MdStore::writeBytes(index, MdStore::indexText(saved)), "mount page");
    NotebookWindow linked(root.path());
    check(linked.start("other"), "start mounted page");
    auto *page = linked.findChild<QTextEdit *>();
    check(!page->isReadOnly() && page->toPlainText() == "Mounted page", "load mounted content");
    check(!MdStore::tryWriteLock(target), "lock physical target");
    page->insertPlainText("edited ");
    for (auto *a : linked.findChildren<QAction *>())
      if (a->text() == "保存")
        a->trigger();
    QByteArray raw;
    check(MdStore::readBytes(target, raw) && raw.contains("edited"), "write linked content");
    check(MdStore::readBytes(dir.filePath("main/other.md"), raw) && raw == body, "preserve local page");
    check(linked.close() && MdStore::tryWriteLock(target), "release mount");
  }
  NotebookWindow reopened(root.path());
  check(reopened.start("section") && reopened.findChild<QTextEdit *>()->isReadOnly(), "protection lost on reopen");
  NotebookWindow direct(root.path(), file);
  check(direct.start() && direct.findChild<QTextEdit *>()->isReadOnly(), "direct file bypassed protection");
  QByteArray after;
  check(MdStore::readBytes(file, after) && after == body && !QFile::exists(file + ".html"), "view wrote the entry");
  return 0;
}
} // namespace entry_read_only_probe
