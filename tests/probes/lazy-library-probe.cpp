#include "tests/probe.h"
#include <QtTest/QTest>

namespace lazy_library_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("lazy-library: %s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  preferences().setValue("autoSave", false);
  constexpr int count = 540;
  const QDir book(data.path());
  const QDir root(book.filePath("main/Shelf"));
  check(book.mkpath("main/Shelf") && MdStore::writeBytes(root.filePath("README.md"), "shelf"),
        "create atlas");
  createTestIndex(book, {QJsonObject{{"kind", "first"}, {"sourcePath", "shelf"}, {"title", "Shelf"},
                                    {"file", "main/Shelf/README.md"}, {"parent", ""}}});
  auto name = [](int i) { return QString("page%1").arg(i, 3, 10, QChar('0')); };
  auto path = [&](int i) { return root.filePath(name(i) + ".md"); };
  auto original = [](int i) { return QByteArray("body ") + QByteArray::number(i); };
  auto read = [&](int i) {
    QByteArray bytes;
    check(MdStore::readBytes(path(i), bytes), "missing discovered Markdown");
    return bytes;
  };
  for (int i = 0; i < count; ++i)
    check(MdStore::writeBytes(path(i), original(i)), "create unregistered page");

  QTimer dialogs;
  QObject::connect(&dialogs, &QTimer::timeout, [] {
    auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
    if (!box)
      return;
    if (box->windowTitle() != "回滚" || !box->button(QMessageBox::Yes))
      qFatal("Unexpected dialog: %s", qPrintable(box->text()));
    box->button(QMessageBox::Yes)->click();
  });
  dialogs.start(50);
  auto action = [](NotebookWindow &window, const QString &title) {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == title) {
        check(a->isEnabled(), "disabled action");
        a->trigger();
        QApplication::processEvents();
        return;
      }
    qFatal("Missing action: %s", qPrintable(title));
  };
  auto edit = [&](NotebookWindow &window, const QString &suffix) {
    auto *page = window.findChild<QTextEdit *>();
    check(page && !page->isReadOnly(), "editable current page");
    page->moveCursor(QTextCursor::End);
    QTest::keyClicks(page, suffix);
    app.processEvents();
    action(window, "保存");
    check(read(count - 1).contains(suffix.toUtf8()), "saved selected body");
  };
  QString selected;
  QByteArray saved;
  {
    NotebookWindow window(data.path());
    check(window.start("main/Shelf/README.md"), "open atlas");
    window.show();
    app.processEvents();
    Branch *branch = nullptr;
    for (auto *view : window.findChildren<QTreeWidget *>())
      if (auto *candidate = dynamic_cast<Branch *>(view))
        branch = candidate;
    check(branch && branch->topLevelItemCount() == count, "discover all files");
    auto *untouched = branch->findItems(name(0), Qt::MatchExactly).value(0);
    auto *item = branch->findItems(name(count - 1), Qt::MatchExactly).value(0);
    check(untouched && item && !untouched->data(0, Body).isValid() &&
          !item->data(0, Body).isValid(), "defer contents until selection");
    selected = static_cast<Entry *>(item)->sourcePath;
    branch->setCurrentItem(item);
    app.processEvents();
    check(window.findChild<QTextEdit *>()->toPlainText() == QString::fromUtf8(original(count - 1)),
          "first open reads the selected file");
    edit(window, " saved");
    saved = read(count - 1);
    check(saved.contains(original(count - 1)) && !untouched->data(0, Body).isValid(),
          "current save keeps unrelated pages unloaded");
    check(window.close(), "close after saving");
  }
  {
    NotebookWindow window(data.path());
    check(window.start(selected), "stable discovered ID after reopen");
    window.show();
    app.processEvents();
    check(window.findChild<QTextEdit *>()->toPlainText().contains("body 539 saved"),
          "read saved page on startup");
    edit(window, " temporary");
    action(window, "回滚到启动版本");
    check(read(count - 1) == saved, "rollback restores the first-write snapshot");
    check(window.close(), "close restored window");
  }
  for (int i = 0; i < count - 1; ++i)
    check(read(i) == original(i), "saving and rolling back preserved every untouched page");
  QJsonArray rows;
  check(MdStore::readIndex(book.filePath("notebook.json"), rows) && rows.size() == count + 1,
        "all rows remain discoverable");
  return 0;
}
} // namespace lazy_library_probe
