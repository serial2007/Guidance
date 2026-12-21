#include "tests/probe.h"
#include <QtTest/QTest>

namespace live_files_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  auto check = [](bool ok, const char *reason) { if (!ok) qFatal("live files: %s", reason); };
  QDir book(data.path()), root(book.filePath("main/Book"));
  check(book.mkpath("main/Book") && MdStore::writeBytes(root.filePath("README.md"), "home"), "home");
  createTestIndex(book, {QJsonObject{{"kind", "first"}, {"sourcePath", "book"}, {"title", "Book"},
                                     {"file", "main/Book/README.md"}, {"parent", ""}}});
  NotebookWindow window(book.path());
  check(window.start("main/Book/README.md"), "open");
  window.show();
  app.processEvents();
  Branch *branch = nullptr;
  for (auto *view : window.findChildren<QTreeWidget *>())
    if (auto *candidate = dynamic_cast<Branch *>(view))
      branch = candidate;
  check(branch && branch->topLevelItemCount() == 0, "empty");
  auto *page = window.findChild<QTextEdit *>();
  page->insertPlainText("draft ");
  const QStringList files{"testing.md", "testing.txt", "Notes.MARKDOWN", "a.log", "x.text",
                          "b.mdown", "c.mkd", "d.mkdn", "e.mdwn", "README"};
  for (const auto &name : files)
    check(MdStore::writeBytes(root.filePath(name), "other"), "create");
  check(MdStore::writeBytes(root.filePath("ignored.png"), "asset"), "asset");
  auto find = [&](const QString &title) { return branch->findItems(title, Qt::MatchExactly).value(0); };
  check(QTest::qWaitFor([&] { return branch->topLevelItemCount() == files.size(); }), "addition while dirty");
  for (const auto &name : files)
    check(find(name == "testing.md" ? "testing" : name), "entry name");
  check(root.rename("testing.md", "new.md") && root.remove("a.log") && QTest::qWaitFor([&] {
    return !find("testing") && !find("a.log") && find("new");
  }), "rename and delete");
  check(page->toPlainText() == "draft home", "keep unsaved body");
  for (auto *a : window.findChildren<QAction *>())
    if (a->text() == "保存")
      a->trigger();
  branch->setCurrentItem(find("testing.txt"));
  app.processEvents();
  check(page->toPlainText() == "other", "open txt");
  check(root.remove("testing.txt") && QTest::qWaitFor([&] { return !find("testing.txt"); }),
        "remove selected file");
  check(window.close() && !root.exists("testing.txt"), "do not resurrect");
  return 0;
}
} // namespace live_files_probe
