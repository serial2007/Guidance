#include "tests/probe.h"
#include <QtTest/QTest>

namespace folder_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  const QDir dir(temp.path());
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  auto check = [](bool ok, const char *message) { if (!ok) qFatal("%s", message); };
  const auto file = dir.filePath("正文.md");
  check(dir.mkpath("目录") && MdStore::writeBytes(dir.filePath("目录/隐藏.md"), "nested") &&
        MdStore::writeBytes(file, "text"), "fixture");
  NotebookWindow window(temp.path(), temp.path());
  check(window.start(), "open folder");
  window.show();
  auto *view = window.findChild<QTreeView *>("folderFiles");
  check(view && view->isVisible() && view->accessibleName() == "文件", "files panel");
  check(window.findChild<QToolButton *>("firstColumnVisible")->isHidden(), "hide first column");
  auto *model = qobject_cast<QFileSystemModel *>(view->model());
  check(model && QTest::qWaitFor([&] { return model->rowCount(view->rootIndex()) == 1; }), "directory");
  check(!view->itemsExpandable() && QTest::qWaitFor([&] {
    return view->visualRect(model->index(file)).isValid();
  }), "only direct files");
  check(model->index(file).data().toString() == "正文", "hide only md extension");
  const auto added = dir.filePath("testing.MD"), renamed = dir.filePath("testing.txt");
  check(MdStore::writeBytes(added, "external") && QTest::qWaitFor([&] {
    return model->rowCount(view->rootIndex()) == 2 && model->index(added).data().toString() == "testing.MD";
  }), "external creation keeps uppercase extension");
  check(QFile::rename(added, renamed) && QTest::qWaitFor([&] {
    return model->rowCount(view->rootIndex()) == 2 && model->index(renamed).data().toString() == "testing.txt";
  }), "external rename");
  check(QFile::remove(renamed) && QTest::qWaitFor([&] {
    return model->rowCount(view->rootIndex()) == 1;
  }), "external removal");
  QTest::mouseClick(view->viewport(), Qt::LeftButton, {}, view->visualRect(model->index(file)).center());
  auto *page = window.findChild<QTextEdit *>();
  check(page->toPlainText() == "text", "open file");
  page->insertPlainText("edited ");
  for (auto *action : window.findChildren<QAction *>())
    if (action->text() == "保存")
      action->trigger();
  QByteArray raw;
  check(MdStore::readBytes(file, raw) && raw.contains("edited"), "save to original");
  check(window.close() && !dir.exists("notebook.json") && !dir.exists("main") && !dir.exists("sub"),
        "folder mode must not create notebook files");
  return 0;
}
} // namespace folder_probe
