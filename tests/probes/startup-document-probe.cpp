#include "tests/probe.h"

namespace startup_document_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("Startup document: %s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  check(temp.isValid(), "temporary directory");
  const QDir root(temp.path());
  const auto book = root.filePath("Notebook");
  const auto index = book + "/notebook.json";
  const auto file = root.filePath("External.md");
  const auto blocked = root.filePath("blocked/default");
  const auto missing = root.filePath("missing.md");
  dataDirectory() = book;
  initializePreferences(preferences());
  check(MdStore::writeBytes(root.filePath("blocked"), "occupied") &&
        MdStore::writeBytes(file, "0123456789"), "write fixtures");
  const auto argument = documentArgument({"Guidance", "--windowed", missing});
  check(argument == missing && startupDirectory(QFileInfo(argument), book).isEmpty() &&
        !QFileInfo::exists(book), "missing argument must not open or create the notebook");
  check(startupDirectory(QFileInfo(), book) == book && QDir(book).exists(),
        "no argument creates the notebook");
  check(startupDirectory(QFileInfo(file), blocked) == blocked, "independent file launch");
  auto page = [](NotebookWindow &window) {
    auto *view = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    check(view, "writing page");
    return view;
  };
  {
    NotebookWindow window(blocked, file);
    check(window.start(), "open with unavailable default");
    window.show();
    app.processEvents();
    auto *view = page(window);
    check(view->toPlainText() == "0123456789", "standalone contents");
    auto selection = view->textCursor();
    selection.setPosition(7);
    selection.setPosition(2, QTextCursor::KeepAnchor);
    view->setTextCursor(selection);
    check(window.close(), "close standalone");
  }
  const auto alias = root.filePath("eXTERNAL.MD");
  const auto other = root.filePath("nOTEBOOK");
  QSettings store(root.filePath("recent.ini"), QSettings::IniFormat);
  store.setValue("recentNotebooks", QStringList{"-2:notebook:" + book, "+1:notebook:" + other});
  RecentFiles notebooks(store, {});
  const auto old = "recent/" + QString::fromLatin1(MdStore::hash(index.toUtf8()));
  store.setValue(old, QStringList{"-1:file:" + file});
  store.setValue(old + "/lastEntryFile", "main/Atlas/Child.txt");
  RecentFiles history(store, index);
  check(history.markdown({}).contains("External.md") &&
        store.value(history.lastEntryKey()) == "main/Atlas/Child.txt", "keep existing local history");
  history.visit("file:" + file);
  history.visit("file:" + alias);
  const auto list = history.markdown({});
#ifdef Q_OS_WIN
  check(notebooks.notebookPaths().size() == 1 && notebooks.markdown({}).contains("取消固定") &&
        list.count("guidance:pin/") == 1, "keep pin and deduplicate case aliases");
  check(RecentFiles(store, other + "/notebook.json").markdown({}) == list,
        "shared recent records");
  {
    NotebookWindow window(blocked, alias);
    check(window.start(), "open differently cased external path");
    window.show();
    app.processEvents();
    const auto restored = page(window)->textCursor();
    check(restored.anchor() == 7 && restored.position() == 2, "reading selection by path");
    check(window.close(), "close alias");
  }
#else
  check(notebooks.notebookPaths().size() == 2 && list.count("guidance:pin/") == 2,
        "distinct names on case-sensitive filesystems");
#endif

  const QDir dir(book);
  const QString child = "main/Atlas/Child.txt";
  const auto unreadable = QByteArray(1, char(0xff));
  const QString sibling = "main/Atlas/Other.md";
  check(dir.mkpath("main/Atlas") && MdStore::writeBytes(dir.filePath("main/Atlas/README.md"), "owner") &&
        MdStore::writeBytes(dir.filePath(sibling), "other") &&
        MdStore::writeBytes(dir.filePath(child), unreadable), "write lazy entry");
  createTestIndex(dir, {});
  preferences().setValue("originalNotebook", index);
  preferences().setValue("lastEntryFile", child);
  int warnings = 0;
  QTimer dismiss;
  QObject::connect(&dismiss, &QTimer::timeout, [&] {
    if (auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget())) {
      check(box->windowTitle() == "读取失败" && box->text() == child, "unexpected dialog");
      ++warnings;
      box->accept();
    }
  });
  dismiss.start(10);
  {
    NotebookWindow window(book);
    check(window.start() && warnings == 1, "one warning for one failed restoration");
    check(window.close() && preferences().value("lastEntryFile") == child, "retain failed target");
    QByteArray bytes;
    check(MdStore::readBytes(dir.filePath(child), bytes) && bytes == unreadable,
          "failed read must not modify original");
  }
  {
    NotebookWindow window(book);
    check(window.start() && warnings == 2, "one retry on a new launch");
    check(window.windowCommand({{"command", "open"}, {"arg", sibling}})["ok"].toBool() &&
          window.close() && preferences().value("lastEntryFile") == sibling,
          "explicit selection supersedes the failed restoration");
  }
  check(MdStore::writeBytes(dir.filePath(child), "recovered"), "release entry");
  preferences().setValue("lastEntryFile", child);
#ifdef Q_OS_WIN
  preferences().setValue("lastEntryFile", child.toUpper());
  check(!MdStore::notebookForFile(dir.filePath(child.toUpper())).isEmpty(),
        "mixed case must still be recognized as a managed entry");
  NotebookWindow restored(other);
#else
  NotebookWindow restored(book);
#endif
  check(restored.start() && page(restored)->toPlainText() == "recovered" && warnings == 2,
        "reopen the original child after recovery");
  check(restored.close() && preferences().value("lastEntryFile") == child, "remember actual spelling");
  return 0;
}
} // namespace startup_document_probe
