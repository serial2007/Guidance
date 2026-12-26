#include "tests/probe.h"
#include <QtTest/QTest>

namespace file_location_stats_probe {
static void check(bool ok, const char *reason) {
  if (!ok) qFatal("Location and statistics: %s", reason);
}

static Editor *open(NotebookWindow &window, const QString &entry = {}) {
  check(window.start(entry), "open fixture");
  window.resize(1100, 740);
  window.show();
  QApplication::processEvents();
  for (auto *widget : window.findChildren<QWidget *>())
    if (auto *editor = dynamic_cast<Editor *>(widget)) return editor;
  qFatal("Missing editor");
  return nullptr;
}

// Inspect the real menu state. Never dispatch the desktop shell action.
static void location(NotebookWindow &window, Editor *editor, const QString &path) {
  QApplication::processEvents();
  auto *action = editor->fileActions().revealCurrent;
  check(action && action->text() == "打开文件所在位置", "missing reveal command");
  QMenu *file = nullptr;
  for (auto *entry : window.menuBar()->actions())
    if (entry->menu() && entry->text().startsWith("文件")) file = entry->menu();
  check(file && file->actions().contains(action), "command must be in File");
  QMetaObject::invokeMethod(file, "aboutToShow", Qt::DirectConnection);
  check(action->isVisible(), "hidden location command");
  if (path.isEmpty()) {
    check(!action->isEnabled() && action->statusTip().isEmpty(), "stale path on a virtual document");
    return;
  }
  const auto native = QDir::toNativeSeparators(QFileInfo(path).canonicalFilePath());
  check(!native.isEmpty() && action->isEnabled() && action->statusTip() == native,
        "wrong location or unavailable in read-only mode");
}

struct Counts {
  int chars, nonspace, paragraphs;
  bool matches(const QString &section) const {
    auto read = [&](const QString &label) {
      const auto value = QRegularExpression(label + QStringLiteral("\\s*[：:]\\s*(\\d+)")).match(section);
      return value.hasMatch() ? value.captured(1).toInt() : -1;
    };
    return read("字符") == chars && read("不计空白") == nonspace && read("段落") == paragraphs;
  }
};

static void statistics(NotebookWindow &window, Editor *editor) {
  QAction *action = nullptr;
  for (auto *a : window.findChildren<QAction *>())
    if (a->text() == "字数统计") action = a;
  check(action && action->isEnabled(), "missing statistics command");
  auto verify = [&](const QTextCursor &cursor, Counts expected) {
    editor->setEditingCursor(cursor);
    QApplication::processEvents();
    const auto before = editor->editingCursor();
    check(before.anchor() == cursor.anchor() && before.position() == cursor.position(), "selection setup");
    const auto revision = before.document()->revision();
    QString text;
    QTimer::singleShot(0, &window, [&] {
      auto *dialog = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
      check(dialog && dialog->windowTitle() == "字数统计", "statistics dialog");
      text = dialog->text() + '\n' + dialog->informativeText();
      dialog->accept();
    });
    LayoutTrace::Sample work;
    work.event.start();
    {
      QScopedValueRollback<LayoutTrace::Sample *> observe(LayoutTrace::current, &work);
      action->trigger();
    }
    check(!work.clones && !work.fullFragments && !work.fullTexts && !work.navigationBuilds,
          "statistics materialized the document");
    const auto after = editor->editingCursor();
    check(before.anchor() == after.anchor() && before.position() == after.position() &&
          before.document() == after.document() && after.document()->revision() == revision,
          "counting changed the document or selection");
    const auto scope = before.hasSelection() ? QStringLiteral("选区") : QStringLiteral("全文");
    const auto other = before.hasSelection() ? QStringLiteral("全文") : QStringLiteral("选区");
    if (!text.contains(scope) || text.contains(other) || !expected.matches(text))
      qFatal("Incorrect statistics: %s", qPrintable(text));
  };
  const auto raw = QStringLiteral("# ABC 汉\n\n甲乙 丙\n\n列 789");
  editor->loadFile(raw, {});
  auto *doc = editor->editingCursor().document();
  check(doc->toPlainText() == "ABC 汉\n甲乙 丙\n列 789", "body fixture");
  QTextCursor cursor(doc);
  verify(cursor, {16, 11, 3});
  for (bool backward : {false, true}) {
    cursor.setPosition(backward ? 9 : 1);
    cursor.setPosition(backward ? 1 : 9, QTextCursor::KeepAnchor);
    verify(cursor, {8, 5, 2});
  }
  editor->showSource(true);
  check(editor->inSource(), "show source");
  cursor = editor->editingCursor();
  check(cursor.document()->toPlainText() == raw, "source fixture");
  cursor.setPosition(0);
  cursor.setPosition(16, QTextCursor::KeepAnchor);
  verify(cursor, {16, 9, 5});
  cursor.setPosition(10);
  cursor.setPosition(0, QTextCursor::KeepAnchor);
  verify(cursor, {10, 6, 3});
  cursor.clearSelection();
  verify(cursor, {20, 12, 5});
  editor->showSource(false);
  editor->loadFile("| A | B |\n|---|---|\n| C2 | D 3 |", {});
  const auto tables = Markdown::tables(editor->editingCursor().document());
  check(tables.size() == 1, "table fixture");
  const auto *grid = tables.first();
  const auto cell = grid->cellAt(1, 1);
  cursor = cell.lastCursorPosition();
  cursor.setPosition(cell.firstPosition(), QTextCursor::KeepAnchor);
  verify(cursor, {3, 2, 1});
  cursor = grid->cellAt(0, 0).firstCursorPosition();
  cursor.setPosition(cell.lastPosition(), QTextCursor::KeepAnchor);
  check(cursor.hasComplexSelection(), "rectangular selection");
  verify(cursor, {10, 6, 4});
  cursor = cell.lastCursorPosition();
  cursor.setPosition(grid->cellAt(0, 0).firstPosition(), QTextCursor::KeepAnchor);
  check(cursor.hasComplexSelection(), "reversed rectangular selection");
  verify(cursor, {10, 6, 4});
  cursor.clearSelection();
  verify(cursor, {12, 6, 6});

  // An index must count complete interior paragraphs as well as the two
  // clipped edges, including non-ASCII whitespace and empty source rows.
  const auto lines = QStringLiteral("甲　乙\n\n").repeated(999) + QStringLiteral("甲　乙");
  editor->loadFile(lines, {});
  cursor = editor->editingCursor();
  cursor.setPosition(0);
  verify(cursor, {3999, 2000, 1000});
  cursor.setPosition(3998);
  cursor.setPosition(1, QTextCursor::KeepAnchor);
  verify(cursor, {3997, 1998, 1000});
  editor->showSource(true);
  cursor = editor->editingCursor();
  cursor.setPosition(0);
  verify(cursor, {4998, 2000, 1999});
  cursor.setPosition(4997);
  cursor.setPosition(1, QTextCursor::KeepAnchor);
  verify(cursor, {4996, 1998, 1999});
  editor->showSource(false);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  const QDir dir(root.path());
  dataDirectory() = dir.filePath("store");
  check(root.isValid() && dir.mkpath("store/main/Root"), "isolated notebook");
  initializePreferences(preferences());
  preferences().setValue("autoSave", false);
  const QString entry = "main/Root/README.md";
  const auto chapter = QDir(dataDirectory()).filePath(entry);
  const auto standalone = dir.filePath("书稿 01.md");
  check(MdStore::writeBytes(standalone, "Document") && MdStore::writeBytes(chapter, "Chapter"), "files");
  createTestIndex(QDir(dataDirectory()), QJsonArray{QJsonObject{{"title", "Root"}, {"sourcePath", "root"},
                                                               {"kind", "first"}, {"file", entry}}});
  {
    NotebookWindow single(dataDirectory(), standalone);
    auto *editor = open(single);
    location(single, editor, standalone);
    {
      NotebookWindow reader(dataDirectory(), standalone);
      auto *locked = open(reader);
      check(locked->isReadOnly(), "second window did not acquire a read-only view");
      location(reader, locked, standalone);
    }
    // A file can disappear without a title update. Reopening the menu
    // must recheck the file. Restore the temporary file before continuing.
    const auto moved = dir.filePath("renamed.md");
    check(QFile::rename(standalone, moved), "simulate an external move");
    auto *reveal = editor->fileActions().revealCurrent;
    auto *menu = qobject_cast<QMenu *>(reveal->parent());
    check(menu, "location command owner");
    QMetaObject::invokeMethod(menu, "aboutToShow", Qt::DirectConnection);
    check(!reveal->isEnabled(), "missing file should not be offered");
    check(QFile::rename(moved, standalone), "restore fixture");
    location(single, editor, standalone);
    editor->fileActions().recent->trigger();
    location(single, editor, {});
    auto *back = single.findChild<QToolButton *>("recentFilesButton");
    check(back, "recent button");
    back->click();
    location(single, editor, standalone);
  }
  {
    NotebookWindow notebook(dataDirectory());
    auto *editor = open(notebook, entry);
    location(notebook, editor, chapter);
    editor->fileActions().newDraft->trigger();
    check(notebook.windowTitle().startsWith("未命名"), "new standalone draft");
    location(notebook, editor, {});
    statistics(notebook, editor);
  }
  return 0;
}
} // namespace file_location_stats_probe
