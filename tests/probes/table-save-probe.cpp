#include "tests/probe.h"
#include <QtTest/QTest>

namespace table_save_probe {
static void check(bool ok, const char *what) {
  if (!ok) qFatal("Table save: %s", what);
}

int run(int argc, char **argv) {
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  check(window.start(), "start");
  window.resize(990, 640);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  check(editor && page && source, "editor surfaces");

  const auto cell = QStringLiteral("| A | B |\n| --- | --- |\n| 1 | abc |\n\n");
  const auto outer = (QStringLiteral("## T\n\n**b**\n\n- x\n- y\n\n") + cell).repeated(42);
  const auto prefix = outer + "Z\n\n";
  const auto suffix = outer + "END";
  auto open = [&](const QString &middle) {
    if (editor->inSource()) editor->showSource(false);
    editor->loadFile(prefix + middle + suffix, {});
    page->setFocus();
    app.processEvents();
    check(page->viewpoint().windowed(), "windowed body");
  };
  auto table = [&]() {
    const auto found = page->document()->find("Z");
    check(!found.isNull(), "separator");
    const auto next = page->document()->find("A", found.selectionEnd());
    check(next.currentTable() && next.currentTable()->columns() == 2, "middle table");
    return next.currentTable();
  };
  auto replace = [&](QTextTable *grid, int row, int column, int start, const QString &old,
                     const QString &value) {
    auto c = grid->cellAt(row, column).firstCursorPosition();
    const auto at = c.position() + start;
    c.setPosition(at + int(old.size()));
    c.setPosition(at, QTextCursor::KeepAnchor);
    editor->setEditingCursor(c);
    check(editor->editingCursor().selectedText() == old, "target selection");
    QInputMethodEvent event;
    event.setCommitString(value);
    QCoreApplication::sendEvent(page, &event);
    app.processEvents();
  };
  auto save = [&](const QString &middle) {
    const auto expected = prefix + middle + suffix;
    const auto version = editor->fileVersion();
    check(bool(version) && !editor->hasPendingEdits(), "commit rejected");
    const auto bytes = version->encode(QStringConverter::Utf8, false);
    check(bytes && bytes->bytes() == expected.toUtf8(), "unmodified source or table padding changed");
    editor->showSource(true);
    check(editor->inSource() && source->toPlainText() == expected, "stale source after save");
  };

  // Repeated headings and lists make a global character diff ambiguous.
  // There is exactly one modified cell in the 43rd of 85 similar tables.
  open(cell);
  replace(table(), 1, 1, 0, "abc", "abcd");
  save(QString(cell).replace("abc", "abcd"));

  const auto styled = QStringLiteral("| A | B |\n| --- | --- |\n| 1 | **abc** |\n|  2  | left  right |\n\n");
  open(styled);
  auto *grid = table();
  replace(grid, 2, 1, 6, "right", "右侧");
  replace(grid, 1, 1, 1, "b", "加粗");
  replace(grid, 2, 0, 0, "2", "20");
  check(editor->stepHistory(false) && editor->stepHistory(true), "undo and redo last cell edit");
  auto expected = QString(styled).replace("right", "右侧").replace("abc", "a加粗c").replace("  2  ", "  20  ");
  save(expected);
  open(expected);
  grid = table();
  auto c = grid->cellAt(1, 1).firstCursorPosition();
  c.movePosition(QTextCursor::NextCharacter, QTextCursor::MoveAnchor, 2);
  check(c.block().text() == "a加粗c" && c.charFormat().fontWeight() >= QFont::Bold &&
        grid->cellAt(2, 0).firstCursorPosition().block().text() == "20" &&
        grid->cellAt(2, 1).firstCursorPosition().block().text() == "left  右侧",
        "reopened cells lost emphasis or intentional spaces");
  return 0;
}
} // namespace table_save_probe
