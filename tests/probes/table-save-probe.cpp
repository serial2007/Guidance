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
  auto saveDocument = [&](const QString &expected) {
    const auto version = editor->fileVersion();
    check(bool(version) && !editor->hasPendingEdits(), "commit rejected");
    const auto bytes = version->encode(QStringConverter::Utf8, false);
    check(bytes && bytes->bytes() == expected.toUtf8(), "unmodified source or table padding changed");
    MdStore::SaveBatch batch;
    QString error;
    QByteArray actual;
    const auto path = temp.filePath("tables.md");
    check(batch.stage(path, *bytes, error) && batch.commit(error) &&
          MdStore::readBytes(path, actual) && actual == expected.toUtf8(), "table bytes on disk");
    editor->showSource(true);
    check(editor->inSource() && source->toPlainText() == expected, "stale source after save");
  };
  auto save = [&](const QString &middle) { saveDocument(prefix + middle + suffix); };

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

  // A raw pipe in a cell becomes a column boundary on reimport. Check both
  // immediate file serialization and the independent switch-to-source path.
  for (bool switchFirst : {false, true}) {
    open(cell);
    replace(table(), 1, 1, 1, "b", "|");
    const auto escaped = QString(cell).replace("abc", "a\\|c");
    if (switchFirst) {
      editor->showSource(true);
      check(editor->inSource() && source->toPlainText() == prefix + escaped + suffix,
            "source switch emitted a column separator");
    }
    save(escaped);
    open(escaped);
    check(table()->cellAt(1, 1).firstCursorPosition().block().text() == "a|c",
          "reopening a pipe truncated the cell");
    replace(table(), 1, 1, 2, "c", "尾");
    save(QString(cell).replace("abc", "a\\|尾"));
  }
  open(QString(cell).replace("abc", "~~abc~~"));
  replace(table(), 1, 1, 1, "b", "Q");
  save(QString(cell).replace("abc", "~~aQc~~"));

  // Undo may restore a whole cell plus its trailing paragraph separator.
  // A later save must still use the narrower change inside the text.
  const QString before = QStringLiteral("中文  🌱 repeated ");
  const auto mixed = QString(cell).replace("abc", before + "待编辑 文本。");
  open(mixed);
  replace(table(), 1, 1, int(before.size()), "待编辑", "编辑完了");
  check(editor->stepHistory(false) && editor->stepHistory(true), "undo and redo multilingual input");
  save(QString(mixed).replace("待编辑", "编辑完了"));

  // Keep a prose insertion and a separate table edit in one transaction.
  open(cell);
  replace(table(), 1, 1, 0, "abc", "abcd");
  auto word = page->document()->find("Z");
  word.clearSelection();
  editor->setEditingCursor(word);
  QInputMethodEvent append;
  append.setCommitString("Q");
  QCoreApplication::sendEvent(page, &append);
  app.processEvents();
  saveDocument(outer + "ZQ\n\n" + QString(cell).replace("abc", "abcd") + suffix);
  return 0;
}
} // namespace table_save_probe
