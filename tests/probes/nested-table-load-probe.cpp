#include "tests/probe.h"
#include <QtTest/QTest>

namespace nested_table_load_probe {
static void check(bool ok, const char *what) {
  if (!ok) qFatal("Nested table load: %s", what);
}

static void checkBody(WritingPage *page) {
  // Markdown::tables() only enumerates top-level frames. Inspect each cell's
  // actual ancestors so a surviving inner table cannot go unnoticed.
  auto *doc = page->document();
  for (auto block = doc->begin(); block.isValid(); block = block.next()) {
    int tables = 0;
    for (auto *frame = QTextCursor(block).currentFrame(); frame; frame = frame->parentFrame())
      tables += qobject_cast<QTextTable *>(frame) != nullptr;
    check(tables <= 1, "nested table reached the body");
  }
  const auto text = doc->toPlainText();
  for (const auto word : {"OuterLeft", "CellBefore", "InnerNorth", "InnerSouth",
                          "InnerEast", "InnerWest", "CellAfter", "OuterEnd"})
    check(text.contains(word), word);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  check(root.isValid(), "temporary directory");
  dataDirectory() = root.path();
  initializePreferences(preferences());
  const QByteArray original =
      "Before\n\n<table><tr><td>OuterLeft</td><td>CellBefore"
      "<table><tr><td>InnerNorth</td><td>InnerSouth</td></tr>"
      "<tr><td>InnerEast</td><td>InnerWest</td></tr></table>"
      "CellAfter</td></tr><tr><td>Other</td><td>OuterEnd</td></tr></table>\n\nAfter\n";
  for (bool pure : {false, true}) {
    const auto file = root.filePath(pure ? "pure.md" : "normal.md");
    check(MdStore::writeBytes(file, original), "write Markdown fixture");
    for (bool reopen : {false, true}) {
      NotebookWindow window(root.path(), file);
      check(window.start(), "open external Markdown");
      window.resize(1100, 700);
      window.show();
      Editor *editor = nullptr;
      for (auto *widget : window.findChildren<QWidget *>())
        if ((editor = dynamic_cast<Editor *>(widget))) break;
      check(editor, "editor");
      editor->setPureMarkdownMode(pure);
      app.processEvents();
      auto *page = dynamic_cast<WritingPage *>(editor->findChild<QTextEdit *>());
      check(page && page->pureMarkdown == pure && !editor->inSource(), "body mode");
      checkBody(page);
      if (reopen) {
        check(page->toPlainText().contains("BeforeEdited"), "missing saved edit");
      } else {
        editor->showSource(true);
        app.processEvents();
        auto *source = editor->findChild<QMarkdownTextEdit *>();
        check(source && source->toPlainText().toUtf8() == original, "source was rewritten on open");
        editor->showSource(false);
        app.processEvents();
        editor->fileActions().save->trigger();
        app.processEvents();
        QByteArray bytes;
        check(MdStore::readBytes(file, bytes) && bytes == original, "unmodified save rewrote source");
        checkBody(page);

        auto cursor = page->document()->find("Before");
        check(!cursor.isNull() && !cursor.currentTable(), "ordinary paragraph");
        cursor.clearSelection();
        editor->setEditingCursor(cursor);
        page->setFocus();
        QTest::keyClicks(page, "Edited");
        app.processEvents();
        editor->fileActions().save->trigger();
        app.processEvents();
        check(MdStore::readBytes(file, bytes) && bytes.contains("BeforeEdited"), "save after body edit");
        checkBody(page);
      }
      check(window.close(), "close file");
    }
  }
  return 0;
}
} // namespace nested_table_load_probe
