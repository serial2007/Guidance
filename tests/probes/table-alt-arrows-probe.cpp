#include "tests/probe.h"
#include <QtTest/QTest>

namespace table_alt_arrows_probe {
static void check(bool ok, const char *what) {
  if (!ok) qFatal("Table Alt+arrow: %s", what);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir home;
  dataDirectory() = home.path();
  initializePreferences(preferences());
  const QString grid = "| Head | Key |\n| --- | --- |\n| left | A |\n| right | B |";
  for (bool windowed : {false, true}) {
    qputenv("GUIDANCE_WINDOWED_EDIT", windowed ? "1" : "0");
    Editor editor;
    editor.resize(960, 600);
    editor.show();
    auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
    check(page, "body");
    for (bool pure : {false, true}) for (const auto &body : {grid, "Before\n\n" + grid + "\n\nAfter"}) {
      editor.setPureMarkdownMode(pure);
      editor.load(body, {});
      page->setFocus();
      app.processEvents();
      check(page->pureMarkdown == pure && page->viewpoint().windowed() == windowed, "view mode");
      auto *doc = page->document();
      const auto before = doc->toRawText();
      auto cursor = doc->find("left");
      cursor.clearSelection();
      editor.setEditingCursor(cursor);
      QTest::keyClick(page, Qt::Key_Q);
      const auto changed = doc->toRawText();
      check(changed != before, "cell edit");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      app.processEvents();
      check(doc->toRawText() == before, "cell undo");

      // A blocked move must preserve the cursor and the existing redo branch.
      auto blocked = [&](QTextCursor at, Qt::Key key) {
        editor.setEditingCursor(at);
        QTest::keyClick(page, key, Qt::AltModifier);
        app.processEvents();
        const auto now = page->textCursor();
        check(now.anchor() == at.anchor() && now.position() == at.position(), "cursor moved");
        check(doc->toRawText() == before && !page->history.canUndo() && page->history.canRedo(),
              "blocked move changed text or history");
      };
      auto *table = doc->find("Head").currentTable();
      check(table && table->rows() == 3 && table->columns() == 2, "table after undo");
      for (auto key : {Qt::Key_Up, Qt::Key_Down}) {
        blocked(table->firstCursorPosition(), key);
        blocked(doc->find("left"), key);
        blocked(table->lastCursorPosition(), key);
        auto span = table->lastCursorPosition();
        span.setPosition(table->firstPosition(), QTextCursor::KeepAnchor);
        blocked(span, key);
      }
      blocked(QTextCursor(table->firstCursorPosition().block().previous()), Qt::Key_Down);
      blocked(QTextCursor(table->lastCursorPosition().block().next()), Qt::Key_Up);
      check(editor.fileVersion().text() == body, "table spelling changed");
      QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
      app.processEvents();
      check(doc->toRawText() == changed, "cell redo lost");
    }
  }
  return 0;
}
} // namespace table_alt_arrows_probe
