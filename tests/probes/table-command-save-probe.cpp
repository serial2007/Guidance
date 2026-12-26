#include "tests/probe.h"
#include <QtTest/QTest>

namespace table_command_save_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  const auto table = QStringLiteral("| A | B |\n| --- | --- |\n| 1 | abc |\n| 2 | def |\n\n");
  const auto repeated = (QStringLiteral("## T\n\n**b**\n\n- x\n- y\n\n") + table).repeated(32);
  const auto prefix = repeated + "BEFORE\n\n", suffix = "AFTER\n\n" + repeated + "END";
  for (bool projected : {false, true}) {
    qputenv("GUIDANCE_WINDOWED_EDIT", projected ? "1" : "0");
    NotebookWindow window(root.path());
    if (!window.start()) qFatal("table commands: window");
    window.resize(990, 640);
    window.show();
    app.processEvents();
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    auto *source = window.findChild<QMarkdownTextEdit *>();
    if (!editor || !page || !source) qFatal("table commands: widgets");
    struct Command {
      QString name;
      int col, rows, columns;
      bool fill = false;
    };
    for (const auto &command : QList<Command>{{"右侧插列", 0, 3, 3}, {"右侧插列", 1, 3, 3, true},
                                              {"下方插行", 1, 4, 2}, {"删行", 1, 2, 2},
                                              {"删列", 1, 3, 1}, {"加粗", 1, 3, 2}}) {
      auto check = [&](bool ok, const char *why) {
        if (!ok) qFatal("table commands: %s col=%d projected=%d: %s",
                        qPrintable(command.name), command.col, projected, why);
      };
      editor->loadFile(prefix+table+suffix, {});
      page->setFocus();
      app.processEvents();
      check(page->viewpoint().windowed()==projected, "wrong layout");
      auto current = [&] {
        auto *doc = page->document();
        auto *grid = doc->find("A", doc->find("BEFORE").selectionEnd()).currentTable();
        check(grid, "middle table missing");
        return grid;
      };
      auto cursor = current()->cellAt(1, command.col).firstCursorPosition();
      if (command.name=="加粗") cursor.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      editor->setEditingCursor(cursor);
      app.processEvents();
      QAction *action = nullptr;
      for (auto *a : window.findChildren<QAction *>())
        if (a->text()==command.name && !a->menu()) { action = a; break; }
      check(action && action->isEnabled(), "menu action unavailable");
      action->trigger();
      app.processEvents();
      auto shape = [&] {
        auto *grid = current();
        check(grid->rows()==command.rows && grid->columns()==command.columns, "shape changed");
        if (command.name=="加粗") {
          auto c = grid->cellAt(1,1).firstCursorPosition();
          c.movePosition(QTextCursor::NextCharacter);
          check(c.charFormat().fontWeight()>=QFont::Bold, "bold missing");
        }
      };
      shape();
      if (command.fill) {
        editor->setEditingCursor(current()->cellAt(1,command.col+1).firstCursorPosition());
        QTest::keyClicks(page, "new");
        app.processEvents();
        check(current()->cellAt(1,command.col+1).firstCursorPosition().block().text()=="new", "inserted text");
      }
      const auto raw = page->document()->toRawText();
      const auto version = editor->fileVersion();
      check(bool(version) && !editor->hasPendingEdits(), "commit refused");
      const auto bytes = version->encode(QStringConverter::Utf8, false);
      check(bytes && bytes->bytes().startsWith(prefix.toUtf8()) && bytes->bytes().endsWith(suffix.toUtf8()),
            "unrelated source changed");
      editor->showSource(true);
      check(editor->inSource() && source->toPlainText().toUtf8()==bytes->bytes(), "source view differs");
      editor->showSource(false);
      editor->loadFile(QString::fromUtf8(bytes->bytes()), {});
      app.processEvents();
      check(page->document()->toRawText()==raw, "reopened text differs");
      shape();
    }
  }
  return 0;
}
} // namespace table_command_save_probe
