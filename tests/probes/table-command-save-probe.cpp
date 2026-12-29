#include "tests/probe.h"
#include <QtTest/QTest>

namespace table_command_save_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  const auto table = QStringLiteral("| A | B |\n| --- | --- |\n| 1 | abc |\n| 2 | def |\n\n");
  const auto unit = QStringLiteral("## T\n\n**b**\n\n- x\n- y\n\n") + table;
  const auto repeated = unit.repeated(32);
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
    bool lost = false;
    for (const auto &initial : QStringList{"---", "\n\n---\n\n","before\n\n---\n\nafter",
                                          "before\n\n---\n\n", "after\n\n---", ""}) {
      for (const bool saveEmpty : {false,true}) {
        editor->loadFile(initial, {});
        page->setFocus();
        app.processEvents();
        auto rule = page->document()->begin();
        while (rule.isValid() && !Markdown::horizontalRule(rule)) rule=rule.next();
        page->setTextCursor(QTextCursor(rule.isValid() ? rule : page->document()->begin()));
        QTimer::singleShot(0,&window,[] {
          auto *dialog=qobject_cast<QDialog *>(QApplication::activeModalWidget());
          if (!dialog || dialog->windowTitle()!="插入表格") qFatal("table insertion dialog missing");
          dialog->accept();
        });
        for(auto *a:window.findChildren<QAction *>())
          if (a->text()=="表格" && !a->menu() && a->isEnabled()) { a->trigger();break; }
        app.processEvents();
        auto *grid=Markdown::tables(page->document()).value(0);
        if (!grid || grid->rows()!=3 || grid->columns()!=3) qFatal("empty 3x3 table missing");
        if (saveEmpty) editor->flushContent();
        page->setTextCursor(grid->cellAt(1,0).firstCursorPosition());
        QTest::keyClicks(page,"ds");
        app.processEvents();
        const auto visible=page->document()->toRawText();
        const auto expected=Markdown::write(page->document(),true);
        editor->showSource(true);
        const auto raw=source->toPlainText();
        editor->showSource(false);
        editor->loadFile(raw,{});
        grid=Markdown::tables(page->document()).value(0);
        if (!grid || grid->rows()!=3 || grid->columns()!=3 ||
            grid->cellAt(1,0).firstCursorPosition().block().text()!="ds" ||
            (!initial.isEmpty() && !raw.contains("---\n\n") && !raw.endsWith("---"))) {
          qWarning() << "missing table or rule" << projected << saveEmpty << initial << visible << expected << raw;
          lost = true;
        }
      }
    }
    if(lost) qFatal("inserted table or neighbouring rule lost in source view");
    enum class Follow { None, Replay, InsertRow, Bold };
    struct Command {
      QString name;
      int col, rows, columns;
      bool fill = false;
      QString marker;
      bool editFirst = false;
      bool keyboard = false;
      Follow follow = Follow::None;
    };
    for (const auto &command : QList<Command>{{"右侧插列", 0, 3, 3}, {"右侧插列", 1, 3, 3, true},
                                              {"下方插行", 1, 4, 2}, {"删行", 1, 2, 2},
                                              {"删列", 1, 3, 1}, {"加粗", 1, 3, 2},
                                              {"删行", 1, 2, 2, false, "BEFORE", true},
                                              {"删行", 1, 2, 2, false, "AFTER"},
                                              {"删列", 1, 3, 1, false, "BEFORE"},
                                              {"删列", 1, 3, 1, false, "AFTER", true},
                                              {"右侧插列", 1, 3, 3, true, "BEFORE"},
                                              {"加粗", 1, 3, 2, false, "AFTER"},
                                              {"删行", 1, 2, 2, false, "AFTER", false, true},
                                              {"删列", 1, 3, 1, false, "AFTER", true, true},
                                              {"删列", 1, 3, 1, false, {}, false, false, Follow::Replay},
                                              {"删行", 1, 2, 2, false, {}, false, false, Follow::InsertRow},
                                              {"右侧插列", 1, 3, 3, false, {}, false, false, Follow::Bold}}) {
      auto check = [&](bool ok, const char *why) {
        if (!ok) qFatal("table commands: %s col=%d side=%s keyboard=%d projected=%d: %s",
                        qPrintable(command.name), command.col, qPrintable(command.marker),
                        command.keyboard, projected, why);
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
      // Paragraph edits can precede or follow the command. Its target stays
      // on the same side of the table even after deleting entire rows.
      auto editWord = [&] {
        auto word = page->document()->find(command.marker);
        check(!word.isNull(), "neighbouring paragraph");
        word.clearSelection();
        editor->setEditingCursor(word);
        QTest::keyClicks(page, "Q");
        app.processEvents();
      };
      if (command.editFirst) editWord();
      auto cursor = current()->cellAt(1, command.col).firstCursorPosition();
      if (command.name=="加粗") cursor.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      editor->setEditingCursor(cursor);
      app.processEvents();
      QAction *action = nullptr;
      for (auto *a : window.findChildren<QAction *>())
        if (a->text()==command.name && !a->menu()) { action = a; break; }
      check(action && action->isEnabled(), "menu action unavailable");
      if (command.keyboard) {
        auto *grid = current();
        const bool row = command.name=="删行";
        auto cells = grid->cellAt(row ? 1 : 2, 1).lastCursorPosition();
        cells.setPosition(grid->cellAt(row ? 1 : 0, row ? 0 : 1).firstPosition(), QTextCursor::KeepAnchor);
        editor->setEditingCursor(cells);
        check(page->textCursor().hasComplexSelection(), "reverse structural selection");
        QTest::keyClick(page, row ? Qt::Key_Delete : Qt::Key_Backspace);
      } else {
        action->trigger();
      }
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
      if (!command.marker.isEmpty() && !command.editFirst) editWord();
      // A history restore may replace the QTextTable. A second command
      // must retain the first grant without owning the 15 tables between.
      const bool paired = command.follow==Follow::InsertRow || command.follow==Follow::Bold;
      auto companion = [&] {
        const auto grids = Markdown::tables(page->document());
        check(grids.size()==65, "table count");
        return grids[48];
      };
      if (command.follow==Follow::Replay) {
        check(editor->stepHistory(false) && editor->stepHistory(true), "undo and redo command");
        app.processEvents();
        shape();
      } else if (paired) {
        auto c = companion()->cellAt(1,1).firstCursorPosition();
        const bool bold = command.follow==Follow::Bold;
        if (bold) c.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
        editor->setEditingCursor(c);
        app.processEvents();
        const auto name = bold ? "加粗" : "下方插行";
        QAction *second = nullptr;
        for (auto *a : window.findChildren<QAction *>())
          if (a->text()==name && !a->menu()) { second = a; break; }
        check(second && second->isEnabled(), "second action unavailable");
        second->trigger();
        app.processEvents();
      }
      const auto raw = page->document()->toRawText();
      const auto version = editor->fileVersion();
      check(!editor->hasPendingEdits(), "table command still pending after save");
      const auto bytes = version.encode(QStringConverter::Utf8, false);
      const auto before = command.marker=="BEFORE" ? QString(prefix).replace("BEFORE","BEFOREQ") : prefix;
      const auto after = command.marker=="AFTER" ? QString(suffix).replace("AFTER","AFTERQ") : suffix;
      check(bytes && bytes->bytes().startsWith(before.toUtf8()), "preceding source changed");
      if (paired) {
        check(bytes->bytes().contains(("AFTER\n\n"+unit.repeated(15)).toUtf8()) &&
              bytes->bytes().endsWith((unit.repeated(16)+"END").toUtf8()), "untouched tables changed");
      } else {
        check(bytes->bytes().endsWith(after.toUtf8()), "following source changed");
      }
      editor->showSource(true);
      check(editor->inSource() && source->toPlainText().toUtf8()==bytes->bytes(), "source view differs");
      editor->showSource(false);
      editor->loadFile(QString::fromUtf8(bytes->bytes()), {});
      app.processEvents();
      check(page->document()->toRawText()==raw, "reopened text differs");
      shape();
      if (command.follow==Follow::InsertRow) check(companion()->rows()==4, "second table row not restored");
      if (command.follow==Follow::Bold) {
        auto c = companion()->cellAt(1,1).firstCursorPosition();
        c.movePosition(QTextCursor::NextCharacter);
        check(c.charFormat().fontWeight()>=QFont::Bold, "second table bold not restored");
      }
    }
  }
  return 0;
}
} // namespace table_command_save_probe
