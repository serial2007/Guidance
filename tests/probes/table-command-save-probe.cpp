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
    // Resolve the actual displayed cells. The frame rectangle also
    // includes both page margins and is not the visible table border.
    const auto checkColumn=[&](QTextTable *grid) {
      const auto geometry=page->viewpoint().tableGeometry(grid);
      const auto border=geometry.gridRect();
      const int vp=page->viewport()->width();
      const int margin=qMax(23,(vp-560)/2);
      if (border.isEmpty() || border.left()<margin-1 || border.right()>vp-margin+1)
        qFatal("default grid outside column: left %g right %g view %d side %d",border.left(),border.right(),vp,margin);
      const auto stop=page->cursorRect(QTextCursor(page->document()->findBlock(grid->lastPosition()+1)));
      if (!page->viewport()->rect().contains(stop.center()) ||
          stop.top()<=border.bottom() || qAbs(stop.left()-margin)>1)
        qFatal("table stop outside column: x %d y %d bottom %g",stop.left(),stop.top(),border.bottom());
    };
    bool lost = false;
    for (const auto &initial : QStringList{"---", "\n\n---\n\n","before\n\n---\n\nafter",
                                          "before\n\n---\n\n", "after\n\n---", ""}) {
      for (const bool saveEmpty : {false,true}) {
        editor->loadFile(initial, {});
        if (initial.isEmpty()) page->setSideLayout(560,23);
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
        if (initial.isEmpty()) {
          checkColumn(grid);
          QTest::keyClick(page,Qt::Key_Return,Qt::ControlModifier);
          app.processEvents();
          checkColumn(grid);
          page->setSideLayout(0,16);
        }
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
    // The following paragraph may extend the same authored gap or
    // start a new one at the already published closing frame marker.
    for (const auto &prior : QStringList{"","\n\n","---","abc","|A|B|C|\n|---|---|---|"})
      for (bool publish : {false,true}) for (bool paragraph : {false,true}) {
        editor->loadFile(prior,{});
        page->setFocus();
        page->moveCursor(QTextCursor::End);
        QTimer::singleShot(0,&window,[] {
          auto *d=qobject_cast<QDialog *>(QApplication::activeModalWidget());
          if (!d) qFatal("missing table dialog");
          d->accept();
        });
        for (auto *action:window.findChildren<QAction *>())
          if (action->text()=="表格" && !action->menu() && action->isEnabled()) {action->trigger();break;}
        app.processEvents();
        if (publish) editor->flushContent();
        page->moveCursor(QTextCursor::End);
        if (paragraph) QTest::keyClick(page,Qt::Key_Return);
        QTest::keyClicks(page,"next");
        app.processEvents();
        const auto display=page->document()->toRawText();
        const auto spelling=editor->currentMarkdown();
        editor->loadFile(spelling,{});
        const auto grids=Markdown::tables(page->document());
        if (!spelling.startsWith(prior) || grids.isEmpty() || grids.last()->rows()!=3 ||
            grids.last()->columns()!=3 || page->document()->toRawText()!=display)
          qFatal("empty table and its suffix must retain their original frame boundaries");
      }
    // The same display text has different spellings at each coordinate.
    // A new cell has no predecessor, even if every cell is empty.
    const QStringList lines={"|A    |  &#65; |  A    |", "|---|------|----|",
      "| x\\* |&#120;\\*     |x&#42; |", "|  x&#42;  |x\\*   | x&#x2a; |", "|   | |       |"};
    const QString head="before  \n\n", tail="\n\nafter";
    const auto rawGrid=head+lines.join(u'\n')+tail;
    auto invoke=[&](int row,int col,const QString &name){
      auto *grid=Markdown::tables(page->document()).value(0);
      if (!grid) qFatal("grid owner missing");
      editor->setEditingCursor(grid->cellAt(row,col).firstCursorPosition());
      app.processEvents();
      for (auto *a:window.findChildren<QAction *>())
        if (!a->menu() && a->text()==name && a->isEnabled()) {
          a->trigger();
          app.processEvents();
          return;
        }
      qFatal("missing grid action: %s",qPrintable(name));
    };
    for (const bool vertical : {true,false}) {
      for (const bool cancel : {true,false}) {
        editor->loadFile(rawGrid,{});
        page->setFocus();
        app.processEvents();
        invoke(2,1,vertical ? "下方插行" : "右侧插列");
        invoke(cancel ? 3 : 1,cancel ? 2 : 0,vertical ? "删行" : "删列");
        const auto visible=page->document()->toRawText();
        const auto result=editor->currentMarkdown();
        if (!result.startsWith(head) || !result.endsWith(tail) || (cancel && result!=rawGrid))
          qFatal("balanced command changed outside text or left a redundant edit");
        const auto next=result.mid(head.size(),result.size()-head.size()-tail.size()).split(u'\n');
        if (next.size()!=lines.size()) qFatal("same shape lost a row");
        if (!cancel && vertical && (next[0]!=lines[0] || next[1]!=lines[1] ||
            next[2]!=lines[3] || next[4]!=lines[4])) qFatal("equal-looking row changed ownership");
        if (!cancel && !vertical) {
          for (int n=0;n<lines.size();++n) {
            const auto old=lines[n].split(u'|'), fields=next[n].split(u'|');
            if (fields.size()!=old.size() || fields[1]!=old[2] || fields[3]!=old[3])
              qFatal("equal-looking column changed ownership: %s",qPrintable(result));
          }
        }
        editor->loadFile(result,{});
        if (page->document()->toRawText()!=visible) qFatal("same-shape command failed on reopen");
      }
    }
    editor->loadFile(rawGrid,{});
    invoke(1,1,"左侧插列");
    if (!editor->stepHistory(false)) qFatal("column undo missing");
    invoke(1,0,"删列");
    QStringList expected;
    for (const auto &line:lines) expected.append(line.mid(line.indexOf(u'|',1)));
    if (editor->currentMarkdown()!=head+expected.join(u'\n')+tail)
      qFatal("a cancelled insertion leaked into the next column operation");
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
