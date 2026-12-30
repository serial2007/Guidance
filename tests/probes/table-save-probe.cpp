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
  // An accidental visit to an unrelated cell can normalize its entities
  // even if its rendered text and the table's padding look unchanged.
  const auto section = QStringLiteral("## T\n\n**b**\n\n- x\n- y\n\n") + cell;
  const auto outer = QString(section).replace("abc", "__BOLD__ and &amp; &#65;") + section.repeated(41);
  const auto prefix = outer + "Z\n\n";
  const auto suffix = outer + "END";
  auto open = [&](const QString &middle) {
    if (editor->inSource()) editor->showSource(false);
    editor->loadFile(prefix + middle + suffix, {});
    page->setFocus();
    app.processEvents();
    check(page->viewpoint().windowed(), "windowed body");
  };
  auto table = [&](int columns = 2) {
    const auto found = page->document()->find("Z");
    check(!found.isNull(), "separator");
    const auto next = page->document()->find("A", found.selectionEnd());
    check(next.currentTable() && next.currentTable()->columns() == columns, "middle table");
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
  for (const bool saveFirst : {false,true}) {
    const auto bad=QStringLiteral("|A|B|\n|---|---|\n|a|b|c|\n|**d**|e|\n\n");
    const auto good=QString(bad).replace("|a|b|c|","|a|b|");
    open(bad);
    auto *grid=table();
    check(grid->rows()==3 && grid->cellAt(1,0).columnSpan()==2 &&
          Markdown::literalTableRow(grid->cellAt(1,0).firstCursorPosition().block()) &&
          grid->cellAt(1,0).firstCursorPosition().block().text()=="|a|b|c|" &&
          grid->cellAt(2,0).firstCursorPosition().block().text()=="d" &&
          grid->cellAt(2,0).lastCursorPosition().charFormat().fontWeight()>=QFont::Bold,
          "malformed row consumed its valid successor");
    // An empty IME event cancels composition. It is not a deletion.
    replace(grid,1,0,5,"c|","");
    check(grid->cellAt(1,0).firstCursorPosition().block().text()=="|a|b|c|" &&
          editor->editingCursor().selectedText()=="c|","empty IME changed a selected literal");
    QTest::keyClick(page,Qt::Key_Backspace);
    app.processEvents();
    check(grid->cellAt(1,0).firstCursorPosition().block().text()=="|a|b|",
          "selection deletion must keep the literal row until leave");
    if (saveFirst) check(editor->currentMarkdown()==prefix+good+suffix,"premature row rewrite");
    page->setTextCursor(grid->cellAt(0,0).firstCursorPosition());
    app.processEvents();
    check(editor->currentMarkdown()==prefix+good+suffix && table()->cellAt(1,0).columnSpan()==1 &&
          table()->cellAt(1,1).firstCursorPosition().block().text()=="b","repair row boundaries");
    check(editor->stepHistory(false) && editor->currentMarkdown()==prefix+bad+suffix &&
          table()->cellAt(1,0).columnSpan()==2,"undo lost the literal row span");
    check(editor->stepHistory(true) && editor->currentMarkdown()==prefix+good+suffix &&
          table()->cellAt(1,0).columnSpan()==1,"redo left the old merge in place");
  }
  {
    const auto damaged=QStringLiteral("| A | B |\n| :--- | ---: |\n| **bad | **right** |\n| tail | `x|y` |\n\n");
    open(damaged);
    auto *grid=table();
    check(grid->rows()==3 && Markdown::sourceLine(grid->cellAt(1,0).firstCursorPosition().block()),
          "damaged cell stays in the logical frame");
    replace(grid,1,0,5,{},"**");
    check(Markdown::sourceLine(grid->cellAt(1,0).firstCursorPosition().block()),
          "repair should wait for the cursor to leave");
    page->setTextCursor(grid->cellAt(1,1).firstCursorPosition());
    app.processEvents();
    const auto fixed=QString(damaged).replace("**bad","**bad**");
    check(editor->currentMarkdown()==prefix+fixed+suffix,"repair exceeded the edited cell");
    check(!Markdown::sourceLine(table()->cellAt(1,0).firstCursorPosition().block()) &&
          table()->cellAt(1,0).lastCursorPosition().charFormat().fontWeight()>=QFont::Bold,
          "leaving repaired field did not restore inline semantics");
    check(editor->stepHistory(false) && editor->currentMarkdown()==prefix+damaged+suffix,"undo cell repair");
    check(Markdown::sourceLine(table()->cellAt(1,0).firstCursorPosition().block()) &&
          table()->cellAt(1,0).firstCursorPosition().block().text()=="**bad",
          "undo restored source but not the literal field");
    check(editor->stepHistory(true) && editor->currentMarkdown()==prefix+fixed+suffix,"redo cell repair");
    check(!Markdown::sourceLine(table()->cellAt(1,0).firstCursorPosition().block()) &&
          table()->cellAt(1,0).lastCursorPosition().charFormat().fontWeight()>=QFont::Bold,
          "redo restored source but not the recovered field");
    open(fixed);
    check(table()->rows()==3 && table()->cellAt(1,0).lastCursorPosition().charFormat().fontWeight()>=QFont::Bold,
          "cell repair changed on reopen");
  }
  {
    // Decoded text alone begins with a pipe. Revalidating this cell
    // as a standalone Markdown row would keep it in E after repair.
    const QString left="| A | B |\n|---|---|\n| \\|left \\| **bad";
    const QString right=" | **right** |\n| tail | end |\n\n";
    open(left+right);
    auto *grid=table();
    auto cell=grid->cellAt(1,0);
    check(Markdown::sourceLine(cell.firstCursorPosition().block()),"pipe field must begin in repair mode");
    page->setTextCursor(cell.lastCursorPosition());
    QTest::keyClicks(page,"**");
    app.processEvents();
    check(Markdown::sourceLine(cell.firstCursorPosition().block()),"stability while completing field");
    page->setTextCursor(grid->cellAt(1,1).firstCursorPosition());
    page->setTextCursor(cell.lastCursorPosition());
    app.processEvents();
    check(Markdown::sourceLine(cell.firstCursorPosition().block()),"returning before callback must postpone repair");
    page->setTextCursor(grid->cellAt(1,1).firstCursorPosition());
    app.processEvents();
    check(!Markdown::sourceLine(cell.firstCursorPosition().block()) &&
          cell.lastCursorPosition().charFormat().fontWeight()>=QFont::Bold &&
          cell.firstCursorPosition().block().text()=="|left | bad" &&
          editor->currentMarkdown()==prefix+left+"**"+right+suffix,
          "repair must obey cell grammar and preserve the physical field");
  }
  for (const auto &broken : QStringList{"**bad", "$bad", "[bad"}) {
    for (const auto &payload : QStringList{"|","\\","A|B","\\|","&&","a\nb"}) {
      const QString left="|A|B|\n|---|---|\n|";
      const QString right="|**right**|\n|tail|end|\n\n";
      const auto raw=left+broken+right;
      open(raw);
      auto *grid=table();
      page->setTextCursor(grid->cellAt(1,0).lastCursorPosition());
      QMimeData in;
      in.setText(payload);
      page->pasteMime(&in,PasteMode::Plain);
      app.processEvents();
      page->setTextCursor(grid->cellAt(1,1).firstCursorPosition());
      app.processEvents();
      auto shown=page->document()->toRawText();
      const auto saved=editor->currentMarkdown();
      check(saved.startsWith(prefix+left+broken) && saved.endsWith(right+suffix),
            "repair field escaped its source grant");
      check(editor->stepHistory(false) && editor->currentMarkdown()==prefix+raw+suffix,"undo literal field");
      check(editor->stepHistory(true) && editor->currentMarkdown()==saved,"redo literal field");
      open(saved.mid(prefix.size(),saved.size()-prefix.size()-suffix.size()));
      if (table()->rows()!=3 || page->document()->toRawText()!=shown)
        qWarning()<<"repair payload"<<broken<<payload<<saved.mid(prefix.size(),100);
      check(table()->rows()==3 && page->document()->toRawText()==shown &&
            Markdown::sourceLine(table()->cellAt(1,0).firstCursorPosition().block()) &&
            table()->cellAt(1,1).lastCursorPosition().charFormat().fontWeight()>=QFont::Bold,
            "literal content changed the table shape or sibling on reopen");
    }
  }
  auto writeDocument = [&](const QString &expected) {
    const auto version = editor->fileVersion();
    check(!editor->hasPendingEdits(), "table edit still pending after save");
    const auto bytes = version.encode(QStringConverter::Utf8, false);
    check(bytes && bytes->bytes() == expected.toUtf8(), "unmodified source or table padding changed");
    MdStore::SaveBatch batch;
    QString error;
    QByteArray actual;
    const auto path = temp.filePath("tables.md");
    check(batch.stage(path, *bytes, error) && batch.commit(error) &&
          MdStore::readBytes(path, actual) && actual == expected.toUtf8(), "table bytes on disk");
  };
  auto saveDocument = [&](const QString &expected) {
    writeDocument(expected);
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
  open(cell);
  replace(table(), 1, 1, 1, "b", "[abc](test.md)");
  const auto literal = QString(cell).replace("abc", "a&#91;abc&#93;(test.md)c");
  save(literal);
  open(literal);
  check(table()->cellAt(1, 1).firstCursorPosition().block().text() == "a[abc](test.md)c",
        "literal pasted link became an active Markdown link");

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

  // Return creates a second paragraph in the cell. Shift+Return creates
  // a line separator. Both have a plain LF but different raw coordinates.
  preferences().setValue("pasteMode", "plain");
  auto multiline = [&](bool soft, const QString &paste, const QString &encoded, int blocks) {
    open(cell);
    auto target = table()->cellAt(1, 1).firstCursorPosition();
    target.movePosition(QTextCursor::NextCharacter);
    target.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
    editor->setEditingCursor(target);
    if (paste.isEmpty()) {
      QTest::keyClick(page, Qt::Key_Return, soft ? Qt::ShiftModifier : Qt::NoModifier);
    } else if (QGuiApplication::platformName() == "offscreen") {
      QApplication::clipboard()->setText(paste);
      QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
    } else {
      QMimeData data;
      data.setText(paste);
      page->pasteMime(&data, WritingPage::Paste::Plain);
    }
    app.processEvents();
    const auto raw = page->document()->toRawText();
    const auto middle = QString(cell).replace("abc", "a" + encoded + "c");
    save(middle);
    open(middle);
    const auto reopened = table()->cellAt(1, 1);
    auto last = reopened.lastCursorPosition();
    check(last.blockNumber() - reopened.firstCursorPosition().blockNumber() + 1 == blocks &&
          page->document()->toRawText() == raw, "cell paragraphs or line separators changed on disk");
    last.movePosition(QTextCursor::PreviousCharacter, QTextCursor::KeepAnchor);
    editor->setEditingCursor(last);
    check(editor->editingCursor().selectedText() == "c", "second line truncated");
    QTest::keyClick(page, Qt::Key_D);
    app.processEvents();
    save(QString(cell).replace("abc", "a" + encoded + "d"));
  };
  multiline(false, {}, "&#x2029;", 2);
  multiline(true, {}, "<br/>", 1);
  multiline(false, "第一行\r\n\r\n第三行", "第一行&#x2029;&#x2029;第三行", 3);

  // Qt can attach consecutive blank cells to the previous value. A round
  // trip alone will miss this if both before and after target the wrong cell.
  const auto blankGrid = QStringLiteral("| A | B | C | D | E |\n| --- | --- | --- | --- | --- |\n"
                                        "| 1 |  |  | abc | 一 |\n| 2 |  |  |  | 二 |\n\n");
  // A whitespace-only edit may have the same Markdown export as an empty
  // cell. Verify the actual stored source and reopened character instead.
  open(blankGrid);
  replace(table(5), 1, 1, 0, "", QString(QChar(0x3000)));
  const auto ideographic = QString(blankGrid).replace("| 1 |  |", "| 1 | &#12288; |");
  save(ideographic);
  open(ideographic);
  check(table(5)->cellAt(1, 1).firstCursorPosition().block().text() == QString(QChar(0x3000)),
        "a single ideographic space disappeared in an empty cell");
  const auto protectedSpaces = QString(cell).replace("abc", "**&#9;X&#160;&#12288;&#8201;&#32;**");
  open(protectedSpaces);
  const auto protectedBlock = table()->cellAt(1, 1).firstCursorPosition().block();
  check(protectedBlock.text() == QStringLiteral("\tX\u00a0\u3000\u2009 "),
        "numeric whitespace in styled table text");
  for (auto it = protectedBlock.begin(); !it.atEnd(); ++it)
    check(it.fragment().charFormat().fontWeight() >= QFont::Bold,
          "whitespace entity interrupted bold text");
  // Plain text conflates both characters and has the same length before
  // and after this replacement. Check the file at every history endpoint.
  const auto asciiSpace = QString(cell).replace("abc", "&#32;");
  const auto nbsp = QString(cell).replace("abc", "&#160;");
  open(asciiSpace);
  replace(table(), 1, 1, 0, " ", QString(QChar::Nbsp));
  writeDocument(prefix + nbsp + suffix);
  check(editor->stepHistory(false), "undo the nonbreaking space after a save");
  writeDocument(prefix + asciiSpace + suffix);
  check(editor->stepHistory(true), "redo the nonbreaking space after a save");
  save(nbsp);
  open(nbsp);
  check(table()->cellAt(1, 1).firstCursorPosition().block().text() == QString(QChar::Nbsp),
        "a nonbreaking space reopened as an ordinary space");
  replace(table(), 1, 1, 0, QString(QChar::Nbsp), " ");
  save(asciiSpace);
  // A decoded entity occupies one UTF-16 unit on screen. Inserting after
  // it must keep its complete source spelling inside the emphasis run.
  const auto trailing = QString(cell).replace("abc", "**a&#32;**");
  open(trailing);
  editor->setEditingCursor(table()->cellAt(1, 1).lastCursorPosition());
  QTest::keyClick(page, Qt::Key_A);
  app.processEvents();
  check(editor->stepHistory(false) && editor->stepHistory(true), "replay after a styled entity");
  const auto appended = QString(trailing).replace("&#32;", "&#32;a");
  save(appended);
  open(appended);
  const auto end = table()->cellAt(1, 1).lastCursorPosition();
  check(end.block().text() == "a a" && end.charFormat().fontWeight() >= QFont::Bold,
        "typing after a styled numeric entity left the original run");
  // Both a named character and a supplementary character can have one
  // spelling in the source but a different number of UTF-16 units on screen.
  for (const auto &entity : {QStringLiteral("&copy;"), QStringLiteral("&#x1f680;")}) {
    const auto middle = QString(cell).replace("abc", "**" + entity + "**");
    open(middle);
    const auto glyph = entity == "&copy;" ? QStringLiteral("©") : QStringLiteral("🚀");
    auto cursor = table()->cellAt(1, 1).lastCursorPosition();
    check(cursor.block().text() == glyph && cursor.charFormat().fontWeight() >= QFont::Bold,
          "entity lost its glyph or emphasis");
    editor->setEditingCursor(cursor);
    QTest::keyClick(page, Qt::Key_M);
    app.processEvents();
    save(QString(middle).replace(entity, entity + "m"));
  }
  open(QString(cell).replace("abc", "&#38;#160; &#38;lt; `&amp;`"));
  check(table()->cellAt(1, 1).firstCursorPosition().block().text() == "&#160; &lt; &amp;",
        "entity nesting or code text was decoded twice");
  open(blankGrid);
  grid = table(5);
  for (int row : {1, 2})
    for (int col : {1, 2}) {
      const auto empty = grid->cellAt(row, col);
      check(empty.column() == col && empty.columnSpan() == 1 &&
            empty.firstPosition() == empty.lastPosition(), "adjacent empty cells merged");
    }
  replace(grid, 1, 1, 0, "", "填|写");
  replace(grid, 2, 2, 0, "", "测试");
  const auto filled = QString(blankGrid).replace("1 |  |  | abc", "1 | 填\\|写 |  | abc")
                                         .replace("2 |  |  |  |", "2 |  | 测试 |  |");
  save(filled);
  open(filled);
  grid = table(5);
  check(grid->cellAt(1, 1).firstCursorPosition().block().text() == "填|写" &&
        grid->cellAt(2, 2).firstCursorPosition().block().text() == "测试" &&
        grid->cellAt(2, 1).firstPosition() == grid->cellAt(2, 1).lastPosition(),
        "reopened text shifted to an adjacent column");
  replace(grid, 1, 2, 0, "", "  1 2  ");
  const auto spaced = QString(filled).replace("  | abc |", " &#32; 1 2 &#32; | abc |");
  save(spaced);
  open(spaced);
  check(table(5)->cellAt(1, 2).firstCursorPosition().block().text() == "  1 2  ",
        "ordinary spaces at both cell edges did not survive");
  // The old "1"/"abc" remain inside two independent edits. Only the two
  // outside spaces of each cell need escaping. The intervening spaces
  // must not be swallowed by a Markdown entity or treated as grid padding.
  open(cell);
  grid = table();
  replace(grid, 1, 0, 0, "1", "  1 2  ");
  replace(grid, 1, 1, 0, "abc", "  abc  ");
  const auto edges = QString(cell).replace("| 1 | abc |", "| &#32; 1 2 &#32; | &#32; abc &#32; |");
  save(edges);
  open(edges);
  grid = table();
  check(grid->cellAt(1, 0).firstCursorPosition().block().text() == "  1 2  " &&
        grid->cellAt(1, 1).firstCursorPosition().block().text() == "  abc  ",
        "internal and edge spaces differed after simultaneous edits");
  auto leading = grid->cellAt(1, 1).firstCursorPosition();
  leading.movePosition(QTextCursor::NextCharacter);
  editor->setEditingCursor(leading);
  QTest::keyClick(page, Qt::Key_M);
  app.processEvents();
  const auto continued = QString(edges).replace("&#32; abc", "&#32;m abc");
  save(continued);
  open(continued);
  check(table()->cellAt(1, 1).firstCursorPosition().block().text() == " m abc  ",
        "typing between reopened leading spaces changed their count");

  // Two identical paragraphs in the same interval between tables must
  // remain distinguishable even before the source view has been created.
  const auto paragraph = QStringLiteral("ordinary foo XYZ 周 边  空格。\n\n");
  const auto heading = QStringLiteral("## Heading\n\n");
  const auto rows = QStringLiteral("| A | B |\n| --- | --- |\n| A1 | targetABC 🌈 |\n| A2 | **content** |\n\n");
  const auto unit = heading + paragraph + paragraph + rows;
  const int index = 21;
  editor->showSource(false);
  editor->loadFile(unit.repeated(42) + "END", {});
  page->setFocus();
  app.processEvents();
  const auto tables = Markdown::tables(page->document());
  check(tables.size() == 42, "repeated table count");
  const auto first = page->document()->find("foo", tables[index-1]->lastPosition());
  check(!first.isNull() && first.selectionEnd() < tables[index]->firstPosition(), "first repeated paragraph");
  editor->setEditingCursor(first);
  QInputMethodEvent commit;
  commit.setCommitString("写入21");
  QCoreApplication::sendEvent(page, &commit);
  app.processEvents();
  replace(tables[index], 1, 1, 0, "targetABC", "写入21");
  const auto changed = heading + QString(paragraph).replace("foo", "写入21") + paragraph +
                       QString(rows).replace("targetABC", "写入21");
  saveDocument(unit.repeated(index) + changed + unit.repeated(41-index) + "END");

  // The text diff sees only "1" -> "20". Bold was applied to a separate
  // cell and must survive in the same save without reformatting the grid.
  const auto twoRows = QStringLiteral("| A | B |\n| --- | --- |\n| 1 | abc |\n| 2 | **brush** |\n\n");
  auto startBold = [&] {
    open(twoRows);
    grid = table();
    auto label = grid->cellAt(1, 1).firstCursorPosition();
    label.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor, 3);
    editor->setEditingCursor(label);
    QTest::keyClick(page, Qt::Key_B, Qt::ControlModifier);
    app.processEvents();
    check(editor->editingCursor().charFormat().fontWeight() >= QFont::Bold, "bold command");
  };
  startBold();
  replace(grid, 1, 0, 0, "1", "20");
  const auto combined = QString(twoRows).replace("abc", "**abc**").replace(" 1 ", " 20 ");
  save(combined);
  open(combined);
  grid = table();
  auto bold = grid->cellAt(1, 1).firstCursorPosition();
  bold.movePosition(QTextCursor::NextCharacter);
  check(bold.charFormat().fontWeight() >= QFont::Bold &&
        grid->cellAt(1, 0).firstCursorPosition().block().text() == "20", "mixed edit round trip");

  // History can join the grants of adjacent cells, or include the trailing
  // paragraph marker. Neither authorizes reformatting the rest of the file.
  const auto boldOnly = QString(twoRows).replace("abc", "**abc**");
  startBold();
  replace(grid, 1, 0, 0, "1", "  A B  ");
  const auto mixedSpaces = QString(boldOnly).replace(" 1 ", " &#32; A B &#32; ");
  save(mixedSpaces);
  open(mixedSpaces);
  grid = table();
  auto label = grid->cellAt(1, 1).firstCursorPosition();
  label.movePosition(QTextCursor::NextCharacter);
  check(label.charFormat().fontWeight() >= QFont::Bold &&
        grid->cellAt(1, 0).firstCursorPosition().block().text() == "  A B  ",
        "formatting one cell stripped its neighbour's edge spaces");
  // A literal code delimiter immediately after ruby must stay bold text.
  const auto ruby = QStringLiteral("<ruby>今日<rt>きょう</rt></ruby>");
  open(QString(twoRows).replace("abc", ruby + "abc"));
  grid = table();
  label = grid->cellAt(1, 1).lastCursorPosition();
  label.movePosition(QTextCursor::PreviousCharacter, QTextCursor::KeepAnchor, 3);
  editor->setEditingCursor(label);
  QTest::keyClick(page, Qt::Key_B, Qt::ControlModifier);
  app.processEvents();
  replace(grid, 1, 1, 2, "abc", "`k`");
  // Backticks newly typed as literal text use the normal Markdown
  // escape. The ruby placeholder must no longer force an entity fallback.
  const auto adjacent = QString(twoRows).replace("abc", ruby + "**\\`k\\`**");
  save(adjacent);
  for (const auto &spelling : {adjacent,QString(twoRows).replace("abc",ruby+"**&#96;k&#96;**")}) {
    open(spelling);
    label = table()->cellAt(1, 1).lastCursorPosition();
    check(label.block().text() == "今日`k`" && label.charFormat().fontWeight() >= QFont::Bold &&
          label.block().begin().fragment().charFormat().stringProperty(Ruby::Reading) == "きょう",
          "editing beside ruby lost the reading or interpreted the literal delimiter");
    save(spelling);
  }
  startBold();
  replace(grid, 1, 0, 0, "1", "X|Y");
  check(editor->stepHistory(false) && editor->stepHistory(true), "replay adjacent cell");
  save(QString(boldOnly).replace(" 1 ", " X\\|Y "));
  for (bool redo : {false, true}) {
    startBold();
    replace(grid, 1, 1, 1, "b", "|");
    check(editor->stepHistory(false), "undo text, keep the preceding bold command");
    if (redo) check(editor->stepHistory(true), "redo in the formatted cell");
    save(redo ? QString(boldOnly).replace("abc", "a\\|c") : boldOnly);

    startBold();
    replace(grid, 1, 0, 0, "1", "第一行\n第二行");
    check(editor->stepHistory(false), "undo paragraph split in the adjacent cell");
    if (redo) check(editor->stepHistory(true), "redo adjacent paragraph split");
    save(redo ? QString(boldOnly).replace(" 1 ", " 第一行&#x2029;第二行 ") : boldOnly);
  }
  // A successful save creates a new baseline between the input and its
  // undo. Replaying across it must still affect exactly the original cell.
  for (bool split : {false, true}) {
    startBold();
    replace(grid, 1, 0, 0, "1", split ? "第一行\n第二行" : "X|Y");
    const auto changedCell = QString(boldOnly).replace(
        " 1 ", split ? " 第一行&#x2029;第二行 " : " X\\|Y ");
    writeDocument(prefix + changedCell + suffix);
    check(editor->stepHistory(false), "undo after writing the table");
    writeDocument(prefix + boldOnly + suffix);
    check(editor->stepHistory(true), "redo after writing the undo");
    save(changedCell);
  }

  // An IME preview must not create an authored range. The commit in
  // one cell and a paste in the next cell are independent undo units.
  editor->showSource(false);
  const auto header = QStringLiteral("| A | B |\n|---|---|\n");
  const auto firstCommit = header + "| abcQ | xyz |";
  const auto withPaste = header + "| abcQ | &#32;界\\|x xyz |";
  editor->loadFile(header + "| abc | xyz |", {});
  page->setFocus();
  app.processEvents();
  auto onlyGrid = [&] {
    const auto all = Markdown::tables(page->document());
    check(all.size() == 1 && all.first()->rows() == 2 && all.first()->columns() == 2,
          "isolated table shape");
    return all.first();
  };
  editor->setEditingCursor(onlyGrid()->cellAt(1, 0).lastCursorPosition());
  const auto initialBody = page->document()->toRawText();
  QInputMethodEvent preview(QStringLiteral("仮入力"), {});
  QCoreApplication::sendEvent(page, &preview);
  app.processEvents();
  check(page->document()->toRawText() == initialBody && !editor->hasPendingEdits(),
        "preedit text entered the committed document");
  QInputMethodEvent committed;
  committed.setCommitString("Q");
  QCoreApplication::sendEvent(page, &committed);
  app.processEvents();
  editor->setEditingCursor(onlyGrid()->cellAt(1, 1).firstCursorPosition());
  QApplication::clipboard()->setText(QStringLiteral(" 界|x "));
  page->pastePlain();
  app.processEvents();
  auto verifyUnits = [&] {
    const auto *doc = page->document();
    const auto raw = doc->toRawText().replace(QChar::ParagraphSeparator, '\n');
    check(raw.size() < 32, "unexpectedly large table fixture");
    for (int at = 0; at <= raw.size(); ++at)
      for (int count = 0; count <= raw.size()-at; ++count)
        check(EditHistory::captureUnits(doc, at, count) == raw.mid(at, count),
              "committed capture changed text at a table boundary");
  };
  verifyUnits();
  writeDocument(withPaste);
  check(editor->stepHistory(false), "undo a paste after saving two cells");
  verifyUnits();
  writeDocument(firstCommit);
  check(editor->stepHistory(true), "redo a paste after saving the undo");
  verifyUnits();
  writeDocument(withPaste);
  editor->loadFile(withPaste, {});
  app.processEvents();
  check(onlyGrid()->cellAt(1, 1).firstCursorPosition().block().text() == " 界|x xyz",
        "reopen lost a pasted space or treated the pipe as a separator");

  // A list insertion and two edits in the following table must keep
  // independent source ranges, even when undo crosses a saved version.
  struct ListCase { QString first, next; };
  for (const auto &item : {ListCase{"- item", "- n"}, ListCase{"- **bold**", "- **n**"},
                           ListCase{"1. **bold**", "2. **n**"}, ListCase{"- [ ] item", "- [ ] n"},
                           ListCase{"- [x] **bold**", "- [ ] **n**"}}) {
    const auto before = item.first + "\n\n" + header;
    const auto after = item.first + "\n" + item.next + "\n\n" + header;
    const auto edited = after + "| **abcQ** | *Qxyz* |";
    editor->loadFile(before + "| **abc** | *xyz* |", {});
    page->setFocus();
    app.processEvents();
    QTextCursor end(page->document()->begin());
    end.movePosition(QTextCursor::EndOfBlock);
    editor->setEditingCursor(end);
    QTest::keyClick(page, Qt::Key_Return);
    QTest::keyClick(page, Qt::Key_N);
    app.processEvents();
    replace(onlyGrid(), 1, 0, 3, {}, "Q");
    replace(onlyGrid(), 1, 1, 0, {}, "Q");
    const auto visible = page->document()->toRawText();
    writeDocument(edited);
    check(editor->stepHistory(false), "undo second cell after saving list and table");
    writeDocument(after + "| **abcQ** | *xyz* |");
    check(editor->stepHistory(true), "redo second cell across saved undo");
    writeDocument(edited);
    editor->loadFile(edited, {});
    app.processEvents();
    const auto sibling = page->document()->begin().next();
    const auto left = onlyGrid()->cellAt(1, 0).lastCursorPosition();
    auto right = onlyGrid()->cellAt(1, 1).firstCursorPosition();
    right.movePosition(QTextCursor::NextCharacter);
    check(page->document()->toRawText() == visible && sibling.text() == "n" &&
          sibling.textList() && sibling.textList() == sibling.previous().textList() &&
          (sibling.begin().fragment().charFormat().fontWeight() >= QFont::Bold) == item.next.contains("**") &&
          sibling.blockFormat().marker() == (item.next.contains("[ ]") ?
              QTextBlockFormat::MarkerType::Unchecked : QTextBlockFormat::MarkerType::NoMarker) &&
          left.charFormat().fontWeight() >= QFont::Bold && right.charFormat().fontItalic(),
          "reopen changed sibling, marker or a style at the edited table boundaries");
  }

  editor->loadFile(header + "| a | b |", {});
  page->setFocus();
  app.processEvents();
  editor->setEditingCursor(onlyGrid()->cellAt(1, 0).lastCursorPosition());
  QTest::keyClick(page, Qt::Key_Space);
  editor->setEditingCursor(onlyGrid()->cellAt(1, 1).firstCursorPosition());
  QTest::keyClick(page, Qt::Key_Space);
  app.processEvents();
  writeDocument(header + "| a&#32; | &#32;b |");
  editor->loadFile(header + "| &#32;abc&#32; | x\\|yz |", {});
  app.processEvents();
  replace(onlyGrid(), 1, 1, 0, {}, "*|*");
  const auto withEntity = header + "| &#32;abc&#32; | *&#124;*x\\|yz |";
  writeDocument(withEntity);
  editor->loadFile(withEntity, {});
  app.processEvents();
  const auto pipe = onlyGrid()->cellAt(1, 1).firstCursorPosition().block();
  check(onlyGrid()->cellAt(1, 0).firstCursorPosition().block().text() == " abc " &&
        pipe.text() == "|x|yz" && pipe.begin().fragment().charFormat().fontItalic(),
        "typed emphasis or a pipe consumed an adjacent cell's entity");

  // Paste is literal. Compare the style of each visible character, not
  // fragment boundaries or a particular spelling of the new entities.
  auto cellSignature = [&] {
    auto block = onlyGrid()->cellAt(1, 0).firstCursorPosition().block();
    QByteArray styles;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      const auto f = fragment.charFormat();
      const char marks = (f.fontWeight() >= QFont::Bold) | (f.fontItalic() << 1) |
                         (f.fontStrikeOut() << 2) | (f.fontUnderline() << 3) |
                         (f.isAnchor() << 4) | (f.fontFixedPitch() << 5);
      check(!f.isAnchor() || f.anchorHref() == "file.md", "paste changed the surviving link target");
      styles.append(fragment.length(), marks);
    }
    return std::pair{block.text(), styles};
  };
  struct PasteCase { QString source; int offset, count; QString text; };
  for (const auto &p : {PasteCase{"**a**b", 0, 1, "  "}, PasteCase{"x**y**z", 2, 0, " "},
                        PasteCase{"**a** **b**", 1, 0, " * "}, PasteCase{"___abc___", 0, 0, "__Z__"},
                        PasteCase{"~~abc~~", 0, 0, " "}, PasteCase{"***ab&#99;***", 3, 0, " | "},
                        PasteCase{"~abc~", 0, 0, "  "}, PasteCase{"a__b__c", 0, 0, " | "},
                        // Whitespace can turn previously literal intraword underscores into delimiters.
                        PasteCase{"x__y__", 1, 0, " "}, PasteCase{"__y__x", 5, 0, " "},
                        PasteCase{"x_y_", 1, 0, " "}, PasteCase{"_y_x", 3, 0, " "},
                        PasteCase{"x___y___", 1, 0, " | "}, PasteCase{"___y___x", 7, 0, "  "},
                        PasteCase{"x__y__", 1, 0, "Q"}, PasteCase{"__y__x", 5, 0, "Q"},
                        PasteCase{"a[bc](file.md)d", 0, 2, "Q"}, PasteCase{"a`bc`d", 1, 2, " | "}}) {
    const auto neighbour = QStringLiteral(" | x\\|yz &amp; &#65; |");
    editor->loadFile(header + "| " + p.source + neighbour, {});
    page->setFocus();
    app.processEvents();
    auto cursor = onlyGrid()->cellAt(1, 0).firstCursorPosition();
    cursor.setPosition(cursor.position() + p.offset);
    cursor.setPosition(cursor.position() + p.count, QTextCursor::KeepAnchor);
    const auto expected = QString(cellSignature().first).replace(p.offset, p.count, p.text);
    editor->setEditingCursor(cursor);
    QApplication::clipboard()->setText(p.text);
    page->pastePlain();
    app.processEvents();
    const auto live = cellSignature();
    check(live.first == expected, "paste did not insert literal text at the style boundary");
    const auto version = editor->fileVersion();
    const auto saved = version.text();
    check(!editor->hasPendingEdits() && saved.startsWith(header + "| ") && saved.endsWith(neighbour),
          "style boundary paste changed neighbouring source");
    editor->loadFile(saved, {});
    app.processEvents();
    check(cellSignature() == live, "reopen exposed delimiters or changed pasted character styles");
  }
  // The edited table may normalize CSS spelling. Test the actual color
  // and object after reimport, along with the surrounding raw owners.
  for (const auto &token : QStringList{"$x$", "**x**", "`x`"}) {
    const auto prior = QStringLiteral("<span style=\"color:red\">X</span>");
    const auto neighbour = QStringLiteral(" | **keep** &amp; &#65; |");
    const auto prefix = QStringLiteral("same &#65; &amp; **keep**\n\n");
    const auto suffix = QStringLiteral("\n\nsame A &amp; __keep__");
    editor->loadFile(prefix+header+"| "+prior+neighbour+suffix, {});
    page->setFocus();
    app.processEvents();
    replace(onlyGrid(),1,0,1,{},token);
    editor->setEditingCursor(onlyGrid()->cellAt(1,1).firstCursorPosition());
    app.processEvents();
    const auto live = cellSignature();
    auto kind = [&] {
      const auto f=onlyGrid()->cellAt(1,0).lastCursorPosition().charFormat();
      return token=="$x$" ? FormulaMeta::isFormula(f) && f.stringProperty(FormulaMeta::Source)=="x"
           : token=="**x**" ? f.fontWeight()>=QFont::Bold : f.fontFixedPitch();
    };
    auto redX = [&] {
      auto c=onlyGrid()->cellAt(1,0).firstCursorPosition();
      c.movePosition(QTextCursor::NextCharacter,QTextCursor::KeepAnchor);
      return c.selectedText()=="X" && c.charFormat().foreground().color()==QColor(Qt::red);
    };
    check(redX() && kind(),"typed cell lost its color or semantic object before saving");
    const auto saved = editor->currentMarkdown();
    check(!saved.contains(QChar::ObjectReplacementCharacter) && saved.startsWith(prefix+header+"| ") &&
          saved.endsWith(neighbour+suffix), "cell edit rewrote a retained owner or leaked an object replacement");
    editor->loadFile(saved,{});
    app.processEvents();
    check(redX() && kind() && cellSignature()==live,"reopened cell lost color, object or style");
  }
  for (bool ime : {false,true}) {
    const auto neighbor=QStringLiteral(" | **keep** &amp; &#65; |");
    editor->loadFile(header+"| **X**"+neighbor,{});
    page->setFocus();
    editor->setEditingCursor(onlyGrid()->cellAt(1,0).lastCursorPosition());
    if (ime) {
      QInputMethodEvent event;
      event.setCommitString("x`y");
      QCoreApplication::sendEvent(page,&event);
    } else QTest::keyClicks(page,"x`y");
    editor->setEditingCursor(onlyGrid()->cellAt(1,1).firstCursorPosition());
    app.processEvents();
    auto marked=[&] {
      const auto cell=onlyGrid()->cellAt(1,0);
      const auto last=cell.lastCursorPosition().charFormat();
      return cell.firstCursorPosition().block().text()=="Xxy" &&
          last.fontFixedPitch() && last.fontWeight()>=QFont::Bold;
    };
    check(marked(),"code at an emphasis boundary lost its input style");
    const auto saved=editor->currentMarkdown();
    check(saved.startsWith(header) && saved.endsWith(neighbor),"emphasized code changed another cell");
    editor->loadFile(saved,{});
    app.processEvents();
    check(marked(),"code inside emphasis must reopen with both properties");
  }
  for (const auto &literal : QStringList{"[","]("}) {
    const auto neighbour = QStringLiteral(" | **keep** &amp; &#65; |");
    editor->loadFile(header+"| X&#x2029;Y"+neighbour,{});
    page->setFocus();
    app.processEvents();
    replace(onlyGrid(),1,0,3,{},literal);
    editor->setEditingCursor(onlyGrid()->cellAt(1,1).firstCursorPosition());
    app.processEvents();
    auto valid = [&] {
      const auto field=onlyGrid()->cellAt(1,0);
      const auto x=field.firstCursorPosition().block(), y=field.lastCursorPosition().block();
      return x.next()==y && x.text()=="X" && y.text()=="Y"+literal &&
             !Markdown::sourceLine(x) && !Markdown::sourceLine(y);
    };
    check(valid(),"typing literal brackets changed body cell ownership");
    const auto saved=editor->currentMarkdown();
    check(saved.startsWith(header+"| X&#x2029;Y") && saved.endsWith(neighbour),
          "literal cell edit changed paragraph seam or neighbouring field");
    editor->loadFile(saved,{});
    app.processEvents();
    check(valid(),"literal text became an E paragraph on reopening");
  }
  return 0;
}
} // namespace table_save_probe
