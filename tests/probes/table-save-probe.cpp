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
  auto writeDocument = [&](const QString &expected) {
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
  const auto adjacent = QString(twoRows).replace("abc", ruby + "**&#96;k&#96;**");
  save(adjacent);
  open(adjacent);
  label = table()->cellAt(1, 1).lastCursorPosition();
  check(label.block().text() == "今日`k`" && label.charFormat().fontWeight() >= QFont::Bold &&
        label.block().begin().fragment().charFormat().stringProperty(Ruby::Reading) == "きょう",
        "editing beside ruby lost the reading or interpreted the literal delimiter");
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
  return 0;
}
} // namespace table_save_probe
