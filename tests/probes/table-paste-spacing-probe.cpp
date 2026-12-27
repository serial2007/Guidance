#include "tests/probe.h"
#include <QtTest/QTest>

namespace table_paste_spacing_probe {
static void check(bool ok, const char *why) {
  if (!ok) qFatal("Table paste spacing: %s", why);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  check(temp.isValid(), "temporary directory");
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  preferences().setValue("pasteMode", "markdown");
  const QString grid = "| 移出部分              | 原码或正数补码 | 负数补码 |\n"
                       "| ----------------- | ------- | ---- |\n"
                       "| 最高位为 0            | 舍去      | 舍去   |\n"
                       "| 最高位为 1，其余位全为 0    | 加 1     | 舍去   |\n"
                       "| 最高位为 1，其余位至少有一个 1 | 加 1     | 加 1  |";
  for (bool windowed : {false, true}) {
    qputenv("GUIDANCE_WINDOWED_EDIT", windowed ? "1" : "0");
    Editor editor;
    editor.resize(1100, 740);
    editor.show();
    auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
    check(page, "writing page");
    auto load = [&](const QString &text) {
      editor.load(text, {});
      page->setFocus();
      app.processEvents();
    };
    auto inspect = [&](const QStringList &before) {
      const auto grids = Markdown::tables(page->document());
      check(grids.size() == 1, "missing or duplicated table");
      auto *table = grids.front();
      check(table->columns() == 3 && table->rows() == 4 &&
            table->cellAt(0, 1).firstCursorPosition().block().text() == "原码或正数补码" &&
            table->cellAt(3, 2).firstCursorPosition().block().text() == "加 1", "table contents");
      QStringList prefix;
      for (auto b = page->document()->begin(); b.isValid() && b.position() < table->firstPosition(); b = b.next())
        prefix << b.text();
      check(prefix == before, "extra paragraph before table");
      return page->cursorRect(table->firstCursorPosition()).top();
    };
    for (bool pure : {false, true}) {
      editor.setPureMarkdownMode(pure);
      load("上文\n\n" + grid);
      check(page->viewpoint().windowed() == windowed, "layout mode");
      const int afterText = inspect({"上文"});
      load("上文\n" + grid);
      check(inspect({"上文"}) == afterText, "single newline exposed a parser placeholder");
      load("上文\n\n\n" + grid);
      const int afterBlank = inspect({"上文", ""});
      check(afterBlank > afterText, "explicit blank line collapsed");
      load(grid);
      const int atStart = inspect({""});
      auto paste = [&](int expectedTop, const QStringList &prefix, const QString &sourcePrefix,
                       const QString &tail = {}) {
        const auto original = page->document()->toRawText();
        QApplication::clipboard()->setText(grid);
        QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
        check(inspect(prefix) == expectedTop, "first visible row displaced on paste");
        app.processEvents();
        check(inspect(prefix) == expectedTop, "deferred layout moved the table");
        const auto saved = editor.fileVersion().text();
        check(saved.startsWith(sourcePrefix + '|') && (tail.isEmpty() || saved.contains(tail)),
              "extra source line or missing suffix");
        check(editor.stepHistory(false) && page->document()->toRawText() == original,
              "one undo must restore the original insertion paragraph");
        load(saved);
        check(inspect(prefix) == expectedTop, "reopen moved the table");
      };

      load("上文");
      page->moveCursor(QTextCursor::End);
      QTest::keyClick(page, Qt::Key_Return);
      paste(afterText, {"上文"}, "上文\n\n");
      load("上文");
      page->moveCursor(QTextCursor::End);
      QTest::keyClick(page, Qt::Key_Return);
      QTest::keyClick(page, Qt::Key_Return);
      paste(afterBlank, {"上文", ""}, "上文\n\n\n");
      load("上文\n\n\n下文");
      editor.setEditingCursor(QTextCursor(page->document()->begin().next()));
      paste(afterText, {"上文"}, "上文\n\n", "下文");
      load("上文\n\n待替换\n\n下文");
      auto selected = page->document()->find("待替换");
      selected.setPosition(selected.selectionEnd());
      selected.setPosition(selected.block().position(), QTextCursor::KeepAnchor);
      editor.setEditingCursor(selected);
      paste(afterText, {"上文"}, "上文\n\n", "下文");

      // Qt always has a frame boundary before a leading table. The structural
      // block must not be painted as a whole extra line of editable prose.
      check(atStart < afterText, "leading frame boundary occupied a paragraph");
      load({});
      paste(atStart, {""}, {});
      load("待替换");
      editor.setEditingCursor(page->document()->find("待替换"));
      paste(atStart, {""}, {});

      for (const QString &text : {QString("~~~cpp\ncode\n~~~\n\n待替换\n\n下文"),
                                  QString("上文\n\n\n\n下文")}) {
        load(text);
        auto target = page->document()->find("待替换");
        if (target.isNull())
          target = QTextCursor(page->document()->begin().next());
        editor.setEditingCursor(target);
        QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
        app.processEvents();
        const auto pasted = page->document()->toRawText();
        const auto saved = editor.fileVersion().text();
        load(saved);
        check(page->document()->toRawText() == pasted && Markdown::tables(page->document()).size() == 1,
              "lost adjacent code or blanks across table round trip");
      }
      if (!pure) {
        load({});
        QMimeData web;
        web.setHtml("<div><br></div><table><tr><td>A</td><td>B</td></tr></table>");
        web.setText("A\tB");
        page->pasteMime(&web, WritingPage::Paste::Rich);
        check(page->document()->begin().length() == 1 && page->document()->find("A").currentTable(),
              "browser spacer before table");
      }
    }
  }
  return 0;
}
} // namespace table_paste_spacing_probe
