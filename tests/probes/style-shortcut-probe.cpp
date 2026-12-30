#include "tests/probe.h"
#include <QtTest/QTest>

namespace style_shortcut_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  NotebookWindow window(dir.path());
  if (!window.start())
    return 1;
  window.show();
  window.activateWindow();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  if (!ed || !page || !bar)
    return 1;
  int failed = 0;
  int tested = 0;
  for (auto *action : bar->actions()) {
    const auto name = action->text();
    if (name != "斜体" && name != "加粗" && name != "下划线" && name != "删除线")
      continue;
    ++tested;
    auto active = [&](const QTextCharFormat &f) {
      if (name == "斜体") return f.fontItalic();
      if (name == "加粗") return f.fontWeight() >= QFont::Bold;
      if (name == "下划线") return f.fontUnderline();
      return f.fontStrikeOut();
    };
    auto press = [&] {
      if (name == "斜体")
        QTest::keyClick(page, Qt::Key_I, Qt::ControlModifier);
      else
        QTest::keySequence(page, action->shortcut());
      app.processEvents();
    };
    for (const auto &example : {"aa目标bb", "目标\n\nnext", "目标`code`", "目标$x$",
                                "`code`目标", "目标\n\n```\ncode\n```", "甲目标乙", "目标"}) {
      ed->load(example, {});
      page->setFocus();
      auto *doc = page->document();
      const auto hit = doc->find("目标");
      if (hit.isNull())
        return 1;
      const int first = hit.selectionStart(), last = hit.selectionEnd();
      auto select = [&](int from, int to) {
        QTextCursor c(doc);
        c.setPosition(from);
        c.setPosition(to, QTextCursor::KeepAnchor);
        page->setTextCursor(c);
      };
      auto check = [&](bool ok, const char *what) {
        if (!ok) {
          fprintf(stderr, "FAIL %s [%s] %s\n", qPrintable(name), example, what);
          ++failed;
        }
      };
      const auto original = Markdown::write(doc);
      for (bool reverse : {false, true}) {
        int a = first, b = last;
        if (QString(example).contains("next"))
          ++b; // selection ends exactly at the next paragraph's start
        if (QString(example).contains('`') || QString(example).contains('$')) {
          a = 0;
          b = doc->characterCount() - 1;
        }
        if (reverse)
          std::swap(a, b);
        select(a, b);
        press();
        check(active(doc->find("目标").charFormat()) && action->isChecked(), "on at boundary");
        for (auto block = doc->begin(); block.isValid(); block = block.next())
          for (auto it = block.begin(); !it.atEnd(); ++it) {
            const auto frag = it.fragment();
            if (frag.position() >= first && frag.position() + frag.length() <= last)
              continue;
            const auto f = frag.charFormat();
            const bool selected = frag.position() < qMax(a, b) && frag.position()+frag.length() > qMin(a, b);
            const bool code=Markdown::code(block) || (f.fontFixedPitch() && !f.isImageFormat());
            const bool inlineFormula=FormulaMeta::isFormula(f) && !f.boolProperty(FormulaMeta::Display);
            check(active(f)==(selected && (code || (inlineFormula && name=="下划线"))),
                  "selected code follows text effects, inline formula accepts underline only");
          }
        press();
        check(!active(doc->find("目标").charFormat()) && !action->isChecked() &&
              Markdown::write(doc) == original, "second press restores original");
        check(page->textCursor().anchor() == a && page->textCursor().position() == b,
              "selection direction and endpoints");
      }
      select(first, last);
      press();
      select(last, first);
      press();
      check(!active(doc->find("目标").charFormat()), "reverse selection cancels style");
    }
    ed->load("left 中间 right", {});
    page->setTextCursor(page->document()->find("中间"));
    press();
    const auto mixed = Markdown::write(page->document());
    page->selectAll();
    auto uniform = [&](bool on) {
      if (!page->textCursor().hasSelection() || action->isChecked() != on)
        return false;
      for (auto it = page->document()->begin().begin(); !it.atEnd(); ++it)
        if (active(it.fragment().charFormat()) != on)
          return false;
      return true;
    };
    press();
    if (!uniform(true)) {
      fprintf(stderr, "FAIL %s did not apply to all selected text\n", qPrintable(name));
      ++failed;
    }
    action->trigger();
    if (!uniform(false)) {
      fprintf(stderr, "FAIL %s did not clear the whole selection\n", qPrintable(name));
      ++failed;
    }
    page->undoWithCursor();
    if (page->textCursor().hasSelection()) {
      fprintf(stderr, "FAIL %s kept undo selection\n", qPrintable(name));
      ++failed;
    }
    page->selectAll();
    if (!uniform(true))
      ++failed;
    page->undoWithCursor();
    if (Markdown::write(page->document()) != mixed)
      ++failed;
    page->redoWithCursor();
    if (page->textCursor().hasSelection()) {
      fprintf(stderr, "FAIL %s kept redo selection\n", qPrintable(name));
      ++failed;
    }
    page->selectAll();
    if (!uniform(true))
      ++failed;
    page->undoWithCursor();
    auto edge = page->document()->find("中间");
    edge.setPosition(edge.selectionEnd());
    page->setTextCursor(edge);
    press();
    press();
    if (!active(page->currentCharFormat()) || Markdown::write(page->document()) != mixed) {
      fprintf(stderr, "FAIL %s collapsed caret at end of styled run\n", qPrintable(name));
      ++failed;
    }
    ed->load("| a | b | c |\n|---|---|---|\n| d | e | f |\n| g | h | i |", {});
    auto *table = Markdown::tables(page->document()).first();
    auto column = table->cellAt(0, 1).firstCursorPosition();
    column.setPosition(table->cellAt(2, 1).lastPosition(), QTextCursor::KeepAnchor);
    page->setTextCursor(column);
    for (bool on : {true, false}) {
      press();
      for (int row = 0; row < 3; ++row)
        for (int col = 0; col < 3; ++col)
          if (active(table->cellAt(row, col).firstCursorPosition().block().begin().fragment().charFormat())
              != (on && col == 1)) {
            fprintf(stderr, "FAIL %s selected column %d,%d\n", qPrintable(name), row, col);
            ++failed;
          }
    }
  }
  return failed || tested != 4 ? 1 : 0;
}
} // namespace style_shortcut_probe
