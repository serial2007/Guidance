#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace table_spacing_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("%s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  TestFonts().apply();
  NotebookWindow window(data.path());
  check(window.start(), "start");
  window.resize(1380, 850);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "editor");
  const double requestedDpr = qEnvironmentVariable("GUIDANCE_TEST_DPR").toDouble();
  check(!requestedDpr || qFuzzyCompare(requestedDpr, page->viewport()->devicePixelRatioF()),
        "unexpected screen scale");
  const QString table = "|阶段|工作|周期|\n|---|---|---|\n|a|b|c|";
  const QString math = R"($$KCM_{\mathrm{run}}[p][j]=\omega^{16p2^{5j}}\bmod q,\qquad j=0,\ldots,11$$)";
  auto borders = [&] {
    app.processEvents();
    const auto image = page->viewport()->grab().toImage();
    QList<int> rows;
    bool insideRule = false;
    for (int y = 0; y < image.height(); ++y) {
      int dark = 0;
      for (int x = 0; x < image.width(); ++x)
        dark += qGray(image.pixel(x, y)) < 100;
      // One border may occupy several adjacent device pixels.
      const bool rule = dark > image.width() / 2;
      if (rule && !insideRule)
        rows.append(qRound(y / image.devicePixelRatio()));
      insideRule = rule;
    }
    check(!rows.isEmpty(), "painted table borders");
    return rows;
  };
  auto beforeLast = [&] {
    const auto tables = Markdown::tables(page->document());
    check(!tables.isEmpty(), "table exists");
    QTextCursor c(page->document());
    c.setPosition(tables.last()->firstPosition() - 1);
    page->setTextCursor(c);
    page->setFocus();
  };
  for (bool pure : {true, false}) {
    editor->setPureMarkdownMode(pure);
    editor->load(math + "\n\n" + table, {});
    beforeLast();
    const int gap = guidanceBlockSpacingGap(page->document());
    const int top = borders().first();
    check(top - page->cursorRect().bottom() >= gap - 2, "formula touches first row");
    QTest::keyClick(page, Qt::Key_Return);
    const int moved = borders().first();
    const auto caret = page->cursorRect();
    check(page->textCursor().block().text().isEmpty() && moved > caret.bottom() &&
          moved - top >= caret.height() - 2, "blank line overlaps table header");
    check(page->cursorForPosition(caret.center()).block() == page->textCursor().block(),
          "blank line cannot be clicked");
    const auto withBlank = Markdown::write(page->document(),pure);
    page->undoWithCursor();
    check(borders().first()==top, "undo removes blank line");
    page->redoWithCursor();
    check(borders().first()==moved, "redo restores blank line");
    editor->load(withBlank,{});
    beforeLast();
    check(page->textCursor().block().text().isEmpty() && borders().first()==moved,
          "Markdown preserves blank line before table");
    QTest::keyClick(page, Qt::Key_X);
    check(!page->textCursor().currentTable() && page->textCursor().block().text() == "x",
          "typing on blank line changes a cell");
    QTest::keyClick(page, Qt::Key_Backspace);
    check(borders().first() == moved, "clearing line collapsed its height");
    QTest::keyClick(page, Qt::Key_Backspace);
    check(borders().first() == top, "joining formula and blank paragraph changed gap");
    editor->load(Markdown::write(page->document(),pure),{});
    check(borders().first() == top, "reload does not add blank lines");
    editor->load(table + "\n\n" + table, {});
    beforeLast();
    const auto rows = borders();
    check(rows.size() == 6 && rows[3] - rows[2] >= gap, "tables touch");
    check(page->cursorRect().top() > rows[2] && page->cursorRect().bottom() < rows[3],
          "separator caret overlaps adjacent grids");
    const auto separator = page->textCursor().position();
    const QPoint between(page->viewport()->width()/2, page->cursorRect().center().y());
    page->moveCursor(QTextCursor::Start);
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, between);
    check(page->textCursor().position() == separator, "click between grids enters a cell");
    QTest::keyClick(page, Qt::Key_Return);
    const auto spaced = borders();
    check(spaced.size() == 6 && spaced[3] > rows[3] && page->cursorRect().top() > spaced[2] &&
          page->cursorRect().bottom() < spaced[3], "extra line overlaps adjacent grids");
    editor->load(Markdown::write(page->document(),pure),{});
    check(borders()==spaced, "Markdown preserves blank line between adjacent grids");
    editor->load(table + "\n\n" + math, {});
    page->moveCursor(QTextCursor::End);
    check(page->cursorRect().top() - borders().last() >= gap - 2, "table touches following formula");
  }
  return 0;
}
} // namespace table_spacing_probe
