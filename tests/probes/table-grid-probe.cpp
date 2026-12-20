#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace table_grid_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    std::cerr << "FAIL " << reason << '\n';
    std::exit(1);
  }
}

static const QStringList dates{"操作系统原理", "2027-1-3", "模拟集成电路设计",
                               "2027-1-6", "计算机组成", "2027-1-8",
                               "计算机网络原理", "2027-1-15"};

static void fill(WritingPage *page, const QImage &photo) {
  QTextCursor c(page->document());
  auto *table = c.insertTable(6, 2);
  Markdown::layoutTable(table, {290, 290}, 6);
  for (int i = 0; i < dates.size(); ++i)
    table->cellAt(i / 2, i % 2).firstCursorPosition().insertText(dates[i]);
  auto paste = [&](int row, int col, const QString &text) {
    page->setTextCursor(table->cellAt(row, col).firstCursorPosition());
    QApplication::clipboard()->setText(text);
    page->pasteMarkdown();
  };
  paste(4, 0, "$\\frac{a+b}{c}$");
  paste(4, 1, "```python\nx = 123\nprint(x)\n```");
  page->setTextCursor(table->cellAt(5, 0).firstCursorPosition());
  QApplication::clipboard()->setImage(photo);
  QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
  paste(5, 1, "行内 `code`");
}

static QImage verify(WritingPage *page, const QImage &photo, int pass) {
  page->moveCursor(QTextCursor::Start);
  page->clearFocus();
  page->reflowLayout();
  QApplication::processEvents();
  auto *doc = page->document();
  const auto tables = Markdown::tables(doc);
  check(tables.size() == 1, "one table");
  auto *table = tables.first();
  check(table->rows() == 6 && table->columns() == 2, "table shape");
  const auto f = table->format();
  check(!f.hasProperty(QTextFormat::BlockAlignment) && f.borderCollapse() && f.cellSpacing() == 0 &&
            f.borderBrush().color() == Qt::black && f.borderStyle() == QTextFrameFormat::BorderStyle_Solid,
        "solid collapsed grid");
  for (int i = 0; i < dates.size(); ++i)
    check(table->cellAt(i / 2, i % 2).firstCursorPosition().block().text() == dates[i],
          "subject and date unchanged");
  QImage shot(page->viewport()->size(), QImage::Format_RGB32);
  shot.fill(Qt::white);
  page->viewport()->render(&shot);
  const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  if (!dir.isEmpty())
    shot.save(QDir(dir).filePath(QString("grid-%1.png").arg(pass)));
  // Check actual pixels, not just the table format. A split HTML border has
  // gaps at intersections or duplicates the bottom and right edges.
  QList<int> xs, ys;
  for (int y = 0; y < shot.height(); ++y) {
    int count = 0;
    for (int x = 0; x < shot.width(); ++x)
      count += shot.pixel(x, y) == qRgb(0, 0, 0);
    if (count > 400)
      ys << y;
  }
  check(ys.size() == 7, "seven single black horizontal lines");
  for (int x = 0; x < shot.width(); ++x) {
    int count = 0;
    for (int y = ys.first(); y <= ys.last(); ++y)
      count += shot.pixel(x, y) == qRgb(0, 0, 0);
    if (count > (ys.last() - ys.first()) * 0.95)
      xs << x;
  }
  check(xs.size() == 3, "three single black vertical lines");
  check(qAbs(xs.first() + xs.last() - shot.width()) <= 4, "grid centered without altering cell formats");
  for (int x : xs)
    for (int y = ys.first(); y <= ys.last(); ++y)
      check(shot.pixel(x, y) == qRgb(0, 0, 0), "continuous vertical borders");
  for (int y : ys)
    for (int x = xs.first(); x <= xs.last(); ++x)
      check(shot.pixel(x, y) == qRgb(0, 0, 0), "continuous horizontal borders");
  auto formula = table->cellAt(4, 0).firstCursorPosition().block().begin().fragment().charFormat();
  check(FormulaMeta::isFormula(formula) && formula.stringProperty(FormulaMeta::Source) == "\\frac{a+b}{c}" &&
            formula.toImageFormat().width() > 0 && formula.toImageFormat().height() > 0,
        "fraction in original cell");
  auto code = table->cellAt(4, 1).firstCursorPosition().block();
  check(code.text() == "x = 123" && code.next().text() == "print(x)" &&
            code.next() == table->cellAt(4, 1).lastCursorPosition().block() &&
            Markdown::code(code) && Markdown::code(code.next()) &&
            code.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == "python",
        "multiline python code in original cell");
  auto image = table->cellAt(5, 0).firstCursorPosition().block().begin().fragment().charFormat();
  check(image.isImageFormat() && !FormulaMeta::isFormula(image) &&
            page->imageForFormat(image).convertToFormat(photo.format()) == photo,
        "image pixels and cell");
  check(table->cellAt(5, 1).lastCursorPosition().charFormat().fontFixedPitch(),
        "inline code in original cell");
  return shot.copy(QRect(QPoint(xs.first(), ys.first()), QPoint(xs.last(), ys.last())));
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  applyInterfaceStyle("Fusion");
  QTemporaryDir data;
  dataDirectory() = data.path();
  TestFonts().apply();
  preferences().setValue("fontSize", 11);
  preferences().setValue("zoom", 6);
  QImage photo(120, 60, QImage::Format_RGB32);
  photo.fill(QColor("#2774ae"));
  photo.setPixelColor(5, 8, Qt::yellow);
  QImage original;
  for (int pass = 0; pass < 3; ++pass) {
    if (pass == 2) {
      const QDir entries(data.filePath("main/今天"));
      for (const auto &file : entries.entryList({"*.html"}, QDir::Files))
        check(QFile::remove(entries.filePath(file)), "remove test style");
    }
    NotebookWindow notebook(data.path());
    check(notebook.start(), "open dictionary");
    notebook.resize(1280, 850);
    notebook.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(notebook.findChild<QTextEdit *>());
    check(page, "writing page");
    page->setMinimumSize(740, 570);
    app.processEvents();
    if (!pass)
      fill(page, photo);
    const auto rendered = verify(page, photo, pass);
    if (!pass)
      original = rendered;
    else if (pass == 1)
      check(rendered == original, "identical rendered table after closing and reopening");
    else
      check(rendered.size() == original.size(), "grid dimensions from Markdown alone");
    check(notebook.close(), "close and save dictionary");
    if (!pass) {
      const QDir entries(data.filePath("main/今天"));
      const auto names = entries.entryList({"*.md"}, QDir::Files);
      check(names.size() == 1, "one saved body");
      QFile body(entries.filePath(names.first()));
      check(body.open(QIODevice::ReadOnly), "saved Markdown");
      const auto bytes = body.readAll();
      check(bytes.contains("print(x)") && bytes.contains("](assets/") &&
                !bytes.contains("../assets/") &&
                bytes.contains("\\frac{a+b}{c}"), "table contents saved in Markdown");
    }
  }
  return 0;
}
} // namespace table_grid_probe
