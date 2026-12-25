#include "tests/probe.h"
#include <QtTest/QTest>

namespace logical_selection_probe {
static void check(bool ok, const char *why) {
  if (!ok)
    qFatal("Logical selection: %s", why);
}

static QString selected(const Logical::Selection &selection) {
  QString result;
  selection.visit([&](const QTextBlock &b, Logical::BlockSlice part) {
    if (!part.text.empty())
      result += b.text().mid(part.text.first - b.position(), part.text.length());
    if (part.separator)
      result += '\n';
  });
  return result;
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  const QString raw = QStringLiteral("\n甲🌱\n\nZ中\n末尾\n");
  doc.setPlainText(raw);
  for (int a = 0; a <= raw.size(); ++a)
    for (int b = 0; b <= raw.size(); ++b) {
      QTextCursor cursor(&doc);
      cursor.setPosition(a);
      cursor.setPosition(b, QTextCursor::KeepAnchor);
      const Logical::Selection selection(cursor);
      check(selection.endpoints().anchor == a && selection.endpoints().focus == b, "direction");
      check(selected(selection) == raw.mid(qMin(a,b), qAbs(a-b)), "partition including line breaks");
      check(selected(selection) == cursor.selectedText().replace(QChar::ParagraphSeparator, '\n'), "native range");
    }
  QTextCursor all(&doc);
  all.select(QTextCursor::Document);
  const Logical::Selection saved(all);
  check(selected(saved) == raw, "select all includes trailing empty line");
  QTextDocument other(raw);
  check(saved.project(other.begin()).empty(), "reject unrelated document");
  QTextCursor(&doc).insertText("前");
  check(!saved.current(&doc) && selected(saved).isEmpty(), "reject stale range");

  QTextDocument grid;
  auto *table = QTextCursor(&grid).insertTable(3, 4);
  for (int n = 0; n < 12; ++n)
    table->cellAt(n/4,n%4).firstCursorPosition().insertText(QString::number(n));
  for (bool reverse : {true,false}) {
    auto range = table->cellAt(reverse ? 2 : 0, reverse ? 2 : 1).firstCursorPosition();
    range.setPosition(table->cellAt(reverse ? 0 : 2, reverse ? 1 : 2).lastPosition(), QTextCursor::KeepAnchor);
    const Logical::Selection cells(range);
    check(cells.rectangular() && selected(cells) == "1\n2\n5\n6\n9\n10\n", "rectangle skips adjacent cells");
    QString runs;
    Formatting::selectedTextRuns(range, [&](int from, int to, QTextCharFormat) {
      runs += grid.toPlainText().mid(from, to-from);
    });
    check(runs == "1256910", "formatting uses the same cells");
  }
  table->mergeCells(0,0,1,2);
  auto cursor = table->cellAt(1,1).firstCursorPosition();
  Formatting::selectAll(cursor);
  check(cursor.hasComplexSelection(), "select table before document");
  const auto contents = selected(Logical::Selection(cursor));
  check(contents.count("0 1") == 1 || contents.count("0\n1\n") == 1, "merged cell visited once");
  Formatting::selectAll(cursor);
  check(cursor.selectionStart() == 0 && cursor.selectionEnd() == grid.characterCount()-1, "second select all");

  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  check(window.start(), "window");
  window.resize(1040, 620);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "editor");
  QString source;
  for (int i = 0; i < 420; ++i)
    source += QStringLiteral("第 %1 段 保留原文 🌱\n\n").arg(i);
  editor->loadFile(source, {});
  page->setFocus();
  auto *body = page->document();
  const auto visible = body->toPlainText();
  auto copy = [&] {
    QTest::keyClick(page, Qt::Key_C, Qt::ControlModifier);
    return QApplication::clipboard()->text();
  };
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  check(page->textCursor().selectionEnd() == body->characterCount()-1 && copy() == visible, "full clipboard");
  const int a = body->findBlockByNumber(13).position()+1;
  const int b = body->findBlockByNumber(398).position();
  // Use the same screen coordinates for the two directions. Neither
  // endpoint is visible, so painting just the active block cannot pass.
  auto middlePixels = [&](int anchor, int focus) {
    QTextCursor range(body);
    range.setPosition(anchor);
    range.setPosition(focus, QTextCursor::KeepAnchor);
    page->setTextCursor(range);
    auto *bar = page->verticalScrollBar();
    bar->setValue(bar->maximum()/2);
    app.processEvents();
    return page->viewport()->grab().toImage();
  };
  const auto normal = middlePixels(a, a);
  const auto forward = middlePixels(a, b);
  const auto backward = middlePixels(b, a);
  check(forward == backward && normal.size() == forward.size(), "same pixels in either direction");
  for (int band = 0; band < 3; ++band) {
    int changes = 0;
    for (int y = band*normal.height()/3; y < (band+1)*normal.height()/3; ++y)
      for (int x = 0; x < normal.width(); ++x)
        changes += normal.pixel(x,y) != forward.pixel(x,y);
    check(changes > 100, "cross-screen selection visible throughout viewport");
  }
  for (bool reverse : {false,true}) {
    QTextCursor range(body);
    range.setPosition(reverse ? b : a);
    range.setPosition(reverse ? a : b, QTextCursor::KeepAnchor);
    page->setTextCursor(range);
    page->verticalScrollBar()->setValue(page->verticalScrollBar()->maximum()/2);
    window.resize(reverse ? 930 : 980, 620);
    app.processEvents();
    page->viewport()->grab();
    check(page->textCursor().anchor() == range.anchor() && page->textCursor().position() == range.position(),
          "reflow preserves direction");
    check(copy() == visible.mid(a,b-a), "cross-screen clipboard includes final separator");
  }
  check(editor->currentMarkdown() == source, "view and copy leave source untouched");
  QTest::keyClick(page, Qt::Key_X);
  check(page->toPlainText() == visible.left(a)+"x"+visible.mid(b), "replace across screens");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  check(page->toPlainText() == visible && editor->currentMarkdown() == source, "undo entire selection edit");
  QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
  check(page->toPlainText() == visible.left(a)+"x"+visible.mid(b), "redo entire selection edit");
  return 0;
}
} // namespace logical_selection_probe
