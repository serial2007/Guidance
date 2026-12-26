#include "tests/probe.h"
#include <QtTest/QTest>

namespace standalone_alignment_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("standalone alignment: %s", what);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  const auto file = root.filePath("objects.md");
  const QString pic = "![photo|120x40](im.png)";
  const QString grid = "| A | B |\n|:---|---:|\n| a | b |";
  const QString right = "<span data-guidance-block style=\"text-align:right\"></span>";
  const QString input = pic + "\n\n" + grid + "\n<!--guidance-tables:[[4,104,116]]-->\n";
  QImage photo(120, 40, QImage::Format_RGB32);
  photo.fill(Qt::red);
  check(photo.save(root.filePath("im.png")) && MdStore::writeBytes(file, input.toUtf8()), "fixture");
  NotebookWindow w(root.path(), file);
  check(w.start(), "window");
  w.resize(1250, 760);
  w.show();
  auto *page = dynamic_cast<WritingPage *>(w.findChild<QTextEdit *>());
  Editor *editor = nullptr;
  for (auto *widget : w.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  check(editor && page, "widgets");
  auto pump = [&] { for (int i = 0; i < 3; ++i) app.processEvents(); };
  auto action = [&](const QString &name) -> QAction * {
    for (auto *a : w.findChildren<QAction *>())
      if (a->text() == name || a->objectName() == name)
        return a;
    qFatal("missing action %s", qPrintable(name));
    Q_UNREACHABLE();
  };
  auto *toggle = action("centerStandaloneObjects");
  check(toggle->isChecked(), "default on");
  page->setSideLayout(0, 45);
  auto table = [&] { return Markdown::tables(page->document()).first(); };
  auto checkTable = [&](Qt::Alignment alignment) {
    pump();
    auto *t = table();
    const auto frame = page->document()->documentLayout()->frameBoundingRect(t);
    const auto x = frame.left() - t->format().cellPadding() - 1.5 - page->horizontalScrollBar()->value();
    // Pure Markdown retains a percentage on the logical table. Resolve it
    // against the same 45 px margins as the rendered grid, then also verify
    // the far edge via the right-aligned final cell.
    const auto width = t->format().width().value(page->viewport()->width() - 2*45 - 4) + 4;
    const auto right = page->cursorRect(t->cellAt(0,1).lastCursorPosition()).x();
    if (qAbs(right + t->format().cellPadding() + 1.5 - (x + width)) > 3)
      qFatal("grid content ends at %d, expected outer edge %g", right, x + width);
    const auto expected = alignment == Qt::AlignLeft ? 45. :
        alignment == Qt::AlignRight ? page->viewport()->width() - width - 45 : (page->viewport()->width() - width) / 2.;
    if (qAbs(x - expected) > 3)
      qFatal("grid at %g expected %g", x, expected);
    check(Markdown::columnAlignment(t) == "LR", "column alignment changed");
  };
  auto checkImage = [&](Qt::Alignment align) {
    pump();
    auto *view = page->viewport();
    const auto img = view->grab().toImage();
    int left = img.width(), right = -1;
    for (int y = 0; y < img.height(); ++y)
      for (int x = 0; x < img.width(); ++x)
        if (img.pixel(x, y) == qRgb(255, 0, 0)) {
          left = qMin(left, x);
          right = qMax(right, x);
        }
    check(right >= left, "image not painted");
    const qreal scale = img.devicePixelRatio();
    const auto delta = align == Qt::AlignHCenter ? (left + right + 1 - img.width()) / 2. :
        align == Qt::AlignLeft ? left - scale * 45 : img.width() - right - 1 - scale * 45;
    if (qAbs(delta) > 2 * scale)
      qFatal("image alignment %d: bounds %d..%d viewport %d", int(align), left, right, img.width());
  };
  checkImage(Qt::AlignHCenter);
  checkTable(Qt::AlignHCenter);
  const auto original = Markdown::write(page->document());
  check(!original.contains("text-align:") && !original.contains("\"align\""), "default serialized");
  for (bool active : {false, true}) {
    toggle->trigger();
    check(toggle->isChecked() == active, "toggle");
    checkImage(active ? Qt::AlignHCenter : Qt::AlignLeft);
    checkTable(active ? Qt::AlignHCenter : Qt::AlignLeft);
    check(!page->history.canUndo() && !w.windowTitle().contains('*') &&
          original == Markdown::write(page->document()), "toggle modified document");
    action("保存")->trigger();
    QByteArray bytes;
    check(MdStore::readBytes(file, bytes) && bytes == input.toUtf8(), "toggle rewrote file");
  }
  page->moveCursor(QTextCursor::Start);
  page->moveCursor(QTextCursor::NextCharacter);
  QTest::keyClicks(page, "x");
  checkImage(Qt::AlignLeft);
  QTest::keyClick(page, Qt::Key_Backspace);
  checkImage(Qt::AlignHCenter);
  page->undoWithCursor();
  checkImage(Qt::AlignLeft);
  page->redoWithCursor();
  checkImage(Qt::AlignHCenter);
  editor->load(grid + "\n<!--guidance-tables:[[4,104,116]]-->", {});
  for (bool before : {true, false}) {
    QTextCursor c(page->document());
    c.setPosition(before ? table()->firstPosition() - 1 : table()->lastPosition() + 1);
    page->setTextCursor(c);
    QTest::keyClicks(page, "a");
    checkTable(Qt::AlignLeft);
    QTest::keyClick(page, Qt::Key_Backspace);
    checkTable(Qt::AlignHCenter);
  }
  page->setTextCursor(table()->cellAt(1, 0).firstCursorPosition());
  QTest::keyClicks(page, "x");
  checkTable(Qt::AlignHCenter);
  for (const auto &s : {pic + "caption", pic + pic}) {
    editor->load(s, {});
    checkImage(Qt::AlignLeft);
    check(page->document()->blockCount() == 1, "mixed contents split");
  }
  editor->setPureMarkdownMode(false);
  editor->load(right + pic, {});
  checkImage(Qt::AlignRight);
  editor->setPureMarkdownMode(true);
  checkImage(Qt::AlignHCenter);
  editor->setPureMarkdownMode(false);
  checkImage(Qt::AlignRight);
  for (bool left : {true, false}) {
    const auto md = grid + "\n<!--guidance-tables:[[4,104,116,{\"align\":\"" +
                    (left ? "left" : "right") + "\"}]]-->";
    editor->load(md, {});
    checkTable(left ? Qt::AlignLeft : Qt::AlignRight);
    editor->setPureMarkdownMode(true);
    checkTable(Qt::AlignHCenter);
    check(editor->currentMarkdown() == md, "table view changed source");
    editor->setPureMarkdownMode(false);
    checkTable(left ? Qt::AlignLeft : Qt::AlignRight);
  }
  // Editing another paragraph while local styles are hidden must not
  // lose an image or grid alignment, even before closing and reopening.
  const auto styled = right + pic + "\n\n" + grid + "\n\nend" +
      "\n<!--guidance-tables:[[4,104,116,{\"align\":\"right\"}]]-->\n";
  editor->load(styled, {});
  checkTable(Qt::AlignRight);
  editor->setPureMarkdownMode(true);
  page->moveCursor(QTextCursor::End);
  QTest::keyClicks(page, "abc");
  action("保存")->trigger();
  QByteArray saved;
  check(MdStore::readBytes(file, saved) && saved == QString(styled).replace("end", "endabc").toUtf8(),
        "body edit changed image or grid markup");
  editor->setPureMarkdownMode(false);
  checkImage(Qt::AlignRight);
  checkTable(Qt::AlignRight);
  check(w.close(), "close");
  return 0;
}
} // namespace standalone_alignment_probe
