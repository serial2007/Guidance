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
  // A viewport can synthesize both an empty leading and an empty trailing
  // paragraph. Neither is evidence about the placement of the owning grid.
  {
    const auto oldSize=w.size();
    w.resize(1500,1540);
    page->setSideLayout(0,45);
    const int n=2*Rendering::maxRunRows+2;
    const auto rows=grid+QString("\n| a | b |").repeated(n-2);
    for (bool attached : {false,true}) {
      const auto md=rows+(attached ? "\n<!--guidance-table-continues-->\n\nTail" : "\n\nTail")+
                    "\n<!--guidance-tables:[[4,104,116]]-->\n";
      editor->loadFile(md,{});
      pump();
      auto verify=[&](bool centered) {
        auto *t=table();
        if (t->rows()!=n || page->centerTable(t)!=centered)
          qFatal("Table context rows %d, center %d expected %d, before %s, after %s, paragraph %d",
                 t->rows(),int(page->centerTable(t)),int(centered),
                 qPrintable(t->document()->findBlock(t->firstPosition()-1).text()),
                 qPrintable(t->document()->findBlock(t->lastPosition()+1).text()),
                 int(t->property("guidanceParagraphBefore").toBool()));
        const auto first=page->cursorRect(t->cellAt(0,0).firstCursorPosition());
        check(!first.isEmpty() && (centered ? first.x()>100 : first.x()<100),"first table origin");
        for (int r=1;r<n;++r) {
          const auto here=page->cursorRect(t->cellAt(r,0).firstCursorPosition());
          check(!here.isEmpty() && here.x()==first.x(),"projected table changed horizontal origin");
          const auto edge=page->cursorRect(t->cellAt(r,1).lastCursorPosition());
          if (centered)
            check(!edge.isEmpty() && qAbs(here.x()+edge.x()-page->viewport()->width())<=3,
                  "whole grid must have equal outer margins");
        }
      };
      verify(!attached);
      check(editor->currentMarkdown()==md,"projection changed source");
      if (!attached) {
        page->setTextCursor(QTextCursor(page->document()));
        QTest::keyClicks(page,"Lead");
        pump();
        verify(false);
        // Check each individual user command. Only the final inverse
        // removes the entire prefix and changes the placement decision.
        for (int remaining=3;remaining>=0;--remaining) {
          check(editor->stepHistory(false),"undo table neighbour");
          pump();
          check(page->document()->begin().text()==QStringLiteral("Lead").left(remaining),
                "neighbour undo skipped an input");
          verify(remaining==0);
        }
        page->setTextCursor(QTextCursor(page->document()));
        QTest::keyClicks(page,"# ");
        QInputMethodEvent title;
        title.setCommitString("Heading");
        QApplication::sendEvent(page,&title);
        pump();
        check(page->document()->begin().blockFormat().headingLevel()==1,"live structural boundary");
        verify(true);
        const auto saved=editor->currentMarkdown();
        check(saved=="# Heading\n\n"+md,"heading write must retain the entire table and its layout record");
        editor->loadFile(saved,{});
        pump();
        verify(true);
      }
    }
    w.resize(oldSize);
    pump();
  }
  // A display object occupying a cell follows the column alignment, not
  // the independent-page default. Check both image edges against text.
  const auto cellMath = QStringLiteral("| Left | Right |\n|:---|---:|\n| $$a+b$$ | $$c+d$$ |");
  editor->loadFile(cellMath, {});
  pump();
  auto *mathTable = table();
  for (const int side : {45, 0, 61}) {
    page->setSideLayout(0, side);
    pump();
    check(Markdown::columnAlignment(mathTable) == "LR", "formula changed column alignment");
    for (int c : {0, 1}) {
      const auto cell = mathTable->cellAt(1, c);
      auto formula = cell.firstCursorPosition();
      check(formula.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor) &&
            formula.charFormat().boolProperty(FormulaMeta::Display), "display formula in table");
      const auto frame = page->formulaFrame(formula.selectionStart(), formula.charFormat().toImageFormat());
      const auto header = mathTable->cellAt(0, c);
      const auto edge = page->cursorRect(c ? header.lastCursorPosition() : header.firstCursorPosition()).left();
      check(!frame.isEmpty() && qAbs((c ? frame.right() : frame.left()) - edge) <= 2, "formula ignored column");
    }
  }
  check(editor->currentMarkdown() == cellMath, "view added formula column markup");
  // A pasted block has never owned screen margins. Its indent or gutter
  // must stay fixed relative to the column, even when padding becomes zero.
  for (const auto &snippet : QStringList{"ordinary", "## heading", "- unordered\n- another",
           "1. ordered\n2. next", "- [ ] task", "> quoted", "```cpp\nint i=0;\nint j=1;\n```",
           "<ruby>今日<rt>きょう</rt></ruby>の一日", pic, "$$\na+b=x\n$$",
           "| A | B |\n|---|---|\n| abc | def |", "first\n\nsecond"}) {
    editor->loadFile("before\n\n## end", {});
    editor->setPureMarkdownMode(false);
    page->setSideLayout(0, 45);
    page->setFocus();
    pump();
    QTextCursor at(page->document()->begin());
    at.movePosition(QTextCursor::EndOfBlock);
    editor->setEditingCursor(at);
    QTest::keyClick(page, Qt::Key_Return);
    pump();
    check(page->textCursor().block().text().isEmpty() && page->cursorRect().left() == 45,
          "new empty paragraph outside column");
    QApplication::clipboard()->setText(snippet);
    page->pasteMarkdown();
    pump();
    const auto finish = page->document()->find("end").block();
    check(finish.isValid() && finish.blockFormat().headingLevel() == 2, "paste displaced heading");
    auto first = page->document()->begin().next();
    while (first.isValid() && first != finish && first.text().isEmpty()) first = first.next();
    check(first.isValid() && first != finish, "missing pasted content");
    const bool object = first.text() == QString(QChar::ObjectReplacementCharacter);
    const bool cell = QTextCursor(first).currentTable() != nullptr;
    const auto text = page->document()->toRawText();
    int indent = -1;
    for (const int side : {45, 0, 61}) {
      page->setSideLayout(0, side);
      pump();
      const auto column = page->textColumn();
      const auto start = page->cursorRect(QTextCursor(first));
      check(column.left() == side && page->cursorRect(QTextCursor(finish)).left() == side &&
            !start.isEmpty() && page->document()->toRawText() == text, "column or neighbour moved");
      if (object) {
        QTextCursor last(first);
        last.movePosition(QTextCursor::EndOfBlock);
        const auto right = page->cursorRect(last);
        check(right.left() > start.left() && qAbs(start.left() + right.left() - column.left() -
            column.right() - 1) <= 3, "pasted standalone object not centered");
      } else {
        const int extra = start.left() - column.left();
        if (indent < 0) indent = extra;
        check(extra >= 0 && extra == indent, "paste inherited stale view margins");
        if (cell)
          check(extra > 0 && extra < 20, "cell inherited the page margin twice");
        else if (first.textList() || first.blockFormat().intProperty(QTextFormat::BlockQuoteLevel))
          check(extra > 0, "list or quote lost its indentation");
        else if (!Markdown::code(first))
          check(extra == 0, "ordinary text or heading outside column");
      }
    }
  }
  editor->loadFile(QString::fromUtf8(saved), {});
  action("保存")->trigger();
  check(w.close(), "close");
  return 0;
}
} // namespace standalone_alignment_probe
