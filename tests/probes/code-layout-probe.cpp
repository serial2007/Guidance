#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>

static void check(bool ok, const char *reason) {
  if (!ok) {
    qCritical() << "FAIL" << reason;
    std::exit(1);
  }
}

int main(int argc, char **argv) {
  qputenv("QT_FORCE_STDERR_LOGGING", "1");
  qputenv("QT_LOGGING_RULES", "qt.qml.*=false;qt.qpa.*=false");
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  preferences().setValue("codeLineNumbers", true);
  preferences().setValue("codeBlockShading", true);
  Diary diary(root.path());
  check(diary.start(), "startup");
  diary.resize(1180, 740);
  diary.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : diary.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(diary.findChild<QTextEdit *>());
  check(page && ed, "editor");
  auto trigger = [&](const QString &name) {
    for (auto *a : diary.findChildren<QAction *>())
      if (a->text() == name && a->isEnabled() && !a->menu()) {
        a->trigger();
        app.processEvents();
        return;
      }
    qCritical() << "missing action" << name;
    std::exit(1);
  };
  auto bars = [&] { return page->viewport()->findChildren<QScrollBar *>("codeScrollBar"); };
  auto load = [&](const QString &md) {
    ed->load(md, "");
    page->setSideLayout(380, 45);
    app.processEvents();
  };
  load("");
  auto *vertical = page->verticalScrollBar();
  const int viewportWidth = page->viewport()->width();
  check(vertical->isVisible() && vertical->maximum() == 0, "empty page reserves scrollbar");
  load(QString("line\n").repeated(100));
  check(vertical->maximum() > 0 && page->viewport()->width() == viewportWidth,
        "overflow keeps body width");
  load("short");
  check(vertical->isVisible() && vertical->maximum() == 0 &&
            page->viewport()->width() == viewportWidth, "short page keeps body width");
  const QString longLine = "start " + QString("abc中文123 ").repeated(40) + "end";
  const QString md = "```cpp\n" + longLine + "\nshort\n```\n";
  const QString overflow = "不换行（允许超出留白）";
  const QString scroll = "不换行（块内横向滚动）";
  const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  auto normal = [&] {
    const auto c = page->textCursor();
    const int side = qMax(45, (page->viewport()->width() - 380) / 2);
    const auto f = c.blockFormat();
    check(!Markdown::code(c.block()) && !f.nonBreakableLines() && !f.headingLevel() &&
              !c.charFormat().fontFixedPitch() && !f.hasProperty(LayoutMeta::ScrollGap) &&
              !f.hasProperty(QTextFormat::BackgroundBrush), "no inherited formatting");
    check(f.leftMargin() == side && f.rightMargin() == side &&
              page->cursorRect(QTextCursor(c.block())).left() == side &&
              page->horizontalScrollBar()->value() == 0 && bars().isEmpty(),
          "normal text inside both margins");
  };
  for (const QString &mode : {QString("自动换行"), scroll, overflow}) {
    trigger(mode);
    load("");
    trigger("代码块");
    for (int i = 0; i < 3; ++i) {
      QTest::keyClick(page, Qt::Key_Return);
      const auto current = page->textCursor().block();
      check(current.blockFormat().topMargin() == 0 &&
                current.previous().blockFormat().bottomMargin() == 0,
            "empty lines join immediately");
      app.processEvents();
    }
    const auto first = page->document()->begin();
    check(page->document()->blockCount() == 4, "four empty code lines");
    const auto shot = page->viewport()->grab().toImage();
    if (!dir.isEmpty())
      shot.save(QDir(dir).filePath("empty-code-" + QString::number(int(codeWrapMode())) + ".png"));
    const int x = page->cursorRect(QTextCursor(first)).x() + 20;
    for (int y = page->cursorRect(QTextCursor(first)).center().y();
         y <= page->cursorRect().center().y(); ++y)
      check(shot.pixelColor(qRound(x * shot.devicePixelRatio()), qRound(y * shot.devicePixelRatio())) ==
                QColor("#edf1f6"), "solid fill across empty lines");
    page->setTextCursor(QTextCursor(first.next()));
    QTest::keyClicks(page, "abc");
    const auto r = page->cursorRect();
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, r.center() + QPoint(12, 0));
    check(page->textCursor().block() == first.next(), "inside code stays in code");
    const int side = qMax(45, (page->viewport()->width() - 380) / 2);
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier,
                      QPoint(page->viewport()->width() - side + 6, r.center().y()));
    check(!Markdown::code(page->textCursor().block()) &&
              page->textCursor().blockNumber() == 4, "right margin exits from middle line");
  }
  trigger("自动换行");
  for (bool block : {true, false}) {
    for (int step = 0; step < 4; ++step) {
      load(block ? "```cpp\nabc\n```\n" : "`abc`");
      page->moveCursor(step == 0 ? QTextCursor::Start : QTextCursor::End);
      if (step < 2) {
        QTest::keyClick(page, step == 0 ? Qt::Key_Left : Qt::Key_Right);
      } else {
        const auto r = page->cursorRect();
        const auto p = step == 2 ? QPoint(page->viewport()->width() - 15, r.center().y())
                                 : QPoint(r.left(), r.bottom() + 20);
        QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, p);
      }
      QTest::keyClicks(page, "X");
      app.processEvents();
      const auto result = Markdown::write(page->document(), true);
      qInfo() << block << step << result;
      check(!Markdown::code(page->textCursor().block()) &&
                !page->currentCharFormat().fontFixedPitch() &&
                result.contains(block ? "\nabc\n" : "`abc`") &&
                ((result.indexOf("X") < result.indexOf("abc")) == (step == 0)),
            "boundary leaves existing code intact");
    }
  }
  load("```\nabc\ndef\n```\n");
  page->moveCursor(QTextCursor::Start);
  page->moveCursor(QTextCursor::EndOfBlock);
  QTest::keyClick(page, Qt::Key_Right);
  check(page->textCursor().block().text() == "def" && Markdown::code(page->textCursor().block()),
        "move within block");
  QTest::keyClick(page, Qt::Key_Left, Qt::ShiftModifier);
  check(page->textCursor().hasSelection(), "shift extends selection");
  trigger(overflow);
  load("代码涵盖\n\n```sh\nexperimental/math/ntt/op_host\n"
       "experimental/math/ntt/op_kernel\nexperimental/math/ntt/examples\n"
       "experimental/math/ntt/scripts\n\n"
       "experimental/math/ntt/tests/ut/op_kernel/test_ntt.cpp  # CPU\n"
       "experimental/math/ntt/examples/test_aclnn_ntt.cpp      # NPU\n```\n\n测试入口");
  const auto blank = page->document()->findBlockByNumber(5);
  check(blank.text().isEmpty() && Markdown::sameCodeBlock(blank, blank.previous()) &&
        Markdown::sameCodeBlock(blank, blank.next()), "blank inside overflowing code");
  auto checkBlank = [&] {
    const auto row = page->cursorRect(QTextCursor(blank));
    const auto shot = page->viewport()->grab().toImage();
    const auto dpr = shot.devicePixelRatio();
    const int x = page->viewport()->width() - 10;
    if (!dir.isEmpty())
      shot.save(QDir(dir).filePath("overflow-blank.png"));
    check(shot.pixelColor(qRound(x * dpr), qRound(row.center().y() * dpr)) == QColor("#edf1f6"),
          "blank line background reaches right edge like surrounding code");
  };
  checkBlank();
  for (const auto &alignment : {"左对齐", "右对齐", "居中"}) {
    load(md);
    page->moveCursor(QTextCursor::Start);
    trigger(alignment);
    page->moveCursor(QTextCursor::EndOfBlock);
    app.processEvents();
    check(page->horizontalScrollBar()->maximum() > 0, "overflow allowed");
    trigger("删除代码块");
    normal();
    page->undoWithCursor();
    app.processEvents();
    check(page->toPlainText().contains(longLine) && Markdown::code(page->document()->begin()),
          "single undo restores code");
    page->redoWithCursor();
    app.processEvents();
    normal();
    QTest::keyClicks(page, "body");
    app.processEvents();
    normal();
  }
  for (auto key : {Qt::Key_Delete, Qt::Key_Backspace, Qt::Key_X}) {
    load(md);
    page->selectAll();
    QTest::keyClick(page, key, key == Qt::Key_X ? Qt::ControlModifier : Qt::NoModifier);
    app.processEvents();
    normal();
  }
  for (const auto &after : {"# title", "> quote", "- list", "**bold**", "`inline`",
                            "$$x$$", "![image](assets/example.png)", "| a |\n|---|\n| b |"}) {
    load(md + "\n" + after);
    page->moveCursor(QTextCursor::Start);
    const auto next = page->document()->begin().next().next();
    const auto text = next.text();
    const auto heading = next.blockFormat().headingLevel();
    const auto tables = Markdown::tables(page->document()).size();
    trigger("删除代码块");
    QTest::keyClicks(page, "body");
    app.processEvents();
    normal();
    const auto remaining = page->document()->begin().next();
    check(remaining.isValid() && remaining.text() == text &&
              remaining.blockFormat().headingLevel() == heading &&
              Markdown::tables(page->document()).size() == tables, "preserve neighbor");
  }
  load(md);
  const auto original = Markdown::write(page->document(), true);
  trigger(scroll);
  auto first = page->document()->begin();
  auto singleLine = [&] {
    page->document()->documentLayout()->documentSize();
    qInfo() << "viewport" << page->viewport()->width() << "bars" << bars().size()
            << "lines" << first.layout()->lineCount() << "width"
            << first.layout()->lineAt(0).naturalTextWidth() << first.layout()->lineAt(0).width();
    check(!bars().isEmpty() && bars().first()->pageStep()<=first.layout()->lineAt(0).width(),
          "local bar fits the available width");
    check(first.layout()->lineCount() == 1 && page->horizontalScrollBar()->maximum() == 0,
          "one line, no page overflow");
  };
  singleLine();
  check(bars().size() == 1 && bars().first()->isVisible() &&
            bars().first()->width() <= 380 && bars().first()->maximum() > 0, "local bar");
  auto *bar = bars().first();
  check(bar->cursor().shape() == Qt::ArrowCursor && bar->testAttribute(Qt::WA_Hover),
        "scrollbar has its own cursor and accepts hover");
#ifdef Q_OS_WIN
  auto hover = [&](QPoint pos) {
    QEnterEvent enter(pos, bar->mapTo(bar->window(), pos), bar->mapToGlobal(pos));
    app.sendEvent(bar, &enter);
    QHoverEvent move(QEvent::HoverMove, pos, bar->mapToGlobal(pos), QPoint(-1, -1));
    app.sendEvent(bar, &move);
    return bar->grab().toImage();
  };
  const auto track = hover({bar->width() - 3, bar->height() / 2});
  check(track != hover({10, bar->height() / 2}), "code scrollbar handle highlights on hover");
#endif
  const auto y = page->cursorRect(QTextCursor(first.next())).bottom();
  qInfo() << "short line bottom" << y << "bar" << bar->geometry();
  check(y < bar->y() + 2, "scrollbar below text");
  bar->setValue(bar->maximum());
  app.processEvents();
  singleLine();
  const auto line = first.layout()->lineAt(0);
  const auto x = line.cursorToX(first.length() - 1) - line.x();
  qInfo() << "last" << x << bar->value() << bar->maximum() << line.cursorToX(0) << line.x();
  check(x > bar->width() / 2 && x <= bar->width() + 2 &&
            line.cursorToX(first.length() - 2) < line.cursorToX(first.length() - 1),
        "last character in view");
  check(Markdown::write(page->document(), true) == original, "scroll does not change text");
  if (!dir.isEmpty())
    page->viewport()->grab().save(QDir(dir).filePath("code-scroll.png"));
  trigger("自动换行");
  check(bars().isEmpty() && first.layout()->lineCount() > 1 &&
            first.layout()->formats().isEmpty(), "wrap restores every glyph");
  trigger(scroll);
  trigger(overflow);
  check(bars().isEmpty() && page->horizontalScrollBar()->maximum() > 0, "restore overflow");
  trigger(scroll);
  const auto complex = QString("a\te\u0301📁中").repeated(25) + "tail";
  load("```text\n" + complex + "\n```");
  first = page->document()->begin();
  check(bars().size() == 1, "tabbed line scrolls");
  const auto beforeScroll = RichDocument::write(page->document());
  page->moveCursor(QTextCursor::End);
  app.processEvents();
  singleLine();
  check(bars().first()->value() > 0 && page->cursorRect().left() <= bars().first()->geometry().right() + 4,
        "follow cursor across tabs and grapheme clusters");
  check(beforeScroll == RichDocument::write(page->document()) && !page->history.canUndo(),
        "scroll positions are transient");
  for (int i = 0; i < 10; ++i) {
    page->moveCursor(QTextCursor::Start);
    page->setSideLayout(360 + i * 4, 45);
    page->moveCursor(QTextCursor::End);
    app.processEvents();
    check(first.layout()->lineCount() == 1 && bars().size() == 1 &&
          bars().first()->value() > 0 && page->toPlainText() == complex,
          "synchronous tab reflow keeps cursor and line intact");
  }
  QTest::keyClicks(page, "more");
  app.processEvents();
  singleLine();
  check(page->toPlainText() == complex + "more" &&
            bars().first()->value() >= bars().first()->maximum() - 2, "typing at scrolled end");
  trigger("自动换行");
  check(first.blockFormat().tabPositions().isEmpty(), "restore natural tabs");
  trigger(scroll);
  const QString cell = "<pre><code class=\"language-cpp\">" + longLine + "</code></pre>";
  load("|" + cell + "|" + cell + "|\n|---|---|\n");
  auto *table = Markdown::tables(page->document()).value(0);
  check(table && table->columns() == 2 && bars().size() == 2, "two independent cell bars");
  first = table->cellAt(0, 0).firstCursorPosition().block();
  singleLine();
  bars().first()->setValue(bars().first()->maximum());
  check(bars().last()->value() == 0, "independent scrolling");
  page->setTextCursor(QTextCursor(first));
  trigger("删除代码块");
  QTest::keyClicks(page, "text");
  app.processEvents();
  check(table->columns() == 2 && first.text() == "text" &&
            table->cellAt(0, 1).firstCursorPosition().block().text() == longLine &&
            bars().size() == 1, "delete only current cell code");
}
