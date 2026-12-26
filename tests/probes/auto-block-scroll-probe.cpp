#include "tests/probe.h"
#include <QtTest/QTest>

namespace auto_block_scroll_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("FAIL %s", what);
}

// Do not ask Qt for cursor geometry from the observer. Doing so can force
// a fresh layout and conceal the bad frame that an actual user would see.
struct ScrollWatch : QObject {
  const QScrollBar *bar;
  int first = -1, displacement = 0, start = 0;
  explicit ScrollWatch(WritingPage *page) : bar(page->verticalScrollBar()) {
    page->viewport()->installEventFilter(this);
    connect(bar, &QScrollBar::valueChanged, this, [this](int value) {
      displacement = qMax(displacement, qAbs(value - start));
    });
  }
  bool eventFilter(QObject *, QEvent *event) override {
    if (event->type() == QEvent::Paint && first < 0)
      first = bar->value();
    return false;
  }
};

static void verify(const QString &text, int zoom) {
  QTemporaryDir root;
  preferences().setValue("bodyZoomFactor", zoom / 100.);
  NotebookWindow window(root.path());
  check(window.start(), "startup");
  window.resize(1200, 800);
  window.show();
  auto settle = [] {
    QCoreApplication::processEvents();
    QCoreApplication::processEvents();
  };
  settle();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "find editor");
  editor->loadFile(text, {});
  settle();
  page->setFocus();
  check(qAbs(page->viewpoint().displayZoom() - zoom / 100.) < .001, "body zoom");
  ScrollWatch watch(page);
  // Reuse one document. Some failures require preceding edits and jumps
  // between distant paragraphs, even when a clean import works.
  int nextRow = page->document()->blockCount() / 2;
  auto position = [&](bool end, bool atStart = false) {
    auto *doc = page->document();
    QTextCursor c(end ? doc->lastBlock() : doc->findBlockByNumber(nextRow -= 32));
    if (!atStart)
      c.movePosition(QTextCursor::EndOfBlock);
    page->setTextCursor(c);
    page->alignToViewportCenter(c);
    settle();
    check(watch.bar->value() > page->viewport()->height() * 4, "fixture is far from top");
    return c;
  };
  auto step = [&](const char *key, int targetRow, auto action) {
    const int y = page->cursorRect().center().y();
    watch.start = watch.bar->value();
    watch.first = -1;
    watch.displacement = 0;
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    action();
    const int immediate = watch.bar->value();
    settle();
    const auto c = page->textCursor();
    const auto rect = page->cursorRect();
    const int height = page->viewport()->height();
    if (work.clones || work.fullFragments)
      qFatal("FAIL %d%% %s: full clones %d, document fragments %d", zoom, key, work.clones, work.fullFragments);
    if (watch.displacement > height || qAbs(immediate - watch.start) > height ||
        qAbs(watch.first - watch.start) > height || qAbs(watch.bar->value() - watch.start) > height ||
        !page->hasFocus() || c.blockNumber() != targetRow || !page->viewpoint().visibleBlocks().contains(targetRow) ||
        !rect.intersects(page->viewport()->rect()) || qAbs(rect.center().y() - y) > height / 2)
      qFatal("FAIL %d%% %s: row %d expected %d, scroll %d -> %d -> first %d -> %d (max delta %d), "
             "caret y %d -> %d, focus %d", zoom, key, c.blockNumber(), targetRow, watch.start, immediate,
             watch.first, watch.bar->value(), watch.displacement, y, rect.center().y(), int(page->hasFocus()));
    return c;
  };
  auto type = [&](const char *s, int row) {
    return step(s, row, [&] { QTest::keyClicks(page, s); });
  };
  auto enter = [&](int row) {
    return step("Enter", row, [&] { QTest::keyClick(page, Qt::Key_Return); });
  };
  auto undo = [&](int row) {
    return step("Undo", row, [&] { QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier); });
  };

  for (const QByteArray mark : {"# ", "> ", "```cpp ", "- ", "1. ", "[ ]"}) {
    const auto before = position(false, true);
    const int row = before.blockNumber();
    const auto original = before.block().text();
    const auto c = type(mark.constData(), row);
    const auto f = c.blockFormat();
    check(c.atBlockStart() && c.block().text() == original, "preserve existing paragraph");
    if (mark == "# ")
      check(f.headingLevel() == 1, "heading");
    else if (mark == "> ")
      check(f.intProperty(QTextFormat::BlockQuoteLevel) == 1, "quote");
    else if (mark == "```cpp ")
      check(Markdown::code(c.block()) && f.stringProperty(QTextFormat::BlockCodeLanguage) == "cpp", "fence");
    else
      check(c.block().textList() && (mark != "[ ]" || f.marker() == QTextBlockFormat::MarkerType::Unchecked),
            "list");
    undo(row);
  }
  for (bool end : {false, true}) {
    for (bool plain : {true, false}) {
      const auto before = position(end);
      const int row = before.blockNumber(), column = before.positionInBlock();
      const auto original = before.block().text();
      preferences().setValue("pasteMode", plain ? "plain" : "markdown");
      QApplication::clipboard()->setText(plain ? QStringLiteral("这里是第一行\n这里是第二行\n这里是第三行")
                                              : QStringLiteral("**标题** 和段落\n\n- 内容 1\n- 内容 2\n\n其他文字"));
      const auto pasted = step(plain ? "plain" : "markdown", row + (plain ? 2 : 3),
                               [&] { QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier); });
      check(pasted.atBlockEnd() && pasted.block().text() == (plain ? "这里是第三行" : "其他文字"), "paste payload");
      const auto restored = undo(row);
      check(restored.positionInBlock() == column && restored.block().text() == original, "restore paste caret");
      if (!plain) {
        const auto redone = step("Redo", row + 3, [&] { QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier); });
        const auto item = redone.block().previous();
        check(item.textList() && item.textList() == item.previous().textList() && item.textList()->count() == 2 &&
              !redone.block().textList() && !item.previous().previous().textList(), "redo only the pasted list");
        check(undo(row).positionInBlock() == column, "undo redone paste");
      }
    }

    const int row = position(end).blockNumber() + 1;
    enter(row);
    type("`", row);
    type("`", row);
    const auto c = type("`", row);
    check(Markdown::code(c.block()) && c.block().text().isEmpty(), "third backtick opens a code block");
    check(type("ds", row).block().text() == "ds", "code input");
    check(Markdown::code(enter(row + 1).block()), "continue fence");
    const auto restored = undo(row);
    check(restored.block().text() == "ds" && restored.atBlockEnd(), "restore code caret");
    check(!Markdown::code(type("```", row + 1).block()), "close fence");
  }
}

// A short document normally uses the native layout. Exercise the same key
// sequence there and in the forced windowed run, including the last paragraph.
static void verifyShortFence() {
  QTemporaryDir root;
  NotebookWindow window(root.path());
  check(window.start(), "short document startup");
  window.show();
  QCoreApplication::processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "short document editor");
  for (bool end : {false, true}) {
    editor->loadFile(QStringLiteral("A short **bold** sentence.\n\nTail."), {});
    page->setFocus();
    QCoreApplication::processEvents();
    auto *doc = page->document();
    QTextCursor cursor(end ? doc->lastBlock() : doc->firstBlock());
    cursor.movePosition(QTextCursor::EndOfBlock);
    page->setTextCursor(cursor);
    QTest::keyClick(page, Qt::Key_Return);
    QTest::keyClicks(page, "```ds");
    QCoreApplication::processEvents();
    const auto before = page->textCursor();
    const int row = before.blockNumber(), column = before.positionInBlock();
    check(Markdown::code(before.block()) && before.block().text() == "ds" && column == 2, "short fence input");
    QTest::keyClick(page, Qt::Key_Return);
    check(page->textCursor().blockNumber() == row + 1 && Markdown::code(page->textCursor().block()), "short fence continuation");
    QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
    auto restored = [&] {
      const auto c = page->textCursor();
      return c.blockNumber() == row && c.positionInBlock() == column && !c.hasSelection() &&
             Markdown::code(c.block()) && c.block().text() == "ds";
    };
    check(restored(), "short fence undo caret");
    QCoreApplication::processEvents();
    check(restored(), "short fence undo caret after events");
  }
}

// Clearing the document can invalidate the last viewport anchor during
// Qt's edit notification. Exercise the next insertion without any menus.
static void verifyClearAndInsert() {
  for (bool keys : {false, true}) {
    Editor editor;
    editor.resize(1000, 600);
    editor.show();
    editor.loadFile(QStringLiteral("Text here.\n\n").repeated(200), {});
    auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
    check(page, "clear and insert editor");
    page->setFocus();
    QCoreApplication::processEvents();
    page->setPlainText("abc\ndefgh");
    auto cursor = page->textCursor();
    cursor.setPosition(6);
    page->setTextCursor(cursor);
    if (keys) QCoreApplication::processEvents();
    page->clear();
    if (keys) QCoreApplication::processEvents();
    const auto expected = keys ? QStringLiteral("Abc.\nDef.") : QStringLiteral("中文\nEnglish\n日本語");
    if (keys) {
      QTest::keyClicks(page, "Abc.");
      QTest::keyClick(page, Qt::Key_Return);
      QTest::keyClicks(page, "Def.");
    } else {
      page->insertPlainText(expected);
    }
    QCoreApplication::processEvents();
    check(page->toPlainText() == expected && page->textCursor().atEnd() && !page->textCursor().hasSelection(),
          "insertion after clearing the projected document");
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir profile;
  dataDirectory() = profile.path();
  initializePreferences(preferences());
  verifyClearAndInsert();
  verifyShortFence();
  const auto line = QStringLiteral("调整窗口大小时，应当保留**原有格式**、空格与位置。在 CPU 和 I/O 之间传递数据，验证每一帧的换行与字形。\n\n");
  const auto text = line.repeated(500000 / line.size() + 1);
  verify(text, 100);
  verify(text, 161);
  return 0;
}
} // namespace auto_block_scroll_probe
