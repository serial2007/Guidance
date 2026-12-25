#include "tests/probe.h"
#include <QtTest/QTest>

namespace window_input_probe {
static void check(bool ok, const char *why) {
  if (!ok)
    qFatal("Window input: %s", why);
}

static void emptyParagraphs() {
  QTextDocument doc;
  doc.setPlainText(QStringLiteral("head") + QString(12000, '\n') + QStringLiteral("tail"));
  Logical::BlockSummary index;
  index.reset(&doc);
  doc.documentLayout();
  QObject::connect(&doc, &QTextDocument::contentsChange, &doc, [&](int p, int, int added) {
    index.changed(&doc, p, added);
  });
  auto verify = [&] {
    const int last = doc.lastBlock().position();
    for (int end : {last, last+1})
      for (bool backward : {false,true}) {
        QTextCursor c(&doc);
        c.setPosition(backward ? end : 4);
        c.setPosition(backward ? 4 : end, QTextCursor::KeepAnchor);
        check(index.current(&doc) && index.replacementFormat(c) == Formatting::replacementFormat(c),
              "first selected character after empty paragraphs");
      }
  };
  verify();
  QTextCursor c(doc.findBlockByNumber(6020));
  auto f = c.blockFormat();
  f.setHeadingLevel(2);
  c.setBlockFormat(f);
  check(index.bodyLines(0,6019) && !index.bodyLines(0,6020) && !index.bodyLines(6020,12000),
        "body line range includes both end blocks");
  QTextCharFormat bold;
  bold.setFontWeight(QFont::Bold);
  c.insertText("x", bold);
  verify();
  c.deletePreviousChar();
  verify();
}

int run(int argc, char **argv) {
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  QApplication app(argc, argv);
  emptyParagraphs();
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  check(window.start(), "startup");
  window.resize(960, 560);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "editor");
  QString source;
  for (int i = 0; i < 1100; ++i)
    source += QStringLiteral("第 %1 段 保留原文 🌱\n\n").arg(i);
  auto open = [&] {
    editor->loadFile(source, {});
    page->setFocus();
    app.processEvents();
    check(page->viewpoint().windowed(), "initial frame");
  };
  open();
  const auto plain = page->toPlainText();
  const int a = page->document()->findBlockByNumber(37).position()+2;
  const int b = page->document()->findBlockByNumber(1012).position()+1;
  const int sep = plain.indexOf('\n');
  const auto inserted = QStringLiteral("新 文A🌱");
  auto frame = [&] {
    app.processEvents();
    return page->viewport()->grab().toImage();
  };
  auto local = [&](const char *name, auto action) {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    action();
    auto pixels = frame();
    const auto rows = page->viewpoint().visibleBlocks();
    if (!page->viewpoint().windowed() || rows.end <= rows.first || rows.end-rows.first >= 120 ||
        work.clones || work.partitions || work.grids > 3 || work.leaves > 180) {
      qWarning() << name << page->viewpoint().windowed() << rows.first << rows.end
                 << work.clones << work.partitions << work.grids << work.leaves;
      check(false, "non-local input");
    }
    return pixels;
  };
  auto ime = [&](QString preedit, QString commit = {}) {
    QInputMethodEvent event(preedit, {});
    event.setCommitString(commit);
    QApplication::sendEvent(page, &event);
  };
  auto select = [&](int from, int to) {
    QTextCursor c(page->document());
    c.setPosition(from);
    c.setPosition(to, QTextCursor::KeepAnchor);
    page->setTextCursor(c);
    auto *bar = page->verticalScrollBar();
    bar->setValue(bar->maximum()/2);
    return frame();
  };
  auto matches = [&](int from, int to) {
    return page->textCursor().anchor() == from && page->textCursor().position() == to;
  };
  for (auto ends : {std::pair{a,b}, {b,a}, {0,int(plain.size())}, {int(plain.size()),0},
                    {sep,sep+1}, {a+3,a}}) {
    const auto [from,to] = ends;
    const int first = qMin(from,to), last = qMax(from,to);
    const auto before = select(from,to);
    const int track = page->verticalScrollBar()->value();
    local("preedit", [&] { ime("xin"); });
    check(matches(first,first) && page->textCursor().block().layout()->preeditAreaText() == "xin" &&
          page->toPlainText() == plain, "defer replacement");
    local("scroll", [&] { auto *bar = page->verticalScrollBar(); bar->setValue(bar->maximum()); });
    local("update", [&] { ime("xin wen"); });
    check(page->textCursor().block().layout()->preeditAreaText() == "xin wen", "resume after eviction");
    const auto after = local("cancel", [&] { ime({}); });
    check(matches(from,to) && page->toPlainText() == plain && !page->history.canUndo() &&
          !editor->hasPendingEdits(), "cancel must restore selection and history");
    check(track == page->verticalScrollBar()->value() && before == after, "cancel restores original pixels");
    check(editor->currentMarkdown() == source, "cancel preserves exact source");
    local("restart", [&] { ime("xin"); });
    local("commit", [&] { ime({}, inserted); });
    const auto expected = plain.left(first)+inserted+plain.mid(last);
    check(page->toPlainText() == expected && matches(first+inserted.size(), first+inserted.size()),
          "replace exactly once");
    QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
    check(page->toPlainText() == plain && matches(first,first) && editor->currentMarkdown() == source,
          "undo restores source and collapses at the start of the edit");
    QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
    check(page->toPlainText() == expected, "redo composition");
    open();
  }
  QApplication::clipboard()->setText(inserted);
  for (bool shift : {false,true})
    for (auto ends : {std::pair{a,a}, {a,b}, {b,a}, {0,int(plain.size())}}) {
      const auto [from,to] = ends;
      select(from,to);
      local("paste", [&] {
        QTest::keyClick(page, shift ? Qt::Key_Insert : Qt::Key_V, shift ? Qt::ShiftModifier : Qt::ControlModifier);
      });
      check(page->toPlainText() == plain.left(qMin(from,to))+inserted+plain.mid(qMax(from,to)),
            "paste at logical range");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      check(page->toPlainText() == plain && editor->currentMarkdown() == source, "undo paste");
      open();
    }
  // A real keyboard paste goes through Markdown detection by default.
  // Replacing the clipboard while the modal dialog is open must be safe.
  const auto large = QString(8191, 'a') + "\r\n" + QStringLiteral("批量输入 A🌱\r\n").repeated(4096);
  for (bool shift : {false,true}) {
    const auto before = select(b,a);
    const auto revision = page->document()->revision();
    QApplication::clipboard()->setText(large);
    bool cancelled = false;
    QTimer::singleShot(0, &window, [&] {
      if (auto *progress = window.findChild<QProgressDialog *>("guidanceBatchProgress")) {
        cancelled = progress->isVisible();
        QApplication::clipboard()->setText("changed");
        progress->cancel();
      }
    });
    const auto after = local("cancel paste", [&] {
      QTest::keyClick(page, shift ? Qt::Key_Insert : Qt::Key_V, shift ? Qt::ShiftModifier : Qt::ControlModifier);
    });
    check(cancelled && matches(b,a) && before == after && page->document()->revision() == revision &&
          !page->history.canUndo() && !page->history.canRedo() && !editor->hasPendingEdits() &&
          editor->currentMarkdown() == source, "cancel keyboard paste without mutating document or view");
  }
  select(b,a);
  QApplication::clipboard()->setText(large);
  QTimer::singleShot(0, &window, [] { QApplication::clipboard()->setText("changed"); });
  page->pastePlain();
  frame();
  check(page->toPlainText() == plain.left(a) + RawCode::normalized(large) + plain.mid(b),
        "one stable clipboard snapshot including CRLF at a chunk boundary");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  check(page->toPlainText() == plain && editor->currentMarkdown() == source, "undo large paste");
  // At a heading immediately before a list, Qt extends the preedit
  // notification into a different structural group. Copying the affected
  // paragraphs into an undo mirror would fall back to a whole-doc clone.
  const auto mixed = QStringLiteral("## 标题\n\n- [ ] 任务\n  - [x] 子任务\n\n正文\n\n").repeated(140);
  editor->loadFile(mixed, {});
  page->setFocus();
  frame();
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  const auto selection = page->textCursor();
  local("heading preedit", [&] { ime("han"); });
  local("heading cancel", [&] { ime({}); });
  check(matches(selection.anchor(), selection.position()) && !page->history.canUndo() &&
        !editor->hasPendingEdits() && editor->currentMarkdown() == mixed, "heading is unchanged");
  return 0;
}
} // namespace window_input_probe
