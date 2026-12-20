#include "tests/probe.h"
#include <QtTest/QTest>

namespace tab_continue_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  initializePreferences(preferences());
  NotebookWindow window(data.path());
  if (!window.start())
    return 1;
  window.show();
  window.activateWindow();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  if (!editor || !page || !source)
    qFatal("missing editing views");
  auto exercise = [&](auto *view, bool raw) {
    editor->showSource(false);
    editor->load("alpha", {});
    editor->showSource(raw);
    view->setFocus();
    if (!QTest::qWaitFor([&] { return view->hasFocus(); }))
      qFatal("missing focus");
    auto expect = [&](const QString &text, const char *reason) {
      if (view->toPlainText() != text)
        qFatal("%s: %s (%s)", raw ? "source" : "body", reason, qPrintable(view->toPlainText()));
    };
    view->moveCursor(QTextCursor::Start);
    QTest::keyClick(view, Qt::Key_Tab);
    QTest::keyClick(view, Qt::Key_Tab);
    expect("\t\talpha", "two levels of indentation");
    view->moveCursor(QTextCursor::End);
    QTest::keyClick(view, Qt::Key_Return);
    expect("\t\talpha\n\t\t", "continue indentation");
    QTest::keyClicks(view, "beta");
    QTest::keyClick(view, Qt::Key_Enter, Qt::KeypadModifier);
    expect("\t\talpha\n\t\tbeta\n\t\t", "keypad enter continues indentation");
    QTest::keyClick(view, Qt::Key_Return);
    expect("\t\talpha\n\t\tbeta\n", "exit blank indentation without adding a line");
    QTest::keyClick(view, Qt::Key_Z, Qt::ControlModifier);
    expect("\t\talpha\n\t\tbeta\n\t\t", "undo blank-line exit");
    QTest::keyClick(view, Qt::Key_Z, Qt::ControlModifier);
    expect("\t\talpha\n\t\tbeta", "undo line break and indent together");
    QTest::keyClick(view, Qt::Key_Y, Qt::ControlModifier);
    expect("\t\talpha\n\t\tbeta\n\t\t", "redo line break with indent");
  };
  exercise(page, false);
  exercise(source, true);
  editor->showSource(false);
  editor->load("alpha\tbeta", {});
  page->moveCursor(QTextCursor::End);
  QTest::keyClick(page, Qt::Key_Return);
  if (!page->textCursor().block().text().isEmpty())
    qFatal("alignment tab must not indent the next paragraph");
  editor->load("\talphabeta", {});
  auto split = page->document()->find("beta");
  split.setPosition(split.selectionStart());
  page->setTextCursor(split);
  QTest::keyClick(page, Qt::Key_Return);
  if (page->toPlainText() != "\talpha\n\tbeta" || page->textCursor().positionInBlock() != 1)
    qFatal("mid-paragraph split");
  editor->load(editor->currentMarkdown(), {});
  if (page->toPlainText() != "\talpha\n\tbeta")
    qFatal("Markdown round-trip");
  return 0;
}
} // namespace tab_continue_probe
