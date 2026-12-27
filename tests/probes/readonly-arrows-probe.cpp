#include "tests/probe.h"
#include <QtTest/QTest>

namespace readonly_arrows_probe {
static void check(bool ok, const char *what) {
  if (!ok) qFatal("Read-only arrows: %s", what);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir home;
  dataDirectory() = home.path();
  initializePreferences(preferences());
  for (bool windowed : {false, true}) {
    qputenv("GUIDANCE_WINDOWED_EDIT", windowed ? "1" : "0");
    const auto gap = QStringLiteral("row\n\n").repeated(windowed ? 320 : 40);
    const auto body = gap + "Target text\n\n" + gap;
    Editor editor;
    editor.resize(980, 500);
    editor.show();
    editor.load(body, {});
    auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
    auto *source = dynamic_cast<MarkdownSourceEdit *>(editor.findChild<QMarkdownTextEdit *>());
    app.processEvents();
    check(page && source && page->viewpoint().windowed() == windowed, "view mode");
    auto exercise = [&](auto *view, bool raw) {
      editor.showSource(raw);
      editor.setReadOnly(true);
      view->setFocus();
      app.processEvents();
      auto selection = view->document()->find("Target");
      check(view->isReadOnly() && !selection.isNull(), "read-only target");
      selection.setPosition(selection.selectionEnd());
      selection.setPosition(selection.position() - 3, QTextCursor::KeepAnchor);
      editor.setEditingCursor(selection);
      view->alignToViewportCenter(selection);
      app.processEvents();
      auto *bar = view->verticalScrollBar();
      check(bar->value() > bar->minimum() && bar->value() < bar->maximum(), "middle of document");
      auto unchanged = [&] {
        const auto now = view->textCursor();
        check(now.position() == selection.position() && now.anchor() == selection.anchor(),
              "plain arrow moved the caret or the selection");
      };
      auto step = [&](Qt::Key key, bool repeat = false) {
        const int top = bar->value();
        if (repeat) {
          QKeyEvent event(QEvent::KeyPress, key, Qt::NoModifier, {}, true);
          QApplication::sendEvent(view, &event);
        } else {
          QTest::keyClick(view, key);
        }
        unchanged();
        app.processEvents();
        unchanged();
        check(key == Qt::Key_Up ? bar->value() < top : bar->value() > top, "wrong scroll direction");
      };
      for (auto key : {Qt::Key_Down, Qt::Key_Up}) {
        step(key);
        step(key);
        step(key, true);
        step(key, true);
      }
      for (auto key : {Qt::Key_Up, Qt::Key_Down}) {
        auto edge = [&] { return key == Qt::Key_Up ? bar->minimum() : bar->maximum(); };
        view->viewpoint().scrollTo(edge());
        app.processEvents();
        QTest::keyClick(view, key);
        app.processEvents();
        unchanged();
        check(bar->value() == edge(), "arrow scrolled away from document boundary");
      }
      selection.clearSelection();
      editor.setEditingCursor(selection);
      view->alignToViewportCenter(selection);
      app.processEvents();
      step(Qt::Key_Down);
      for (auto key : {Qt::Key_Up, Qt::Key_Down}) {
        editor.setEditingCursor(selection);
        QTest::keyClick(view, key, Qt::ShiftModifier);
        const auto c = view->textCursor();
        check(c.anchor() == selection.position() && (key == Qt::Key_Up ? c.position() < c.anchor()
                                                                      : c.position() > c.anchor()),
              "Shift+arrow no longer selects text");
      }
      editor.setReadOnly(false);
      editor.setEditingCursor(selection);
      QTest::keyClick(view, Qt::Key_Down);
      const int lower = view->textCursor().position();
      check(lower > selection.position(), "editable Down did not move the caret");
      QTest::keyClick(view, Qt::Key_Up);
      check(view->textCursor().position() < lower, "editable Up did not move the caret");
      check(!editor.hasPendingEdits() && editor.currentMarkdown() == body, "arrows edited the document");
    };
    exercise(page, false);
    exercise(source, true);
  }
  return 0;
}
} // namespace readonly_arrows_probe
