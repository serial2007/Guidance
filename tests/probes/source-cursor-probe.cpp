#include "tests/probe.h"
#include <QtTest/QTest>

namespace source_cursor_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("source cursor: %s", message);
}

// A correct-looking caret alone cannot distinguish native QPlainTextEdit
// calls from commands delegated to the source Viewpoint.
struct Source final : MarkdownSourceEdit {
  int places = 0, reveals = 0, selections = 0, scrolls = 0;
  void setTextCursor(const QTextCursor &c) override {
    ++places;
    MarkdownSourceEdit::setTextCursor(c);
  }
  void ensureCursorVisible() override {
    ++reveals;
    MarkdownSourceEdit::ensureCursorVisible();
  }
  void selectAll() override {
    ++selections;
    MarkdownSourceEdit::selectAll();
  }
  void scrollByLines(int delta) override {
    ++scrolls;
    MarkdownSourceEdit::scrollByLines(delta);
  }
};

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  Source edit;
  edit.setLineWrapMode(QPlainTextEdit::NoWrap);
  edit.resize(740, 480);
  edit.show();
  edit.activateWindow();
  edit.setFocus();
  const auto text = QStringLiteral("first\n") + QStringLiteral("源码 input\n").repeated(512) + "last";
  edit.setPlainText(text);
  auto *bar = edit.verticalScrollBar();
  auto at = [&](int pos) {
    QTextCursor c(edit.document());
    c.setPosition(pos);
    edit.setTextCursor(c);
    app.processEvents();
  };
  at(3);
  check(edit.hasFocus(), "source focus before key input");
  edit.places = 0;
  QTest::keyClick(&edit, Qt::Key_Up);
  check(edit.places == 1 && edit.textCursor().position() == 0, "first-line Up");
  at(text.size()-2);
  edit.places = 0;
  QTest::keyClick(&edit, Qt::Key_Down);
  check(edit.places == 1 && edit.textCursor().position() == text.size(), "last-line Down");
  at(edit.document()->findBlockByNumber(256).position());
  edit.alignToViewportCenter(edit.textCursor());
  app.processEvents();
  const int middle = bar->value();
  check(middle > 1 && middle < bar->maximum()-1, "middle of source");
#ifndef Q_OS_MAC
  const int caret = edit.textCursor().position();
  QTest::keyClick(&edit, Qt::Key_Down, Qt::ControlModifier);
  check(edit.scrolls == 1 && bar->value() == middle+1, "Ctrl+Down");
  QTest::keyClick(&edit, Qt::Key_Up, Qt::ControlModifier);
  check(edit.scrolls == 2 && bar->value() == middle && edit.textCursor().position() == caret, "Ctrl+Up");
#endif
  for (bool readOnly : {false, true}) {
    edit.setReadOnly(readOnly);
    at(edit.document()->findBlockByNumber(256).position());
    const int top = bar->value();
    const auto center = edit.viewport()->rect().center();
    const auto hit = edit.cursorForPosition(center);
    const auto geometry = edit.cursorRect(hit);
    const auto sameView = [&] {
      return edit.cursorForPosition(center) == hit && edit.cursorRect(hit) == geometry;
    };
    edit.selections = 0;
    int moves = 0;
    const auto track = QObject::connect(bar, &QScrollBar::valueChanged, [&](int) { ++moves; });
    QTest::keyClick(&edit, Qt::Key_A, Qt::ControlModifier);
    check(sameView(), "select all moved the internal top row before paint");
    app.processEvents();
    check(sameView(), "select all changed hit testing after paint");
    check(edit.selections == 1 && edit.textCursor().selectionStart() == 0 &&
          edit.textCursor().selectionEnd() == text.size() && edit.toPlainText() == text, "native select all");
    QTextCursor first(edit.document());
    check(Rendering::Viewpoint::locate(edit, first, Rendering::Landing::Preserve) &&
          edit.textCursor().position() == 0 && sameView(), "preserving a distant cursor changed hit testing");
    QObject::disconnect(track);
    check(!moves && bar->value() == top, "select all moved the source");
  }
  edit.setReadOnly(false);
  edit.setPlainText("1. input");
  at(8);
  edit.reveals = 0;
  QTest::keyClick(&edit, Qt::Key_Return);
  check(edit.reveals && edit.toPlainText() == "1. input\n2. ", "list continuation reveal");
  return 0;
}
} // namespace source_cursor_probe
