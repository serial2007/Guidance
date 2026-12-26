#include "tests/probe.h"
#include <QtTest/QTest>

namespace object_scroll_probe {
static void check(bool ok, const char *reason) {
  if (!ok) qFatal("object scroll: %s", reason);
}

struct Frames final : QObject {
  std::function<void()> inspect;
  bool eventFilter(QObject *, QEvent *event) override {
    if (event->type() == QEvent::Paint && inspect) inspect();
    return false;
  }
};

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  applyInterfaceStyle("Fusion");
  applyCursorBlink(false);
  preferences().setValue("bodyZoomFactor", 1.61);
  preferences().setValue("ruby/language", "zh");
  const auto prose = QStringLiteral("缓冲区从队列摘下后，按当前用途传送数据，完成时通知 CPU。").repeated(5) + "\n\n";
  const QString group = "## 输入输出与进程调度\n\n- [x] 复核事件\n    - [ ] 保留原始时间顺序\n    - [x] 校验记录\n\n";
  const auto body = (group + prose.repeated(5)).repeated(90) + group +
                    "以设备输入为例，驱动程序设置内存缓冲区首地址、传送字节数和方向，启动设备。" +
                    prose.repeated(18);
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  enum Kind { Reading, Inline, Display };
  for (auto kind : {Reading, Inline, Display}) {
    const auto file = root.filePath(QString::number(int(kind)) + ".md");
    check(MdStore::writeBytes(file, body.toUtf8()), "write Markdown");
    NotebookWindow window(root.path(), file);
    check(window.start(), "open Markdown");
    window.setAttribute(Qt::WA_DontShowOnScreen);
    window.resize(1290, 850);
    window.show();
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    check(page, "missing page");
    if (kind == Reading)
      for (auto *widget : window.findChildren<QWidget *>())
        if (auto *ed = dynamic_cast<Editor *>(widget)) {
          ed->setPureMarkdownMode(false);
          break;
        }
    page->setFocus();
    flush();
    auto *doc = page->document();
    auto *view = page->viewport();
    auto *bar = page->verticalScrollBar();
    check(page->viewpoint().windowed() && qRound(page->viewpoint().displayZoom()*100) == 161,
          "wrong projection or zoom");
    const auto found = doc->find("以设备输入为例");
    check(!found.isNull(), "target paragraph");
    const int at = found.selectionStart() + 2;
    auto cursor = [&](int pos, bool select = false) {
      QTextCursor c(doc);
      c.setPosition(pos);
      if (select) c.setPosition(pos+1, QTextCursor::KeepAnchor);
      return c;
    };
    page->setTextCursor(cursor(at, kind == Reading));
    // Leave room for the formula editor even on a short high-DPI screen.
    page->alignToViewportTop(cursor(at), 120);
    flush();
    if (kind != Reading)
      QTest::mouseClick(view, Qt::LeftButton, {}, page->cursorRect(cursor(at)).center()+QPoint(1,0));
    flush();
    check(page->textCursor().selectionStart() == at && bar->value() > 0, "place distant caret");

    // Ruby adds ascent above its base. A formula can increase its own line
    // height or split the paragraph. Pin the base glyph for ruby and an
    // untouched, visible line immediately above the formula otherwise.
    const int anchor = kind == Reading ? at : doc->findBlock(at).previous().position();
    const int y = page->cursorRect(cursor(anchor)).top();
    check(y > 0 && y < view->height(), "anchor must be on screen");
    auto verify = [&](const char *stage) {
      const auto row = page->cursorRect(cursor(anchor));
      if (bar->value() <= 0 || row.isEmpty() || qAbs(row.top()-y) > 1)
        qFatal("object scroll: kind %d, %s, y %d -> %d, scroll %d",
               int(kind), stage, y, row.top(), bar->value());
    };
    Frames frames;
    view->installEventFilter(&frames);
    int paints = 0;
    frames.inspect = [&] { ++paints; verify("paint"); };
    bool reset = false;
    QObject::connect(bar, &QScrollBar::valueChanged, &frames, [&](int value) { reset |= value == 0; });
    auto verifyChange = [&](bool inserted, const char *stage) {
      verify(stage);
      flush();
      verify(stage);
      check(!reset && paints, "the scroll track reset or the viewport did not repaint");
      paints = 0;
      if (kind == Reading) {
        const auto reading = cursor(at, true).charFormat().stringProperty(Ruby::Reading);
        check(reading == (inserted ? QStringLiteral("bèi") : QString()), "incorrect ruby history");
      } else if (inserted) {
        const auto formula = cursor(at + int(kind == Display), true).charFormat();
        check(FormulaMeta::isFormula(formula) && formula.stringProperty(FormulaMeta::Source) == "a+b" &&
              formula.boolProperty(FormulaMeta::Display) == (kind == Display), "incorrect formula history");
      } else {
        check(doc->findBlock(at).text().startsWith("以设备输入为例") && page->textCursor().position() == at,
              "formula undo restored unrelated text or the wrong caret");
      }
    };
    if (kind == Reading) {
      auto *action = window.findChild<QAction *>("createReading");
      check(action && action->isEnabled(), "create reading command");
      action->trigger();
    } else {
      for (auto *a : window.findChildren<QAction *>())
        if (a->text() == (kind == Inline ? "行内公式" : "行外公式")) {
          a->trigger();
          break;
        }
      auto *edit = window.findChild<QPlainTextEdit *>("formulaSource");
      check(edit && edit->isVisible(), "open formula editor");
      edit->setPlainText("a+b");
      flush();
      verify("preview");
      paints = 0;
      QTest::keyClick(edit, Qt::Key_Return, Qt::ControlModifier);
      check(!edit->isVisible(), "accept formula");
    }
    verifyChange(true, "insert");
    page->undoWithCursor();
    verifyChange(false, "undo");
    page->redoWithCursor();
    verifyChange(true, "redo");
    frames.inspect = {};
  }
  return 0;
}
} // namespace object_scroll_probe
