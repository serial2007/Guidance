#include "tests/probe.h"
#include <QtTest/QTest>

namespace code_toolbar_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "code toolbar: %s\n", what);
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  initializePreferences(preferences());
  preferences().setValue("bar/formatRows", 1);
  preferences().setValue("pasteMode", "markdown");
  preferences().setValue("pureMarkdown", false);
  preferences().setValue("codeBlockShading", true);
  NotebookWindow window(data.path());
  check(window.start(), "start");
  window.resize(1230, 830);
  window.show();
  const auto settle = [&] { app.processEvents(); app.processEvents(); };
  settle();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *bar = dynamic_cast<FlowToolBar *>(window.findChild<QToolBar *>("formatToolbar"));
  auto *group = window.findChild<QToolBar *>("codeToolGroup");
  auto *zoom = window.findChild<QLineEdit *>("zoomPercent");
  check(editor && page && bar && group && zoom && bar->maximumRows() == 1, "single format row");
  QTest::mouseDClick(zoom, Qt::LeftButton);
  QTest::keyClicks(zoom, "168");
  QTest::keyClick(zoom, Qt::Key_Return);
  settle();
  check(zoom->text() == "168%", "editor zoom");
  const auto code = QStringLiteral("module sampler (\n    input clk,\n    input d,\n"
                                   "    input rst,\n    output q\n);\nendmodule");
  const auto md = RawCode::fenced(code, "verilog") + "\nAfter.";
  editor->load({}, {});
  auto *mime = new QMimeData;
  mime->setText(code);
  mime->setData("text/markdown", md.toUtf8());
  app.clipboard()->setMimeData(mime);
  page->setFocus();
  QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
  settle();
  auto target = [&](const QString &text) {
    auto c = page->document()->find(text);
    check(!c.isNull(), "text target");
    c.setPosition(c.selectionStart()+1);
    return c;
  };
  const auto line = target("output");
  const auto outside = target("After.");
  check(line.blockNumber() == 4 && Markdown::code(line.block()) &&
        line.blockFormat().background().color() == QColor("#edf1f6"), "fifth shaded code line");
  auto *language = group->actions().first();
  auto *button = group->widgetForAction(language);
  for (int width : {1230, 680, 1850, 1030}) {
    window.resize(width, 830);
    editor->setEditingCursor(outside);
    settle();
    check(!group->isVisible(), "code tools hidden in prose");
    const int height = bar->height();
    auto *viewport = page->viewport();
    const auto origin = viewport->mapTo(&window, QPoint());
    const auto point = page->cursorRect(line).center();
    check(viewport->rect().contains(point), "visible code target");
    QTest::mousePress(viewport, Qt::LeftButton, {}, point);
    QTest::mouseRelease(viewport, Qt::LeftButton, {}, point);
    settle();
    check(page->textCursor().block() == line.block() && button && button->isVisible() &&
          language->isEnabled() && language->text() == "语言：verilog" &&
          bar->rect().contains(group->geometry()) && group->rect().contains(button->geometry()),
          "code language must be reachable on the active row");
    check(bar->maximumRows() == 1 && bar->height() == height && viewport->mapTo(&window, QPoint()) == origin,
          "showing code tools changed row count or moved the editor");
  }
  bool opened = false;
  QTimer::singleShot(0, &window, [&] {
    auto *dialog = qobject_cast<QInputDialog *>(QApplication::activeModalWidget());
    check(dialog && dialog->textValue() == "verilog", "current code language");
    opened = true;
    dialog->reject();
  });
  QTest::mouseClick(button, Qt::LeftButton);
  check(opened, "language button opens the picker");

  // Even the first group may not fit. Its original actions must remain
  // usable in overflow, without changing the user's maximum row count.
  editor->load(RawCode::fenced(code, QString(200, u'W')), {});
  editor->setEditingCursor(target("output"));
  settle();
  QToolButton *more = nullptr;
  for (auto *b : bar->findChildren<QToolButton *>(Qt::FindDirectChildrenOnly))
    if (b->isVisible() && b->toolTip() == "更多命令") more = b;
  check(more && !group->isVisible() && bar->maximumRows() == 1, "overwide context has an overflow menu");
  QTest::mouseClick(more, Qt::LeftButton);
  settle();
  auto *menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
  check(menu && language->isEnabled(), "missing language in overflow");
  for (auto *action : group->actions())
    check(menu->actions().contains(action), "missing code action in overflow");
  menu->close();
  editor->load(md, {});
  editor->setEditingCursor(target("output"));
  settle();
  check(button->isVisible() && language->text() == "语言：verilog" &&
        group->rect().contains(button->geometry()), "short language did not return from overflow");
  return 0;
}
} // namespace code_toolbar_probe
