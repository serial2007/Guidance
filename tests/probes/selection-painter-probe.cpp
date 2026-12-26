#include "tests/probe.h"
#include <QtTest/QTest>

namespace selection_painter_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL: %s\n", what);
    exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  NotebookWindow window(dir.path());
  check(window.start(), "open");
  window.resize(1800, 860);
  window.show();
  window.activateWindow();
  app.processEvents();
  auto *page = window.findChild<QTextEdit *>();
  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  auto *corner = window.menuBar()->cornerWidget();
  auto *mode = corner->findChild<QToolButton *>("paintMode");
  auto *raw = window.findChild<QMarkdownTextEdit *>();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  check(editor && raw, "editor and source view");
  auto navigation = [&] {
    app.processEvents();
    QCoreApplication::sendPostedEvents(nullptr, QEvent::LayoutRequest);
    QList<QRect> geometry{window.menuBar()->geometry()};
    for (auto *b : corner->findChildren<QToolButton *>())
      if (b->text() == "上一个界面" || b->text() == "下一个界面")
        geometry.append(QRect(b->mapTo(&window, QPoint()), b->size()));
    return geometry;
  };
  const auto original = navigation();
  check(original.size() == 3, "both navigation arrows");
  auto checkNavigation = [&] {
    const auto current = navigation();
    if (current != original)
      fprintf(stderr, "menu and arrows: %s -> %s (corner %dx%d, preferred %dx%d)\n",
              qPrintable(QDebug::toString(original)), qPrintable(QDebug::toString(current)),
              corner->width(), corner->height(), corner->sizeHint().width(), corner->sizeHint().height());
    check(current == original, "mode changes leave menu height and arrow positions fixed");
    check(corner->width() == corner->sizeHint().width(), "corner releases space when modes close");
  };
  auto button = [bar](const QString &name) -> QToolButton * {
    for (auto *a : bar->actions())
      if (a->text() == name)
        return qobject_cast<QToolButton *>(bar->widgetForAction(a));
    qFatal("missing action: %s", qPrintable(name));
    Q_UNREACHABLE();
  };
  auto clickMode = [&](const QString &name) {
    checkNavigation();
    for (auto *b : corner->findChildren<QToolButton *>())
      if (b->isVisible() && b->text() == name) {
        QTest::mouseClick(b, Qt::LeftButton);
        app.processEvents();
        check(!b->isVisible(), "click mode name to exit");
        checkNavigation();
        return;
      }
    qFatal("missing mode: %s", qPrintable(name));
  };
  auto lock = [&](const QString &name) {
    auto *tool = button(name);
    check(tool->isEnabled() && tool->isVisible(), qPrintable(name));
    const QPoint pos(8, tool->height()/2);
    QTest::mouseDClick(tool, Qt::LeftButton, {}, pos);
    QTest::mouseRelease(tool, Qt::LeftButton, {}, pos);
    app.processEvents();
    check(mode->isVisible() && mode->text() == name, "show locked mode");
    checkNavigation();
    check(mode->width() >= mode->sizeHint().width(), "mode label fits beside navigation");
    for (auto *b : corner->findChildren<QToolButton *>())
      if (b->text() == "上一个界面")
        check(mode->geometry().right() < b->x(), "mode left of back button");
  };
  auto drag = [&](int start, int end) {
    const auto point = [&](int i) {
      QTextCursor c(page->document());
      c.setPosition(i);
      return page->cursorRect(c).center();
    };
    auto *view = page->viewport();
    QTest::mousePress(view, Qt::LeftButton, {}, point(start));
    check(!page->textCursor().hasSelection(), "press inside previous selection starts fresh");
    QTest::mouseMove(view, point(end));
    QTest::mouseRelease(view, Qt::LeftButton, {}, point(end));
    app.processEvents();
    check(page->textCursor().anchor() == start && page->textCursor().position() == end,
          "drag selects correct range");
  };
  check(page && bar && mode && !mode->isVisible(), "no default paint mode");
  for (auto *a : window.findChildren<QAction *>())
    if (a->text() == "Markdown" && a->isCheckable())
      a->setChecked(false);
  const QString line = "alpha beta gamma delta";
  page->setPlainText(line);
  const auto before = page->currentCharFormat();
  QTest::mouseClick(button("加粗"), Qt::LeftButton);
  lock("加粗");
  QTest::keyClick(page, Qt::Key_Escape);
  check(page->currentCharFormat() == before, "double-click leaves typing format unchanged");
  lock("高亮");
  lock("清除选中格式");
  lock("高亮");
  clickMode("高亮");
  auto suspend = [&](const QString &name) {
    editor->showSource(true);
    app.processEvents();
    check(raw->isVisible() && mode->isHidden(), "no brush in source");
    editor->showSource(false);
    app.processEvents();
    check(mode->isVisible() && mode->text() == name, "restore after source");
    editor->setReadOnly(true);
    check(mode->isHidden(), "no brush in read-only view");
    editor->setReadOnly(false);
    check(mode->isVisible() && mode->text() == name, "restore after read-only view");
  };
  for (const QString name : {"高亮", "文字颜色", "清除选中格式", "加粗", "斜体", "下划线", "删除线"}) {
    page->setPlainText(line);
    page->selectAll();
    page->setCurrentCharFormat(QTextCharFormat());
    const bool clear = name == "清除选中格式";
    if (clear) {
      page->selectAll();
      page->setFontItalic(true);
    }
    page->moveCursor(QTextCursor::Start);
    auto applied = [&](const QString &word) {
      const auto f = page->document()->find(word).charFormat();
      if (clear) return !f.fontItalic();
      if (name == "加粗") return f.fontWeight() >= QFont::Bold;
      if (name == "斜体") return f.fontItalic();
      if (name == "下划线") return f.fontUnderline();
      if (name == "删除线") return f.fontStrikeOut();
      return (name == "高亮" ? f.background() : f.foreground()).style() != Qt::NoBrush;
    };
    lock(name);
    suspend(name);
    drag(0, 5);
    check(applied("alpha") && !applied("beta"), qPrintable(name + ": first application"));
    drag(3, 10);
    check(applied("beta") && !applied("gamma") && mode->isVisible() && page->toPlainText() == line,
          "second selection overlaps previous one without moving text");
    if (clear)
      clickMode(name);
    else
      QTest::keyClick(page, Qt::Key_Escape);
    check(!mode->isVisible(), "exit locked style");
    checkNavigation();
    drag(16, 11);
    check(!applied("gamma"), "no format after cancel");
  }
  lock("加粗");
  drag(0, 5);
  QTest::mouseClick(button("加粗"), Qt::LeftButton);
  check(!mode->isVisible() && page->document()->find("alpha").charFormat().fontWeight() >= QFont::Bold,
        "cancel with same tool does not undo selection");
  for (int i = 0; i < 2; ++i)
    QTest::keyClick(page, Qt::Key_I, Qt::ControlModifier);
  check(!mode->isVisible(), "shortcut never locks");
  for (auto *a : window.findChildren<QAction *>()) {
    if (a->text() == "格式刷") {
      a->trigger();
      check(mode->isVisible(), "single brush");
      QTest::keyClick(page, Qt::Key_Escape);
      check(!mode->isVisible() && !a->isChecked(), "escape cancels single brush");
      a->trigger();
      clickMode("格式刷");
      for (auto *b : window.findChildren<QToolButton *>()) {
        if (dynamic_cast<FormatPainterButton *>(b) && b->isVisible()) {
          QTest::mouseDClick(b, Qt::LeftButton);
          QTest::mouseRelease(b, Qt::LeftButton);
          check(mode->isVisible() && a->isChecked(), "locked brush");
          suspend("格式刷");
          QTest::keyClick(page, Qt::Key_Escape);
          check(!mode->isVisible() && !a->isChecked(), "escape cancels locked brush");
          break;
        }
      }
    }
    if (a->text() == "私密视图") {
      a->trigger();
      check(a->isChecked(), "private view still available from the menu");
      checkNavigation();
      for (auto *b : corner->findChildren<QToolButton *>())
        check(b->defaultAction() != a && b->text() != a->text(), "no private view indicator");
      a->trigger();
    }
    if (QStringList{"改写模式", "源码", "只读模式"}.contains(a->text())) {
      a->trigger();
      check(!window.windowTitle().contains("只读模式"), "no title mode");
      clickMode(a->text());
    }
  }
  return 0;
}
} // namespace selection_painter_probe
