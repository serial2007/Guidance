#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace grammar_columns_probe {
static void check(bool ok, const char *message) {
  if (!ok) {
    std::cerr << "FAIL " << message << '\n';
    exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  check(GrammarCheck::check("今天。。", "zh").size() == 1 &&
            GrammarCheck::check("猫がが", "ja").size() == 1 &&
            GrammarCheck::check("a hour, an user, a university", "en").size() ==
                2 &&
            GrammarCheck::check("They\n\nis", "en").isEmpty(),
        "punctuation, particles, articles and paragraph boundaries");
  {
    NotebookWindow notebook(data.path());
    check(notebook.start(), "open");
    notebook.show();
    app.processEvents();
    auto *split = qobject_cast<QSplitter *>(notebook.centralWidget());
    auto *first = notebook.findChild<QToolButton *>("firstColumnVisible");
    auto *second = notebook.findChild<QToolButton *>("secondColumnVisible");
    check(split && first && second && first->isVisible() &&
              second->isVisible() && !first->icon().isNull() && !second->icon().isNull() &&
              first->isChecked() && second->isChecked(), "pane icons");
    auto closePane = [&](const QString &label) {
      for (auto *b : notebook.findChildren<QToolButton *>())
        if (b->isVisible() && b->toolTip() == label) {
          b->click();
          return;
        }
      check(false, "missing close button");
    };
    closePane("关闭图鉴");
    check(!first->isChecked() && split->widget(0)->isHidden() && !split->widget(1)->isHidden(),
          "hide first");
    closePane("关闭词条");
    check(!second->isChecked() && split->widget(1)->isHidden() && split->widget(2)->isVisible(),
          "hide both");
    first->click();
    check(!split->widget(0)->isHidden() && split->widget(1)->isHidden(),
          "show first");
    auto *page = notebook.findChild<QTextEdit *>();
    auto *status = notebook.findChild<QToolButton *>("grammarStatus");
    QToolButton *mode = nullptr;
    for (auto *button : notebook.findChildren<QToolButton *>())
      if (button->toolTip() == "源码")
        mode = button;
    auto action = [&](const QString &name) -> QAction * {
      for (auto *a : notebook.findChildren<QAction *>())
        if (a->text() == name)
          return a;
      return nullptr;
    };
    auto *standard = notebook.findChild<QToolBar *>("standardToolbar");
    auto *newAtlas = action("新建图鉴");
    check(standard && newAtlas && !standard->actions().contains(newAtlas),
          "keep new atlas in the menu but not on the standard toolbar");
    auto *toggle = action("语法检查");
    check(mode && status && page && toggle && !toggle->isChecked(), "controls");
    page->insertPlainText("我的的书。 He are here. ですです");
    toggle->trigger();
    check(status->isVisible() && page->extraSelections().size() == 3,
          "auto check");
    for (const auto &p : QList<QPair<QString, QString>>{
             {"中文", "的的"}, {"英文", "He are"}, {"日文", "ですです"}}) {
      auto *choice = action(p.first);
      check(choice && choice->isCheckable(), "language menu");
      choice->trigger();
      auto issues = page->extraSelections();
      check(issues.size() == 1 &&
                issues.first().cursor.selectedText() == p.second &&
                issues.first().format.background().style() == Qt::NoBrush &&
                issues.first().format.underlineStyle() ==
                    QTextCharFormat::WaveUnderline,
            "language-specific underline");
      status->click();
      check(page->textCursor().selectedText() == p.second, "jump to issue");
    }
    action("英文")->trigger();
    mode->click();
    auto *source = notebook.findChild<QMarkdownTextEdit *>();
    source->setPlainText(
        "They is here.\n\n`He are` $\\text{He are}$\n\n```cpp\nHe are\n```");
    QTest::qWait(500);
    check(page->extraSelections().isEmpty() &&
              source->extraSelections().isEmpty() && !status->isVisible(),
          "no checking in source mode");
    mode->click();
    check(QTest::qWaitFor([&] { return page->extraSelections().size() == 1; },
                          2000),
          "restart in visual mode, skip code");
    check(page->extraSelections().first().cursor.selectedText() == "They is",
          "prose only");
    page->document()->find("They is").insertText("They are");
    check(QTest::qWaitFor([&] { return page->extraSelections().isEmpty(); },
                          2000),
          "typing refreshes grammar");
    toggle->trigger();
    check(!status->isVisible(), "disable grammar");
    check(notebook.close(), "close");
  }
  {
    NotebookWindow notebook(data.path());
    check(notebook.start(), "reopen");
    notebook.resize(1150, 680);
    notebook.show();
    app.processEvents();
    auto *split = qobject_cast<QSplitter *>(notebook.centralWidget());
    check(!split->widget(0)->isHidden() && split->widget(1)->isHidden(),
          "saved columns");
    check(preferences().value("grammarLanguage").toString() == "en",
          "saved language");
    for (auto *a : notebook.findChildren<QAction *>())
      if (a->text() == "恢复默认布局")
        a->trigger();
    check(split->widget(0)->isVisible() && split->widget(1)->isVisible(),
          "reset layout restores both columns");
    split->setSizes({225, 200, split->sizes().at(2)});
    notebook.close();
  }
  {
    NotebookWindow notebook(data.path());
    check(notebook.start(), "reopen custom layout");
    notebook.resize(1200, 680);
    notebook.show();
    app.processEvents();
    auto *split = qobject_cast<QSplitter *>(notebook.centralWidget());
    const auto sizes = split->sizes();
    check(sizes[0] == 225 && sizes[1] == 200, "preserve saved column widths");
    auto *first = notebook.findChild<QToolButton *>("firstColumnVisible");
    auto *second = notebook.findChild<QToolButton *>("secondColumnVisible");
    auto *outline = notebook.findChild<QToolButton *>("outlineVisible");
    auto *pane = notebook.findChild<QTreeWidget *>("headingOutline");
    auto *page = notebook.findChild<QTextEdit *>();
    check(outline && outline->isVisible() && !outline->icon().isNull() &&
          first->geometry().right() < second->geometry().left() &&
          second->geometry().right() < outline->geometry().left(), "pane buttons in column order");
    auto *inner = notebook.findChild<QSplitter *>("outlineSplit");
    auto checkEdge = [](QSplitterHandle *handle, bool expected) {
      if (!handle->isVisible()) {
        check(!expected, "missing sidebar handle");
        return;
      }
      const auto image = handle->grab().toImage();
      const auto scale = image.devicePixelRatio();
      int lines = 0;
      for (int x = 0; x < image.width(); ++x) {
        int y = 0;
        while (y < image.height() && image.pixelColor(x, y) == QColor("#b4b4b4"))
          ++y;
        if (y == image.height()) {
          check(x >= image.width() - qCeil(scale), "line touches the document");
          ++lines;
        }
      }
      check(expected ? lines >= qFloor(scale) && lines <= qCeil(scale) : lines == 0,
            "single vertical line only next to the document");
    };
    auto layout = [&](int width, bool left, bool right, bool headings) {
      notebook.resize(width, 680);
      app.processEvents();
      const bool matches = split->widget(0)->isVisible() == left && first->isChecked() == left &&
            split->widget(1)->isVisible() == right && second->isChecked() == right &&
            pane->isVisible() == headings && outline->isChecked() == headings;
      if (!matches)
        std::cerr << "requested " << width << " actual " << split->width() << " panes "
                  << split->widget(0)->isVisible() << split->widget(1)->isVisible() << pane->isVisible()
                  << " toggles " << first->isChecked() << second->isChecked() << outline->isChecked()
                  << " expected " << left << right << headings << '\n';
      check(matches, "responsive panes and buttons agree");
      checkEdge(split->handle(1), false);
      checkEdge(split->handle(2), (left || right) && !headings);
      checkEdge(inner->handle(1), headings);
    };
    notebook.activateWindow();
    page->setFocus();
    app.processEvents();
    check(QTest::qWaitFor([&] { return page->hasFocus(); }), "focus editor for window shortcuts");
    QTest::keyClick(page, Qt::Key_F12);
    layout(1200, true, true, true);
    check(first->toolTip().contains("F1") && second->toolTip().contains("F2"), "column key hints");
    QTest::keyClick(page, Qt::Key_F1);
    layout(1200, false, true, true);
    QTest::keyClick(page, Qt::Key_F2);
    layout(1200, false, false, true);
    QTest::keyClick(page, Qt::Key_F1);
    layout(1200, true, false, true);
    QTest::keyClick(page, Qt::Key_F2);
    layout(1200, true, true, true);
    auto *entries = split->widget(1)->findChild<QToolBar *>();
    auto *headings = inner->widget(0)->findChild<QToolBar *>();
    auto *atlasTree = split->widget(0)->findChild<QTreeWidget *>();
    auto *entryTree = split->widget(1)->findChild<QTreeWidget *>();
    auto gap = [split](QWidget *left, QWidget *right) {
      return right->mapTo(split, QPoint()).x() - left->mapTo(split, QPoint()).x() - left->width();
    };
    check(atlasTree && entryTree && gap(atlasTree, entryTree) == gap(entryTree, pane),
          "atlas, entries and outline have equal gaps");
    for (auto *tree : {atlasTree, entryTree, pane})
      check(tree->frameShape() == QFrame::NoFrame && tree->frameWidth() == 0,
            "sidebar trees have no frame");
    check(page->frameWidth() == 0, "the splitter alone borders the document");
    auto title = [](QToolBar *bar) { return bar->widgetForAction(bar->actions().first()); };
    check(title(entries)->font() == title(headings)->font() &&
          title(entries)->height() == title(headings)->height() &&
          title(entries)->mapToGlobal(QPoint()).y() == title(headings)->mapToGlobal(QPoint()).y(),
          "entry and outline titles share font, height and baseline");
    if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
      split->grab({0, 0, page->mapTo(split, QPoint()).x(), entries->height()})
          .save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/sidebar-headers.png");
    auto *close = [&]() -> QToolButton * {
      for (auto *b : notebook.findChildren<QToolButton *>())
        if (b->toolTip() == "关闭大纲") return b;
      return nullptr;
    }();
    check(close && close->isVisible(), "outline close");
    close->click();
    layout(1200, true, true, false);
    first->click();
    layout(1200, false, true, false);
    second->click();
    layout(1200, false, false, false);
    first->click();
    layout(1200, true, false, false);
    second->click();
    outline->click();
    layout(940, false, true, true);
    layout(760, false, false, true);
    layout(560, false, false, false);
    check(preferences().value("firstColumnVisible").toBool() &&
          preferences().value("secondColumnVisible").toBool() &&
          preferences().value("navigation").toBool(), "auto collapse keeps user choices");
    outline->click();
    check(pane->isVisible() && outline->isChecked(), "manually reveal collapsed outline");
    QTest::keyClick(page, Qt::Key_F12);
    check(!pane->isVisible() && !outline->isChecked(), "F12 hides manually opened outline");
    QTest::keyClick(page, Qt::Key_F12);
    check(pane->isVisible() && outline->isChecked(), "F12 reveals collapsed outline");
    layout(760, false, false, true);
    layout(940, false, true, true);
    layout(1200, true, true, true);
    check(split->sizes().mid(0, 2) == sizes.mid(0, 2), "restore custom column widths");
    second->click();
    layout(560, false, false, false);
    layout(1200, true, false, true);
    QTest::keyClick(page, Qt::Key_F11);
    check(QTest::qWaitFor([&] { return notebook.isFullScreen(); }), "F11 enters fullscreen");
    QTest::keyClick(page, Qt::Key_F11);
    check(QTest::qWaitFor([&] { return !notebook.isFullScreen() && !notebook.isMaximized(); }),
          "F11 restores normal window");
    notebook.showMaximized();
    app.processEvents();
    check(notebook.isMaximized(), "maximize before fullscreen");
    QTest::keyClick(page, Qt::Key_F11);
    app.processEvents();
    check(notebook.isFullScreen(), "fullscreen from maximized");
    QTest::keyClick(page, Qt::Key_F11);
    app.processEvents();
    check(!notebook.isFullScreen() && notebook.isMaximized(), "F11 restores maximized window");
    notebook.close();
  }
  QFile md(data.filePath("standalone.md"));
  check(md.open(QIODevice::WriteOnly), "create md");
  md.close();
  NotebookWindow notebook(data.path(), md.fileName());
  check(notebook.start(), "open markdown");
  notebook.show();
  app.processEvents();
  for (const auto *name : {"firstColumnVisible", "secondColumnVisible"})
    check(!notebook.findChild<QToolButton *>(name)->isVisible(),
          "hide entry controls in standalone");
  auto *outline = notebook.findChild<QToolButton *>("outlineVisible");
  auto *filePage = notebook.findChild<QTextEdit *>();
  auto *formats = notebook.findChild<QToolBar *>("formatToolbar");
  auto checkRows = [&](int expected) {
    app.processEvents();
    app.processEvents();
    QList<QRect> rows;
    for (auto *action : formats->actions()) {
      auto *w = formats->widgetForAction(action);
      if (!w || w->isHidden() || action->isSeparator())
        continue;
      const auto rect = w->geometry();
      check(formats->rect().contains(rect), "format control inside toolbar");
      bool found = false;
      for (auto &row : rows)
        if (row.top() <= rect.center().y() && row.bottom() >= rect.center().y()) {
          check(!row.intersects(rect), "no overlapping format controls");
          row |= rect;
          found = true;
          break;
        }
      if (!found)
        rows.append(rect);
    }
    if (rows.size() != expected)
      qWarning() << "format rows" << rows << formats->size() << formats->sizeHint();
    check(rows.size() == expected, "one wide or two narrow format rows");
  };
  notebook.resize(560, 600);
  checkRows(2);
  app.processEvents();
  check(outline->isVisible() && !outline->isChecked(), "standalone keeps outline control when narrow");
  check(filePage && filePage->frameWidth() > 0, "standalone retains frame without sidebars");
  notebook.resize(1000, 600);
  app.processEvents();
  check(outline->isChecked() && notebook.findChild<QTreeWidget *>("headingOutline")->isVisible(),
        "standalone restores outline");
  check(filePage->frameWidth() == 0, "standalone outline replaces the document frame");
  notebook.resize(1760, 640);
  checkRows(1);
  check(notebook.close(), "close markdown");
  return 0;
}
} // namespace grammar_columns_probe
