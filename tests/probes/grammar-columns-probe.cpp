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
  const bool available = !GrammarCheck::command().isEmpty();
  check(GrammarCheck::detect(u"今天 CPU 空闲。") == "zh" &&
        GrammarCheck::detect(u"猫がいます。") == "ja" &&
        GrammarCheck::detect(u"They are here.") == "en", "automatic language selection");
  {
    Tree tree;
    auto *beta = new Entry(nullptr, "Beta");
    tree.addTopLevelItem(beta);
    Alphabet index(&tree);
    QFont font = index.font();
    font.setPixelSize(19);
    index.setFont(font);
    QPalette palette;
    palette.setColor(QPalette::Window, Qt::white);
    palette.setColor(QPalette::WindowText, Qt::black);
    index.setPalette(palette);
    auto rows = [&](int height) {
      index.resize(index.width(), height);
      const auto image = index.grab().toImage();
      if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
        image.save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + QString("/alphabet-%1.png").arg(height));
      bool prev = false;
      int count = 0;
      for (int y = 0; y < image.height(); ++y) {
        bool ink = false;
        for (int x = 0; x < image.width(); ++x)
          ink |= qGray(image.pixel(x, y)) < 180;
        count += ink && !prev;
        prev = ink;
      }
      return count;
    };
    check(rows(900) == 27 && rows(392) == 14, "crowded alphabet shows alternate letters and #");
    const auto compact = index.grab().toImage();
    for (int y : {28, 364}) {
      const QPoint gap(index.width() / 2, y);
      QTest::mousePress(&index, Qt::LeftButton, {}, gap);
      const auto pressed = index.grab().toImage();
      const int edge = compact.height() / 14;
      for (int top : {0, compact.height() - edge}) {
        QRect cell(0, top, compact.width(), edge);
        check(compact.copy(cell) == pressed.copy(cell), "A and # remain visible while dragging over B or Z");
      }
      QTest::mouseRelease(&index, Qt::LeftButton, {}, gap);
    }
    check(tree.currentItem() == beta, "gap still selects omitted letter");
    const int mid = rows(180), low = rows(90);
    check(index.height() == 90 && mid < 14 && low < mid && low > 2,
          "index shrinks below 324 pixels and progressively drops letters");
    check(rows(36) == 2 && index.height() == 36, "smallest index retains A and #");
    check(rows(900) == 27, "growing the pane restores the whole alphabet");
  }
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
    auto *toggle = notebook.findChild<QAction *>("grammarCheck");
    check(mode && status && page && toggle && !toggle->isChecked(), "controls");
    auto *position = notebook.findChild<QLabel *>("editorStatus");
    page->setPlainText("abc\ndefgh");
    QTimer::singleShot(0, [&] {
      auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
      check(dialog && dialog->windowTitle() == "定位", "position dialog");
      dialog->findChild<QSpinBox *>("goToParagraph")->setValue(2);
      dialog->findChild<QSpinBox *>("goToColumn")->setValue(3);
      dialog->accept();
    });
    QTest::mouseDClick(position, Qt::LeftButton, {}, QPoint(15, position->height() / 2));
    check(page->textCursor().position() == 6, "jump by paragraph and column");
    bool counted = false;
    QTimer::singleShot(0, [&] {
      auto *dialog = qobject_cast<QMessageBox *>(app.activeModalWidget());
      counted = dialog && dialog->windowTitle() == "字数统计";
      if (dialog)
        dialog->accept();
    });
    const int x = position->fontMetrics().horizontalAdvance(position->text().section("字符", 0, 0));
    QTest::mouseClick(position, Qt::LeftButton, {}, QPoint(x + 5, position->height() / 2));
    check(!counted, "single click does not open statistics");
    QTest::mouseDClick(position, Qt::LeftButton, {}, QPoint(x + 5, position->height() / 2));
    app.processEvents();
    check(counted, "double click character count opens statistics");
    page->clear();
    auto off = [&] { return status->isVisible() && status->text() == "语法检查：关"; };
    check(off(), "disabled grammar remains visible");
    if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
      position->parentWidget()->grab(QRect(0, position->y(), position->parentWidget()->width(), position->height()))
          .save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/status.png");
    if (!available) {
      check(!toggle->isEnabled() && toggle->text() == "语法检查（未安装 LanguageTool）" &&
            !status->isEnabled() && !app.activeModalWidget(), "missing engine only annotated in menu");
    } else {
    page->insertPlainText("我已经消毁了所有文件。\nHe are here.\nこれわ本です。");
    status->click();
    check(status->text() == "语法检查：--", "pending status");
    check(status->isVisible() && QTest::qWaitFor([&] { return page->extraSelections().size() == 3; }, 60000),
          "auto check");
    auto *view = notebook.findChild<QToolButton *>("markdownModeButton");
    check(view && view->isVisible() && status->geometry().right() < view->x() &&
          !notebook.findChild<QToolButton *>("grammarToolbar"), "grammar beside view toggle only");
    for (const auto &word : {"消毁", "are", "これわ"}) {
      status->click();
      check(page->textCursor().selectedText() == word, "jump to issue");
    }
    auto click = [&](const QString &text) {
      for (auto *button : notebook.findChildren<QToolButton *>())
        if (button->isVisible() && button->text() == text && button->parentWidget() == status->parentWidget()) {
          button->click();
          return;
        }
      check(false, "navigation control");
    };
    click("上一处");
    check(page->textCursor().selectedText() == "are", "previous");
    click("下一处");
    check(page->textCursor().selectedText() == "これわ", "next");
    click("关闭");
    check(toggle->isChecked() && status->isVisible(), "collapse keeps checking active");
    auto ignore = [&](const QString &name) {
      QMenu choices;
      dynamic_cast<WritingPage *>(page)->grammarMenu(choices, page->textCursor().selectionStart());
      for (auto *choice : choices.actions())
        if (choice->text() == name) {
          choice->trigger();
          return;
        }
      check(false, "ignore action");
    };
    ignore("忽略此处");
    check(page->extraSelections().size() == 2, "ignore single occurrence");
    status->click();
    ignore("屏蔽此规则");
    check(page->extraSelections().size() == 1 && !preferences().value("grammar/disabledRules").toMap().isEmpty(),
          "disable persistent rule");
    QTimer::singleShot(0, [&] {
      auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
      check(dialog && dialog->findChild<QTreeWidget *>()->topLevelItemCount() == 2, "manage exclusions");
      for (auto *button : dialog->findChildren<QPushButton *>())
        if (button->text() == "全部恢复")
          button->click();
      dialog->accept();
    });
    action("管理语法屏蔽…")->trigger();
    check(page->extraSelections().size() == 3 && preferences().value("grammar/disabledRules").toMap().isEmpty(),
          "restore without rechecking");
    const auto japanese = page->document()->find("これわ本です。");
    page->setTextCursor(japanese);
    QTest::keyClick(page, Qt::Key_Delete);
    check(page->extraSelections().size() == 2 && status->text() == "语法检查：2 处" &&
          page->extraSelections().last().cursor.selectedText() == "are",
          "deleting the last line keeps both preceding diagnostics immediately");
    QTest::keyClick(page, Qt::Key_Backspace);
    check(page->extraSelections().size() == 2 && status->text() == "语法检查：2 处",
          "removing the empty paragraph preserves the preceding one");
    page->moveCursor(QTextCursor::Start);
    page->insertPlainText("今天");
    check(page->extraSelections().size() == 1 && page->extraSelections().first().cursor.selectedText() == "are",
          "untouched diagnostic follows the edit above it");
    page->moveCursor(QTextCursor::End);
    QTest::keyClick(page, Qt::Key_Return);
    page->insertPlainText("これわ本です。");
    check(page->extraSelections().size() == 1 && page->extraSelections().first().cursor.selectedText() == "are",
          "disjoint pending edits leave the middle paragraph visible");
    check(QTest::qWaitFor([&] { return page->extraSelections().size() == 3; }, 60000),
          "merge both pending paragraphs with the unchanged middle");
    for (const auto &word : {"消毁", "are", "これわ"}) {
      status->click();
      check(page->textCursor().selectedText() == word, "updated offsets in document order");
    }
    Editor *editor = nullptr;
    for (auto *w : notebook.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(w)))
        break;
    editor->setReadOnly(true);
    check(!toggle->isChecked() && off() && preferences().value("grammarCheck").toBool(),
          "read-only starts disabled without losing edit preference");
    toggle->trigger();
    check(toggle->isChecked() && status->isVisible(), "temporary read-only override");
    editor->load("They are here.", {});
    check(!toggle->isChecked(), "read-only override ends on next document");
    editor->setReadOnly(false);
    check(toggle->isChecked(), "restore editing preference");
    // Cached issues can arrive before the separate --list process finishes.
    check(QTest::qWaitFor([&] {
      return action("英语（美国） (en-US)") && action("中文（中国） (zh-CN)") && action("日语（日本） (ja-JP)");
    }, 15000), "localized grammar languages with region codes");
    action("英语（美国） (en-US)")->trigger();
    mode->click();
    auto *source = notebook.findChild<QMarkdownTextEdit *>();
    source->setPlainText(
        "They is here.\n\n`He are` $\\text{He are}$\n\n```cpp\nHe are\n```");
    QTest::qWait(500);
    check(page->extraSelections().isEmpty() &&
              source->extraSelections().isEmpty() && off() && !status->isEnabled(),
          "no checking in source mode");
    mode->click();
    check(QTest::qWaitFor([&] { return page->extraSelections().size() == 1; },
                          30000),
          "restart in visual mode, skip code");
    check(page->extraSelections().first().cursor.selectedText() == "is" &&
          page->extraSelections().first().format.hasProperty(WritingPage::GrammarWave),
          "prose only");
    const auto errorCursor = page->document()->find("They is");
    auto point = page->cursorRect(errorCursor).center() - QPoint(2, 0);
    QTimer::singleShot(0, [&] {
      auto *menu = qobject_cast<QMenu *>(app.activePopupWidget());
      check(menu && menu->actions().first()->text() == "are", "suggestion first in context menu");
      menu->actions().first()->trigger();
      menu->close();
    });
    QContextMenuEvent event(QContextMenuEvent::Mouse, point, page->viewport()->mapToGlobal(point));
    QApplication::sendEvent(page->viewport(), &event);
    check(page->toPlainText().startsWith("They are"), "apply suggestion");
    check(QTest::qWaitFor([&] { return status->text() == "语法检查：0 处" && page->extraSelections().isEmpty(); },
                          30000),
          "typing refreshes grammar");
    toggle->trigger();
    check(off(), "disable grammar");
    }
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
    check(!available || preferences().value("grammarLanguage").toString() == "en",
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
    check(first->toolTip().contains("F1") && second->toolTip().contains("F4"), "column key hints");
    QTest::keyClick(page, Qt::Key_F2);
    layout(1200, true, true, true);
    QTest::keyClick(page, Qt::Key_F1);
    layout(1200, false, true, true);
    QTest::keyClick(page, Qt::Key_F4);
    layout(1200, false, false, true);
    QTest::keyClick(page, Qt::Key_F1);
    layout(1200, true, false, true);
    QTest::keyClick(page, Qt::Key_F4);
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
    check(rows.size() == expected, "format toolbar row count");
  };
  notebook.resize(560, 600);
  checkRows(2);
  auto chooseRows = [&](QToolBar *bar, int count) {
    const QPoint point(bar->width()-2, bar->height()-2);
    QContextMenuEvent event(QContextMenuEvent::Mouse, point, bar->mapToGlobal(point));
    QApplication::sendEvent(bar, &event);
    auto *menu = qobject_cast<QMenu *>(app.activePopupWidget());
    check(menu, "toolbar context menu");
    for (auto *a : menu->actions()) {
      if (a->text() != "最多显示的排数")
        continue;
      const auto choices = a->menu()->actions();
      check(choices.size()==3 && choices.at(count-1)->text()==QString::number(count), "row choices");
      choices.at(count-1)->trigger();
      menu->close();
      app.processEvents();
      return;
    }
    check(false, "row limit menu");
  };
  chooseRows(formats,1);
  // The overflow threshold varies with the platform style and font metrics.
  // Check every pixel around the spacing control, including 559–560 on
  // Fusion and 567–572 on Windows 11.
  for (int width = 510; width <= 600; ++width) {
    notebook.resize(width, 600);
    checkRows(1);
  }
  notebook.resize(560, 600);
  checkRows(1);
  chooseRows(formats,3);
  checkRows(3);
  auto *standard = notebook.findChild<QToolBar *>("standardToolbar");
  chooseRows(standard,2);
  checkRows(3);
  check(preferences().value("bar/fileRows").toInt()==2 &&
        preferences().value("bar/formatRows").toInt()==3, "independent limits");
  chooseRows(formats,2);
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
  NotebookWindow reopened(data.path(),md.fileName());
  check(reopened.start(), "reopen toolbar settings");
  for(auto *bar:reopened.findChildren<QToolBar*>())
    if(auto *flow=dynamic_cast<FlowToolBar*>(bar))
      check(flow->maximumRows()==2,"restore both row settings");
  return 0;
}
} // namespace grammar_columns_probe
