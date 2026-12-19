#include "tests/probe.h"
#include <QtTest/QTest>

namespace color_tools_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", reason);
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  applyInterfaceStyle("Fusion");
  QTemporaryDir root;
  dataDirectory() = root.path();
  NotebookWindow window(root.path());
  check(window.start(), "start");
  window.setMinimumSize(1680, 730);
  window.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  check(page && bar, "editor and toolbar");
  page->insertPlainText("alpha beta");
  for (bool highlight : {true, false}) {
    const QString key = highlight ? "highlightColor" : "fontColor";
    auto *button = bar->findChild<QToolButton *>(key + "Button");
    check(button && button->isVisible() && button->menu() &&
          button->popupMode()==QToolButton::MenuButtonPopup, "split control");
    auto *menu = button->menu();
    const QString hex = highlight ? "#00ff00" : "#ff0000";
    auto brush = [&](const QString &word) {
      const auto f = page->document()->find(word).charFormat();
      return highlight ? f.background() : f.foreground();
    };
    page->setTextCursor(page->document()->find("alpha"));
    bool opened = false;
    QTimer::singleShot(0, menu, [&] {
      opened = menu->isVisible();
      for (auto *tile : menu->findChildren<QToolButton *>())
        if (tile->toolTip() == hex) {
          QTest::mouseClick(tile, Qt::LeftButton);
          return;
        }
      menu->close();
    });
    QTest::mouseClick(button, Qt::LeftButton, Qt::NoModifier,
                      QPoint(button->width()-4,button->height()/2));
    app.processEvents();
    check(opened && !menu->isVisible() && preferences().value(key).toString()==hex,
          "arrow opens palette and remembers chosen color");
    check(brush("alpha").color()==QColor(hex), "picker applies to selection");
    check(page->textCursor().selectedText()=="alpha", "picker keeps text selected");
    const auto selected = page->viewport()->grab().toImage();
    bool visible = false;
    for (int y = 0; y < selected.height() && !visible; ++y)
      for (int x = 0; x < selected.width(); ++x) {
        const auto pixel = selected.pixelColor(x, y);
        if (highlight ? pixel.green() > pixel.red() + 100 && pixel.green() > pixel.blue() + 100
                      : pixel.red() > pixel.green() + 100 && pixel.red() > pixel.blue() + 100) {
          visible = true;
          break;
        }
      }
    check(visible, highlight ? "selected highlight visible" : "selected font color visible");
    check(button->isChecked(),"palette sets pressed state");
    const auto shot = button->grab().toImage();
    QRect line;
    for (int y=0; y<shot.height(); ++y)
      for (int x=0; x<shot.width(); ++x)
        if (shot.pixelColor(x,y)==QColor(hex))
          line |= QRect(x,y,1,1);
    check(line.width()>=12 && line.width()>=4*line.height() &&
          line.top()>=shot.height()/2,"current color is a line beneath icon");
    page->setTextCursor(page->document()->find("beta"));
    check(!button->isChecked(),"unformatted selection releases button");
    QTest::mouseClick(button,Qt::LeftButton,Qt::NoModifier,QPoint(8,button->height()/2));
    check(brush("beta").color()==QColor(hex) && button->isChecked() &&
          !menu->isVisible(),"main click reuses color");
    page->undoWithCursor();
    check(brush("beta").style()==Qt::NoBrush && brush("alpha").color()==QColor(hex),
          "one undo per application");
    page->setTextCursor(page->document()->find("alpha"));
    menu->actions().first()->trigger();
    check(brush("alpha").style()==Qt::NoBrush && !button->isChecked(),"reset selected color");
  }
  auto action = [&](const QString &name) {
    for (auto *a : bar->actions())
      if (a->text()==name)
        return a;
    check(false,qPrintable(name));
    return static_cast<QAction *>(nullptr);
  };
  auto *clear=action("清除选中格式");
  auto *color=action("文字颜色");
  auto *highlight=action("高亮");
  const QList<QAction *> styles{action("加粗"),action("斜体"),action("下划线"),
                                action("删除线"),color,highlight};
  auto checked=[&](bool on) {
    for(auto *style:styles)
      check(style->isChecked()==on,qPrintable(style->text()));
  };
  auto plain=[](const QTextCharFormat &f) {
    return f.fontWeight()<QFont::Bold && !f.fontStrikeOut() && !f.fontItalic() &&
           !f.fontUnderline() && f.foreground().style()==Qt::NoBrush &&
           f.background().style()==Qt::NoBrush;
  };
  page->setTextCursor(page->document()->find("beta"));
  for(auto *style:styles)
    style->trigger();
  page->moveCursor(QTextCursor::End);
  checked(true);
  const auto formatted=page->document()->find("beta").charFormat();
  const auto unchanged=[&] {
    const auto f=page->document()->find("beta").charFormat();
    return f.fontWeight()==formatted.fontWeight() && f.fontStrikeOut()==formatted.fontStrikeOut() &&
           f.fontItalic()==formatted.fontItalic() && f.fontUnderline()==formatted.fontUnderline() &&
           f.foreground()==formatted.foreground() && f.background()==formatted.background();
  };
  page->selectAll();
  check(!color->isChecked() && !highlight->isChecked(),"mixed selection");
  page->moveCursor(QTextCursor::End);
  checked(true);
  const auto revision=page->document()->revision();
  auto *eraser=qobject_cast<QToolButton *>(bar->widgetForAction(clear));
  check(eraser,"eraser button");
  QTest::mouseClick(eraser,Qt::LeftButton);
  app.processEvents();
  checked(false);
  check(page->document()->revision()==revision && plain(page->currentCharFormat()),
        "clear without selection changes only input format");
  QTest::keyClicks(page,"typing");
  QInputMethodEvent ime;
  ime.setCommitString("中文");
  app.sendEvent(page,&ime);
  check(page->toPlainText()=="alpha betatyping中文","typed and committed text");
  check(unchanged(),"previous text retains all six styles");
  check(plain(page->document()->find("typing").charFormat()),"keyboard after clear");
  check(plain(page->document()->find("中文").charFormat()),"IME after clear");
  page->setTextCursor(page->document()->find("beta"));
  checked(true);
  clear->trigger();
  checked(false);
  check(plain(page->document()->find("beta").charFormat()),"clear selected text");
  page->undoWithCursor();
  check(unchanged(),"undo selected clear");
  page->moveCursor(QTextCursor::End);
  QTest::keyClick(page,Qt::Key_Return);
  for (auto *style:styles)
    style->trigger();
  checked(true);
  clear->trigger();
  checked(false);
  QTest::keyClicks(page,"fresh");
  check(plain(page->document()->find("fresh").charFormat()),"clear pending styles in empty paragraph");
  QTest::keyClick(page, Qt::Key_Return);
  auto commit = [&](const QString &text) {
    QInputMethodEvent preedit("zhong", {});
    app.sendEvent(page, &preedit);
    QInputMethodEvent input;
    input.setCommitString(text);
    app.sendEvent(page, &input);
    app.processEvents();
  };
  commit("连续中文没有空格");
  auto cursor = page->document()->find("连续中文");
  cursor.clearSelection();
  page->setTextCursor(cursor);
  auto click = [&](QAction *a, bool on) {
    const auto pos = page->textCursor().position();
    const auto revision = page->document()->revision();
    auto *button = bar->widgetForAction(a);
    QTest::mouseClick(button, Qt::LeftButton, Qt::NoModifier, QPoint(8,button->height()/2));
    app.processEvents();
    check(!page->textCursor().hasSelection() && page->textCursor().position() == pos &&
          page->document()->revision() == revision, "color toggle leaves text and caret untouched");
    check(a->isChecked() == on, "color button reflects pending input format");
  };
  click(color, true);
  click(highlight, true);
  commit("新增");
  click(highlight, false);
  QTest::keyClicks(page, "X");
  click(color, false);
  commit("原色");
  check(page->textCursor().block().text() == "连续中文新增X原色没有空格", "insert at original caret");
  const auto both = page->document()->find("新增").charFormat();
  const auto ink = page->document()->find("X").charFormat();
  check(both.foreground().color() == Formatting::textColor(false) &&
        both.background().color() == Formatting::textColor(true), "IME inherits both colors");
  check(ink.foreground() == both.foreground() && ink.background().style() == Qt::NoBrush,
        "turning off highlight preserves text color");
  for (const auto &text : {"连续中文", "原色", "没有空格"})
    check(plain(page->document()->find(text).charFormat()), "surrounding and later text stays plain");
  page->moveCursor(QTextCursor::End);
  click(highlight, true);
  click(highlight, false);
  click(color, true);
  click(color, false);
  const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  if (!dir.isEmpty()) {
    auto rect = bar->findChild<QToolButton *>("highlightColorButton")->geometry() |
                bar->findChild<QToolButton *>("fontColorButton")->geometry();
    bar->grab(rect.adjusted(-4,0,4,0)).save(QDir(dir).filePath("color-tools.png"));
  }
  for (auto *action : window.findChildren<QAction *>())
    if (action->text()=="Markdown" && action->isCheckable())
      action->setChecked(true);
  for (const auto *name : {"fontColorButton", "highlightColorButton"})
    check(!bar->findChild<QToolButton *>(name)->isEnabled(),"no color controls in pure Markdown");
  page->moveCursor(QTextCursor::End);
  action("加粗")->trigger();
  action("删除线")->trigger();
  QTest::keyClicks(page,"marked");
  check(action("加粗")->isChecked() && action("删除线")->isChecked(),"Markdown emphasis active");
  clear->trigger();
  checked(false);
  QTest::keyClicks(page,"normal");
  const auto marked=page->document()->find("marked").charFormat();
  check(marked.fontWeight()>=QFont::Bold && marked.fontStrikeOut() &&
        plain(page->document()->find("normal").charFormat()),"clear at end of Markdown emphasis");
  return 0;
}
} // namespace color_tools_probe
