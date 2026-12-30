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
  auto *table = window.findChild<QToolBar *>("tableToolGroup");
  auto *inlineCode = window.findChild<QToolBar *>("inlineToolGroup");
  auto *zoom = window.findChild<QLineEdit *>("zoomPercent");
  check(editor && page && bar && group && table && inlineCode && zoom && bar->maximumRows() == 1,
        "single format row");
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
  mime->setText(md);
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
  auto overflow = [&](QToolBar *hidden, QAction *invoke = nullptr) {
    QToolButton *more = nullptr;
    for (auto *b : bar->findChildren<QToolButton *>(Qt::FindDirectChildrenOnly))
      if (b->isVisible() && b->toolTip() == "更多命令") more = b;
    check(more && !hidden->isVisible() && bar->maximumRows() == 1, "overwide context has an overflow menu");
    QTest::mouseClick(more, Qt::LeftButton);
    settle();
    auto *menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
    check(menu && menu->isVisible(), "overflow popup");
    for (auto *action : hidden->actions())
      if (!action->isSeparator())
        check(menu->actions().count(action) == 1 && action->isVisible() && action->isEnabled() &&
              !menu->actionGeometry(action).isEmpty(), "missing or inaccessible action in overflow");
    if (invoke) QTest::mouseClick(menu, Qt::LeftButton, {}, menu->actionGeometry(invoke).center());
    else menu->close();
    settle();
  };
  overflow(group);
  editor->load(md, {});
  editor->setEditingCursor(target("output"));
  settle();
  check(button->isVisible() && language->text() == "语言：verilog" &&
        group->rect().contains(button->geometry()), "short language did not return from overflow");

  editor->load("Outside `literal`.\n\n| A | B |\n|---|---|\n| plain | `nested` |", {});
  const auto prose = target("Outside"), literal = target("literal");
  const auto cell = target("plain"), nested = target("nested");
  check(!literal.currentTable() && literal.charFormat().fontFixedPitch() &&
        cell.currentTable() && !cell.charFormat().fontFixedPitch() &&
        nested.currentTable() == cell.currentTable() && nested.charFormat().fontFixedPitch(),
        "inline and table fixtures");
  auto exposed = [&](QToolBar *active) {
    check(active->isVisible() && bar->rect().contains(active->geometry()), "context group outside toolbar");
    for (auto *action : active->actions()) {
      if (action->isSeparator()) continue;
      auto *widget = active->widgetForAction(action);
      check(widget && widget->isVisible() && widget->isEnabled() && active->rect().contains(widget->geometry()),
            "context action clipped");
    }
  };
  auto focus = [&](const QTextCursor &cursor) {
    const auto origin = page->viewport()->mapTo(&window, QPoint());
    const auto height = bar->height();
    editor->setEditingCursor(cursor);
    settle();
    check(bar->maximumRows() == 1 && bar->height() == height &&
          page->viewport()->mapTo(&window, QPoint()) == origin && !group->isVisible(),
          "context transition moved the editor or kept unrelated tools");
  };
  editor->setEditingCursor(prose);
  settle();
  focus(literal);
  exposed(inlineCode);
  check(!table->isVisible(), "table actions outside a table");
  focus(cell);
  exposed(table);
  check(!inlineCode->isVisible(), "inline actions in an ordinary cell");
  focus(nested);
  auto both = [&] {
    exposed(inlineCode);
    exposed(table);
    check(!table->geometry().intersects(inlineCode->geometry()), "overlapping context groups");
  };
  both();
  // Size the row from the live style. Each group fits on its own, but
  // the inline run inside a cell takes priority when the pair cannot fit.
  const int narrow = qMax(table->sizeHint().width(), inlineCode->sizeHint().width()) + 48;
  const int wide = narrow + qMin(table->sizeHint().width(), inlineCode->sizeHint().width()) + 96;
  const int height = bar->height();
  window.resize(narrow, 830);
  settle();
  exposed(inlineCode);
  overflow(table);
  focus(cell);
  exposed(table);
  check(!inlineCode->isVisible(), "inline tools stayed active after leaving the run");
  focus(nested);
  exposed(inlineCode);
  QAction *insert = nullptr;
  for (auto *action : table->actions())
    if (action->text() == "上方插行") insert = action;
  check(insert, "table insert command");
  const int rows = nested.currentTable()->rows();
  overflow(table, insert);
  auto *expanded = target("nested").currentTable();
  check(expanded && expanded->rows() == rows + 1, "overflow command did not insert one row");
  check(editor->stepHistory(false), "cannot undo the overflow command");
  settle();
  const auto restored = target("nested");
  check(restored.currentTable() && restored.currentTable()->rows() == rows,
        "undo did not restore the table");
  focus(restored);
  window.resize(wide, 830);
  settle();
  both();
  check(bar->height() == height && bar->maximumRows() == 1, "resize changed the single row");
  focus(target("Outside"));
  check(!inlineCode->isVisible() && !table->isVisible(), "stale contextual actions in prose");
  // Two fences can use identical delimiters and language names. The
  // command must still operate on exactly the block under the caret.
  const QString adjacent = "```cpp\nfirst\nsecond\n```\n\n```cpp\nthird\n```";
  editor->load(adjacent, {});
  editor->setEditingCursor(target("second"));
  settle();
  QAction *copy = nullptr;
  for (auto *action : group->actions())
    if (action->text() == "复制代码") copy = action;
  check(copy && copy->isEnabled(), "copy command");
  copy->trigger();
  check(app.clipboard()->text() == "first\nsecond", "copy crossed a closing fence");
  editor->setEditingCursor(target("third"));
  settle();
  copy->trigger();
  check(app.clipboard()->text() == "third" && editor->currentMarkdown() == adjacent,
        "copy crossed an opening fence or modified the source");
  // The language is a field of one owner. Its first unit must not
  // lengthen the opening run, and none of it may become payload.
  auto chooseLanguage = [&](const QString &value, std::function<void()> during = {}) {
    QTimer::singleShot(0, &window, [value,during] {
      auto *dialog = qobject_cast<QInputDialog *>(QApplication::activeModalWidget());
      check(dialog, "language picker");
      if (during) during();
      dialog->setTextValue(value);
      dialog->accept();
    });
    language->trigger();
    settle();
  };
  for (const auto &marker : QStringList{"~~~", "```", "~~~~~"}) {
    const auto input = marker+"cpp\nfirst\nsecond\n"+marker;
    for (const auto &value : QStringList{"~lang", "x y", "a&amp;b", "a`b", "lang\\*name", "文|本<\"x\">"}) {
      editor->load(input,{});
      editor->setEditingCursor(target("second"));
      settle();
      chooseLanguage(value);
      const auto after = editor->currentMarkdown();
      QTextDocument fresh;
      Markdown::read(&fresh,after);
      const auto first = fresh.begin();
      if (!Markdown::code(first) || first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)!=value)
        qWarning() << "language field" << value << after;
      check(Markdown::code(first) && Markdown::sameCodeBlock(first,first.next()) &&
            first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)==value &&
            first.text()=="first" && first.next().text()=="second", "language round trip");
      check(after==marker.first(3)+RawCode::languageToken(value)+"\nfirst\nsecond\n"+marker.first(3),
            "language edit must minimize both ends without changing the family or terminal whitespace");
      check(editor->stepHistory(false) && editor->currentMarkdown()==input,"language undo");
      check(editor->stepHistory(true) && editor->currentMarkdown()==after,"language redo");
    }
  }
  const QString raw = "before  \n\n~~~~~  cpp  flags=1 \nfirst\nsecond\n~~~~~~~ \t\n\n\nafter  ";
  editor->load(raw,{});
  editor->setEditingCursor(target("second"));
  settle();
  chooseLanguage("Text Mode");
  const QString minimal="before  \n\n~~~  cpp  flags=1 \nfirst\nsecond\n~~~ \t\n\n\nafter  ";
  const QString expected=QString(minimal).replace("cpp",RawCode::languageToken(u"Text Mode"));
  check(editor->currentMarkdown()==expected,"only the label and delimiter suffixes may change");
  chooseLanguage("纯文本");
  const auto cleared=editor->currentMarkdown();
  QTextDocument plain;
  Markdown::read(&plain,cleared);
  const auto first=plain.find("first").block();
  check(Markdown::code(first) && first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage).isEmpty()
        && cleared==QString(minimal).replace("cpp",RawCode::languageToken(u" ")),
        "clearing language must not promote or erase other attributes");
  check(editor->stepHistory(false) && editor->currentMarkdown()==expected,"undo cleared label");
  settle();
  chooseLanguage("stale",[&] { editor->load(adjacent,{}); });
  check(editor->currentMarkdown()==adjacent && !editor->hasPendingEdits(),
        "old language picker must not select a new owner");
  editor->load("```\n```",{});
  editor->setEditingCursor(QTextCursor(page->document()->begin()));
  settle();
  chooseLanguage("empty");
  check(editor->currentMarkdown()=="```empty\n```" &&
        editor->stepHistory(false) && editor->currentMarkdown()=="```\n```" &&
        editor->stepHistory(true) && editor->currentMarkdown()=="```empty\n```",
        "changing a hidden header needs no body character to carry the edit");
  return 0;
}
} // namespace code_toolbar_probe
