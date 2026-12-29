#include "tests/probe.h"
#include <QtTest/QTest>

namespace formula_toolbar_probe {
static void check(bool ok, const char *what) {
  if (!ok) qFatal("formula toolbar: %s", what);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir home;
  dataDirectory() = home.path();
  initializePreferences(preferences());
  preferences().setValue("bar/formatRows", 1);
  NotebookWindow window(home.path());
  check(window.start(), "startup");
  window.resize(1250, 820);
  window.show();
  const auto settle = [&] { app.processEvents(); app.processEvents(); };
  settle();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  auto *group = window.findChild<QToolBar *>("formulaToolGroup");
  auto *table = window.findChild<QToolBar *>("tableToolGroup");
  auto *input = window.findChild<QPlainTextEdit *>("formulaSource");
  QPointer<QWidget> options = window.findChild<QWidget *>("formulaOptions");
  check(editor && page && bar && group && table && input && options, "editor controls");
  auto *mode = options->findChild<QComboBox *>();
  auto *scale = options->findChild<QDoubleSpinBox *>();
  auto *download = options->findChild<QToolButton *>();
  check(mode && scale && download, "formula options");
  auto draft = [&] {
    check(editor->editingFormula() && input->isVisible() && input->toPlainText() == "x+y",
          "focus change closed the editor or changed the draft");
  };
  auto available = [](QWidget *widget) {
    return widget->isVisible() && widget->isEnabled() && !widget->visibleRegion().isEmpty();
  };
  auto interact = [&] {
    if (qEnvironmentVariableIsSet("GUIDANCE_FORMULA_FIELDS"))
      options->grab().save(qEnvironmentVariable("GUIDANCE_FORMULA_FIELDS"));
    check(options && available(mode) && available(scale) && available(download), "inaccessible options");
    const double before = scale->value();
    QTest::mouseClick(scale, Qt::LeftButton, {}, {scale->width()-6, scale->height()/4});
    settle();
    check(scale->value() > before, "scale control");
    draft();
    const int index = mode->currentIndex();
    QTest::mouseClick(mode, Qt::LeftButton, {}, {mode->width()-6, mode->height()/2});
    settle();
    check(mode->view()->isVisible(), "mode popup");
    QTest::keyClick(mode->view(), index ? Qt::Key_Up : Qt::Key_Down);
    QTest::keyClick(mode->view(), Qt::Key_Return);
    settle();
    check(mode->currentIndex() == 1-index, "mode change");
    draft();
  };

  const auto body = QStringLiteral("prose\n\n| A | B |\n|---|---|\n| cell | here |");
  editor->load(body, {});
  for (bool inside : {false, true}) {
    auto at = page->document()->find(inside ? "cell" : "prose");
    check(at.hasSelection() && bool(at.currentTable()) == inside, "insertion point");
    at.setPosition(at.selectionEnd());
    editor->setEditingCursor(at);
    page->setFocus();
    settle();
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == "行内公式" && action->isEnabled()) {
        action->trigger();
        break;
      }
    check(editor->editingFormula(), "open formula editor");
    input->setPlainText("x+y");
    settle();
    check(group->isVisible() && table->isVisible() == inside, "wide context");
    interact();
    const int width = group->width();
    const int height = bar->height();
    // The inner context fits here, but both groups cannot fit together.
    window.resize(width + table->sizeHint().width()/2, 820);
    settle();
    check(group->isVisible() && !table->isVisible() && bar->rect().contains(group->geometry()) &&
          bar->height() == height, "formula controls lost priority in a narrow row");
    interact();

    // Limit the dock directly because the window has its own minimum width.
    bar->setMaximumWidth(width-1);
    settle();
    auto openMenu = [&]() {
      QToolButton *more = nullptr;
      for (auto *button : bar->findChildren<QToolButton *>(Qt::FindDirectChildrenOnly))
        if (button->toolTip() == "更多命令" && button->isVisible()) more = button;
      check(more && !group->isVisible(), "formula group did not enter overflow");
      QTest::mouseClick(more, Qt::LeftButton);
      settle();
      QPointer<QMenu> menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
      check(menu && options && menu->isAncestorOf(options), "menu missing the live formula options");
      return menu;
    };
    for (int i = 0; i < 2; ++i) {
      auto menu = openMenu();
      interact();
      const auto index = mode->currentIndex();
      const auto ratio = scale->value();
      if (menu) menu->close();
      settle();
      check(options && group->isAncestorOf(options) && mode->currentIndex() == index &&
            scale->value() == ratio, "return controls and state to the toolbar");
      draft();
    }
    // A live dropdown must survive ordinary editing, but both popups
    // must relinquish the controls when the row can display them again.
    auto menu = openMenu();
    QTest::mouseClick(mode, Qt::LeftButton, {}, {mode->width()-6, mode->height()/2});
    settle();
    check(menu && menu->isVisible() && mode->view()->isVisible(), "dropdown closed its host");
    bar->setMaximumWidth(QWIDGETSIZE_MAX);
    window.resize(1250, 820);
    settle();
    check((!menu || !menu->isVisible()) && !mode->view()->isVisible() && group->isAncestorOf(options),
          "stale overflow after widening the toolbar");
    check(group->isVisible() && table->isVisible() == inside, "restore both contexts");
    interact();
    // Cancel via the editor while the menu is still open. The borrowed
    // controls cannot remain active once the draft has been dismissed.
    bar->setMaximumWidth(width-1);
    settle();
    menu = openMenu();
    QTest::keyClick(input, Qt::Key_Escape);
    settle();
    check((!menu || !menu->isVisible()) && options && group->isAncestorOf(options) && !options->isVisible(),
          "stale overflow after cancelling the formula");
    check(!editor->editingFormula() && !group->isVisible() && editor->currentMarkdown() == body,
          "cancel after using overflow");
    bar->setMaximumWidth(QWIDGETSIZE_MAX);
    settle();
  }
  return 0;
}
} // namespace formula_toolbar_probe
