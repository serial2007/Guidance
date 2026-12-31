#include "tests/formulaactivation.h"
#include <QtTest/QTest>

namespace table_formula_edit_probe {
static void check(bool ok, const char *why) {
  if (!ok) qFatal("Formula edit: %s", why);
}

int run(int argc, char **argv) {
  QTemporaryDir home;
  QApplication app(argc, argv);
  app.setApplicationName(QUuid::createUuid().toString(QUuid::Id128));
  dataDirectory() = home.path();
  initializePreferences(preferences());
  preferences().setValue("autoSave", false);
  {
    preferences().setValue("fitLargeTables", false);
    Editor fresh;
    fresh.resize(1100, 720);
    auto *body = dynamic_cast<WritingPage *>(fresh.findChild<QTextEdit *>());
    check(body, "body for cold table");
    body->setSideLayout(360, 16);
    const auto seed = QString::number(QRandomGenerator::global()->generate());
    const auto term = QStringLiteral("\\frac{\\mathrm{%1}}{\\mathrm{%1}}").arg(seed);
    const auto wide = term + QStringLiteral("+x").repeated(12);
    QString source = "| item | first | second |\n|---|---|---|\n| a | $" + term + "$ | $" + wide + "$ |\n";
    for (int i = 0; i < 24; ++i)
      source += QString("\n\n$%1+%2$").arg(term).arg(i);
    auto columns = [&](bool cold) {
      fresh.load(source, {});
      auto *doc = body->document();
      auto pending = [&] { return doc->property("guidancePendingFormulas").isValid(); };
      check(pending() == cold, "expected cold then cached formula import");
      if (cold) {
        fresh.show();
        app.processEvents();
      }
      auto *table = QTextCursor(doc->findBlockByNumber(1)).currentTable();
      check(table, "formula table at top");
      const auto initial = body->viewpoint().tableGeometry(table).columns;
      check(QTest::qWaitFor([&] { return !pending(); }, 20000), "cold table render timed out");
      const auto widths = body->viewpoint().tableGeometry(table).columns;
      check(widths.size() == 3 && !body->history.canUndo() && fresh.currentMarkdown() == source,
            "table measurement changed document");
      if (cold)
        check(initial.size() == 3 && widths.last() > initial.last(),
              "only confirmed formula geometry may widen the column");
      fresh.resize(1360, 720);
      app.processEvents();
      check(body->viewpoint().tableGeometry(table).columns == widths, "window width changed the same text column");
      return widths;
    };
    const auto cold = columns(true);
    check(columns(false) == cold, "cold table retained provisional formula widths");
    // During startup the table can be projected before the window reaches
    // its restored size. The formula is already cached, but does not fit
    // the initial share of its column. Keep the same text width throughout.
    fresh.resize(620, 720);
    app.processEvents();
    check(columns(false) == cold, "startup width changed the natural size of a cached object");
    preferences().setValue("fitLargeTables", true);
  }
  NotebookWindow window(home.path());
  check(window.start(), "open notebook");
  window.resize(1240, 820);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *input = dynamic_cast<FormulaSourceEdit *>(window.findChild<QPlainTextEdit *>("formulaSource"));
  check(editor && page && input, "editor surfaces");
  auto action = [&](const QString &name) {
    for (auto *a : window.findChildren<QAction *>()) {
      if (a->text() != name) continue;
      check(a->isEnabled(), "disabled action");
      a->trigger();
      return;
    }
    qFatal("Missing action %s", qPrintable(name));
  };

  for (bool large : {false, true}) for (bool display : {false, true}) {
    const auto body = large ? QString("| A | B | C |\n|---|---|---|\n") +
        QString("| aa | bb | cc |\n").repeated(999) + "\n" + QString("after\n\n").repeated(6000) : QString();
    editor->loadFile(body, {});
    if (!large) {
      QTimer::singleShot(0, &window, [] {
        auto *box = qobject_cast<QDialog *>(QApplication::activeModalWidget());
        check(box && box->windowTitle() == "插入表格", "new table dialog");
        box->accept();
      });
      action("表格");
    }
    app.processEvents();
    auto *doc = page->document();
    auto firstCell = [&] {
      auto *table = QTextCursor(doc->findBlockByNumber(1)).currentTable();
      check(table && table->rows() == (large ? 1000 : 3) && table->columns() == 3, "table shape");
      return table->cellAt(0, 0);
    };
    editor->setEditingCursor(firstCell().lastCursorPosition());
    page->setFocus();
    app.processEvents();
    const auto before = doc->toRawText();
    const auto tex = QString::number(QRandomGenerator::global()->generate()) +
        QStringLiteral("+\\frac{a_i}{b_i}").repeated(40);
    auto local = [&](const char *label, auto perform) {
      LayoutTrace::Sample sample;
      QScopedValueRollback<LayoutTrace::Sample *> guard(LayoutTrace::current, &sample);
      sample.event.start();
      perform();
      qInfo() << label << large << display << sample.event.elapsed() << "ms"
              << sample.clones << sample.fullFragments << sample.fullTexts
              << sample.leaves << sample.grids << sample.measuredTableRows;
      check(!sample.fullTexts && !sample.fullFragments && !sample.clones, label);
      if (large && page->viewpoint().windowed())
        check(sample.grids < 300 && sample.measuredTableRows < 100, "measured all rows");
    };
    local("type and select in floating editor", [&] {
      action(display ? "行外公式" : "行内公式");
      app.processEvents();
      check(input->isVisible(), "open editor");
      input->setPlainText(tex);
      input->moveCursor(QTextCursor::End);
      for (int i = 0; i < 6; ++i) {
        QTest::keyClick(input, Qt::Key_X);
        QTest::keyClick(input, Qt::Key_Left, Qt::ShiftModifier);
        check(input->textCursor().selectedText() == "x", "formula selection");
        QTest::keyClick(input, Qt::Key_Right);
        app.processEvents();
      }
    });
    check(doc->toRawText() == before, "draft changed the body");
    const auto original = tex + "xxxxxx";
    local("commit cold formula", [&] {
      QTest::keyClick(input, Qt::Key_Return, Qt::ControlModifier);
    });
    check(!input->isVisible() && Formula::pending(doc, original, display), "confirmation waited for MathJax");
    auto object = [&](const QString &source) {
      auto cursor = firstCell().lastCursorPosition();
      const int end = cursor.position();
      cursor.setPosition(end - 1);
      cursor.setPosition(end, QTextCursor::KeepAnchor);
      auto format = cursor.charFormat();
      check(FormulaMeta::isFormula(format) && format.stringProperty(FormulaMeta::Source) == source &&
            format.boolProperty(FormulaMeta::Display) == display, "wrong source, cell or mode");
      return cursor;
    };
    const auto first = object(original);
    if (!large) {
      const auto saved = editor->fileVersion();
      check(saved.text().contains(original) && !saved.text().contains(QChar::ObjectReplacementCharacter) &&
            Formula::pending(doc, original, display) &&
            !Formula::formulaSvgCache().contains(Formula::renderKey(original, display)),
            "saving a pending formula rendered it or lost TeX");
    }
    local("re-edit while first render is pending", [&] {
      auto cursor = first;
      cursor.setPosition(first.selectionStart());
      editor->setEditingCursor(cursor);
      passAndOpenFormula(page, Qt::Key_Right);
      check(input->isVisible() && input->toPlainText() == original, "edit from cell");
      input->moveCursor(QTextCursor::End);
      QTest::keyClick(input, Qt::Key_Y);
      QTest::keyClick(input, Qt::Key_Return, Qt::ControlModifier);
    });
    const auto revised = original + "y";
    object(revised);
    check(Formula::pending(doc, revised, display), "second edit blocked");
    local("undo and redo formula in cell", [&] {
      check(editor->stepHistory(false), "undo");
      object(original);
      check(editor->stepHistory(false), "undo insertion");
      check(doc->toRawText() == before, "undo insertion changed other cells");
      check(editor->stepHistory(true), "redo insertion");
      object(original);
      check(editor->stepHistory(true), "redo");
      object(revised);
    });
    const auto position = editor->editingCursor().position();
    const auto text = doc->toRawText();
    check(QTest::qWaitFor([&] { return !doc->property("guidancePendingFormulas").isValid(); }, 20000),
          "worker left a pending formula");
    check(doc->toRawText() == text && editor->editingCursor().position() == position,
          "late formula moved caret or changed text");
    const auto shown = page->viewpoint().displayFormat(object(revised));
    const auto rendered = Formula::renderAsset(revised, display);
    check(shown.doubleProperty(FormulaMeta::WidthAt10) == rendered.widthAt10 &&
          shown.doubleProperty(FormulaMeta::HeightAt10) == rendered.heightAt10, "stale projected formula");
    local("scroll formula out and back", [&] {
      auto *v = page->viewport();
      const auto at = v->rect().center();
      for (int step : {-120, 120}) {
        QWheelEvent wheel(at, v->mapToGlobal(at), {}, QPoint(0, step), Qt::NoButton,
                          Qt::NoModifier, Qt::ScrollUpdate, false);
        QApplication::sendEvent(v, &wheel);
        app.processEvents();
      }
    });
    object(revised);
  }
  return 0;
}
} // namespace table_formula_edit_probe
