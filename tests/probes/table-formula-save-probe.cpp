#include "tests/probe.h"
#include <QtTest/QTest>

namespace table_formula_save_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("Table and formula save: %s", message);
}

// A formula is one object character in toRawText(). Check its source,
// display mode and owning cell independently, including after a second save.
static QStringList formulas(QTextTable *table) {
  QStringList result;
  for (int row = 0; row < table->rows(); ++row) {
    for (int col = 0; col < table->columns(); ++col) {
      const auto cell = table->cellAt(row, col);
      for (auto b = cell.firstCursorPosition().block(); b.isValid() && b.position() <= cell.lastPosition();
           b = b.next()) {
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto f = it.fragment().charFormat();
          if (FormulaMeta::isFormula(f))
            result.append(QStringLiteral("%1,%2 %3 %4").arg(row).arg(col)
                              .arg(f.boolProperty(FormulaMeta::Display) ? "display" : "inline",
                                   f.stringProperty(FormulaMeta::Source)));
        }
      }
    }
  }
  return result;
}

static void exercise(bool file, bool split, bool saveEach) {
  QTemporaryDir root;
  dataDirectory() = root.path();
  const QDir dir(root.path());
  const QString entry = "main/Root/README.md";
  const auto path = dir.filePath(entry);
  check(root.isValid() && dir.mkpath("main/Root"), "isolated notebook");
  createTestIndex(dir, QJsonArray{QJsonObject{{"title", "Root"}, {"sourcePath", "root"},
                                              {"kind", "first"}, {"file", entry}}});
  const auto align = QStringLiteral("<span data-guidance-block style=\"text-align:justify\"></span>");
  const auto before = align + "Before **untouched** &amp; repeated\n\n";
  const auto after = "## " + align + "Following heading\n\n" + align + "After &amp; **untouched**";
  const auto initial = before + align + "left side right side\n\n" + after;
  check(MdStore::writeBytes(path, initial.toUtf8()), "fixture");
  qInfo() << "table round trip" << (file ? "file" : "notebook") << "split" << split
          << "save each step" << saveEach;
  QString raw;
  QStringList objects;
  for (int pass = 0; pass < 3; ++pass) {
    NotebookWindow window(dir.path(), file ? path : QString());
    check(window.start(file ? QString() : entry), "open fixture");
    window.resize(1180, 760);
    window.show();
    QApplication::processEvents();
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    check(editor && page && !editor->inSource() && !page->isReadOnly(), "editable body");
    auto grid = [&] {
      const auto tables = Markdown::tables(page->document());
      check(tables.size() == 1 && tables.first()->rows() == 3 && tables.first()->columns() == 3,
            "a cell paragraph or formula pipe changed the table shape");
      return tables.first();
    };
    auto locate = [&](QTextCursor cursor) {
      check(!cursor.isNull(), "locate insertion");
      editor->setEditingCursor(cursor);
      page->setFocus();
      QApplication::processEvents();
    };
    auto command = [&](const QString &title) {
      for (auto *action : window.findChildren<QAction *>()) {
        if (action->text() != title) continue;
        check(action->isEnabled(), "disabled command");
        action->trigger();
        QApplication::processEvents();
        return;
      }
      qFatal("Missing command: %s", qPrintable(title));
    };
    auto save = [&](const char *step) {
      raw = page->document()->toRawText();
      objects = formulas(grid());
      editor->fileActions().save->trigger();
      QApplication::processEvents();
      QByteArray bytes;
      if (editor->hasPendingEdits()) qWarning() << step << QToolTip::text();
      check(!editor->hasPendingEdits() && MdStore::readBytes(path, bytes), step);
      check(bytes.startsWith(before.toUtf8()) && bytes.endsWith(after.toUtf8()),
            "save rewrote an untouched paragraph or heading");
      check(bytes != initial.toUtf8() && raw == page->document()->toRawText() && objects == formulas(grid()),
            "save skipped the file or changed the live document");
    };
    if (pass) {
      const auto reopened = page->document()->toRawText();
      if (raw != reopened) {
        int i = 0;
        while (i < raw.size() && i < reopened.size() && raw.at(i) == reopened.at(i)) ++i;
        qWarning() << "first differing unit" << i << raw.mid(qMax(0, i-12), 40)
                   << reopened.mid(qMax(0, i-12), 40);
      }
      check(raw == reopened, "reopen changed a table boundary or paragraph separator");
      check(formulas(grid()) == objects, "reopen moved or changed a formula");
      if (pass == 1) {
        locate(grid()->cellAt(2, 2).lastCursorPosition());
        QTest::keyClick(page, Qt::Key_Q);
        check(grid()->cellAt(2, 2).lastCursorPosition().block().text() == "q", "edit after reopening");
        save("save a second edit to the reopened table");
      }
    } else {
      auto where = page->document()->find("left side");
      check(!where.isNull(), "target paragraph");
      where.clearSelection();
      if (!split) where.movePosition(QTextCursor::EndOfBlock);
      locate(where);
      if (!split) QTest::keyClick(page, Qt::Key_Return);
      QTimer::singleShot(0, &window, [] {
        auto *dialog = qobject_cast<QDialog *>(QApplication::activeModalWidget());
        check(dialog && dialog->windowTitle() == "插入表格", "insert table dialog");
        dialog->accept();
      });
      command("表格");
      if (saveEach) save("save a new empty table");
      auto insert = [&](int row, int col, bool display, const QString &source) {
        locate(grid()->cellAt(row, col).lastCursorPosition());
        command(display ? "行外公式" : "行内公式");
        auto *input = page->findChild<QPlainTextEdit *>("formulaSource");
        check(input && input->isVisible(), "formula editor");
        input->setPlainText(source);
        QTest::keyClick(input, Qt::Key_Return, Qt::ControlModifier);
        QApplication::processEvents();
        check(!input->isVisible(), "commit formula");
      };
      insert(0, 0, true, "P(A|B)");
      if (saveEach) save("save a display formula in the first cell");
      insert(0, 1, false, "x^2");
      if (saveEach) save("save an inline formula in the neighbouring cell");
      locate(grid()->cellAt(1, 0).firstCursorPosition());
      QTest::keyClicks(page, "label");
      insert(1, 0, true, "a+b");
      const auto cell = grid()->cellAt(1, 0);
      check(cell.firstCursorPosition().block() != cell.lastCursorPosition().block() &&
            cell.firstCursorPosition().block().text() == "label", "display formula needs a separate paragraph");
      check(formulas(grid()) == QStringList{"0,0 display P(A|B)", "0,1 inline x^2", "1,0 display a+b"},
            "formula input or ownership changed before saving");
      save("save a table with multiple paragraphs and formulas");
    }
    check(window.close(), "close fixture");
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  initializePreferences(preferences());
  preferences().setValue("autoSave", false);
  for (bool file : {true, false}) {
    exercise(file, false, true);
    exercise(file, true, false);
  }
  return 0;
}
} // namespace table_formula_save_probe
