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

static void fencedFormulas() {
  for (const auto &text : QStringList{"\\[x&y","\\(x &amp; y","\\(x(y)","\\[x[y]","\\[x&#41;"}) {
    for (const auto &prefix : QStringList{"","|a|b|\n|---|---|\n| "}) {
      const auto raw=prefix+text+(prefix.isEmpty() ? "" : " | right |");
      const auto damage=Markdown::SourceLines::damaged(raw);
      check(damage.size()==1 && raw.mid(damage.first().first,damage.first().end-damage.first().first)==text,
            "unmatched math borrowed an unrelated closer or entity");
    }
  }
  for (const auto &text : QStringList{"\\[x]","\\[x&#93;","\\[&#91;x&#93;]","\\(x(y))","\\(x\\)","\\[x\\]"}) {
    check(Markdown::SourceLines::damaged(text).isEmpty(), "balanced escape reported as damage");
  }
  auto expect = [](const QString &raw, const QStringList &expected) {
    QList<Formula::MarkdownSource> items;
    QString masked;
    Formula::maskMarkdown(raw, items, masked);
    QStringList payloads;
    for (const auto &item : items) payloads << item.source;
    check(payloads==expected,"formula crossed an independent source owner");
  };
  for (const bool dollars : {true,false}) {
    const QString open = dollars ? "$$" : "\\[";
    const QString close = dollars ? "$$" : "\\]";
    for (const auto &table : QStringList{"|A|B|\n|---|---|\n|$x$|$y$|", "A|B\n---|---\n$x$|$y$"}) {
      const auto raw = open+"\n"+table+"\n"+close;
      expect(raw, {"x","y"});
      const auto bad = Markdown::SourceLines::damaged(raw);
      check(!bad.isEmpty() && bad.first().first==0 && bad.first().end==open.size() &&
            (!dollars || (bad.size()==2 && bad.last().first==raw.size()-close.size())),
            "unpaired display swallowed table or did not remain literal");
    }
    expect("|A|B|\n|---|---|\n|"+open+"|x|\n|"+close+"|$y$|", {"y"});
    expect(open+"\nx\\\n|y|\n"+close, {"x\\\n|y|"});
    expect(open+"\nx\\\n\n$y$\n"+close, {"y"});
    for (const auto &code : QStringList{"> ~~~\n> $hidden$\n> ~~~", "- ~~~\n  $hidden$\n  ~~~"}) {
      expect(open+"\n"+code+"\n"+close, {});
      expect(code+"\n$y$", {"y"});
    }
  }
  expect("\\[x\\\\]y\\]", {"x\\\\]y"});
  expect("$x\\$y$", {"x\\$y"});
  expect("<style> .a{content:'$foo$'} </style>\n$x$", {"x"});
  expect("[cap](index.md\n \"title $x$\") $outside$", {"outside"});
  expect("`abc\n<span> $x$`\n$outside$", {"outside"});
  expect("$x\\\nend$\n$z$", {"z"});
  for (auto pair : {qMakePair("$","$"), qMakePair("$$","$$"),
                    qMakePair("\\(","\\)"), qMakePair("\\[","\\]")}) {
    const QString start = "|A|B|\n|---|---|\n|";
    expect(start+pair.first+"a|b"+pair.second+"|", {});
    expect(start+pair.first+"unclosed|$y$|", {"y"});
    expect(start+pair.first+"unclosed|"+pair.first+"P(A|B)"+pair.second+"|", {"P(A|B)"});
    expect(start+pair.first+"P(A|B)"+pair.second+"|$y$|", {"P(A|B)","y"});
  }
  {
    const QString header = "|A|B|C|\n|---|---|---|\n";
    const QString conflict = "|$a|b$|$P(A|B)$|";
    const auto damaged = Markdown::SourceLines::damaged(header+conflict);
    check(damaged.size()==1 && damaged.first().first==header.size() &&
          damaged.first().end==header.size()+conflict.size(),
          "ambiguous separators must preserve the entire literal row");
  }
  const auto grid = QStringLiteral("| left | middle | right |\n|:---|:---:|---:|\n"
                                   "| $$P(A|B)$$ | $x^2$ | first&#x2029;second |\n");
  for (const QChar marker : {QChar('~'), QChar('`')}) {
    const auto fence = QString(4, marker);
    check(Formula::containsFormula("    " + fence + "text\n\n$outside$"),
          "four spaces opened a top-level fence");
    for (int n = 0; n <= 3; ++n) {
      const auto indent = QString(n, ' ');
      const auto source = indent + fence + "text\n$hidden$\n" + fence.left(3) +
          "\n$short$\n    " + fence + "\n$indented$\n" + fence + "suffix\n$named$\n" +
          indent + fence + marker + " \t\n\n`$inline$` and $visible$";
      QList<Formula::MarkdownSource> items;
      QString masked;
      check(Formula::maskMarkdown(source, items, masked) && items.size() == 1 &&
            items.first().source == "visible" && items.first().start == source.lastIndexOf("$visible$") &&
            items.first().end == source.size(), "false fence close changed the formula range");
    }
    // An invalid close used to hide every formula up to the next fence.
    // A pipe inside the lost formula then consumed the neighbouring cell.
    const auto section = fence + "text\n" + fence.left(3) + "\n$hidden$\n" + fence + "\n\n" + grid;
    QTextDocument doc;
    doc.setLayoutEnabled(false);
    Formula::readMarkdown(&doc, section + "\n## middle\n\n" + section,
        [](const QString &tex, bool display, double) {
          QTextImageFormat image;
          image.setName("fixture");
          image.setProperty(FormulaMeta::Source, tex);
          image.setProperty(FormulaMeta::Display, display);
          return image;
        }, {}, Formula::ReadMode::Metadata);
    const auto tables = Markdown::tables(&doc);
    check(tables.size() == 2, "formula changed table count after fences");
    for (auto *table : tables) {
      check(table->rows() == 2 && table->columns() == 3 &&
            formulas(table) == QStringList{"1,0 display P(A|B)", "1,1 inline x^2"},
            "pipe formula escaped its cell after a long fence");
      const auto cell = table->cellAt(1, 2);
      check(cell.firstCursorPosition().block().text() == "first" &&
            cell.lastCursorPosition().block().text() == "second", "formula displaced a multi-paragraph cell");
    }
  }
}

enum class Placement { NewLine, MidParagraph, BeforeHeading };

static void exercise(bool file, Placement placement) {
  const bool saveEach = placement == Placement::NewLine;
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
  auto after = "## " + align + "Following heading\n\n" + align + "After &amp; **untouched**";
  // A distant fence has two source rows without matching body paragraphs.
  // Neither delimiter can invalidate the ownership of the heading above it.
  if (placement == Placement::BeforeHeading)
    after += "\n\n```cpp\nint x;\n```";
  const auto paragraph = before + align + "left side right side";
  const auto initial = paragraph + "\n\n" + after;
  check(MdStore::writeBytes(path, initial.toUtf8()), "fixture");
  qInfo() << "table round trip" << (file ? "file" : "notebook") << "placement" << int(placement);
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
      const auto &prefix = placement == Placement::MidParagraph ? before : paragraph;
      check(bytes.startsWith(prefix.toUtf8()) && bytes.endsWith(after.toUtf8()),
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
      const auto heading = page->document()->find("Following heading");
      check(!heading.isNull() && heading.block().blockFormat().headingLevel() == 2,
            "table insertion changed the following heading level");
      check(formulas(grid()) == objects, "reopen moved or changed a formula");
      if (pass == 1) {
        locate(grid()->cellAt(2, 2).lastCursorPosition());
        QTest::keyClick(page, Qt::Key_Q);
        check(grid()->cellAt(2, 2).lastCursorPosition().block().text() == "q", "edit after reopening");
        save("save a second edit to the reopened table");
      }
    } else {
      auto where = page->document()->find(placement == Placement::BeforeHeading ? "Following heading" : "left side");
      check(!where.isNull(), "target paragraph");
      where.clearSelection();
      if (placement == Placement::BeforeHeading) where.movePosition(QTextCursor::StartOfBlock);
      if (placement == Placement::NewLine) where.movePosition(QTextCursor::EndOfBlock);
      locate(where);
      if (placement == Placement::NewLine) QTest::keyClick(page, Qt::Key_Return);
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
  fencedFormulas();
  for (bool file : {true, false}) {
    exercise(file, Placement::NewLine);
    exercise(file, Placement::MidParagraph);
    exercise(file, Placement::BeforeHeading);
  }
  return 0;
}
} // namespace table_formula_save_probe
