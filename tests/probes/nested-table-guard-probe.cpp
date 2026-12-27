#include "tests/probe.h"
#include <QtTest/QTest>

namespace nested_table_guard_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("Nested table guard: %s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  check(temp.isValid(), "temporary directory");
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  Editor editor;
  editor.resize(1024, 720);
  editor.show();
  auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  check(page, "writing page");
  using Paste = WritingPage::Paste;
  const QString body = "Before\n\n| A | B |\n| --- | --- |\n| leftKEEPright | outside |\n\nAfter";
  const QString grid = "<table><tr><td>North</td><td>South</td></tr>"
                       "<tr><td>East</td><td>West</td></tr></table>";
  QMimeData web, nested, markdown, internal, plain;
  web.setHtml(grid);
  web.setText("North\tSouth\nEast\tWest");
  nested.setHtml("<table><tr><td>start" + grid + "end</td></tr></table>");
  nested.setText("start North South East West end");
  markdown.setText("| North | South |\n| --- | --- |\n| East | West |");
  QTextDocument copied;
  copied.setHtml(grid);
  internal.setData("application/x-guidance-rich", RichDocument::write(&copied).toUtf8());
  internal.setData("text/markdown", markdown.text().toUtf8());
  internal.setText(web.text());
  plain.setText("ordinary");

  auto select = [&](const QString &needle) {
    const auto found = page->document()->find(needle);
    check(!found.isNull(), "selection target");
    auto cursor = found;
    cursor.setPosition(found.selectionEnd());
    cursor.setPosition(found.selectionStart(), QTextCursor::KeepAnchor);
    editor.setEditingCursor(cursor);
    page->setFocus();
    app.processEvents();
  };
  auto action = [&](const QString &name) -> QAction * {
    for (auto *bar : editor.toolbars())
      for (auto *a : bar->actions())
        if (a->text() == name) return a;
    qFatal("Missing action: %s", qPrintable(name));
    Q_UNREACHABLE();
  };
  auto *table = action("表格"), *image = action("图片"), *formula = action("行内公式");
  for (bool pure : {false, true}) {
    editor.setPureMarkdownMode(pure);
    editor.load(body, {});
    app.processEvents();
    check(page->pureMarkdown == pure, "editor mode");
    const auto original = page->document()->toRawText();
    select("Before");
    check(table->isEnabled(), "table command unavailable in prose");
    const bool images = image->isEnabled(), formulas = formula->isEnabled();
    select("KEEP");
    check(!table->isEnabled(), "table insertion still offered inside a cell");
    check(image->isEnabled() == images && formula->isEnabled() == formulas,
          "table guard disabled image or formula actions");
    page->pasteMime(&plain, Paste::Plain);
    app.processEvents();
    const auto changed = page->document()->toRawText();
    check(changed.contains("leftordinaryright"), "plain paste in cell");
    check(editor.stepHistory(false) && page->document()->toRawText() == original,
          "ordinary paste undoes in one step");
    // Keep a real redo operation. A blocked paste must not delete the
    // selection, insert the clipboard's fallback text, or consume history.
    auto reject = [&](const QMimeData &data, Paste mode, const char *what) {
      const int anchor = page->textCursor().anchor(), position = page->textCursor().position();
      check(position < anchor, "reverse selection");
      page->pasteMime(&data, mode);
      app.processEvents();
      const auto after = page->textCursor();
      check(page->document()->toRawText() == original, what);
      check(after.position() == position && after.anchor() == anchor,
            "rejected paste moved selection");
      check(!page->history.canUndo() && page->history.canRedo(), "rejected paste changed history");
    };
    select("KEEP");
    reject(web, Paste::Rich, "HTML table pasted inside cell");
    reject(web, Paste::Markdown, "HTML table replaced selection with its text alternative");
    web.setData("text/markdown", "caption");
    reject(web, Paste::Rich, "Markdown caption bypassed HTML table check");
    web.removeFormat("text/markdown");
    reject(markdown, Paste::Markdown, "Markdown table pasted inside cell");
    reject(internal, Paste::Rich, "Guidance table pasted inside cell");
    QMimeData large;
    large.setData("text/markdown", markdown.text().toUtf8());
    large.setText(QString(32768, 'x'));
    reject(large, Paste::Markdown, "batch paste used the fallback after rejection");
    select("Before");
    check(table->isEnabled(), "table insertion stayed disabled after leaving cell");
    reject(nested, Paste::Rich, "clipboard already contains nested tables");
    check(editor.stepHistory(true) && page->document()->toRawText() == changed,
          "prior redo was lost");
    check(editor.stepHistory(false) && page->document()->toRawText() == original,
          "prior undo was lost");

    // The caret points at prose. Qt's drop target is independently hit-tested
    // and a successful MoveAction can make the source delete its own text.
    auto drop = [&](const QMimeData &mime) {
      auto at = page->document()->find("KEEP");
      at.clearSelection();
      const auto point = page->cursorRect(at).center();
      check(page->cursorForPosition(point).currentTable(), "drop target inside cell");
      auto *viewport = page->viewport();
      QDragEnterEvent enter(point, Qt::MoveAction, &mime, Qt::LeftButton, Qt::NoModifier);
      QApplication::sendEvent(viewport, &enter);
      if (!enter.isAccepted()) return false;
      QDropEvent event(QPointF(point), Qt::MoveAction, &mime, Qt::LeftButton, Qt::NoModifier);
      QApplication::sendEvent(viewport, &event);
      app.processEvents();
      return event.isAccepted();
    };
    select("Before");
    const int anchor = page->textCursor().anchor(), position = page->textCursor().position();
    check(!drop(markdown), "table drop accepted inside cell");
    check(page->document()->toRawText() == original && page->textCursor().anchor() == anchor &&
          page->textCursor().position() == position && !page->history.canUndo(),
          "table drop changed document or selection");
    check(drop(plain) && page->toPlainText().contains("ordinary") && page->toPlainText().contains("Before"),
          "ordinary drop in a cell");
    check(editor.stepHistory(false) && page->document()->toRawText() == original,
          "ordinary drop undoes in one step");

    select("KEEP");
    QMimeData literal;
    literal.setText(markdown.text());
    literal.setData("text/markdown", ("~~~\n" + markdown.text() + "\n~~~").toUtf8());
    page->pasteMime(&literal, Paste::Markdown);
    check(page->toPlainText().contains("| North | South |") &&
          Markdown::nestedTables(*page->document()).isEmpty(), "literal code mistaken for a table");
    check(editor.stepHistory(false) && page->document()->toRawText() == original, "undo code paste");

    editor.load("replace", {});
    select("replace");
    page->pasteMime(&web, Paste::Rich);
    app.processEvents();
    const auto tables = Markdown::tables(page->document());
    check(tables.size() == 1 && tables.first()->rows() == 2 && tables.first()->columns() == 2 &&
          tables.first()->cellAt(1, 1).firstCursorPosition().block().text() == "West",
          "regular table paste outside a table");
    check(editor.stepHistory(false) && page->toPlainText() == "replace",
          "ordinary table paste undoes in one step");
  }
  return 0;
}
} // namespace nested_table_guard_probe
