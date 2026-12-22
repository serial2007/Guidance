#include "tests/probe.h"
#include <QtTest/QTest>

namespace formula_color_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("FAIL %s", what);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  preferences().setValue("fontColor", "#c01234");
  preferences().setValue("highlightColor", "#ffee00");
  NotebookWindow window(root.path());
  check(window.start(), "startup");
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  check(editor && page && bar, "editor");
  auto action = [&](QString label) -> QAction * {
    for (auto *a : bar->actions())
      if (a->text() == label)
        return a;
    qFatal("missing action");
    return nullptr;
  };
  auto *color = action("文字颜色");
  auto *highlight = action("高亮");
  auto *clear = action("清除选中格式");
  auto select = [&](int n) {
    auto *doc = page->document();
    auto c = doc->find(QString(QChar::ObjectReplacementCharacter));
    for (int i = 0; i < n; ++i)
      c = doc->find(QString(QChar::ObjectReplacementCharacter), c.selectionEnd());
    check(!c.isNull() && FormulaMeta::isFormula(c.charFormat()), "formula still exists");
    page->setTextCursor(c);
    app.processEvents();
    return c.charFormat();
  };
  editor->setPureMarkdownMode(false);
  editor->load("text $x$ and $x$\n\n$$\ny+z\n$$", "");
  const auto original = Markdown::write(page->document(), true);
  check(Markdown::write(page->document()) == original, "inherited formulas must stay plain TeX");
  select(0);
  color->trigger();
  highlight->trigger();
  const QColor red("#c01234"), yellow("#ffee00");
  auto ink = select(0);
  check(ink.foreground().color() == red && ink.background().color() == yellow &&
        color->isChecked() && highlight->isChecked(), "inline and toolbar");
  check(select(1).foreground().style() == Qt::NoBrush, "identical formula remains independent");
  select(2);
  color->trigger();
  check(select(2).foreground().color() == red, "display formula");
  page->undoWithCursor();
  check(select(2).foreground().style() == Qt::NoBrush, "undo color");
  color->trigger();
  const auto source = Markdown::write(page->document());
  check(!source.contains("guidance-formulas") && !source.contains("font-size:") &&
        source.contains("color:#c01234") && source.contains("background-color:#ffee00"),
        "only authored color CSS should be stored");
  editor->load(source, "");
  check(select(0).foreground().color() == red && select(0).background().color() == yellow &&
        select(2).foreground().color() == red, "formatted source round trip");
  const auto rich = RichDocument::write(page->document());
  editor->load(original, rich);
  check(select(0).foreground().color() == red && select(0).background().color() == yellow &&
        select(2).foreground().color() == red, "rich round trip");
  check(Markdown::write(page->document(), true) == original, "unchanged Markdown");
  const auto image = Formula::displayImage(page->document(), select(0), QSize(150, 150));
  bool seen = false;
  for (int y = 0; y < image.height(); ++y)
    for (int x = 0; x < image.width(); ++x)
      seen |= image.pixelColor(x, y) == red;
  check(seen, "rendered glyph color");
  const auto copy = Office::exportDocument(page->document());
  check(copy->toHtml().count("data:image/png;base64,") == 2 &&
        !page->document()->toHtml().contains("data:image/png;base64,"), "independent export colors");
  auto cursor = page->textCursor();
  cursor.setPosition(cursor.selectionStart());
  page->setTextCursor(cursor);
  QTest::keyClick(page, Qt::Key_Right);
  auto *input = page->findChild<QPlainTextEdit *>("formulaSource");
  check(input && input->isVisible(), "edit formula");
  input->setPlainText("x+1");
  QTest::keyClick(input, Qt::Key_Return, Qt::ControlModifier);
  check(select(0).stringProperty(FormulaMeta::Source) == "x+1" &&
        select(0).foreground().color() == red, "edit preserves ink");
  color->trigger();
  check(select(0).foreground().style() == Qt::NoBrush, "toggle off");
  clear->trigger();
  check(select(0).background().style() == Qt::NoBrush, "clear without losing formula");
  editor->load("text <span style=\"font-size:16pt\">$x$</span> and $y$", {});
  check(select(0).doubleProperty(FormulaMeta::FontSize) == 16 &&
        !select(0).boolProperty(FontMeta::AutoSize) && select(1).boolProperty(FontMeta::AutoSize),
        "local formula size is independent of inherited size");
  const auto saved = Markdown::write(page->document());
  check(saved.count("font-size:16pt") == 1 && !saved.contains("guidance-formulas"), "no numeric footer");
  editor->load(saved, {});
  check(select(0).doubleProperty(FormulaMeta::FontSize) == 16 && select(1).boolProperty(FontMeta::AutoSize),
        "formula size CSS survives reopening");
  const auto plain = QStringLiteral("$s$");
  const auto old = plain + "\n<!--guidance-formulas:[0]-->";
  editor->load(old, {});
  check(editor->currentMarkdown() == old && Markdown::write(page->document()) == plain &&
        select(0).boolProperty(FontMeta::AutoSize), "render legacy formula without rewriting source");
  editor->showSource(true);
  check(window.findChild<QMarkdownTextEdit *>()->toPlainText() == old, "source must retain the original footer");
  editor->showSource(false);
  auto *size = window.findChild<QComboBox *>("fontSize");
  select(0);
  size->activated(size->findText("12"));
  const QString explicitSize = "<span style=\"font-size:12pt\">$s$</span>";
  check(editor->currentMarkdown() == explicitSize, "formula and text must store size the same way");
  select(0);
  size->activated(0);
  check(editor->currentMarkdown() == plain, "reset must remove the span and leave no metadata");
  // A formula is an inline run. It shares authored CSS with contiguous
  // text without escaping TeX or crossing an inherited or differently styled run.
  const QString body = "电压 A $V_{out}$ 和 $s$ 完成";
  const QString shared = "<span style=\"font-size:12pt\">" + body + "</span>";
  editor->load(body, {});
  page->selectAll();
  size->activated(size->findText("12"));
  check(editor->currentMarkdown() == shared, "one shared span for text and formulas");
  editor->load(shared, {});
  check(Markdown::write(page->document()) == shared && select(0).doubleProperty(FormulaMeta::FontSize) == 12 &&
        select(1).doubleProperty(FormulaMeta::FontSize) == 12, "shared span round trip");
  size->activated(0);
  const auto separated = Markdown::write(page->document());
  check(separated.contains("</span>$s$<span") && !separated.contains("guidance-formulas"),
        "inherited formula must not absorb explicit size");
  const QString colored = "<span style=\"font-size:16pt;color:#c01234\">a$s$b</span>";
  editor->load(colored + " [link](a.md) " + colored, {});
  const auto split = Markdown::write(page->document());
  check(split.count(colored) == 2 && split.contains("[link](a.md)"), "link separates matching styled runs");
  editor->load(split, {});
  check(select(0).foreground().color() == red && select(1).foreground().color() == red,
        "shared color applied to both formulas");
  check(Formula::inlineStyles("~~~md\n" + old + "\n~~~") == "~~~md\n" + old + "\n~~~",
        "fenced example changed");
  editor->setPureMarkdownMode(true);
  check(!color->isEnabled() && !highlight->isEnabled(), "pure Markdown");
  return 0;
}
} // namespace formula_color_probe
