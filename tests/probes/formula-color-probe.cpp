#include "tests/formulaactivation.h"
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
  for (const auto &body : {"申请$R_i$后", "$F(R_i) \\ge F(R_j)$的资源", "$R_i$", "$F(R_i) \\ge F(R_j)$"}) {
    const auto styled = QStringLiteral("<span style=\"text-decoration:underline\">") + body + "</span>";
    editor->load(styled, {});
    page->clearFocus();
    app.processEvents();
    const auto object = page->document()->find(QString(QChar::ObjectReplacementCharacter));
    check(object.hasSelection() && object.charFormat().fontUnderline(), "underlined math");
    const auto b = object.block();
    const auto line = b.layout()->lineAt(0);
    const auto image = page->viewpoint().displayFormat(object).toImageFormat();
    Rendering::Viewpoint testView(*page);
    const auto view = testView.prepare();
    const auto origin = view.row(b.blockNumber())->bounds.topLeft();
    check(view.decorations.size() == 1, "one continuous stroke across text and formula");
    const auto &stroke = view.decorations.first();
    const auto left = origin.x()+line.cursorToX(line.textStart());
    const auto right = origin.x()+line.cursorToX(line.textStart()+line.textLength());
    check(qAbs(stroke.line.x1()-left) < .1 && qAbs(stroke.line.x2()-right) < .1,
          "stroke covers the full text and formula advance");
    const bool alone = line.textLength() == 1;
    const auto h = image.doubleProperty(FormulaMeta::HeightAt10);
    const auto ascent = alone ? image.height() * (image.doubleProperty(FormulaMeta::InlinePadTop) +
        h * (1-image.doubleProperty(FormulaMeta::DescentFraction))) / FormulaMeta::totalHeightAt10(image, h)
        : line.ascent();
    const auto em = QFontInfo(page->viewpoint().displayFont()).pixelSize();
    const auto weight = TextDecoration::thickness(em, page->viewport()->devicePixelRatioF());
    check(qAbs(stroke.weight-weight) < .01 &&
          qAbs(stroke.line.y1()-(origin.y()+line.y()+ascent+qMax(weight, em/12.))) < .1,
          "formula underline follows the body baseline even without neighboring text");
    check(editor->currentMarkdown() == styled && !page->history.canUndo(), "drawing preserves math source");
  }

  auto *underline = action("下划线");
  const QString units = "a `foo中文` $x$ b `z` $x$";
  editor->load(units, {});
  auto find = [&](const QString &word) { return page->document()->find(word); };
  auto decorated = [](const QTextCharFormat &f) {
    return f.fontUnderline() && f.background().style() != Qt::NoBrush &&
           f.background().color() == QColor("#ffee00");
  };
  auto checkUnits = [&] {
    for (const auto *word : {"foo", "中文"}) {
      const auto f = find(word).charFormat();
      check(f.fontFixedPitch() && decorated(f), "whole code including CJK");
    }
    check(decorated(select(0)), "formula decorations");
    for (auto f : {find("a").charFormat(), find("b").charFormat(), find("z").charFormat(), select(1)})
      check(!f.fontUnderline() && f.background().style() == Qt::NoBrush, "independent neighbors");
  };
  auto choose = [&](QTextCursor cursor) {
    page->setTextCursor(cursor);
    app.processEvents();
  };
  choose(find("f"));
  highlight->trigger();
  underline->trigger();
  app.processEvents();
  check(underline->isChecked() && highlight->isChecked(), "code toolbar");
  select(0);
  underline->trigger();
  highlight->trigger();
  app.processEvents();
  check(underline->isChecked() && highlight->isChecked(), "formula toolbar");
  checkUnits();
  const auto styledUnits = editor->currentMarkdown();
  check(styledUnits == Markdown::write(page->document()) && Markdown::write(page->document(), true) == units,
        "decorations preserve the literal code and TeX");
  const auto cachedUnits = RichDocument::write(page->document());
  editor->load(styledUnits, {});
  checkUnits();
  editor->load(units, cachedUnits);
  checkUnits();
  select(0);
  const auto frame = page->formulaFrame(page->textCursor().selectionStart(),
                                        page->textCursor().charFormat().toImageFormat());
  auto atMath = page->textCursor();
  atMath.setPosition(atMath.selectionStart());
  const auto mathLine = page->viewpoint().lineBox(atMath, 1);
  auto pixels = [&] {
    page->moveCursor(QTextCursor::Start);
    app.processEvents();
    return page->viewport()->grab().toImage();
  };
  const auto decoratedPage = pixels();
  const auto scale = decoratedPage.devicePixelRatioF();
  auto yellowPixels = [&](QRectF rect) {
    const auto area = QRectF(rect.topLeft() * scale, rect.size() * scale).toAlignedRect();
    int count = 0;
    for (int y = area.top(); y <= area.bottom(); ++y)
      for (int x = area.left(); x <= area.right(); ++x)
        count += decoratedPage.pixelColor(x, y) == QColor("#ffee00");
    return count;
  };
  auto codeStart = find("foo");
  codeStart.setPosition(codeStart.selectionStart());
  const auto codeBox = page->cursorRect(codeStart).united(page->cursorRect(find("中文")));
  check(yellowPixels(codeBox) > codeBox.width() && yellowPixels(frame) > frame.width(),
        "highlight takes precedence over code shading and remains visible behind math");
  choose(find("文"));
  underline->trigger();
  check(!find("foo").charFormat().fontUnderline() &&
        find("foo").charFormat().background().color() == QColor("#ffee00"), "toggle code underline alone");
  highlight->trigger();
  check(find("foo").charFormat().background().style() == Qt::NoBrush, "toggle code highlight");
  select(0);
  underline->trigger();
  check(!select(0).fontUnderline() && select(0).background().color() == QColor("#ffee00"),
        "toggle formula underline alone");
  const auto plainPage = pixels();
  const auto strip = QRectF(mathLine.bounds.left() * scale, (mathLine.bounds.top()+mathLine.ascent)*scale,
                            mathLine.bounds.width() * scale, 3 * scale).toAlignedRect();
  check(decoratedPage.copy(strip) != plainPage.copy(strip), "visible stroke at text height");
  auto inside = find("foo");
  inside.setPosition(inside.selectionStart() + 1);
  choose(inside);
  underline->trigger();
  check(find("文").charFormat().fontUnderline() && !page->textCursor().hasSelection(),
        "caret in code applies to the unit without expanding the selection");
  page->undoWithCursor();
  check(!find("文").charFormat().fontUnderline(), "undo code decoration");
  editor->load(units, {});
  auto mixed = find("b");
  mixed.setPosition(mixed.selectionEnd());
  mixed.setPosition(find("foo").selectionStart()+1, QTextCursor::KeepAnchor);
  choose(mixed);
  highlight->trigger();
  underline->trigger();
  check(decorated(find("foo").charFormat()) && decorated(find("b").charFormat()) &&
        decorated(select(0)) && !decorated(select(1)), "backwards mixed selection");
  auto roundTrip = editor->currentMarkdown();
  editor->load(roundTrip, {});
  check(decorated(find("foo").charFormat()) && decorated(find("b").charFormat()) &&
        decorated(select(0)) && !decorated(select(1)), "mixed selection round trip");
  for (const QString sample : {"``a`b  xx``", "| col |\n| --- |\n| `xx中文` |"}) {
    editor->load(sample, {});
    const auto text = page->toPlainText();
    choose(find("xx"));
    underline->trigger();
    highlight->trigger();
    const auto savedCode = editor->currentMarkdown();
    editor->load(savedCode, {});
    check(page->toPlainText() == text && find("xx").charFormat().fontFixedPitch() &&
          decorated(find("xx").charFormat()), "literal code and table cell round trip");
  }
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
  underline->trigger();
  auto cursor = page->textCursor();
  cursor.setPosition(cursor.selectionStart());
  page->setTextCursor(cursor);
  passAndOpenFormula(page, Qt::Key_Right);
  auto *input = page->findChild<QPlainTextEdit *>("formulaSource");
  check(input && input->isVisible(), "edit formula");
  input->setPlainText("x+1");
  QTest::keyClick(input, Qt::Key_Return, Qt::ControlModifier);
  check(select(0).stringProperty(FormulaMeta::Source) == "x+1" &&
        select(0).foreground().color() == red && decorated(select(0)), "edit preserves ink and decorations");
  color->trigger();
  check(select(0).foreground().style() == Qt::NoBrush, "toggle off");
  clear->trigger();
  check(select(0).background().style() == Qt::NoBrush && !select(0).fontUnderline(), "clear without losing formula");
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
