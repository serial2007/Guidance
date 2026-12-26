#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <linenumberarea.h>
#include <iostream>

namespace source_format_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    std::cerr << "FAIL " << reason << '\n';
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  TestFonts().apply();
  preferences().setValue("fontSize", 11);
  preferences().setValue("zoom", 6);
  NotebookWindow d(temp.path());
  check(d.start(), "start");
  d.resize(1360, 800);
  d.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : d.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
  auto *src = dynamic_cast<MarkdownSourceEdit *>(d.findChild<QMarkdownTextEdit *>());
  auto action = [&](const QString &name) -> QAction * {
    for (auto *a : d.findChildren<QAction *>())
      if (a->text() == name && !a->menu())
        return a;
    std::cerr << name.toStdString() << '\n';
    std::exit(2);
  };
  auto shot = [&](QWidget *view, QString name) {
    const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
    if (!dir.isEmpty())
      view->grab().save(QDir(dir).filePath(name + ".png"));
  };
  QToolButton *mode = nullptr;
  for (auto *b : d.findChildren<QToolButton *>())
    if (b->toolTip() == "源码" && b->isCheckable())
      mode = b;
  check(ed && page && src && mode, "controls");
  const QString dates = "|操作系统原理  |2027-1-3 |\n|--------|---------|\n"
                        "|模拟集成电路设计|2027-1-6 |\n|计算机组成      |2027-1-8 |\n"
                        "|计算机网络原理 |2027-1-15|";
  const QString canonical = SourceFormat::format(dates);
  check(canonical.contains("| 操作系统原理     | 2027-1-3  |") &&
            SourceFormat::format(canonical) == canonical, "CJK display columns");
  const QString fence = "~~~md\n" + dates + "\n$$x$$\n~~~\n";
  check(SourceFormat::format(fence, true) == fence, "literal examples protected");
  const QString combined = "|单列|\n|---|\n| |\n|正文|\n\n"
                           "|a|b|\n|---|---|\n|a\\|b|`a|b`|\n|$x|y$||";
  const auto aligned = SourceFormat::format(combined);
  check(aligned.contains("|      |") && aligned.contains("a\\|b") &&
            aligned.contains("`a|b`") && aligned.contains("$x|y$") &&
            SourceFormat::format(aligned) == aligned, "empty, single, multiple, escaped and literal pipes");
  const QString math = "$$   x = \\frac{1}{2}  $$";
  const QString raw = dates + "\n\n" + math + "\n\n" + fence;
  ed->load(raw, "");
  app.processEvents();
  const auto getTable = [&] {
    const auto tables = Markdown::tables(page->document());
    check(tables.size() == 1, "one table");
    return tables.first();
  };
  auto *t = getTable();
  check(t->rows() == 4 && t->format().headerRowCount() == 0 &&
            t->cellAt(0, 0).firstCursorPosition().block().begin().fragment()
                .charFormat().fontWeight() < QFont::Bold, "ordinary first row");
  page->setTextCursor(t->cellAt(0, 1).firstCursorPosition());
  auto *bar = d.findChild<QToolBar *>("tableToolGroup");
  check(bar && bar->toolButtonStyle() == Qt::ToolButtonIconOnly,
        "compact table toolbar");
  int commands = 0;
  for (auto *a : bar->actions()) {
    if (a->isSeparator())
      continue;
    ++commands;
    check(!a->icon().isNull() && !a->toolTip().isEmpty(), "icons with labels");
  }
  check(commands == 13, "table editing and layout commands");
  app.processEvents();
  shot(bar, "table-actions");
  mode->click();
  app.processEvents();
  check(src->toPlainText() == raw, "source view preserves original spacing");
  auto *wrap = d.findChild<QToolButton *>("sourceWrap");
  auto *ending = d.findChild<QComboBox *>("sourceLineEnding");
  check(wrap && wrap->isVisible() && wrap->x() < ending->x(), "wrap before LF");
  wrap->setChecked(false);
  check(src->lineWrapMode() == QPlainTextEdit::NoWrap, "disable wrap");
  wrap->setChecked(true);
  check(src->lineWrapMode() == QPlainTextEdit::WidgetWidth, "enable wrap");
  const auto codeMode = codeWrapMode();
  src->setFocus();
  QTest::keyClick(src, Qt::Key_Z, Qt::AltModifier);
  check(!wrap->isChecked() && src->lineWrapMode() == QPlainTextEdit::NoWrap &&
        codeMode == codeWrapMode(), "Alt+Z toggles only source wrapping");
  QTest::keyClick(src, Qt::Key_Z, Qt::AltModifier);
  check(wrap->isChecked() && src->lineWrapMode() == QPlainTextEdit::WidgetWidth &&
        src->toPlainText() == raw, "Alt+Z restores source wrapping");
  auto *numbers = src->findChild<LineNumArea *>();
  check(numbers && numbers->isVisible(), "source numbers default on");
  action("源码行号")->trigger();
  check(!numbers->isVisible(), "hide numbers");
  action("源码行号")->trigger();
  app.processEvents();
  action("格式化全部")->trigger();
  app.processEvents();
  shot(src, "aligned-source");
  qreal separator = -1;
  auto b = src->document()->begin();
  for (int i = 0; i < 5; ++i, b = b.next()) {
    const qreal x = b.layout()->lineAt(0).cursorToX(b.text().indexOf('|', 1));
    if (i == 0)
      separator = x;
    std::cerr << "column x=" << x << '\n';
    check(qAbs(x - separator) < 1, "rendered source column alignment");
  }
  src->setPlainText(raw);
  src->setTextCursor(src->document()->find(math));
  action("格式化选中")->trigger();
  check(src->toPlainText() == QString(raw).replace(math, "$$\nx = \\frac{1}{2}\n$$"),
        "only selected formula formatted");
  QTest::keyClick(src, Qt::Key_Z, Qt::ControlModifier);
  check(src->toPlainText() == raw, "single undo");
  action("格式化全部")->trigger();
  check(src->toPlainText() == canonical + "\n\n$$\nx = \\frac{1}{2}\n$$\n\n" + fence,
        "format all");
  src->selectAll();
  app.clipboard()->setText(dates);
  src->paste();
  check(src->toPlainText() == dates, "source paste keeps original table spacing");
  mode->click();
  check(!wrap->isVisible(), "wrap hidden in visual mode");
  t = getTable();
  auto col = t->cellAt(0, 1).firstCursorPosition();
  col.setPosition(t->cellAt(3, 1).lastCursorPosition().position(), QTextCursor::KeepAnchor);
  page->setTextCursor(col);
  action("右对齐")->trigger();
  check(Markdown::columnAlignment(t).endsWith('R'), "whole-column rich alignment");
  auto md = Markdown::write(page->document(), true);
  std::cerr << md.toStdString() << '\n';
  check(md.contains("-:|"), "GFM right marker");
  ed->load(md, "");
  t = getTable();
  check(Markdown::columnAlignment(t).endsWith('R'), "right alignment reopens");
  page->setTextCursor(t->cellAt(1, 0).firstCursorPosition());
  action("Markdown")->setChecked(true);
  check(action("居中")->isEnabled() && action("两端对齐")->isEnabled(), "Markdown alignments");
  action("居中")->trigger();
  check(Markdown::columnAlignment(t) == "CR", "single cell applies whole Markdown column");
  action("下方插行")->trigger();
  check(Markdown::columnAlignment(t) == "CR", "new row follows columns");
  action("左对齐")->trigger();
  check(Markdown::columnAlignment(t) == "CR" && !preferences().value("paragraph/justify", true).toBool(),
        "Markdown default left preserves table");
  action("两端对齐")->trigger();
  check(Markdown::columnAlignment(t) == "CR" && preferences().value("paragraph/justify").toBool(),
        "Markdown default justify preserves table");
  action("列左对齐")->trigger();
  check(Markdown::columnAlignment(t) == "LR", "left column");
  ed->load("|正常 **强调**|B|\n|:---:|---:|\n|内容|xx|\n", "");
  t = getTable();
  check(Markdown::columnAlignment(t) == "CR" && Markdown::write(page->document(), true).contains("**强调**"),
        "manual bold and alignment survive");
  action("代码块底纹")->setChecked(true);
  ed->load("```cpp\n#include\n```\n", "");
  auto first = page->document()->begin();
  auto cursor = QTextCursor(first);
  cursor.movePosition(QTextCursor::EndOfBlock);
  page->setTextCursor(cursor);
  for (int i = 0; i < 4; ++i)
    QTest::keyClick(page, Qt::Key_Return);
  app.processEvents();
  const auto before = page->cursorRect(QTextCursor(first)).left();
  const auto content = Markdown::write(page->document(), true);
  for (auto line = first; line.isValid() && Markdown::code(line.next()); line = line.next()) {
    check(line.blockFormat().bottomMargin() == 0 && line.next().blockFormat().topMargin() == 0,
          "Enter keeps code block contiguous");
  }
  action("代码块行号")->trigger();
  app.processEvents();
  check(page->cursorRect(QTextCursor(first)).left() > before &&
            Markdown::write(page->document(), true) == content, "numbers only affect display");
  shot(page->viewport(), "code-lines");
  const auto rendered = page->viewport()->grab().toImage();
  const auto last = page->cursorRect(page->textCursor());
  for (int y = page->cursorRect(QTextCursor(first)).center().y(); y <= last.center().y(); ++y)
    check(rendered.pixelColor(rendered.width() - 40, y) == QColor("#edf1f6"), "no white gaps in code");

  const auto padding = QString(1200, ' ');
  const auto paddedText = "left" + padding + "right";
  ed->load(paddedText, {});
  for (bool pure : {false, true})
    check(Markdown::write(page->document(), pure) == paddedText,
          "long interior spaces survive export without hard breaks");
  ed->showSource(true);
  auto *vertical = src->verticalScrollBar();
  for (const auto &text : {QString(), QStringLiteral("一行\n末行"),
                           QStringLiteral("正文\n").repeated(100) + QStringLiteral("末行").repeated(120)}) {
    ed->load(text, {});
    src->moveCursor(QTextCursor::End);
    app.processEvents();
    check(vertical->isVisible(), "source scrollbar stays visible even for empty files");
    src->viewpoint().scrollTo(vertical->maximum());
    app.processEvents();
    const auto lastLine = src->cursorRect();
    check(lastLine.top() >= 0 && lastLine.top() <= src->document()->documentMargin() + 1,
          "last visual line can scroll to the top");
    check(src->toPlainText() == text, "scrolling past the end adds no blank lines");
  }
  return 0;
}
} // namespace source_format_probe
