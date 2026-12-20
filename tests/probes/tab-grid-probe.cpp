#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace tab_grid_probe {
int run(int argc, char **argv) {
  qputenv("QT_FORCE_STDERR_LOGGING", "1");
  qputenv("QT_LOGGING_RULES", "qt.qml.*=false;qt.qpa.*=false");
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  initializePreferences(preferences());
  const TestFonts fonts;
  fonts.apply();
  preferences().setValue("fontQueue", QStringList{fonts.latin, fonts.primary});
  preferences().setValue("fontSize", 12);
  NotebookWindow window(data.path());
  if (!window.start())
    return 1;
  window.resize(1440, 820);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  QString sample;
  auto check = [&](bool ok, const char *why) {
    if (!ok)
      qFatal("%s: %s", qPrintable(sample), why);
  };
  check(editor && page && source, "missing editor");
  auto load = [&](const QString &md, bool raw = false) {
    sample = md;
    editor->load(md, {});
    editor->showSource(raw);
    (raw ? static_cast<QWidget *>(source) : page)->setFocus();
    app.processEvents();
  };
  auto at = [&](auto *view, const QString &target, int offset) {
    auto c = view->document()->find(target);
    check(!c.isNull(), "target missing");
    c.setPosition(c.selectionStart() + offset);
    view->setTextCursor(c);
    return c;
  };
  auto tab = [&](QWidget *view, bool back = false) {
    QTest::keyClick(view, Qt::Key_Tab, back ? Qt::ShiftModifier : Qt::NoModifier);
    app.processEvents();
  };
  auto checkColumn = [&](QTextBlock b, int at, qreal origin, qreal grid) {
    const auto line = b.layout()->lineForTextPosition(at);
    const qreal before = line.cursorToX(at) - origin;
    const qreal after = line.cursorToX(at + 1) - origin;
    const qreal expected = (qFloor(before / grid) + 1) * grid;
    if (b.text().at(at) != '\t' || qAbs(after - expected) > 0.1)
      qFatal("%s: tab %d at %g moved to %g, expected %g on %g grid",
             qPrintable(sample), at, before, after, expected, grid);
  };
  auto song = [&](qreal points) { return 2 * qRound(points * page->viewport()->logicalDpiY() / 72.0); };
  auto zoom = [&](int value) {
    auto *percent = window.findChild<QLineEdit *>("zoomPercent");
    QTest::mouseDClick(percent, Qt::LeftButton);
    QTest::keyClicks(percent, QString::number(value));
    QTest::keyClick(percent, Qt::Key_Return);
    app.processEvents();
    check(percent->text() == QString::number(value) + "%", "zoom not applied");
  };
  QStringList prefixes{"", "> ", "- ", "* ", "+ ", "1. ", "2) ", "- [ ] ", "- [x] ", "\t- "};
  for (int i = 1; i <= 6; ++i)
    prefixes << QString(i, '#') + ' ';
  for (bool pure : {false, true}) {
    editor->setPureMarkdownMode(pure);
    for (const auto &prefix : prefixes) {
      const auto md = prefix + "abcd";
      load(md);
      const auto row = at(page, "abcd", 2).block();
      const auto depth = [](QTextBlock b) { return b.textList() ? b.textList()->format().indent() : 0; };
      const auto before = depth(row);
      const auto heading = row.blockFormat().headingLevel();
      const auto quote = row.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
      const auto marker = row.blockFormat().marker();
      tab(page);
      check(row.text() == "ab\tcd" && depth(row) == before && row.blockFormat().marker() == marker,
            "middle Tab altered structure");
      const auto font = page->textCursor().charFormat().font().resolve(page->document()->defaultFont());
      checkColumn(row, 2, row.blockFormat().leftMargin() - LayoutMeta::baseLeft(row.blockFormat()),
                  song(font.pointSizeF()));
      page->undoWithCursor();
      check(page->textCursor().positionInBlock() == 2 && page->textCursor().block().text() == "abcd",
            "undo middle tab");
      page->redoWithCursor();
      check(page->textCursor().block().text() == "ab\tcd", "redo middle tab");
      at(page, "cd", 2);
      tab(page);
      const auto saved = editor->currentMarkdown();
      check(saved.contains("ab\tcd\t"), "literal tabs missing from Markdown");
      load(saved);
      check(at(page, "ab", 0).block().text() == "ab\tcd\t", "lost trailing tab on reload");
      load(md);
      at(page, "abcd", 0);
      tab(page);
      const auto indented = page->textCursor().block();
      check(before ? depth(indented) == before + 1 && indented.text() == "abcd"
                   : indented.text() == "\tabcd", "indent first body character");
      const auto nested = editor->currentMarkdown();
      tab(page, true);
      check(page->textCursor().block().text() == "abcd" && depth(page->textCursor().block()) == before,
            "outdent restores one level");
      load(nested);
      const auto restored = at(page, "abcd", 0).block();
      check(restored.blockFormat().headingLevel() == heading &&
            restored.blockFormat().intProperty(QTextFormat::BlockQuoteLevel) == quote &&
            restored.blockFormat().marker() == marker &&
            (before ? depth(restored) == before + 1 : restored.text() == "\tabcd"),
            "indented format lost on reload");
      load(md, true);
      at(source, "abcd", 0);
      tab(source);
      check(source->toPlainText() == "\t" + md, "source prefix indentation");
      tab(source, true);
      at(source, "abcd", 2);
      tab(source);
      check(source->toPlainText() == prefix + "ab\tcd", "source middle tab");
      QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
      check(source->toPlainText() == md, "source undo");
      editor->showSource(false);
    }
  }
  editor->setPureMarkdownMode(false);
  for (const auto *md : {"- **abcd**", "> ## *abcd*", "1. [abcd](url)", "- [x] `abcd`"}) {
    load(md, true);
    at(source, "abcd", 0);
    tab(source);
    check(source->toPlainText() == QString("\t") + md, "nested source prefix");
    tab(source, true);
    at(source, "abcd", 1);
    tab(source);
    check(source->toPlainText() == QString(md).replace("abcd", "a\tbcd"), "nested source text");
    editor->showSource(false);
  }
  load("```text\nabcd\nefgh\n```");
  page->selectAll();
  tab(page);
  check(page->toPlainText() == "    abcd\n    efgh", "code selection indent");
  tab(page, true);
  check(page->toPlainText() == "abcd\nefgh", "code selection outdent");
  at(page, "abcd", 0);
  tab(page);
  check(page->toPlainText() == "    abcd\nefgh", "code first column indent");
  tab(page, true);
  check(page->toPlainText() == "abcd\nefgh", "code first column outdent");
  for (const auto *md : {"**abcd**", "*abcd*", "~~abcd~~", "[abcd](https://example.org)",
                         "`abcd`", "```cpp\nabcd\n```", "正文 $x$ abcd", "正文 ![图](none.png) abcd"}) {
    load(md);
    auto c = at(page, "abcd", 2);
    const auto style = c.charFormat();
    tab(page);
    check(c.block().text().contains("ab\tcd") &&
          page->textCursor().charFormat().fontFixedPitch() == style.fontFixedPitch() &&
          page->textCursor().charFormat().fontWeight() == style.fontWeight() &&
          page->textCursor().charFormat().anchorHref() == style.anchorHref(), "inline style lost");
    if (style.fontFixedPitch() || Markdown::code(c.block())) {
      const auto line = c.block().layout()->lineAt(0);
      const auto cell = line.cursorToX(1) - line.cursorToX(0);
      check(qAbs(line.cursorToX(3) - line.cursorToX(0) - cell * 4) < 0.1, "four code cells");
    }
    const auto saved = editor->currentMarkdown();
    load(saved);
    check(page->toPlainText().contains("ab\tcd"), "lost inline tab on reload");
  }
  for (const auto *name : {"加粗", "斜体", "删除线", "下划线", "上标", "下标", "高亮", "文字颜色"}) {
    load("abcd");
    sample = name;
    page->selectAll();
    const auto originalStyle = page->textCursor().charFormat();
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == name && a->isEnabled()) {
        a->trigger();
        break;
      }
    const auto before = at(page, "abcd", 2).charFormat();
    check(before != originalStyle, "style action not applied");
    tab(page);
    check(page->toPlainText() == "ab\tcd" && page->textCursor().charFormat() == before,
          "tab changed the active style");
    at(page, "ab", 0);
    tab(page);
    at(page, "cd", 2);
    tab(page);
    const auto saved = editor->currentMarkdown();
    load(saved);
    check(page->toPlainText() == "\tab\tcd\t", "styled edge tabs did not survive Markdown");
  }
  for (const auto *md : {"**abcd** xyz", "*abcd* xyz", "~~abcd~~ xyz", "- **abcd** xyz", "## *abcd* xyz"}) {
    load(md);
    const auto style = at(page, "abcd", 4).charFormat();
    tab(page);
    load(editor->currentMarkdown());
    const auto restored = at(page, "abcd", 2).charFormat();
    check(page->toPlainText() == "abcd\t xyz" && restored.fontWeight() == style.fontWeight() &&
          restored.fontItalic() == style.fontItalic() && restored.fontStrikeOut() == style.fontStrikeOut(),
          "tab at closing delimiter broke emphasis");
  }
  load("| abcd | xyz |\n|---|---|\n| 甲 | 乙 |");
  const auto original = page->toPlainText();
  at(page, "abcd", 2);
  tab(page);
  check(page->textCursor().block().text() == "xyz", "next cell");
  tab(page, true);
  check(page->textCursor().block().text() == "abcd" && page->toPlainText() == original, "previous cell");
  editor->setReadOnly(true);
  tab(page);
  check(page->textCursor().block().text() == "xyz" && page->toPlainText() == original, "read-only cell");
  tab(page, true);
  check(page->textCursor().block().text() == "abcd" && page->toPlainText() == original, "read-only previous cell");
  editor->setReadOnly(false);
  load("| i\tword | 甲 |\n|---|---|\n| W\tX | 乙 |");
  for (const auto *field : {"word", "X"}) {
    const auto row = at(page, field, 0).block();
    checkColumn(row, 1, row.layout()->lineAt(0).cursorToX(0), song(12));
  }
  load("abcd\tb\tc", true);
  for (int percent : {137, 200, 100}) {
    zoom(percent);
    const auto b = source->document()->begin();
    const auto line = b.layout()->lineAt(0);
    for (int at : {4, 6})
      checkColumn(b, at, line.cursorToX(0), 4 * (line.cursorToX(1) - line.cursorToX(0)));
  }
  editor->showSource(false);
  load("a\ti\tb\tc");
  QTextCursor bigger(page->document());
  bigger.setPosition(2);
  bigger.setPosition(4, QTextCursor::KeepAnchor);
  QTextCharFormat size;
  size.setFontPointSize(18);
  bigger.mergeCharFormat(size);
  for (int percent : {125, 150, 175, 200, 100}) {
    zoom(percent);
    const auto row = page->document()->begin();
    for (int i : {1, 3, 5})
      checkColumn(row, i, row.blockFormat().leftMargin(), song((i == 3 ? 18.0 : 12.0) * percent / 100));
  }
  load("```text\nabcd\tb\tc\n```");
  for (int percent : {137, 200, 100}) {
    zoom(percent);
    const auto b = page->document()->begin();
    const auto line = b.layout()->lineAt(0);
    for (int at : {4, 6})
      checkColumn(b, at, line.cursorToX(0), 4 * (line.cursorToX(1) - line.cursorToX(0)));
  }

  load("```text\nab中cd\n```");
  at(page, "ab中cd", 3);
  app.processEvents();
  for (auto *combo : window.findChildren<QComboBox *>())
    if (combo->isEditable() && combo->findText("11") >= 0 && combo->findText("24") >= 0) {
      combo->setCurrentText("24");
      QTest::keyClick(combo->lineEdit(), Qt::Key_Return);
      app.processEvents();
      break;
    }
  page->setFocus();
  tab(page);
  {
    const auto row = page->document()->begin();
    const auto line = row.layout()->lineAt(0);
    const auto cell = line.cursorToX(1) - line.cursorToX(0);
    check(row.text() == "ab中\tcd" && row.begin().fragment().charFormat().fontPointSize() == 24 &&
          page->document()->find("中").charFormat().doubleProperty(MonoMeta::BasePointSize) == 24,
          "custom code size");
    checkColumn(row, 3, line.cursorToX(0), 4 * cell);
  }

  // Compare actual cursor coordinates, not the stored tab settings.
  for (auto alignment : {Qt::AlignLeft, Qt::AlignJustify, Qt::AlignHCenter, Qt::AlignRight}) {
    for (const auto &family : {fonts.latin, fonts.otherLatin, fonts.mono}) {
      for (int size : {11, 18, 24}) {
        load("i\tword\nW\tX");
        sample = QString("%1 %2 pt alignment %3").arg(family).arg(size).arg(int(alignment));
        QTextCursor all(page->document());
        all.select(QTextCursor::Document);
        QTextCharFormat style;
        style.setFontFamilies({family});
        style.setFontPointSize(size);
        all.setCharFormat(style);
        QTextBlockFormat block;
        block.setAlignment(alignment);
        all.mergeBlockFormat(block);
        page->reflowLayout();
        const auto first = page->document()->begin();
        const auto second = first.next();
        auto x = [&](QTextBlock b, int n) { return b.layout()->lineAt(0).cursorToX(n); };
        const auto grid = family == fonts.mono ? 4 * (x(first, 1) - x(first, 0))
            : 2.0 * qRound(size * page->viewport()->logicalDpiY() / 72.0);
        const auto left = first.blockFormat().leftMargin();
        const auto pos = x(first, 2) - left;
        check(qAbs(x(first, 2) - x(second, 2)) < 0.1 &&
              qAbs(pos - grid * qRound(pos / grid)) < 0.1 &&
              qAbs(x(first, 2) - x(first, 0) - grid) < 0.1, "physical column mismatch");
        page->reflowLayout();
        check(qAbs(x(first, 2) - left - pos) < 0.1, "repeated reflow moved tab");
      }
    }
  }
  for (auto alignment : {Qt::AlignLeft, Qt::AlignJustify, Qt::AlignHCenter, Qt::AlignRight}) {
    load("a" + QString(120, '\t') + "b");
    page->setAlignment(alignment);
    page->setSideLayout(260, 40);
    page->reflowLayout();
    const auto b = page->document()->begin();
    check(b.layout()->lineCount() > 1, "tabs did not wrap");
    for (int i = 0; i < b.layout()->lineCount(); ++i) {
      const auto line = b.layout()->lineAt(i);
      const auto right = page->document()->textWidth() - b.blockFormat().rightMargin();
      for (int k = line.textStart(); k <= line.textStart() + line.textLength(); ++k)
        check(line.cursorToX(k) >= b.blockFormat().leftMargin() - 0.1 &&
              line.cursorToX(k) <= right + 0.1, "tab entered margin");
    }
  }
  // Editing a later visual row must not expose Qt's temporary letter
  // expansion on the unmodified rows, even before the layout timer fires.
  editor->setPureMarkdownMode(false);
  page->setSideLayout(660, 24);
  const auto face = QFontDatabase::hasFamily("Yu Mincho") ? QStringLiteral("Yu Mincho") : fonts.latin;
  for (const auto &prefix : {QString("本\t\t物xxxxxxxx\t\txxx\t\txxxxxxxxxxxx\t\t"),
                             QString("word\tword\t\t")}) {
    const auto body = prefix + QString(22, 'x') + QString(6, '\t') + QString(240, 'x') + "だ";
    load("<span data-guidance-block style=\"text-align:justify\"></span><span style=\"font-family:" +
         face + "\">" + body + "</span>");
    const auto b = page->document()->begin();
    QTextCursor c(b);
    c.setPosition(body.indexOf(QString(140, 'x')) + 100);
    page->setTextCursor(c);
    app.processEvents();
    auto positions = [&] {
      QList<QPointF> result;
      const auto *layout = b.layout();
      check(layout->lineCount() >= 3 && layout->lineForTextPosition(c.position()).lineNumber() >= 2,
            "need two untouched rows above the edit");
      for (int i = 0; i < 2; ++i) {
        const auto line = layout->lineAt(i);
        for (const auto &run : line.glyphRuns())
          result.append(run.positions());
      }
      return result;
    };
    const auto unchanged = positions();
    check(!unchanged.isEmpty(), "empty glyph run");
    for (int n = 0; n < 32; ++n) {
      if (n % 2) {
        QInputMethodEvent preedit("x", {});
        QApplication::sendEvent(page, &preedit);
        check(positions() == unchanged, "IME preedit shifted an earlier row");
        QInputMethodEvent commit;
        commit.setCommitString("x");
        QApplication::sendEvent(page, &commit);
      } else {
        QTest::keyClick(page, Qt::Key_X);
      }
      check(positions() == unchanged, "first frame shifted an earlier row");
      app.processEvents();
      check(positions() == unchanged, "settled frame shifted an earlier row");
    }
    check(page->toPlainText() == QString(body).insert(body.indexOf(QString(140, 'x')) + 100, QString(32, 'x')),
          "reflow changed text or tab stops");
  }
  return 0;
}
} // namespace tab_grid_probe
