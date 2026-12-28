#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace body_line_probe {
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
  const TestFonts fonts;
  fonts.apply();
  preferences().setValue("fontSize", 11);
  preferences().setValue("zoom", 6);
  NotebookWindow notebook(temp.path());
  check(notebook.start(), "startup");
  notebook.resize(1300, 700);
  notebook.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : notebook.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(notebook.findChild<QTextEdit *>());
  auto commit = [&](const QString &text) {
    QInputMethodEvent event;
    event.setCommitString(text);
    QApplication::sendEvent(page, &event);
    app.processEvents();
  };
  auto inputFont = [&] {
    QInputMethodQueryEvent query(Qt::ImFont);
    QApplication::sendEvent(page, &query);
    return query.value(Qt::ImFont).value<QFont>().family();
  };
  // Qt can report the intended font in one format range but draw a
  // subsequent IME underline with the preceding character's actual font.
  auto checkLatin = [&](int at, int count, const QString &family) {
    const auto block = page->textCursor().block();
    const auto runs = block.layout()->glyphRuns(at, count);
    check(!runs.isEmpty(), "shaped Latin glyphs");
    const auto expected = QRawFont::fromFont(QFont(family)).familyName();
    for (const auto &run : runs)
      if (run.rawFont().familyName() != expected)
        qFatal("IME glyph at %d: expected %s, saw %s", at, qPrintable(expected),
               qPrintable(run.rawFont().familyName()));
  };
  auto markedDraft = [&](const QString &family) {
    const auto original = page->toPlainText();
    const auto cursor = page->textCursor();
    const int base = cursor.positionInBlock();
    QTextCharFormat mark;
    mark.setUnderlineStyle(QTextCharFormat::DashUnderline);
    const QString draft = "deng’da";
    QInputMethodEvent start(draft, {{QInputMethodEvent::TextFormat, 0, int(draft.size()), mark},
                                    {QInputMethodEvent::Cursor, int(draft.size()), 1, {}}});
    QApplication::sendEvent(page, &start);
    app.processEvents();
    checkLatin(base, 4, family);
    checkLatin(base+5, 2, family);
    QTextCharFormat candidate;
    candidate.setBackground(QColor("#123456"));
    candidate.setFontFamilies({fonts.primary});
    QInputMethodEvent update("de中ng", {{QInputMethodEvent::TextFormat, 0, 5, mark},
                                       {QInputMethodEvent::TextFormat, 1, 3, candidate},
                                       {QInputMethodEvent::Cursor, 4, 1, {}}});
    QApplication::sendEvent(page, &update);
    app.processEvents();
    checkLatin(base, 2, family);
    checkLatin(base+3, 2, family);
    for (int i = 0; i < 5; ++i) {
      int marked = 0;
      for (const auto &range : cursor.block().layout()->formats()) {
        if (range.start > base+i || range.start+range.length <= base+i ||
            range.format.underlineStyle() != QTextCharFormat::DashUnderline) continue;
        const auto &f = range.format;
        check(f.fontFamilies().toStringList().contains(i == 2 ? fonts.primary : family),
              "IME mark follows the script font");
        check((f.background() == candidate.background()) == (i >= 1 && i < 4),
              "native candidate highlight bounds");
        ++marked;
      }
      check(marked == 1, "one IME mark per character");
    }
    check(page->toPlainText() == original, "preedit leaves text untouched");
  };
  const QString a = "示例文本Markdown", b = "第二行正文";
  auto verify = [&] {
    auto *doc = page->document();
    check(doc->blockCount() == 2 && doc->begin().text() == a && doc->lastBlock().text() == b,
          "exactly two lines");
    doc->documentLayout()->documentSize();
    const auto first = doc->begin();
    const auto gap = Markdown::paragraphGap(doc);
    const auto advance = doc->lastBlock().layout()->position().y() - first.layout()->position().y();
    check(gap > 0 && first.blockFormat().bottomMargin() == gap &&
          qAbs(advance - first.layout()->lineCount() * LayoutMeta::bodyStep(first) - gap) < 0.1,
          "one paragraph gap after Return, including after reopening");
    const auto md = Markdown::write(doc, true);
    std::cerr << "body=[" << md.toStdString() << "]\n";
    check(md == a + "\n\n" + b, "new paragraph uses a bare two-LF separator");
  };
  ed->load("", "");
  page->setFocus();
  commit("示例文本");
  check(inputFont() == fonts.latin, "input font after Chinese");
  markedDraft(fonts.latin);
  QInputMethodEvent preedit("mark", {});
  QApplication::sendEvent(page, &preedit);
  bool english = false;
  for (const auto &range : page->textCursor().block().layout()->formats())
    if (range.format.fontFamilies().toStringList().contains(fonts.latin))
      english = true;
  check(english, "Latin preedit font");
  commit("Markdown");
  checkLatin(4, 8, fonts.latin);
  QTest::keyClick(page, Qt::Key_Return);
  commit(b);
  verify();
  check(inputFont() == fonts.latin, "input font after second line");
  auto *doc = page->document();
  check(doc->find("Markdown").charFormat().fontFamilies().toStringList().contains(fonts.latin) &&
            doc->find("示例").charFormat().fontFamilies().toStringList().contains(fonts.primary),
        "committed script fonts");
  const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  if (!dir.isEmpty())
    page->viewport()->grab().save(QDir(dir).filePath("body-lines.png"));
  const auto md = Markdown::write(doc);
  const auto rich = RichDocument::write(doc);
  ed->load(md, rich);
  app.processEvents();
  verify();
  auto legacy = rich;
  legacy.replace(QString("margin-bottom:%1px").arg(Markdown::paragraphGap(page->document())),
                 "margin-bottom:0px");
  check(legacy != rich, "legacy zero-margin fixture");
  ed->load(md, legacy);
  app.processEvents();
  verify();
  QTextBlockFormat compact;
  LayoutMeta::setParagraphFields(compact, LayoutMeta::After);
  compact.setBottomMargin(0);
  QTextCursor(page->document()->begin()).mergeBlockFormat(compact);
  ed->load(md, RichDocument::write(page->document()));
  check(page->document()->begin().blockFormat().bottomMargin() == 0, "explicit compact spacing survives");
  ed->load(md, "");
  app.processEvents();
  verify();
  const auto styled = [](const QString &text, bool bold = false) {
    return "<span style=\"font-family:楷体;font-size:12.7796pt" +
        QString(bold ? ";font-weight:700" : "") + "\">" + text + "</span>";
  };
  const auto before = styled(QString("示例内容").repeated(15)) + styled("重点", true) + styled("。");
  const auto after = styled(QString("下一段正文").repeated(28));
  auto checkMiddleGap = [&] {
    app.processEvents();
    auto *d = page->document();
    d->documentLayout()->documentSize();
    const auto hit = d->find("重点"), next = d->find("下一段");
    const auto first = hit.block();
    check(first.next() == next.block() && hit.charFormat().fontWeight() >= QFont::Bold &&
          next.charFormat().fontWeight() < QFont::Bold, "styled paragraphs remain separate");
    const auto advance = next.block().layout()->position().y() - first.layout()->position().y();
    const auto height = first.layout()->lineCount() * LayoutMeta::bodyStep(first);
    check(height > 0 && qAbs(advance - height - Markdown::paragraphGap(d)) < 0.1,
          "one visible gap between wrapped, styled paragraphs");
  };
  ed->load("---\n\n前文\n\n" + before + "\n" + after + "\n\n" +
           styled(QString(QChar::LineSeparator)) + "\n\n末尾", {});
  checkMiddleGap();
  ed->load("", {});
  QMimeData mime;
  mime.setHtml(QString("<p>前文</p><div style=\"line-height:100%\">%1</div>"
                       "<div style=\"line-height:100%\">%2</div><p>末尾</p>").arg(before, after));
  page->pasteMime(&mime, WritingPage::Paste::Rich);
  checkMiddleGap();
  page->setTextCursor(QTextCursor(page->document()->find("下一段").block()));
  QTest::keyClick(page, Qt::Key_Backspace);
  QTest::keyClick(page, Qt::Key_Return);
  checkMiddleGap();
  page->undoWithCursor();
  check(page->document()->blockCount() == 3, "undo paragraph split");
  page->redoWithCursor();
  checkMiddleGap();
  const auto saved = Markdown::write(page->document());
  check(saved.contains(QRegularExpression(R"(。</span>(?:</p>)?\n\n(?:<p style="[^"]*">)?<span)")), "two LFs separate newly split styled paragraphs");
  ed->load(saved, RichDocument::write(page->document()));
  checkMiddleGap();
  const QString longLine = QString("the quick brown fox ").repeated(18).trimmed();
  const QString prose = longLine + "\n" + QString("中文").repeated(80) + "\n`a|b`\nlast";
  ed->load(prose, "");
  check(page->document()->blockCount() == 4, "literal pipe does not swallow a line");
  check(Markdown::write(page->document(), true) == prose, "no automatic source wraps");
  for (auto key : {Qt::Key_Backspace, Qt::Key_Delete}) {
    ed->load("left\nright\n\nnext", "");
    QTextCursor join(page->document());
    join.setPosition(key == Qt::Key_Backspace ? 5 : 4);
    page->setTextCursor(join);
    QTest::keyClick(page, key);
    const auto format = page->document()->begin().blockFormat();
    check(format.bottomMargin() > 0 && format.lineHeight() > 0 &&
          Markdown::write(page->document(), true) == "leftright\n\nnext",
          "deleting a line break preserves the following paragraph gap");
    page->undoWithCursor();
    check(Markdown::write(page->document(), true) == "left\nright\n\nnext", "undo join");
  }
  ed->load("left\n\nright\nnext", "");
  QTextCursor range(page->document());
  range.setPosition(3);
  range.setPosition(6, QTextCursor::KeepAnchor);
  page->setTextCursor(range);
  QTest::keyClick(page, Qt::Key_Delete);
  check(Markdown::write(page->document(), true) == "lefight\nnext", "preserve trailing hard break");
  ed->load("leftRIGHTend", "");
  page->setTextCursor(page->document()->find("RIGHT"));
  QTest::keyClick(page, Qt::Key_Return);
  check(Markdown::write(page->document(), true) == "left\n\nend", "replace selection with two-LF paragraph split");
  page->undoWithCursor();
  check(page->toPlainText() == "leftRIGHTend", "undo line and selection together");
  ed->load("left", "");
  page->moveCursor(QTextCursor::End);
  for (int n = 1; n <= 3; ++n) {
    QTest::keyClick(page, Qt::Key_Return);
    check(Markdown::write(page->document(), true) == "left" + QString(n, '\n'), "exact final LF count");
  }
  commit("right");
  check(Markdown::write(page->document(), true) == "left\n\n\n\nright", "preserve empty lines");
  ed->load("left\n\n\nright", "");
  check(Markdown::write(page->document(), true)=="left\n\n\nright", "reopen consecutive empty lines");
  const auto mixed = longLine + " $x$ " + longLine + " `code` last\nnext";
  ed->load(mixed, "");
  std::cerr << "mixed: [" << Markdown::write(page->document(), true).toStdString() << "]\n";
  check(Markdown::write(page->document(), true)==mixed, "mixed long line stays physical line");
  ed->load("中文", "");
  page->moveCursor(QTextCursor::End);
  QTextCharFormat local;
  local.setFontFamilies({fonts.primary});
  local.setProperty(FontMeta::Queue, QStringList{fonts.primary});
  local.setProperty(FontMeta::English, fonts.otherLatin);
  page->setCurrentCharFormat(local);
  check(inputFont() == fonts.otherLatin, "local override precedes global override");
  markedDraft(fonts.otherLatin);
  commit("ABC中文");
  check(page->document()->find("ABC").charFormat().fontFamilies().toStringList().contains(fonts.otherLatin),
        "local English commit");
  ed->load("", "");
  page->setFocus();
  QInputMethodEvent mixedPreedit("a中μξ±→", {});
  QApplication::sendEvent(page, &mixedPreedit);
  app.processEvents();
  bool preeditLatin = false, preeditHan = false;
  for (const auto &range : page->document()->begin().layout()->formats()) {
    const auto families = range.format.fontFamilies().toStringList();
    preeditLatin |= families.contains(fonts.latin);
    preeditHan |= families.contains(fonts.primary);
  }
  check(preeditLatin && preeditHan, "preedit splits Latin and Han fonts");
  QInputMethodEvent cancelMixed;
  QApplication::sendEvent(page, &cancelMixed);
  ed->load("", "");
  page->setFocus();
  QInputMethodEvent mixedCommit;
  mixedCommit.setCommitString("甲Aμξ乙→");
  QApplication::sendEvent(page, &mixedCommit);
  app.processEvents();
  check(page->toPlainText() == "甲Aμξ乙→", "mixed IME commit text");
  const auto mixedDoc = page->document();
  bool mixedLatin = true;
  for (const auto &part : {"A", "μ", "ξ", "→"})
    mixedLatin &= mixedDoc->find(part).charFormat().fontFamilies().toStringList().contains(fonts.latin);
  bool mixedHan = true;
  for (const auto &part : {"甲", "乙"})
    mixedHan &= mixedDoc->find(part).charFormat().fontFamilies().toStringList().contains(fonts.primary);
  check(mixedLatin && mixedHan, "mixed IME commit splits scripts, symbols and Han fonts");
  ed->load("```cpp\nfirst\nsecond\n```\n\n# Heading\n\n- one\n- two\n", "");
  check(inputFont() != fonts.latin, "code keeps monospace IME");
  check(Markdown::write(page->document(), true).contains("first\nsecond\n```"), "code intact");
  return 0;
}
} // namespace body_line_probe
