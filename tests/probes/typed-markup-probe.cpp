#include "tests/formulaactivation.h"
#include <QtTest/QTest>
#include <iostream>

namespace typed_markup_probe {
static void check(bool success, const char *why) {
  if (!success) {
    std::cerr << "FAIL " << why << '\n';
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  if (qEnvironmentVariableIsSet("GUIDANCE_LARGE_SCREEN")) {
    const auto *screen = app.primaryScreen();
    check(qAbs(screen->size().width()*screen->devicePixelRatio() - 4096) <= 1 &&
          qAbs(screen->size().height()*screen->devicePixelRatio() - 2400) <= 1, "large-screen fixture");
  }
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  const auto fonts = qEnvironmentVariable("GUIDANCE_TEST_FONTS").split(';');
  if (fonts.size() == 3) {
    preferences().setValue("fontQueue", QStringList{fonts[0]});
    preferences().setValue("englishFontOverride", fonts[1]);
    preferences().setValue("codeFont", fonts[2]);
  }
  NotebookWindow d(temp.path());
  check(d.start(), "startup");
  d.resize(1440, 780);
  d.show();
  d.activateWindow();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : d.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
  auto *input = page->findChild<QPlainTextEdit *>("formulaSource");
  auto load = [&](const QString &md) {
    ed->load(md, "");
    page->setFocus();
    app.processEvents();
  };
  auto type = [&](const QString &s) {
    for (auto ch : s)
      QTest::keyClicks(input->isVisible() ? static_cast<QWidget *>(input) : page, QString(ch));
    app.processEvents();
  };
  auto commit = [&](const QString &s) {
    QInputMethodEvent event;
    event.setCommitString(s);
    QApplication::sendEvent(input->isVisible() ? static_cast<QWidget *>(input) : page, &event);
    app.processEvents();
  };
  auto checkRule = [&] {
    auto *doc = page->document();
    check(doc->blockCount() == 2 && Markdown::horizontalRule(doc->begin()) &&
          doc->begin().text().isEmpty() && Markdown::bodyLine(doc->lastBlock()),
          "one rule followed by an editable paragraph");
    check(Markdown::write(doc, true).trimmed() == "---", "rule survives Markdown export at EOF");
  };
  load("");
  type("--");
  check(page->toPlainText() == "--", "two dashes stay literal");
  type("-");
  checkRule();
  check(page->textCursor().block() == page->document()->lastBlock(), "cursor below rule");
  page->undoWithCursor();
  check(page->toPlainText() == "---" && page->textCursor().atEnd() &&
        Markdown::bodyLine(page->textCursor().block()), "undo automatic rule");
  page->redoWithCursor();
  checkRule();
  const auto ruleMd = Markdown::write(page->document());
  ed->load(ruleMd, RichDocument::write(page->document()));
  checkRule();
  load(ruleMd);
  checkRule();
  load("before");
  page->moveCursor(QTextCursor::End);
  QTest::keyClick(page, Qt::Key_Return);
  commit("---");
  type("after");
  const auto divided = Markdown::write(page->document(), true);
  check(divided == "before\n\n---\n\nafter", "IME rule separates paragraphs");
  load(divided);
  check(Markdown::horizontalRule(page->document()->begin().next()) &&
        page->toPlainText() == "before\n\nafter", "rule reopens between paragraphs");
  for (int method : {0,1,2}) {
    load(divided);
    const auto divider = page->document()->begin().next();
    const auto box = page->cursorRect(QTextCursor(divider));
    QTest::mouseClick(page->viewport(),Qt::LeftButton,{},QPoint(page->viewport()->width()/2,box.center().y()));
    const bool onLine = Markdown::horizontalRule(page->textCursor().block());
    if (!method) type("X");
    if (method==1) commit("X");
    if (method==2) {
      app.clipboard()->setText("X");
      page->pastePlain();
    }
    const auto saved = ed->currentMarkdown();
    if (onLine || !divider.text().isEmpty() || saved!="before\n\n---\n\nXafter")
      qWarning()<<"divider"<<method<<onLine<<page->toPlainText()<<saved;
    check(!onLine && divider.text().isEmpty() && saved=="before\n\n---\n\nXafter",
          "input on a rule belongs to the following paragraph and survives saving");
    load(saved);
    check(page->toPlainText()=="before\n\nXafter","reopen input next to a rule");
  }
  load(divided);
  page->setTextCursor(QTextCursor(page->document()->lastBlock()));
  QTest::keyClick(page,Qt::Key_Left);
  check(page->textCursor().block()==page->document()->begin() && page->textCursor().atBlockEnd(),
        "left skips the rule");
  QTest::keyClick(page,Qt::Key_Right);
  check(page->textCursor().block()==page->document()->lastBlock() && page->textCursor().atBlockStart(),
        "right skips the rule");
  load("---");
  page->moveCursor(QTextCursor::Start);
  commit("正文");
  check(page->toPlainText()=="\n正文" && ed->currentMarkdown().trimmed()=="---\n\n正文",
        "an initial rule cannot consume input");
  load("");
  type("a---b");
  check(page->toPlainText() == "a---b", "embedded hyphens stay literal");
  load("");
  type("`---`");
  check(page->toPlainText() == "---" && page->document()->find("---").charFormat().fontFixedPitch(),
        "literal hyphens in inline code");
  load("");
  type("```---");
  check(Markdown::code(page->textCursor().block()) && page->toPlainText() == "---",
        "literal hyphens in a fence");
  load("| a | b |\n|---|---|\n| x | y |");
  auto cell = Markdown::tables(page->document()).first()->cellAt(1, 0).firstCursorPosition();
  cell.deleteChar();
  page->setTextCursor(cell);
  type("---");
  check(page->textCursor().currentTable() && page->textCursor().block().text() == "---",
        "literal hyphens in a table cell");
  for (const auto &mark : QStringList{"*", "**", "***", "~", "~~", "_"}) {
    load("");
    type(mark + "word");
    check(page->toPlainText() == mark + "word", "incomplete pair remains editable");
    type(mark + "!");
    auto f = page->document()->find("word").charFormat();
    auto after = page->document()->find("!").charFormat();
    check(page->toPlainText() == "word!" &&
          f.fontItalic() == (mark == "*" || mark == "***") &&
          (f.fontWeight() >= QFont::Bold) == (mark == "**" || mark == "***") &&
          f.fontStrikeOut() == mark.startsWith('~') && f.fontUnderline() == (mark == "_"),
          "paired markup applies the matching style");
    check(!after.fontItalic() && after.fontWeight() < QFont::Bold && !after.fontStrikeOut() &&
          !after.fontUnderline(), "closing delimiter ends the style");
  }
  for (const auto &mark : QStringList{"*", "**", "***", "~", "~~", "_"}) {
    for (bool ime : {false, true}) {
      load("");
      const auto literal = mark + "大三大四" + mark;
      if (ime) {
        commit(literal);
      } else {
        type(mark);
        commit("大三大四");
        type(mark);
      }
      check(page->toPlainText() == "大三大四", "convert CJK emphasis");
      page->undoWithCursor();
      app.processEvents();
      check(page->toPlainText() == literal && page->textCursor().position() == literal.size(),
            "undo restores both markers and caret");
      const auto escapedMark = (QString("\\") + mark.front()).repeated(mark.size());
      const auto source = Markdown::write(page->document(), true);
      check(source == escapedMark + "大三大四" + escapedMark, "undo escapes both delimiters in source");
      QTextDocument reopened;
      Markdown::read(&reopened, source);
      if (ime) {
        ed->showSource(true);
        app.processEvents();
        auto *raw = d.findChild<QMarkdownTextEdit *>();
        check(raw && raw->toPlainText() == source, "source view shows literal escapes");
        ed->showSource(false);
        app.processEvents();
      }
      check(reopened.toPlainText() == literal && !reopened.find("大三大四").charFormat().fontItalic(),
            "literal delimiters survive reopen");
      const auto again = Markdown::write(&reopened, true);
      if (again != source)
        qWarning() << "re-exported literal" << again << source;
      check(again == source, "literal delimiters remain escaped on second export");
      QTextCursor probe(page->document());
      probe.setPosition(1);
      const auto first = probe.charFormat().font().resolve(page->document()->defaultFont());
      for (int i = 0; i < literal.size(); ++i) {
        if (literal.at(i) != mark.front())
          continue;
        probe.setPosition(i + 1);
        const auto font = probe.charFormat().font().resolve(page->document()->defaultFont());
        if (font != first)
          qWarning() << "delimiter mismatch" << mark << ime << first << font;
        check(font == first, "matching glyphs after undo");
      }
      page->redoWithCursor();
      check(page->toPlainText() == "大三大四", "redo CJK emphasis");
      type("!");
      const auto tail = page->document()->find("!").charFormat();
      check(!tail.fontItalic() && !tail.fontStrikeOut() && !tail.fontUnderline() &&
            tail.fontWeight() < QFont::Bold, "redo does not extend emphasis");
    }
  }
  const auto longText = QString("远").repeated(1200);
  for (bool paste : {false, true}) {
    load("");
    if (paste) {
      QMimeData mime;
      mime.setText("*" + longText + "*");
      page->pasteMime(&mime, WritingPage::Paste::Rich);
    } else {
      type("*");
      commit(longText);
      type("*");
    }
    check(page->toPlainText() == longText && page->document()->find("远").charFormat().fontItalic(),
          "long same-line emphasis from typing and paste");
  }
  load("");
  commit("**中文**和*日文*");
  check(page->toPlainText() == "中文和日文" &&
        page->document()->find("中文").charFormat().fontWeight() >= QFont::Bold &&
        page->document()->find("日文").charFormat().fontItalic(), "IME commits several paired spans");
  page->undoWithCursor();
  check(page->toPlainText() == "中文和*日文*", "undo keeps literal pair");
  page->redoWithCursor();
  check(page->toPlainText() == "中文和日文", "redo paired markup");
  load("prefix suffix");
  auto insertion = page->textCursor();
  insertion.setPosition(7);
  page->setTextCursor(insertion);
  type("*one **two** three*");
  const auto two = page->document()->find("two").charFormat();
  check(page->toPlainText() == "prefix one two threesuffix" && two.fontItalic() &&
        two.fontWeight() >= QFont::Bold && !page->document()->find("suffix").charFormat().fontItalic(),
        "nested emphasis preserves existing styles and following text");
  load("");
  type("\\*literal* \\~plain\\~ \\[x\\]");
  check(page->toPlainText() == "*literal* ~plain~ [x]" &&
        !page->document()->find("literal").charFormat().fontItalic(), "escaped syntax stays literal");
  const auto escaped = Markdown::write(page->document(), true);
  ed->load(escaped, RichDocument::write(page->document()));
  check(Markdown::write(page->document(), true) == escaped, "rich cache retains escaped delimiters");
  load(escaped);
  check(page->toPlainText() == "*literal* ~plain~ [x]" &&
        !page->document()->find("plain").charFormat().fontStrikeOut(), "escaped Markdown reopens");
  load("");
  type("\\---");
  check(page->toPlainText() == "---" && Markdown::bodyLine(page->document()->begin()), "escape rule");
  load("");
  type("\\- [ ] literal");
  check(!page->textCursor().currentList() && page->toPlainText() == "- [ ] literal", "escape list");
  for (int level = 1; level <= 6; ++level) {
    load("前文\n\n已有*内容*\n\n后文");
    page->moveCursor(QTextCursor::NextBlock);
    const auto hashes = QString(level, '#');
    if (level % 2)
      type(hashes + " ");
    else
      commit(hashes + " ");
    auto verifyHeading = [&] {
      auto *doc = page->document();
      const auto title = doc->find("已有");
      check(doc->toPlainText() == "前文\n已有内容\n后文" &&
            title.blockFormat().headingLevel() == level && title.charFormat().fontWeight() >= QFont::Bold &&
            doc->find("内容").charFormat().fontItalic() && !doc->lastBlock().blockFormat().headingLevel(),
            "heading prefix converts just the current paragraph and preserves emphasis");
    };
    verifyHeading();
    check(page->textCursor().atBlockStart() && !page->textCursor().hasSelection(), "heading caret");
    page->undoWithCursor();
    check(page->textCursor().block().text() == hashes + "已有内容" &&
          page->textCursor().positionInBlock() == level && !page->textCursor().blockFormat().headingLevel(),
          "undo restores heading prefix and caret");
    page->redoWithCursor();
    verifyHeading();
    const auto saved = Markdown::write(page->document(), true);
    check(saved.contains("\n" + hashes + " "), "heading level saved");
    load(saved);
    verifyHeading();
  }
  load("已有正文");
  type("#");
  commit("# 新");
  check(page->textCursor().blockFormat().headingLevel() == 2 && page->toPlainText() == "新已有正文",
        "IME finishes a partially typed heading");
  load("**强调**后文");
  type("> ");
  check(page->textCursor().blockFormat().intProperty(QTextFormat::BlockQuoteLevel) == 1 &&
        page->textCursor().atBlockStart() && Markdown::write(page->document(), true).startsWith("> **强调**后文"),
        "prepend a quote to styled prose");
  load("待办事项");
  type("- [ ] ");
  check(page->textCursor().blockFormat().marker() == QTextBlockFormat::MarkerType::Unchecked &&
        page->toPlainText() == "待办事项" && page->textCursor().atBlockStart(), "task before existing text");
  type(" ");
  check(page->toPlainText() == " 待办事项", "consume only the task separator");
  load("已办事项");
  commit("- [x] ");
  check(page->textCursor().blockFormat().marker() == QTextBlockFormat::MarkerType::Checked &&
        page->toPlainText() == "已办事项" && page->textCursor().atBlockStart(), "IME task before existing text");
  for (const auto &mark : {"```cpp ", "~~~cpp ", "``` "}) {
    load("int x;\n\n后文");
    type(mark);
    check(Markdown::code(page->textCursor().block()) && page->textCursor().atBlockStart() &&
          page->textCursor().blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) ==
              QString(mark).mid(3).trimmed() &&
          page->toPlainText() == "int x;\n后文" && !Markdown::code(page->document()->lastBlock()),
          "fence applies to existing text without appending a block");
  }
  load("已有正文");
  type("--- ");
  check(Markdown::horizontalRule(page->document()->begin()) && page->textCursor().atBlockStart() &&
        page->textCursor().block().text() == "已有正文", "rule before an existing paragraph");
  for (const auto &mark : {"\\# ", "####### ", "\\> ", "1\\) ", "text ## "}) {
    load("已有正文");
    type(mark);
    check(Markdown::bodyLine(page->textCursor().block()) &&
          page->toPlainText() == QString(mark).remove('\\') + "已有正文", "invalid or escaped block prefix");
  }
  load("**第一项**\n\n**粗体片段**其余正文");
  type("1. ");
  page->moveCursor(QTextCursor::NextBlock);
  type("2. ");
  auto numbered = [&] {
    auto first = page->document()->begin(), second = first.next();
    auto *list = first.textList();
    check(list && second.textList() == list && list->itemText(second) == "2." &&
          second.text() == "粗体片段其余正文", "prefix joins preceding ordered list");
    check(second.charFormat().fontWeight() >= QFont::Bold &&
          page->document()->find("粗体").charFormat().fontWeight() >= QFont::Bold &&
          page->document()->find("其余").charFormat().fontWeight() < QFont::Bold,
          "marker follows first character without making the whole item bold");
  };
  numbered();
  check(page->textCursor().atBlockStart(), "caret before existing item");
  page->undoWithCursor();
  check(!page->textCursor().currentList() && page->textCursor().block().text().startsWith("2.粗体"),
        "undo restores typed prefix");
  page->redoWithCursor();
  numbered();
  const auto numberedMd = Markdown::write(page->document());
  const auto numberedCache = RichDocument::write(page->document());
  for (const auto &cache : {QString(), numberedCache}) {
    ed->load(numberedMd, cache);
    numbered();
  }
  page->setTextCursor(page->document()->find("粗"));
  QTest::keyClick(page, Qt::Key_B, Qt::ControlModifier);
  app.processEvents();
  check(page->document()->begin().next().charFormat().fontWeight() < QFont::Bold, "marker updates after editing");
  for (const auto &mark : {"- ", "+ ", "* "}) {
    load("已输入");
    type(mark);
    check(Formatting::listKind(page->textCursor().block()) == QTextListFormat::ListDisc &&
          page->toPlainText() == "已输入", "bullet before existing text");
  }
  for (const auto &mark : QStringList{"-", "*", "+", "1.", "1)", "(1)", "1、", "1）", "（1）", "A.", "a)"}) {
    load("条目");
    commit(mark + " ");
    auto *list = page->textCursor().currentList();
    check(list && ListMarkers::sameStyle(list->format(), ListMarkers::format(mark)), "typed list style");
    const auto md = Markdown::write(page->document(), true);
    check(md.startsWith(mark + " "), qPrintable("source prefix: " + md));
    load(md);
    auto *reopened = page->document()->begin().textList();
    check(reopened && ListMarkers::sameStyle(reopened->format(), ListMarkers::format(mark)) &&
          page->document()->begin().text() == "条目", qPrintable("list round trip: " + md));
  }
  load("条目");
  type("1) ");
  check(page->textCursor().currentList() && page->textCursor().currentList()->itemText(page->textCursor().block()) == "1)" &&
        Markdown::write(page->document(), true).startsWith("1) "), "parenthesized ordered marker");
  load("<span style=\"font-size:22pt;font-weight:700\">首字</span>后文");
  commit("- ");
  auto checkBullet = [&] {
    auto *doc = page->document();
    const auto item = doc->begin();
    check(item.textList() && item.charFormat().fontWeight() >= QFont::Bold &&
          qAbs(ZoomMeta::basePointSize(item.charFormat()) - 22) < 0.01 &&
          !doc->find("后文").charFormat().hasProperty(QTextFormat::FontPointSize) &&
          doc->find("后文").charFormat().fontWeight() < QFont::Bold, "IME bullet inherits first run only");
  };
  checkBullet();
  page->selectAll();
  page->copyRich();
  load("");
  page->pasteRich();
  checkBullet();
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
  load("已有内容");
  type("12. ");
  check(page->textCursor().currentList() && page->textCursor().currentList()->itemText(page->textCursor().block()) == "12." &&
        Markdown::write(page->document()).startsWith("12. "), "explicit start number");
#endif
  load("");
  using Marker = QTextBlockFormat::MarkerType;
  type("- [ ]");
  check(page->textCursor().blockFormat().marker() == Marker::Unchecked, "task closes immediately");
  const auto emptyTask = Markdown::write(page->document(), true);
  type(" todo");
  check(page->textCursor().currentList() && page->textCursor().blockFormat().marker() == Marker::Unchecked &&
        page->toPlainText() == "todo" && Markdown::write(page->document()).startsWith("- [ ] todo"),
        "typed unchecked task");
  load(emptyTask);
  check(page->textCursor().blockFormat().marker() == Marker::Unchecked, "empty task reopens");
  load("");
  commit("- [x] 已完成");
  check(page->textCursor().blockFormat().marker() == Marker::Checked && page->toPlainText() == "已完成",
        "IME checked task");
  load("");
  type("`*x* **y** ~z~ \\*`");
  check(page->toPlainText() == "*x* **y** ~z~ \\*", "inline code protects literal syntax");
  for (const auto &mark : {QString("$"), QString("`")}) {
    load("中文");
    page->moveCursor(QTextCursor::End);
    type(mark);
    const auto family = page->currentCharFormat().fontFamilies().toStringList().value(0);
    check(family == preferences().value("englishFontOverride").toString(), "pending delimiter uses Latin font");
    QKeyEvent compose(QEvent::KeyPress, Qt::Key_unknown, Qt::NoModifier);
    QApplication::sendEvent(page, &compose);
    commit("int");
    if (mark == "$") {
      check(ed->editingFormula() && input->toPlainText() == "int", "composition keeps pending dollar");
      QTest::keyClick(input, Qt::Key_Escape);
      check(page->toPlainText() == "中文" && !page->history.canUndo(), "cancel after composition");
    } else {
      check(page->toPlainText() == "中文int" && page->currentCharFormat().fontFixedPitch(),
            "composition keeps pending tick");
    }
  }
  load("");
  commit("$int");
  check(ed->editingFormula() && input->toPlainText() == "int", "combined IME inline formula");
  commit("$");
  check(!ed->editingFormula() && Markdown::write(page->document(), true) == "$int$", "IME closes formula");
  load("");
  commit("$$");
  check(ed->editingFormula() && input->toPlainText().isEmpty(), "combined IME display opening");
  commit("x$$");
  check(!ed->editingFormula() && Markdown::write(page->document(), true).contains("$$\nx\n$$"),
        "combined IME display close");
  load("");
  commit("`int`");
  check(Markdown::write(page->document(), true) == "`int`" && !page->currentCharFormat().fontFixedPitch(),
        "combined IME inline code");
  load("");
  commit("```int");
  check(Markdown::code(page->textCursor().block()) && page->toPlainText()=="int", "combined IME fence");
  commit("```");
  check(!Markdown::code(page->textCursor().block()), "IME exits fence");
  // Splitting an IME commit differently must not skip a trigger between
  // ordinary letters, or split the two UTF-16 units of the first glyph.
  for (const auto &text : QStringList{"\\>literal","\\-word","\\#heading","---正文",
                                    "`🌱a`","$🌱$","**🌱**","- [x]  task","## title",
                                    "```a```b","$x$**text**"}) {
    load("");
    commit(text);
    const auto emitted = ed->currentMarkdown();
    const auto shown = page->toPlainText();
    load("");
    for (auto scalar : text.toUcs4()) {
      const char32_t value=scalar;
      commit(QString::fromUcs4(&value,1));
    }
    check(ed->currentMarkdown()==emitted && page->toPlainText()==shown,
          qPrintable("IME conversion changed with packet boundaries: "+text));
    load(emitted);
    check(page->toPlainText()==shown,qPrintable("IME conversion replay changed content: "+text));
  }
  load("");
  commit("`🌱`");
  check(page->toPlainText()=="🌱" && page->document()->find("🌱").charFormat().fontFixedPitch(),
        "supplementary scalar did not open inline code");
  // During composition only the painted caret is collapsed. The original
  // directed selection is still the destination and disables shortcuts.
  for (const auto &text : QStringList{"`text`","$x$","**bold**","```","- [x] work"}) {
    for (bool reverse : {false,true}) {
      load("previous");
      QTextCursor range(page->document());
      range.setPosition(reverse ? 8 : 0);
      range.setPosition(reverse ? 0 : 8,QTextCursor::KeepAnchor);
      page->setTextCursor(range);
      QInputMethodEvent pending("compose",{});
      QApplication::sendEvent(page,&pending);
      commit(text);
      const auto saved=ed->currentMarkdown();
      check(!ed->editingFormula() && page->toPlainText()==text && page->textCursor().position()==text.size(),
            qPrintable("provisional selection lost on commit: "+text));
      page->undoWithCursor();
      check(page->toPlainText()=="previous" && ed->currentMarkdown()=="previous",
            "IME selection replacement was not a single history entry");
      page->redoWithCursor();
      check(ed->currentMarkdown()==saved,"IME selection redo");
      load(saved);
      check(page->toPlainText()==text,qPrintable("literal selection reinterpreted as syntax: "+saved));
    }
  }
  load("");
  type("a`");
  check(!page->currentCharFormat().fontFixedPitch(), "pending tick");
  type("x");
  check(page->toPlainText() == "ax" && page->currentCharFormat().fontFixedPitch(), "start inline");
  type("y`b");
  check(Markdown::write(page->document(), true) == "a`xy`b", "close inline");
  load("");
  type("`");
  QInputMethodEvent ime;
  ime.setCommitString("中文");
  QApplication::sendEvent(page, &ime);
  type("`a");
  check(page->document()->find("中文").charFormat().fontFixedPitch() &&
            !page->currentCharFormat().fontFixedPitch(), "IME inside delimiters");
  load("");
  type("\\`literal \\$5");
  check(page->toPlainText()=="`literal $5" && !ed->editingFormula() &&
        !page->currentCharFormat().fontFixedPitch(), "escaped delimiters stay literal");
  for (bool batch : {false,true}) {
    for (const QString &span : QStringList{"$a$","`b`","*c*"}) {
      load("");
      const QString keys = QStringLiteral("a\\\\")+span;
      if (batch) commit(keys); else type(keys);
      check(!ed->editingFormula() && Markdown::write(page->document(),true)==keys,
            "a quoted backslash cannot quote its successor a second time");
    }
  }
  load("ab");
  page->moveCursor(QTextCursor::End);
  type("$x");
  ed->setReadOnly(true);
  type("y$");
  QTest::keyClick(input,Qt::Key_Return,Qt::ControlModifier);
  check(ed->editingFormula() && input->isReadOnly() && input->toPlainText()=="x" &&
        page->toPlainText()=="ab", "locked formula changed the draft or document");
  ed->setReadOnly(false);
  QTextCursor(page->document()).insertText("first");
  type("$");
  check(!ed->editingFormula() && Markdown::write(page->document(),true)=="firstab$x$",
        "unrelated prefix edit invalidated the original draft anchor");
  load("ab");
  page->moveCursor(QTextCursor::End);
  type("$$xy$");
  auto competing = page->textCursor();
  competing.insertText("changed");
  commit("$");
  check(input->toPlainText()=="xy$$" && ed->editingFormula() && page->toPlainText()=="abchanged",
        "closing a stale display draft consumed part of the delimiter or retargeted the edit");
  QTest::keyClick(input,Qt::Key_Escape);
  load("abc");
  page->moveCursor(QTextCursor::End);
  type("$active");
  QTest::keyClicks(page,"$lost");
  check(page->toPlainText()=="abc$lost" && input->toPlainText()=="active",
        "body input while a draft is open must remain literal");
  QTest::keyClick(input,Qt::Key_Escape);
  for (bool batch : {false,true}) {
    for (const auto &keys : QStringList{"```", "`body`", "$y$"}) {
      load("$x$");
      page->moveCursor(QTextCursor::End);
      if (batch) commit(keys); else type(keys);
      const auto first = page->document()->begin();
      check(first.text().startsWith(QChar::ObjectReplacementCharacter) && !ed->editingFormula(),
            "a conversion after a formula must preserve the original object");
      if (keys=="```")
        check(first.length()==2 && Markdown::code(first.next()) && first.next().text().isEmpty(),
              "the first of three backticks inherited its neighbour's image format");
      else if (keys.startsWith('`'))
        check(first.length()==6 && page->document()->find("body").charFormat().fontFixedPitch(),
              "inline marker after an object was ignored");
      else
        check(first.length()==3 && first.text().endsWith(QChar::ObjectReplacementCharacter),
              "adjacent typed formula did not start on the first dollar");
    }
  }
  load("");
  type("`a`$b$`c`");
  std::cerr << "adjacent: " << Markdown::write(page->document(), true).toStdString() << '\n';
  check(Markdown::write(page->document(), true)=="`a`$b$`c`", "adjacent inline objects");
  load("");
  type("`price$5`");
  check(page->toPlainText()=="price$5" && !ed->editingFormula(), "code protects math delimiter");
  load("");
  type("``");
  check(!Markdown::code(page->textCursor().block()), "pending second tick");
  type("`");
  check(Markdown::code(page->textCursor().block()), "open fence");
  type("x=1");
  QTest::keyClick(page, Qt::Key_Return);
  type("y=2```end");
  check(page->toPlainText() == "x=1\ny=2\nend" && !Markdown::code(page->textCursor().block()) &&
            Markdown::write(page->document(), true).contains("x=1\ny=2\n```"), "close fence");
  load("");
  type("```foo");
  QTest::keyClick(page, Qt::Key_Return);
  type("```bar");
  check(page->toPlainText()=="foo\nbar" && !Markdown::code(page->textCursor().block()),
        "fence on own line does not leave an empty code line");
  // A terminal paragraph can have a caret but no character in the
  // retained run tree. Structural changes still have a source owner.
  for (const auto &before : QStringList{"    ","\n    ","a\n","\n\n","---","a\n\n    ","\n   \n"}) {
    for (const auto &keys : QStringList{"```","~~~ ","## ","- ","[x] ","$$x$$"}) {
      load(before);
      page->moveCursor(QTextCursor::End);
      type(keys);
      const auto expected = Markdown::write(page->document(),true);
      const auto visible = page->toPlainText();
      const auto saved = ed->currentMarkdown();
      const auto site = before.endsWith("    ") ? before.size()-4 : before.size();
      check(saved.size()>before.size() && saved.startsWith(before.left(site)) &&
            saved.endsWith(before.mid(site)) && !saved.contains(QChar::ObjectReplacementCharacter),
            qPrintable(QString("lost structural input or touched original: %1 + %2 -> %3").arg(before,keys,saved)));
      load(saved);
      check(Markdown::write(page->document(),true)==expected && page->toPlainText()==visible,
            qPrintable(QString("terminal command %1 in %2 reopened as %3, expected %4 (source %5)")
              .arg(keys,before,Markdown::write(page->document(),true),expected,saved)));
    }
  }
  // A save is an observation, never an extra input key. Compare every
  // prefix with a fresh projection, including styled and repeated text.
  for (const auto &original : QStringList{"same\n\nsame", "**same**\n\nsame"}) {
    for (const auto &mark : QStringList{"```cpp ", "~~~cpp ", "## ", "> ", "- "}) {
      load(original);
      for (auto ch : mark) {
        type(QString(ch));
        const auto spelling = ed->currentMarkdown();
        QTextDocument reopened;
        Markdown::read(&reopened, spelling);
        const auto live = page->document()->begin(), fresh = reopened.begin();
        check(page->toPlainText() == reopened.toPlainText() &&
              Markdown::blockKind(live) == Markdown::blockKind(fresh) &&
              Markdown::sourceLine(live) == Markdown::sourceLine(fresh) &&
              live.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) ==
              fresh.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) &&
              spelling.endsWith("\n\nsame"),
              qPrintable(QString("conversion %1 key %2: %3 -> %4 (source %5, kinds %6/%7, literal %8/%9)")
                .arg(mark, QString(ch), page->toPlainText(), reopened.toPlainText(), spelling)
                .arg(int(Markdown::blockKind(live))).arg(int(Markdown::blockKind(fresh)))
                .arg(Markdown::sourceLine(live)).arg(Markdown::sourceLine(fresh))));
      }
      const auto converted = ed->currentMarkdown();
      page->undoWithCursor();
      check(page->toPlainText()==mark.trimmed()+"same\nsame", "undo restores the prefix before its conversion");
      page->redoWithCursor();
      check(ed->currentMarkdown()==converted, "redo changed the converted spelling");
    }
  }
  load("leftRIGHT");
  QTextCursor interior(page->document());
  interior.setPosition(4);
  page->setTextCursor(interior);
  type("```");
  check(page->toPlainText()=="left```RIGHT" && page->textCursor().position()==7 &&
        !Markdown::code(page->document()->lastBlock()), "fence trigger crossed the surviving suffix");
  for (const auto &mark : QStringList{"- [x] ", "~~~cpp ", "# ", "> ", "- "}) {
    load("prior\n\nline");
    page->moveCursor(QTextCursor::End);
    QString visible = page->toPlainText();
    for (auto ch : mark) {
      type(QString(ch));
      visible += ch;
      QTextDocument opened;
      const auto saved = ed->currentMarkdown();
      Markdown::read(&opened,saved);
      check(opened.toPlainText()==visible && page->toPlainText()==visible,
            qPrintable(QString("literal mid-line prefix: %1 reopened from %2").arg(visible,saved)));
    }
  }
  for (const auto &mark : QStringList{"`", "``", "$"}) {
    load("one\n\ntwo");
    page->moveCursor(QTextCursor::End);
    type(mark);
    // Same cursor, same pending glyphs, same document, different edit.
    auto other = page->document()->find("one");
    other.insertText("new");
    type(mark.size()==2 ? "`" : "x");
    check(!ed->editingFormula() && !Markdown::code(page->document()->lastBlock()) &&
          page->toPlainText()=="new\ntwo"+mark+(mark.size()==2 ? "`" : "x"),
          "a stale delimiter resumed history across a different edit");
  }
  load("");
  type("before$");
  commit("变量");
  check(ed->editingFormula() && input->toPlainText()=="变量", "formula via IME");
  QTest::keyClick(input, Qt::Key_Escape);
  check(page->toPlainText()=="before" && !ed->editingFormula(), "cancel typed formula");
  page->undoWithCursor();
  check(!page->toPlainText().contains('$'), "cancel never restores a stray dollar");
  load("");
  type("$x");
  QTest::keyClick(input, Qt::Key_Escape);
  check(!page->history.canUndo(),"cancel typed formula leaves no empty undo");
  type("`x`");
  page->undoWithCursor();
  check(page->toPlainText().isEmpty() && !page->history.canUndo(),"undo inline without opening delimiter");
  load("");
  type("```");
  page->undoWithCursor();
  check(page->toPlainText().isEmpty() && !Markdown::code(page->textCursor().block()) &&
        !page->history.canUndo(), "undo fence without backticks");
  load("");
  type("a$x");
  check(input->isVisible() && input->toPlainText() == "x" && page->toPlainText()=="a", "start math");
  type("^2$b");
  auto doc = page->document();
  check(!input->isVisible() && Markdown::write(doc, true) == "a$x^2$b", "commit inline");
  const auto original = doc->size();
  auto *panel = page->findChild<QFrame *>("formulaPanel");
  auto formulaImage = [&] {
    QTextCursor at(doc);
    at.setPosition(1);
    at.setPosition(2, QTextCursor::KeepAnchor);
    const auto box = page->formulaFrame(1, at.charFormat().toImageFormat()).toAlignedRect();
    if (panel->isVisible()) {
      check(panel->y() > box.bottom() && panel->y() <= box.bottom()+4, "input just below formula");
      check(panel->x() == page->cursorRect(QTextCursor(doc)).left(), "input aligned to text column");
    }
    // The insertion caret can occupy either edge pixel on Windows.
    return page->viewport()->grab(box.adjusted(1,0,-1,0)).toImage();
  };
  const auto ink = formulaImage();
  QTest::keyClick(page, Qt::Key_Left);
  passAndOpenFormula(page, Qt::Key_Left);
  check(input->isVisible() && input->textCursor().atStart(), "double-click opens formula");
  input->moveCursor(QTextCursor::End);
  check(formulaImage() == ink, "original inline formula remains visible");
  type("+z");
  check(formulaImage() == ink, "draft leaves formula pixels unchanged");
  const auto shots = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  if (!shots.isEmpty())
    d.grab().save(QDir(shots).filePath("formula-panel.png"));
  std::cerr << original.width() << "x" << original.height() << " -> " << doc->size().width()
            << "x" << doc->size().height() << " md=" << Markdown::write(doc, true).toStdString() << '\n';
  check(doc->size() == original && Markdown::write(doc, true) == "a$x^2$b", "virtual edit");
  QTest::keyClick(input, Qt::Key_Right);
  check(!input->isVisible() && page->textCursor().position() == 2 &&
            Markdown::write(doc, true) == "a$x^2+z$b", "exit right");
  check(formulaImage() != ink, "commit updates visible formula");
  page->undoWithCursor();
  check(Markdown::write(doc, true) == "a$x^2$b", "one undo");
  QTextCursor c(doc);
  c.setPosition(1);
  page->setTextCursor(c);
  passAndOpenFormula(page, Qt::Key_Right);
  check(input->isVisible() && input->textCursor().atStart(), "double-click after passing math from the left");
  QTest::keyClick(input, Qt::Key_Left);
  check(!input->isVisible() && page->textCursor().position() == 1, "exit left");
  QTest::keyClick(page, Qt::Key_Right, Qt::ShiftModifier);
  check(!input->isVisible() && page->textCursor().hasSelection(), "selection skips editor");
  load("");
  type("$$");
  check(input->isVisible() && input->toPlainText().isEmpty(), "display opening");
  type("x+y$");
  check(input->isVisible(), "pending display close");
  type("$end");
  check(!input->isVisible() && Markdown::write(page->document(), true).contains("$$\nx+y\n$$") &&
            page->textCursor().block().text() == "end", "display close");
  load("beforeafter");
  auto mid = page->textCursor();
  mid.setPosition(6);
  page->setTextCursor(mid);
  type("$$x$$");
  check(page->document()->blockCount()==3 && page->document()->begin().text()=="before" &&
        page->document()->lastBlock().text()=="after" &&
        page->document()->begin().next().text()==QString(QChar::ObjectReplacementCharacter),
        "split display at insertion position");
  load("");
  type("a$x");
  QTest::qWait(500);
  check(ed->editingFormula() && input->toPlainText()=="x", "debounce never closes input");
  type("\\$");
  check(ed->editingFormula() && input->toPlainText()=="x\\$", "escaped close");
  input->setPlainText("x+1");
  QToolButton *sourceMode = nullptr;
  for (auto *button : d.findChildren<QToolButton *>())
    if (button->toolTip()=="源码")
      sourceMode=button;
  check(sourceMode, "source button");
  sourceMode->click();
  app.processEvents();
  check(!ed->editingFormula() && ed->findChild<QMarkdownTextEdit *>()->toPlainText().contains("a$x+1$"),
        "source switch commits draft");
  sourceMode->click();
  app.processEvents();
  page->moveCursor(QTextCursor::End);
  passAndOpenFormula(page, Qt::Key_Left);
  check(input->isVisible(), "reenter after source switch");
  type("+2");
  QTest::keyClick(input, Qt::Key_Escape);
  check(Markdown::write(page->document(),true)=="a$x+1$", "cancel restores original");
  // The formula starts at the lower right, where a child placed at the
  // caret without panning would leave the input and buttons clipped.
  load(QString("line\n").repeated(65) + "edge $v$");
  page->setSideLayout(480, 32);
  page->moveCursor(QTextCursor::End);
  page->setAlignment(Qt::AlignRight);
  page->ensureCursorVisible();
  app.processEvents();
  auto edge = page->textCursor();
  edge.movePosition(QTextCursor::PreviousCharacter);
  const auto originalSize = page->document()->size();
  const int oldMax = page->horizontalScrollBar()->maximum();
  passAndOpenFormula(page, Qt::Key_Left);
  auto visibleAtEdge = [&] {
    app.processEvents();
    auto object=edge;
    object.movePosition(QTextCursor::NextCharacter,QTextCursor::KeepAnchor);
    const auto frame=page->formulaFrame(edge.position(),object.charFormat().toImageFormat());
    const int side=qMax(32,(page->viewport()->width()-480)/2);
    const QRect screen=page->screen()->availableGeometry();
    const QRect visible(page->viewport()->mapFromGlobal(screen.topLeft()), screen.size());
    const auto area=page->viewport()->rect().adjusted(side,0,-side,0).intersected(visible);
    if (!area.contains(panel->geometry()))
      std::cerr<<"area "<<area.x()<<","<<area.y()<<" "<<area.width()<<"x"<<area.height()
               <<" panel "<<panel->x()<<","<<panel->y()<<" "<<panel->width()<<"x"<<panel->height()<<"\n";
    check(panel->isVisible() && panel->x()==area.left() && area.contains(panel->geometry()) &&
          frame.top() >= area.top() && panel->y() >= frame.bottom() &&
          page->horizontalScrollBar()->maximum()==oldMax,"inline panel below right-aligned formula within margins");
    check(page->viewport()->rect().contains(panel->geometry()), "panel fully visible");
  };
  visibleAtEdge();
  check(page->document()->size()==originalSize,"no layout shift while panning");
  input->moveCursor(QTextCursor::End);
  type("+delta");
  visibleAtEdge();
  auto command = [&](QString name) {
    for (auto *a : d.findChildren<QAction *>())
      if (a->text()==name && a->isEnabled()) {
        a->trigger();
        return;
      }
    check(false,"enabled formula history action");
  };
  command("撤销");
  check(input->toPlainText()=="v" && ed->editingFormula(),"formula undo isolated");
  command("重做");
  check(input->toPlainText()=="v+delta","formula redo isolated");
  command("全选");
  check(input->textCursor().selectedText()=="v+delta" && !page->textCursor().hasSelection(),
        "menu selects only formula input");
  QAction *bold = nullptr;
  for (auto *action : d.findChild<QToolBar *>("formatToolbar")->actions())
    if (action->text() == "加粗")
      bold = action;
  check(bold && !bold->isEnabled() && d.findChild<QToolButton *>("firstColumnVisible")->isEnabled(),
        "formula editing disables body formatting but keeps navigation");
  command("剪切");
  check(input->toPlainText().isEmpty() && app.clipboard()->text()=="v+delta" &&
        page->toPlainText().endsWith(QChar::ObjectReplacementCharacter),"cut inside formula only");
  command("粘贴");
  QTest::keyClick(input,Qt::Key_A,Qt::ControlModifier);
  command("复制");
  check(input->textCursor().selectedText()=="v+delta" && app.clipboard()->text()=="v+delta" &&
        !page->textCursor().hasSelection(), "inner copy stays local");
  QTest::keyClick(input, Qt::Key_Plus, Qt::ControlModifier);
  visibleAtEdge();
  input->setPlainText(QString(1500,'x'));
  visibleAtEdge();
  check(input->document()->begin().layout()->lineCount()>1,"long draft wraps at text margin");
  const auto codeMode=codeWrapMode();
  QTest::keyClick(input,Qt::Key_Z,Qt::AltModifier);
  visibleAtEdge();
  check(input->document()->begin().layout()->lineCount()==1 && input->horizontalScrollBar()->isVisible() &&
        codeWrapMode()==codeMode,"Alt+Z scrolls long formula without changing block wrap");
  QTest::keyClick(input,Qt::Key_Z,Qt::AltModifier);
  visibleAtEdge();
  check(input->document()->begin().layout()->lineCount()>1 && !input->horizontalScrollBar()->isVisible(),
        "Alt+Z restores formula wrap");
  QTest::keyClick(input,Qt::Key_Escape);
  app.processEvents();
  check(page->horizontalScrollBar()->maximum()==oldMax && page->document()->size()==originalSize,
        "cancel restores original scroll range");
  check(bold->isEnabled(),"body tools restored");
  load("left $x+y$ right");
  auto at = [&](int pos) {
    QTextCursor cursor(page->document());
    cursor.setPosition(pos);
    return page->cursorRect(cursor).center();
  };
  auto *view = page->viewport();
  QTest::mousePress(view,Qt::LeftButton,Qt::NoModifier,at(1));
  QTest::mouseMove(view,(at(5)+at(6))/2);
  QTest::mouseMove(view,at(10));
  QTest::mouseRelease(view,Qt::LeftButton,Qt::NoModifier,at(10));
  check(!input->isVisible() && page->textCursor().selectedText().contains(QChar::ObjectReplacementCharacter),
        "drag across formula selects the object without entering");
  QTest::mouseClick(view,Qt::LeftButton,Qt::NoModifier,at(1));
  QTest::mouseClick(view,Qt::LeftButton,Qt::ShiftModifier,at(9));
  check(!input->isVisible() && page->textCursor().selectedText().contains(QChar::ObjectReplacementCharacter),
        "shift click across formula");
  page->moveCursor(QTextCursor::End);
  for (int i=0; i<8; ++i)
    QTest::keyClick(page,Qt::Key_Left,Qt::ShiftModifier);
  check(!input->isVisible() && page->textCursor().selectedText().contains(QChar::ObjectReplacementCharacter),
        "reverse shift selection passes formula");
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  check(!input->isVisible() && page->textCursor().selectedText()==page->toPlainText(),
        "body select all keeps formula closed");
  const auto hit = (at(5)+at(6))/2;
  QTest::mouseClick(view,Qt::LeftButton,Qt::NoModifier,hit);
  QTest::mouseDClick(view,Qt::LeftButton,Qt::NoModifier,hit);
  app.processEvents();
  check(input->isVisible() && !page->textCursor().hasSelection(), "enter clears outer selection");
  auto *inside = input->viewport();
  QTest::mousePress(inside,Qt::LeftButton,Qt::NoModifier,QPoint(4,9));
  QTest::mouseMove(inside,QPoint(inside->width()+40,9));
  QTest::mouseRelease(inside,Qt::LeftButton,Qt::NoModifier,QPoint(inside->width()+40,9));
  check(input->textCursor().hasSelection() && !page->textCursor().hasSelection(),
        "drag out from inside never selects body");
  page->selectAll();
  check(!ed->editingFormula() && !input->textCursor().hasSelection() &&
        page->textCursor().selectedText()==page->toPlainText(), "body selection closes layer");
  load("left $x$");
  QTest::mouseDClick(view, Qt::LeftButton, Qt::NoModifier, at(6)+QPoint(45,0));
  check(!ed->editingFormula(), "double click in whitespace after formula stays in body");
  page->setTextCursor(page->document()->find("left"));
  command("行内公式");
  check(input->isVisible() && !page->textCursor().hasSelection(), "replace selection without leaking it");
  QTest::keyClick(input,Qt::Key_Escape);
  check(page->textCursor().selectedText()=="left", "cancel restores replacement selection");
  load("`code`");
  page->moveCursor(QTextCursor::End);
  auto *mime = new QMimeData;
  mime->setText("text");
  mime->setHtml("<b style='font-size:40pt'>text</b>");
  QApplication::clipboard()->setMimeData(mime);
  page->pasteRich();
  check(page->document()->find("text").charFormat().fontFixedPitch() &&
            page->document()->find("text").charFormat().fontPointSize() != 40, "literal paste");
  return 0;
}
} // namespace typed_markup_probe
