#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace format_painter_probe {
static void check(bool ok, const char *why) {
  if (!ok) {
    std::cerr << "FAIL " << why << '\n';
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  preferences().setValue("fontSize", 11);
  const TestFonts fonts;
  fonts.apply();
  NotebookWindow notebook(root.path());
  check(notebook.start(), "start");
  notebook.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : notebook.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(notebook.findChild<QTextEdit *>());
  auto action = [&](const QString &name) -> QAction * {
    for (auto *a : notebook.findChildren<QAction *>())
      if (a->text() == name)
        return a;
    std::exit(2);
  };
  auto *brush = action("格式刷");
  auto *copy = action("复制格式");
  auto *paste = action("粘贴格式");
  QTextDocument *doc = nullptr;
  auto select = [&](const QString &name) {
    auto c = doc->find(name);
    check(!c.isNull(), "find text");
    page->setTextCursor(c);
    app.processEvents();
  };
  for (bool local : {false, true}) {
    const QString western = local ? fonts.otherLatin : fonts.latin;
    const QString sample = local
        ? QStringLiteral("<span style=\"--guidance-font-queue:%1;--guidance-english:%2\">中文A</span>")
              .arg(QString::fromLatin1(QUrl::toPercentEncoding(fonts.primary)),
                   QString::fromLatin1(QUrl::toPercentEncoding(western)))
        : QStringLiteral("中文A");
    ed->load(sample + "\n\n<span style=\"font-family:" + fonts.mono + "\">前输B入后</span>", {});
    doc = page->document();
    select(local ? "文" : "A");
    (local ? brush : copy)->trigger();
    select("输B入");
    if (local)
      QTest::mouseRelease(page->viewport(), Qt::LeftButton, Qt::NoModifier, page->cursorRect().center());
    else
      paste->trigger();
    auto verify = [&] {
      for (const auto &ch : {"输", "B", "入"}) {
        const auto f = doc->find(ch).charFormat();
        check(f.fontFamilies().toStringList() == QStringList{QString(ch) == "B" ? western : fonts.primary} &&
              FontMeta::hasQueue(f) == local && FontMeta::inheritedFamily(f) != local,
              "paint resolves each target script with the original family source");
      }
      check(doc->find("前").charFormat().fontFamilies().toStringList() == QStringList{fonts.mono} &&
            doc->find("后").charFormat().fontFamilies().toStringList() == QStringList{fonts.mono},
            "painting stays inside selection");
    };
    verify();
    app.processEvents();
    verify();
    const auto saved = ed->currentMarkdown();
    page->undoWithCursor();
    check(doc->find("B").charFormat().fontFamilies().toStringList() == QStringList{fonts.mono},
          "one undo restores mixed-script target");
    page->redoWithCursor();
    verify();
    ed->load(saved, {});
    doc = page->document();
    verify();
  }
  const QString span = "<span style=\"font-family:Yu Mincho;text-decoration:underline;font-weight:700\">";
  const QString old = "<ruby>" + span + "今日</span><rt style=\"font-size:8pt\">きょう</rt></ruby>" +
                      span + "の</span><ruby>" + span + "外</span><rt>がい</rt></ruby><ruby>" +
                      span + "勤</span><rt>きん</rt></ruby>" + span + " 　後</span>";
  ed->load(old, "");
  check(ed->currentMarkdown() == old, "opening keeps original markup");
  doc = page->document();
  const auto compact = Markdown::write(doc);
  check(compact.size() < old.size() / 2 && compact.count("font-family:Yu Mincho") == 1 && compact.count("<ruby>") == 3, "shared ruby style");
  ed->load(compact, "");
  doc = page->document();
  const auto today = doc->find("今日").charFormat();
  check(doc->toPlainText().trimmed() == "今日の外勤 　後" && today.fontUnderline() &&
        today.stringProperty(Ruby::Reading) == "きょう" && today.stringProperty(Ruby::Style).contains("8pt") &&
        doc->find("勤").charFormat().stringProperty(Ruby::Reading) == "きん" &&
        doc->find("の").charFormat().fontWeight() >= QFont::Bold &&
        Markdown::write(doc) == compact, "compact ruby round trip");
  ed->load("source\n\n```cpp\nint x;\nint y;\n```\n\n`inline` body $a+b$ ![test](photo.png)\n\n" + compact, "");
  doc = page->document();
  select("source");
  QTextCharFormat style;
  style.setFontFamilies({fonts.latin});
  style.setFontPointSize(18);
  style.setFontWeight(QFont::Bold);
  style.setBackground(Qt::yellow);
  style.setForeground(Qt::red);
  page->mergeCurrentCharFormat(style);
  check(brush->isEnabled() && copy->isEnabled(), "body is valid source");
  copy->trigger();
  for (auto name : {"int x;", "inline"}) {
    select(name);
    check(!brush->isEnabled() && !copy->isEnabled(), "no code source");
    const auto before = page->textCursor().charFormat();
    paste->trigger();
    app.processEvents();
    const auto applied=doc->find(name).charFormat();
    check(applied.fontWeight()>=QFont::Bold && applied.fontFixedPitch() &&
          applied.fontFamilies()==before.fontFamilies() &&
          Prose::Style(applied).points(0)==18, "painter applies effects without replacing code face");
    if (QString(name)=="inline")
      check(applied.background().color()==Qt::yellow && applied.foreground().color()==Qt::red,
            "inline code accepts ink");
    else
      check(applied.background()==before.background() && applied.foreground()==before.foreground(),
            "fence owns syntax colors");
    if (QString(name) == "int x;")
      check(doc->find("int y;").charFormat().fontPointSize() == 18, "whole code run");
    page->undoWithCursor();
    check(doc->find(name).charFormat() == before, "one undo");
  }
  bool formula = false, image = false;
  QList<int> objects;
  for (auto b = doc->begin(); b.isValid(); b = b.next())
    for (auto it = b.begin(); !it.atEnd(); ++it)
      if (it.fragment().charFormat().isImageFormat())
        objects << it.fragment().position();
  for (int pos : objects) {
    QTextCursor c(doc);
    c.setPosition(pos);
    c.setPosition(pos + 1, QTextCursor::KeepAnchor);
    page->setTextCursor(c);
    check(!copy->isEnabled() && !brush->isEnabled(), "no object source");
    auto before = c.charFormat();
    paste->trigger();
    auto after = c.charFormat();
    if (FormulaMeta::isFormula(before)) {
      formula = true;
      check(FormulaMeta::isFormula(after) && after.stringProperty(FormulaMeta::Source) == "a+b" &&
                after.doubleProperty(FormulaMeta::FontSize) == 18 &&
                after.background() == before.background(), "formula size only");
    } else {
      image = true;
      check(before == after, "image untouched");
    }
  }
  check(formula && image, "object coverage");
  select("source");
  brush->trigger();
  check(brush->isChecked(), "start painter");
  select("inline");
  QTest::mouseRelease(page->viewport(), Qt::LeftButton, Qt::NoModifier, page->cursorRect().center());
  app.processEvents();
  const auto code = doc->find("inline").charFormat();
  check(!brush->isChecked() && code.fontFixedPitch() && code.fontPointSize() == 18 &&
            code.background().color() == Qt::yellow && code.fontWeight()>=QFont::Bold, "mouse painter styles inline code");
  select("source");
  brush->trigger();
  select("今日の外勤");
  const auto group = doc->find("今日").charFormat().property(Ruby::Group);
  QTest::mouseRelease(page->viewport(), Qt::LeftButton, Qt::NoModifier, page->cursorRect().center());
  app.processEvents();
  const auto painted = doc->find("今日").charFormat();
  check(painted.background().color() == Qt::yellow && painted.property(Ruby::Group) == group &&
        painted.stringProperty(Ruby::Reading) == "きょう" && painted.stringProperty(Ruby::Style).contains("8pt") &&
        !doc->find("の").charFormat().hasProperty(Ruby::Reading) &&
        doc->find("外").charFormat().stringProperty(Ruby::Reading) == "がい", "paint keeps target ruby");
  page->undoWithCursor();
  check(doc->find("今日").charFormat().fontUnderline(), "undo painted ruby");
  select("body");
  paste->trigger();
  check(doc->find("body").charFormat().background().color() == Qt::yellow, "ordinary target");
  page->selectAll();
  check(!brush->isEnabled() && !copy->isEnabled(), "mixed source rejected");
  paste->trigger();
  check(doc->find("int x;").charFormat().fontFixedPitch() &&
            doc->find("inline").charFormat().fontFixedPitch(), "mixed target preserves code");
  auto snapshot = [&] {
    return QList<QTextCharFormat>{doc->find("int x;").charFormat(),
                                  doc->find("inline").charFormat()};
  };
  auto protectedText = snapshot();
  for (auto name : {"加粗", "斜体", "删除线", "下划线", "高亮", "文字颜色",
                    "上标", "下标", "清除选中格式", "无序列表", "有序列表", "引用",
                    "增加缩进", "两倍行距", "正文"}) {
    page->selectAll();
    const auto block = doc->find("int x;").blockFormat();
    action(name)->trigger();
    app.processEvents();
    const auto current=snapshot();
    check(current.first().background()==protectedText.first().background() &&
          current.first().foreground()==protectedText.first().foreground() &&
          doc->find("int x;").blockFormat()==block, name);
    for (int i=0;i<2;++i) {
      const auto &f=current.at(i);
      check(f.fontFixedPitch() && f.fontFamilies()==protectedText.at(i).fontFamilies(),name);
      if(QString(name)=="清除选中格式")
        check(f.fontWeight()==QFont::Normal && !f.fontItalic() && !f.fontUnderline() &&
              !f.fontStrikeOut() && f.verticalAlignment()==QTextCharFormat::AlignNormal,name);
      if(QString(name)=="上标") check(f.verticalAlignment()==QTextCharFormat::AlignSuperScript,name);
      if(QString(name)=="下标") check(f.verticalAlignment()==QTextCharFormat::AlignSubScript,name);
    }
    protectedText=current;
  }
  select("source");
  page->mergeCurrentCharFormat(style);
  notebook.activateWindow();
  page->setFocus();
  app.processEvents();
  QTest::keyClick(page, Qt::Key_C, Qt::ControlModifier | Qt::ShiftModifier);
  select("body");
  QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier | Qt::ShiftModifier);
  check(doc->find("body").charFormat().foreground().color() == Qt::red, "keyboard paste format");
  FormatPainterButton *button = nullptr;
  for (auto *w : notebook.findChildren<QToolButton *>())
    if ((button = dynamic_cast<FormatPainterButton *>(w)) && button->isVisible())
      break;
  check(button && button->isEnabled(), "painter button");
  QTest::mouseDClick(button, Qt::LeftButton);
  check(button->toolTip()=="格式刷" && brush->toolTip()=="格式刷", "short painter tooltip");
  for (const auto *name : {"inline", "int y;"}) {
    select(name);
    QTest::mouseRelease(page->viewport(), Qt::LeftButton, Qt::NoModifier, page->cursorRect().center());
    app.processEvents();
    const auto applied=doc->find(name).charFormat();
    check(brush->isChecked() && applied.fontFixedPitch() && applied.fontWeight()>=QFont::Bold &&
          (QString(name)=="inline" ? applied.foreground().color()==Qt::red :
           applied.foreground()==protectedText.first().foreground()), "locked painter respects code policy");
  }
  brush->trigger();
  check(!brush->isChecked(), "cancel locked painter");
  ed->setPureMarkdownMode(true);
  ed->load("1. origin\n\nfirst\nsecond\n\n`literal` $z$\n\n# header\n\nending\n\n> quote\n\nplain", "");
  doc = page->document();
  select("origin");
  style.setFontItalic(true);
  style.setFontStrikeOut(true);
  style.setFontUnderline(true);
  page->mergeCurrentCharFormat(style);
  check(brush->isEnabled() && copy->isEnabled() && paste->isEnabled() && button->isEnabled(),
        "Markdown painter enabled");
  brush->trigger();
  auto range = doc->find("first");
  range.setPosition(doc->find("second").selectionEnd(), QTextCursor::KeepAnchor);
  page->setTextCursor(range);
  const auto original = doc->find("first").charFormat();
  QTest::mouseRelease(page->viewport(), Qt::LeftButton, Qt::NoModifier, page->cursorRect().center());
  app.processEvents();
  auto checkNumbering = [&] {
    auto *numbering = doc->find("first").currentList();
    check(numbering && numbering == doc->find("second").currentList() &&
          numbering->format().style()==QTextListFormat::ListDecimal && numbering->count()==2,
          "paint decimal numbering as one independent list");
    const auto f=doc->find("first").charFormat();
    check(f.fontWeight()>=QFont::Bold && f.fontItalic() && f.fontStrikeOut(),
          "Markdown emphasis painted");
    check(f.fontFamilies()==original.fontFamilies() && f.fontPointSize()==original.fontPointSize() &&
          f.background()==original.background() && f.foreground()==original.foreground() &&
          f.fontUnderline()==original.fontUnderline(), "Markdown painter ignores CSS");
  };
  checkNumbering();
  page->undoWithCursor();
  check(!doc->find("first").currentList() && doc->find("first").charFormat()==original,
        "undo numbering and emphasis together");
  page->redoWithCursor();
  checkNumbering();
  select("literal");
  const auto literal = page->textCursor().charFormat();
  paste->trigger();
  const auto marked=doc->find("literal").charFormat();
  check(marked.fontFixedPitch() && marked.fontFamilies()==literal.fontFamilies() &&
        marked.fontWeight()>=QFont::Bold && marked.fontItalic() && marked.fontStrikeOut() &&
        marked.background()==literal.background() && !doc->find("literal").currentList() &&
        !copy->isEnabled(), "Markdown painter applies emphasis only");
  select("header");
  copy->trigger();
  select("ending");
  paste->trigger();
  check(doc->find("ending").blockFormat().headingLevel()==1, "paint Markdown heading");
  select("quote");
  copy->trigger();
  select("plain");
  paste->trigger();
  check(doc->find("plain").blockFormat().intProperty(QTextFormat::BlockQuoteLevel)==1,
        "paint Markdown quote");
  // Compare the live run at every position before asking for the
  // source. A row-wide "contains bold" check misses a shifted boundary.
  const auto effects=[](QTextDocument *document) {
    QList<int> result;
    for (auto b=document->begin();b.isValid();b=b.next()) {
      for (auto it=b.begin();!it.atEnd();++it) {
        const auto part=it.fragment();
        for (int i=0;i<part.length();++i) {
          auto f=part.charFormat();
          const int at=part.position()+i-b.position();
          for (const auto &overlay:b.layout()->formats())
            if (overlay.start<=at && at<overlay.start+overlay.length) f.merge(overlay.format);
          // Markdown edge spaces can sit outside emphasis. Compare text
          // exactly and ignore only the weight of an ASCII space.
          const bool bold=document->characterAt(part.position()+i)!=u' ' && f.fontWeight()>=QFont::Bold;
          result << int(bold)+2*f.fontItalic()+4*f.fontStrikeOut()+
              8*f.fontUnderline()+16*f.fontFixedPitch()+32*int(f.verticalAlignment());
        }
      }
      result << -1;
    }
    return result;
  };
  const auto verifyWire=[&] {
    app.processEvents();
    const auto live=effects(page->document());
    const auto text=page->document()->toPlainText();
    const auto wire=ed->currentMarkdown();
    QTextDocument fresh;
    Markdown::read(&fresh,wire);
    if (fresh.toPlainText()!=text || effects(&fresh)!=live) {
      qWarning()<<wire<<text<<live<<fresh.toPlainText()<<effects(&fresh);
      check(false,"live formatting differs from reopened source");
    }
    return wire;
  };
  for (const auto &input:QStringList{
           "**题目** **`data`** **依次含 `char x`。**", "**a `data` z**","**a `data`** z",
           "| A | B |\n|---|---|\n| **`data`** | **other** |",
           "before\n\n~~~cpp flag\nfirst\ndata\nlast\n~~~\n\nafter",
           "before\n\n~~~\ndata\n~~~\n\nafter",
           "| A | B |\n|---|---|\n| <pre><code class=\"language-cpp\">first&#10;data</code></pre> | other |"}) {
    ed->loadFile(input,{});ed->setPureMarkdownMode(false);
    doc=page->document();
    auto c=doc->find("data");
    check(!c.isNull(),"code payload");
    const bool fenced=Markdown::code(c.block());
    const int pos=c.selectionStart();
    c.setPosition(pos+3);c.setPosition(pos+2,QTextCursor::KeepAnchor);
    page->setTextCursor(c);app.processEvents();
    check(action("加粗")->isChecked()==!fenced,"selection reads code weight");
    action("加粗")->trigger();
    const auto wire=verifyWire();
    for (int i=0;i<4;++i) {
      c.setPosition(pos+1+i);
      check(c.charFormat().fontFixedPitch() && (c.charFormat().fontWeight()>=QFont::Bold)==fenced,
            "all or nothing code selection");
    }
    if (input.contains("flag")) check(wire.startsWith("before\n\n~~~cpp flag ") &&
       wire.endsWith("\nfirst\ndata\nlast\n~~~\n\nafter"),"only the opening attribute may change");
    if (fenced && !doc->find("first").isNull())
      check(doc->find("first").charFormat().fontWeight()>=QFont::Bold,"first fence row was skipped");
    check(ed->stepHistory(false) && ed->currentMarkdown()==input,"undo restores exact syntax");
  }
  for (const auto &v : QStringList{"!","&","&#65;","[x](y)","<b>"}) {
    ed->loadFile("**a**b",{});page->setFocus();
    auto pos=page->document()->find("a");
    pos.clearSelection();
    page->setTextCursor(pos);
    QMimeData text;
    text.setText(v);
    page->pasteMime(&text,WritingPage::Paste::Plain);
    check(page->document()->toPlainText()=="a"+v+"b","literal paste at bold edge");
    verifyWire();
  }
  for (auto typed:{"**a `data` z**","**a `data`** z","**a** `data` **z**"}) {
    ed->loadFile("",{});page->setFocus();QTest::keyClicks(page,typed);verifyWire();
  }
  for (auto input:{"**a**b","**a**`data`Z","**a** **`data`** **z**"}) {
    ed->loadFile(input,{});page->setFocus();
    auto c=page->document()->find("a");
    c.setPosition(c.selectionEnd()); page->setTextCursor(c);
    if (QString(input).contains("data")) QTest::keyClick(page,Qt::Key_Right);
    QTest::keyClicks(page,"`foo`");verifyWire();
  }
  return 0;
}
} // namespace format_painter_probe
