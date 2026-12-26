#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace default_css_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 // typed default text
 ed->load("","");page->setTextCursor(QTextCursor(page->document()));page->setFocus();app.processEvents();
 for(QChar ch:QString("Hello 中文测试 123")){QKeyEvent e(QEvent::KeyPress,0,Qt::NoModifier,QString(ch));QApplication::sendEvent(page,&e);app.processEvents();}
 QString md=Markdown::write(page->document());
 std::cerr<<"typed md=["<<md.toStdString()<<"]\n";
 req(!md.contains("style=")&&!md.contains("<span")&&!md.contains("<p "),"typed default no css/html");
 req(md.contains("Hello 中文测试 123"),"typed text preserved");
 // rich roundtrip default formatting
 ed->load("# 标题\n\n正文 **粗体** 和 *斜体* 以及 ~~删除~~ 和 `code`\n\n1. 第一项\n2. 第二项\n\n- 无序号\n\n| A | B |\n|---|---|\n| 1 | 2 |\n\n$$\nx^2\n$$\n","");page->reflowLayout();app.processEvents();
  QString rich=RichDocument::write(page->document());
  req(Markdown::write(page->document(),true).contains("**粗体**"),"pure markdown preserves emphasis");
 req(!rich.isEmpty(),"rich written");
 ed->load("",rich);page->reflowLayout();app.processEvents();
 md=Markdown::write(page->document());
 std::cerr<<"rich roundtrip md:\n"<<md.toStdString()<<"\n";
 req(!md.contains("style=")&&!md.contains("<span")&&!md.contains("<li style")&&!md.contains("<p "),"rich default roundtrip no css/html");
 req(md.contains("# 标题")&&md.contains("**粗体**")&&md.contains("*斜体*")&&md.contains("~~删除~~")&&md.contains("`code`"),"rich roundtrip markdown syntax");
  req(md.contains("1.  ")||md.contains("1. "),"list markdown");
  QComboBox *size = nullptr;
  for (auto *combo : d.findChildren<QComboBox *>())
    if (combo->isEditable() && combo->findText("10.5") >= 0)
      size = combo;
  req(size && size->itemText(0) == "<默认>", "default size option");
  auto choose = [&](const QString &value) {
    size->setCurrentText(value);
    QTest::keyClick(size->lineEdit(), Qt::Key_Return);
    app.processEvents();
  };
  ed->setPureMarkdownMode(false);
  ed->load("# One\n\n## Two\n\n正文 **粗体**\n\n- 列表", {});
  QTest::keyClick(page, Qt::Key_Plus, Qt::ControlModifier);
  page->selectAll();
  choose("24");
  req(Markdown::write(page->document()).contains("font-size:"), "custom size written");
  size->setCurrentIndex(0);
  size->activated(0);
  app.processEvents();
  auto checkSizes = [&] {
    auto *doc = page->document();
    const auto bodySize = page->viewpoint().displayFont().pointSizeF();
    req(bodySize > 11, "zoomed");
    req(qAbs(page->viewpoint().displayFormat(doc->find("One")).fontPointSize() - 2 * bodySize) < 0.01 &&
        qAbs(page->viewpoint().displayFormat(doc->find("Two")).fontPointSize() - 1.6 * bodySize) < 0.01,
        "each heading inherits its own level");
    req(!doc->find("正文").charFormat().hasProperty(QTextFormat::FontPointSize) &&
        !doc->find("列表").charFormat().hasProperty(ZoomMeta::PointSize) &&
        doc->find("粗体").charFormat().fontWeight() >= QFont::Bold, "body inherits, bold preserved");
    req(!Markdown::write(doc).contains("font-size:"), "no CSS size after reset");
  };
  checkSizes();
  page->undoWithCursor();
  req(Markdown::write(page->document()).contains("font-size:"), "undo size reset");
  page->redoWithCursor();
  checkSizes();
  rich = RichDocument::write(page->document());
  req(!rich.contains("font-size:"), "computed sizes omitted from cache CSS");
  ed->load(Markdown::write(page->document()), rich);
  checkSizes();
  ed->load("## 标题 $x$ `abc`\n\n正文 $y$\n\n```\ncode 代码\n```", {});
  page->selectAll();
  choose("24");
  auto fontOptions = [&] {
    for (auto *action : d.findChildren<QAction *>())
      if (action->text() == "字体和字号") {
        action->trigger();
        return;
      }
    req(false, "font options");
  };
  QTimer::singleShot(0, [&] {
    auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
    req(dialog, "selection font options");
    for (auto *check : dialog->findChildren<QCheckBox *>())
      if (check->text() == "<默认>")
        check->click();
    for (auto *button : dialog->findChildren<QPushButton *>())
      if (button->text() == "保存") {
        button->click();
        return;
      }
    req(false, "save selection settings");
  });
  fontOptions();
  auto checkSpecial = [&] {
    app.processEvents();
    auto *doc = page->document();
    const double body = page->viewpoint().displayFont().pointSizeF();
    int formulas = 0;
    for (auto b = doc->begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment().charFormat();
        if (!FormulaMeta::isFormula(f))
          continue;
        ++formulas;
        QTextCursor at(b);
        at.setPosition(it.fragment().position());
        const auto shown = page->viewpoint().windowed() ? page->viewpoint().displayFormat(at) : f;
        req(f.boolProperty(FontMeta::AutoSize) && FormulaMeta::isFormula(shown), "formula retains size inheritance");
        req(qAbs(FormulaMeta::displayFontSize(shown, page->viewpoint().displayZoom()) -
                 (b.blockFormat().headingLevel() ? 1.6 : 1.0) * body) < 0.01, "formula inherits block size");
      }
    req(formulas == 2, "both formulas");
    req(qAbs(page->viewpoint().displayFormat(doc->find("abc")).fontPointSize() - 1.6 * body) < 0.01,
        "inline code follows heading");
    const auto blockSize = page->viewpoint().displayFormat(doc->find("code")).fontPointSize();
    req(blockSize == 0 || qAbs(blockSize - body) < 0.01, "fenced code follows body");
    req(!Markdown::write(doc).contains("font-size:"), "dialog resets selection sizes");
  };
  checkSpecial();
  const auto saved = Markdown::write(page->document());
  rich = RichDocument::write(page->document());
  page->moveCursor(QTextCursor::Start);
  QTimer::singleShot(0, [&] {
    auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
    req(dialog, "global font options");
    dialog->findChild<QDoubleSpinBox *>()->setValue(15);
    dialog->accept();
  });
  fontOptions();
  req(page->document()->defaultFont().pointSizeF() >= 15, "changed global size");
  checkSpecial();
  ed->load(saved, rich);
  checkSpecial();
  ed->load(saved, {});
  checkSpecial();
  ed->load("<span style=\"font-size:23px;color:#ab1234;--x:'a;b';letter-spacing:2px\">AB</span>", {});
  page->setTextCursor(page->document()->find("A"));
  choose("<默认>");
  const auto first = page->document()->find("A").charFormat();
  req(!first.hasProperty(QTextFormat::FontPixelSize) && !first.hasProperty(QTextFormat::FontPointSize) &&
      !first.stringProperty(InlineMeta::ExtraCss).contains("font-size") &&
      first.stringProperty(InlineMeta::ExtraCss).contains("--x:'a;b'") &&
      first.stringProperty(InlineMeta::ExtraCss).contains("letter-spacing") &&
      first.foreground().color() == QColor("#ab1234"), "remove only selected font size");
  req(page->document()->find("B").charFormat().stringProperty(InlineMeta::ExtraCss).contains("font-size"),
      "adjacent CSS preserved");
  page->moveCursor(QTextCursor::End);
  choose("<默认>");
  QTest::keyClicks(page, "C");
  const auto typed = page->document()->find("C").charFormat();
  req(!typed.hasProperty(QTextFormat::FontPixelSize) && !typed.hasProperty(QTextFormat::FontPointSize) &&
      !typed.stringProperty(InlineMeta::ExtraCss).contains("font-size"), "subsequent typing inherits");
  ed->load("前文 **粗体** abc\n\n第二段 尾部", {});
  d.activateWindow();
  page->setFocus();
  req(QTest::qWaitFor([&]{ return page->hasFocus(); }), "active keyboard window");
  QTest::keyClick(page, Qt::Key_0, Qt::ControlModifier);
  req(qFuzzyCompare(page->viewpoint().displayZoom(), 1.0), "reset before setting sizes");
  page->setTextCursor(page->document()->find("粗体"));
  choose("24");
  page->setTextCursor(page->document()->find("第二段"));
  choose("13.5");
  QTest::keyClick(page, Qt::Key_Plus, Qt::ControlModifier);
  auto selection = page->document()->find("粗体");
  selection.setPosition(page->document()->find("第二段").selectionEnd(), QTextCursor::KeepAnchor);
  page->setTextCursor(selection);
  QTest::keyClick(page, Qt::Key_C, Qt::ControlModifier);
  const auto copyZoom = page->viewpoint().displayZoom();
  ed->load("替换这里。", {});
  QTest::keyClick(page, Qt::Key_Plus, Qt::ControlModifier);
  page->setTextCursor(page->document()->find("这里"));
  QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
  auto pastedSizes = [&] {
    app.processEvents();
    auto *doc = page->document();
    const auto zoom = page->viewpoint().displayZoom();
    req(zoom > copyZoom && copyZoom > 1 && doc->find("粗体").charFormat().fontWeight() >= QFont::Bold,
        "zoomed rich paste");
    auto verify = [&](const QString &text, double pt) {
      const auto f = doc->find(text).charFormat();
      req(qAbs(ZoomMeta::basePointSize(f) - pt) < 0.01, "paste preserves explicit size");
      req(qAbs(page->viewpoint().displayFormat(doc->find(text)).fontPointSize() - pt * zoom) < 0.01, "pasted size uses destination zoom");
    };
    verify("粗体", 24);
    verify("第二段", 13.5);
    req(!doc->find("abc").charFormat().hasProperty(QTextFormat::FontPointSize), "default remains inherited");
  };
  pastedSizes();
  page->undoWithCursor();
  req(page->toPlainText() == "替换这里。", "undo rich paste");
  page->redoWithCursor();
  pastedSizes();
  ed->load(Markdown::write(page->document()), RichDocument::write(page->document()));
  pastedSizes();
  ed->load("", {});
  ed->showSource(true);
  auto *source = ed->findChild<QMarkdownTextEdit *>();
  QTest::keyClick(source, Qt::Key_V, Qt::ControlModifier);
  req(source->toPlainText().contains("font-size:24pt") && source->toPlainText().contains("font-size:13.5pt"),
      "rich selection pasted into source keeps explicit sizes");
  ed->showSource(false);
  pastedSizes();
  const double collision = page->document()->defaultFont().pointSizeF();
  ed->load("A<span style=\"font-size:" + QString::number(collision) + "pt\">B</span>C", {});
  page->setTextCursor(page->document()->find("B"));
  page->copyRich();
  page->moveCursor(QTextCursor::End);
  page->pasteRich();
  req(qAbs(ZoomMeta::basePointSize(page->textCursor().charFormat()) - collision) < 0.01,
      "explicit size matching the view's default survives same-page paste");
 std::cerr<<"ok\n";return 0;
}
} // namespace default_css_probe
