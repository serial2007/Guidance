#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace pure_markdown_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 const TestFonts fonts;fonts.apply();preferences().setValue("pureMarkdown",false);
 QString dir=data.path()+"/store";QDir().mkpath(dir);NotebookWindow d(dir);req(d.start(),"start");d.setMinimumSize(1550,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());auto*src=ed->findChild<QMarkdownTextEdit*>();
 QToolButton*mode=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->isCheckable()&&b->toolTip()=="源码")mode=b;
 auto *mdBtn=d.findChild<QToolButton*>("markdownModeButton");
 auto *status=d.findChild<QLabel*>("editorStatus");
 req(mdBtn && mdBtn->text()=="默认视图" && mdBtn->parentWidget()==status->parentWidget() &&
     mdBtn->x()>status->x() && mdBtn->geometry().intersects(status->geometry().adjusted(0,0,d.width(),0)),
     "view toggle at right of status row");
 auto paragraphs = [&](int current, int total) {
   app.processEvents();
   req(status->text().trimmed().startsWith(QString("第 %1/%2 段").arg(current).arg(total)),
       "status paragraph position and total must follow the active document");
 };
 ed->load("one", {});
 page->moveCursor(QTextCursor::End);
 paragraphs(1, 1);
 QTest::keyClick(page, Qt::Key_Return);
 paragraphs(2, 2);
 QTest::keyClick(page, Qt::Key_Backspace);
 paragraphs(1, 1);
 page->undoWithCursor();
 paragraphs(2, 2);
 ed->load("alpha\n\nbeta\n\ngamma", {});
 paragraphs(1, 3);
 mode->click();
 paragraphs(1, 5);
 // Removing a line break can change the total without moving the cursor.
 QTextCursor lineEnd(src->document()->begin());
 lineEnd.movePosition(QTextCursor::EndOfBlock);
 ed->setEditingCursor(lineEnd);
 QTest::keyClick(src, Qt::Key_Delete);
 paragraphs(1, 4);
 QTest::keyClick(src, Qt::Key_Z, Qt::ControlModifier);
 paragraphs(1, 5);
 mode->click();
 paragraphs(1, 3);
 const auto shots=qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
 if(!shots.isEmpty())
   d.findChild<QToolBar*>("zoomToolbar")->grab().save(QDir(shots).filePath("zoom-toolbar.png"));
 // create rich formatted content through editor load + format operations
 ed->load("**bold** *italic* `code`\n\n正文 abc\n","");app.processEvents();
 // apply CSS-style formats to doc
 {QTextCursor c(page->document());QTextCursor all(page->document());all.select(QTextCursor::Document);QTextCharFormat f;f.setForeground(Qt::red);f.setBackground(Qt::yellow);f.setFontUnderline(true);f.setFontPointSize(18);f.setFontFamilies({fonts.primary});all.mergeCharFormat(f);page->setTextCursor(all);}
 app.processEvents();
 // normal mode source has spans/CSS
 mode->click();app.processEvents();
 std::cerr<<"normal source=["<<src->toPlainText().toStdString()<<"]\n";
 const auto fullSource = src->toPlainText();
 req(src->toPlainText().contains("<span"),"normal mode uses span");
 mode->click();app.processEvents();
 QTest::mouseClick(mdBtn,Qt::RightButton);app.processEvents();
 req(mdBtn->text()=="Markdown" && ed->isPureMarkdown() && !mdBtn->isChecked() && !mdBtn->isDown(),
     "right click toggles view without latched appearance");
 mdBtn->click();app.processEvents();
 req(mdBtn->text()=="默认视图" && !ed->isPureMarkdown(),"left click returns to default");
 mdBtn->click();app.processEvents();
 std::cerr<<"pure pref="<<preferences().value("pureMarkdown").toBool()<<" disabled family="<<(d.findChildren<QComboBox*>().size()>0)<<"\n";
 // formatting actions disabled check: find 下划线 action
 for(auto*a:d.findChildren<QAction*>())if(a->text()=="下划线")req(!a->isEnabled(),"underline disabled in pure mode");
 // source mode pure
 mode->click();app.processEvents();
 QString pureSrc=src->toPlainText();
 std::cerr<<"pure source=["<<pureSrc.toStdString()<<"]\n";
 req(pureSrc==fullSource,"Markdown mode exposes original source");
 src->selectAll();
 auto before=src->textCursor();
 mdBtn->click();mdBtn->click();app.processEvents();
 req(src->toPlainText()==fullSource && src->textCursor().position()==before.position() &&
     src->textCursor().anchor()==before.anchor(),"switch preserves raw selection");
  req(pureSrc.contains("**bold**")||pureSrc.contains("*italic*")||pureSrc.contains("bold")||pureSrc.contains("italic"),"keeps markdown text");
  mode->click();app.processEvents();
  auto paste=[&](QString plain,QString html){
    ed->load("","");
    auto *mime=new QMimeData;
    mime->setText(plain);mime->setHtml(html);
    QApplication::clipboard()->setMimeData(mime);
    page->pasteRich();app.processEvents();
  };
  paste("网页内容","<p style='background:blue;color:red;font-size:47pt'>网页内容</p>");
  auto text=page->document()->find("网页内容");
  req(!text.isNull() && text.charFormat().fontPointSize()!=47 &&
      text.charFormat().foreground().color()!=Qt::red &&
      text.charFormat().background().color()!=Qt::blue,"web CSS stripped on insertion");
  paste("# Title\n\n- $x^2$","<span style='font-size:47pt'># Title<br>- $x^2$</span>");
  req(page->document()->begin().blockFormat().headingLevel()==1,"pure heading");
  bool mathList=false;
  for(auto b=page->document()->begin();b.isValid();b=b.next())
    for(auto it=b.begin();!it.atEnd();++it)
      if(b.textList()&&FormulaMeta::isFormula(it.fragment().charFormat()))mathList=true;
  req(mathList,"pure list and formula");
  paste("def f(x):\n    return x + 1\n","<pre style='color:red'>def f(x):\n    return x + 1</pre>");
  for (auto b=page->document()->begin(); b.isValid(); b=b.next())
    req(!Markdown::code(b),"preformatted HTML does not create a Markdown fence");
  req(!ed->currentMarkdown().contains("```") && page->toPlainText().contains("return x + 1"),
      "unfenced source remains readable");
   req(!ed->currentMarkdown().contains("style="),"pure source without web CSS");
   ed->load("![small|90](a.png) ![large|300x200](b.png) ![fit](c.png)", "");
   const auto sizes=Markdown::write(page->document(),true);
   req(sizes.contains("small|90]") && sizes.contains("large|300x200]") && sizes.contains("![fit]"),
       "explicit image dimensions survive Markdown export");
  ed->load("![](a.png) ![a&#124;b&#93;](b.png)\n\n`![](c.png)`\n\n```text\n![](d.png)\n```\n","");
  const auto loaded=page->toPlainText();
  req(loaded.count(QChar::ObjectReplacementCharacter)==2&&loaded.contains("![](c.png)")&&
      loaded.contains("![](d.png)"),"empty and escaped image labels, literal code");
 std::cerr<<"ok\n";return 0;
}
} // namespace pure_markdown_probe
