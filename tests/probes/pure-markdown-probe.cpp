#include "tests/probe.h"
#include "tests/testfonts.h"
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
 QToolButton*mdBtn=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->text()=="Markdown")mdBtn=b;
 req(mdBtn!=nullptr,"Markdown text toggle exists");
 auto center = [](QWidget *button) {
   const auto image=button->grab().toImage();
   int top=image.height(), bottom=-1;
   for(int y=0;y<image.height();++y)
     for(int x=0;x<image.width();++x)
       if(qGray(image.pixel(x,y))<105) {
         top=qMin(top,y);
         bottom=qMax(bottom,y);
       }
   req(bottom>=top,"toolbar label rendered");
   return button->y()+(top+bottom+1)/(2*image.devicePixelRatio());
 };
 auto aligned = [&] {
   auto *percent=d.findChild<QLineEdit*>("zoomPercent");
   const auto label=center(mdBtn), icon=center(mode), zoom=center(percent);
   std::cerr<<"Markdown="<<label<<" icon="<<icon<<" percent="<<zoom<<"\n";
   req(qAbs(label-icon)<=1 && qAbs(label-zoom)<=1,"Markdown centered with zoom and source");
 };
 aligned();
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
 req(src->toPlainText().contains("<span"),"normal mode uses span");
 mode->click();app.processEvents();
 mdBtn->click();app.processEvents();
 aligned();
 std::cerr<<"pure pref="<<preferences().value("pureMarkdown").toBool()<<" disabled family="<<(d.findChildren<QComboBox*>().size()>0)<<"\n";
 // formatting actions disabled check: find 下划线 action
 for(auto*a:d.findChildren<QAction*>())if(a->text()=="下划线")req(!a->isEnabled(),"underline disabled in pure mode");
 // source mode pure
 mode->click();app.processEvents();
 QString pureSrc=src->toPlainText();
 std::cerr<<"pure source=["<<pureSrc.toStdString()<<"]\n";
 req(!pureSrc.contains("<span")&&!pureSrc.contains("style=")&&!pureSrc.contains("<!--guidance-"),"no css/html tags");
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
  req(Markdown::code(page->document()->begin()),"pure source paste recognized");
  req(!ed->currentMarkdown().contains("style="),"pure source without web CSS");
  ed->load("![](a.png) ![a&#124;b&#93;](b.png)\n\n`![](c.png)`\n\n```text\n![](d.png)\n```\n","");
  const auto loaded=page->toPlainText();
  req(loaded.count(QChar::ObjectReplacementCharacter)==2&&loaded.contains("![](c.png)")&&
      loaded.contains("![](d.png)"),"empty and escaped image labels, literal code");
 std::cerr<<"ok\n";return 0;
}
} // namespace pure_markdown_probe
