#define main appMain
#include "main.cpp"
#undef main
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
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
 std::cerr<<"ok\n";return 0;
}
