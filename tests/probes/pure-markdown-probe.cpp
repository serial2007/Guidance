#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("pureMarkdown",false);preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("englishFontOverride","Times New Roman");
 QString dir=data.path()+"/store";QDir().mkpath(dir);Diary d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());auto*src=static_cast<QMarkdownTextEdit*>(ed->findChild<QPlainTextEdit*>());
 QToolButton*mode=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->isCheckable()&&b->toolTip()=="源码")mode=b;
 QToolButton*mdBtn=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->text()=="Markdown")mdBtn=b;
 req(mdBtn!=nullptr,"Markdown text toggle exists");
 // create rich formatted content through editor load + format operations
 ed->load("**bold** *italic* `code`\n\n正文 abc\n","");app.processEvents();
 // apply CSS-style formats to doc
 {QTextCursor c(page->document());QTextCursor all(page->document());all.select(QTextCursor::Document);QTextCharFormat f;f.setForeground(Qt::red);f.setBackground(Qt::yellow);f.setFontUnderline(true);f.setFontPointSize(18);f.setFontFamilies({"宋体"});all.mergeCharFormat(f);page->setTextCursor(all);}
 app.processEvents();
 // normal mode source has spans/CSS
 mode->click();app.processEvents();
 std::cerr<<"normal source=["<<src->toPlainText().toStdString()<<"]\n";
 req(src->toPlainText().contains("<span"),"normal mode uses span");
 mode->click();app.processEvents();
 mdBtn->click();app.processEvents();
 std::cerr<<"pure pref="<<preferences().value("pureMarkdown").toBool()<<" disabled family="<<(d.findChildren<QComboBox*>().size()>0)<<"\n";
 // formatting actions disabled check: find 下划线 action
 for(auto*a:d.findChildren<QAction*>())if(a->text()=="下划线")req(!a->isEnabled(),"underline disabled in pure mode");
 // source mode pure
 mode->click();app.processEvents();
 QString pureSrc=src->toPlainText();
 std::cerr<<"pure source=["<<pureSrc.toStdString()<<"]\n";
 req(!pureSrc.contains("<span")&&!pureSrc.contains("style=")&&!pureSrc.contains("<!--guidance-"),"no css/html tags");
 req(pureSrc.contains("**bold**")||pureSrc.contains("*italic*")||pureSrc.contains("bold")||pureSrc.contains("italic"),"keeps markdown text");
 std::cerr<<"ok\n";return 0;
}
