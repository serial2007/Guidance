#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void dump(QTextDocument*doc,const char*tag){std::cerr<<"== "<<tag<<" blocks="<<doc->blockCount()<<"\n";for(auto b=doc->begin();b.isValid();b=b.next()){std::cerr<<"["<<b.text().left(40).toStdString()<<"] code="<<Markdown::code(b)<<" lang="<<b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage).toStdString()<<" lm="<<b.blockFormat().leftMargin()<<" bg="<<(b.blockFormat().hasProperty(QTextFormat::BackgroundBrush))<<" fixed="<<QTextCursor(b).charFormat().fontFixedPitch()<<"\n";}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 QString raw="module cd74hc670 (\n    input D0, D1, D2, D3,\n    input WE, RE,\n    output Q0, Q1, Q2, Q3\n);\n    wire [3:0] din = {D3, D2, D1, D0};";
 QString fenced="```verilog\n"+raw+"\n```\n";
 for(auto pair:QList<QPair<QString,QString>>{{"raw",raw},{"fenced",fenced}}){
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  QApplication::clipboard()->setText(pair.second);page->pasteRich();app.processEvents();
  dump(page->document(),pair.first.toUtf8().constData());
  QString md=Markdown::write(page->document());std::cerr<<"md=["<<md.toStdString()<<"]\n";
 }
 return 0;}
