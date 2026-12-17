#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("englishFontOverride","Times New Roman");preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("中文 English 测试\n","");page->reflowLayout();app.processEvents();
 QComboBox*family=nullptr,*size=nullptr;
 for(auto*c:d.findChildren<QComboBox*>()){
   if(c->isEditable()&&c->findText("字体选项…")>=0)family=c;
   if(c->isEditable()&&c->findText("24")>=0&&!c->findText("字体选项…")>=0)size=c;
 }
 req(family&&size,"combos");
 std::cerr<<"family count="<<family->count()<<" first=["<<family->itemText(0).toStdString()<<"] defaultIndex="<<family->findText("<默认>")<<"\n";
 req(family->findText("<默认>")>=0,"default item exists");
 // caret in default body should show default/size 11
 QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 QMetaObject::invokeMethod(ed,"refreshContext");
 std::cerr<<"uniform default family=["<<family->currentText().toStdString()<<"] size=["<<size->currentText().toStdString()<<"]\n";
 req(family->currentText()=="<默认>","default family shown");
 req(size->currentText()=="11","uniform size shown");
 // Apply custom font Hack through combo
 family->setCurrentText("Hack");QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 QString md=Markdown::write(page->document());
 std::cerr<<"after Hack md=["<<md.toStdString()<<"] family=["<<family->currentText().toStdString()<<"]\n";
 req(md.contains("font-family:Hack"),"custom font creates css");
 req(family->currentText()=="Hack","combo shows Hack");
 // Apply default format
 all=QTextCursor(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 family->setCurrentText("<默认>");QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 md=Markdown::write(page->document());
 std::cerr<<"after default md=["<<md.toStdString()<<"] family=["<<family->currentText().toStdString()<<"]\n";
 req(!md.contains("<span")&&!md.contains("style="),"default format clears css");
 req(family->currentText()=="<默认>","combo shows default");
 bool anyAuto=false;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){if(it.fragment().charFormat().property(FontMeta::AutoFamily).toBool())anyAuto=true;}
 req(anyAuto,"default format marked");
 // Mixed fonts: custom Hack on first part, default on second
 QTextCursor part=page->textCursor();part.setPosition(0);part.setPosition(2,QTextCursor::KeepAnchor);page->setTextCursor(part);app.processEvents();
 family->setCurrentText("Hack");QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 QTextCursor sel(page->document());sel.select(QTextCursor::Document);page->setTextCursor(sel);app.processEvents();
 QMetaObject::invokeMethod(ed,"refreshContext");
 std::cerr<<"mixed family shows=["<<family->currentText().toStdString()<<"]\n";
 req(family->currentText().isEmpty(),"mixed fonts blank");
 // Mixed sizes: set first part 24, rest 11
 part=QTextCursor(page->document());part.setPosition(0);part.setPosition(2,QTextCursor::KeepAnchor);page->setTextCursor(part);app.processEvents();
 size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 sel=QTextCursor(page->document());sel.select(QTextCursor::Document);page->setTextCursor(sel);app.processEvents();
 QMetaObject::invokeMethod(ed,"refreshContext");
 std::cerr<<"mixed size shows=["<<size->currentText().toStdString()<<"] lineEdit=["<<size->lineEdit()->text().toStdString()<<"]\n";
 req(size->currentText()=="11+","mixed size shows min+");
 // Apply 11 to whole mixed selection -> uniform 11
 size->setCurrentText("11");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 QMetaObject::invokeMethod(ed,"refreshContext");
 std::cerr<<"after apply 11 size=["<<size->currentText().toStdString()<<"]\n";
 req(size->currentText()=="11","uniform size after apply");
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){double pts=it.fragment().charFormat().fontPointSize();if(pts>0.1)req(qAbs(pts-11)<0.05,"all fragments 11");}
 // Default format with mixed sizes stays no css
 all=QTextCursor(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 family->setCurrentText("<默认>");QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 md=Markdown::write(page->document());
 std::cerr<<"final md=["<<md.toStdString()<<"]\n";
 req(!md.contains("style="),"default still no css");
 std::cerr<<"ok\n";return 0;
}
