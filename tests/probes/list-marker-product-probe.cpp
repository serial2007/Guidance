#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("englishFontOverride","Times New Roman");preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("1. 第一项\n2. 第二项\n\n- 项目\n","");page->reflowLayout();app.processEvents();
 int dec=0,bul=0;
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
   if(!b.textList())continue;
   auto style=b.textList()->format().style();auto cf=QTextCursor(b).blockCharFormat();
   std::cerr<<"list text=["<<b.text().toStdString()<<"] style="<<int(style)<<" markerFont="<<cf.fontFamilies().toStringList().join(",").toStdString()<<" auto="<<cf.property(FontMeta::AutoFamily).toBool()<<"\n";
   if(style==QTextListFormat::ListDecimal){dec++;req(cf.fontFamilies().toStringList()==QStringList{"Times New Roman"},"decimal marker Times");req(cf.property(FontMeta::AutoFamily).toBool(),"decimal marker auto");}
   if(style==QTextListFormat::ListDisc){bul++;req(cf.fontFamilies().toStringList()==QStringList{"宋体"},"bullet marker primary");}
 }
 req(dec==2&&bul==1,"list block counts");
 // Enter creates new list item: marker font remains Times
 QTextBlock first=page->document()->begin();QTextCursor c(first);c.movePosition(QTextCursor::EndOfBlock);page->setTextCursor(c);page->setFocus();app.processEvents();
 QTest::keyClick(page,Qt::Key_Return);app.processEvents();
 QTextBlock nb=page->textCursor().block();
 auto ncf=QTextCursor(nb).blockCharFormat();
 std::cerr<<"after enter list="<<(nb.textList()!=nullptr)<<" markerFont="<<ncf.fontFamilies().toStringList().join(",").toStdString()<<" auto="<<ncf.property(FontMeta::AutoFamily).toBool()<<"\n";
 req(nb.textList()!=nullptr,"enter keeps list");
 req(ncf.fontFamilies().toStringList()==QStringList{"Times New Roman"},"new item marker inherits Times");
 // type Chinese into new item: text should get primary Songti
 for(QChar ch:QString("新项")){QKeyEvent press(QEvent::KeyPress,0,Qt::NoModifier,QString(ch));QApplication::sendEvent(page,&press);app.processEvents();}app.processEvents();
 bool typed=false;for(auto it=nb.begin();!it.atEnd();++it){if(it.fragment().text().contains("新")){typed=true;std::cerr<<"typed fam="<<it.fragment().charFormat().fontFamilies().toStringList().join(",").toStdString()<<"\n";req(it.fragment().charFormat().fontFamilies().toStringList()==QStringList{"宋体"},"typed Chinese gets Songti");}}
 req(typed,"typed text exists");
 // toolbar list creation
 ed->load("测试\n","");page->reflowLayout();app.processEvents();
 auto*ol=findAction(&d,"有序列表");req(ol,"ordered list action");QTextCursor tc(page->document()->begin());page->setTextCursor(tc);ol->trigger();app.processEvents();
 QTextBlock lb=page->document()->begin();req(lb.textList()&&lb.textList()->format().style()==QTextListFormat::ListDecimal,"toolbar creates decimal list");
 std::cerr<<"toolbar markerFont="<<QTextCursor(lb).blockCharFormat().fontFamilies().toStringList().join(",").toStdString()<<"\n";
 req(QTextCursor(lb).blockCharFormat().fontFamilies().toStringList()==QStringList{"Times New Roman"},"toolbar decimal marker Times");
 // default formatting Markdown export should use Markdown syntax without CSS spans
 ed->load("# 标题\n\n**粗体** 和 *斜体* 以及 ~~删除~~ 和 `code`\n\n1. 一项\n2. 二项\n\n- 无序号\n","");page->reflowLayout();app.processEvents();
 QString md=Markdown::write(page->document());
 std::cerr<<"default markdown output:\n"<<md.toStdString()<<"\n";
 req(!md.contains("style="),"default export has no css style");
 req(!md.contains("<span"),"default export has no css span");
 req(md.contains("# 标题")&&md.contains("**粗体**")&&md.contains("*斜体*")&&md.contains("~~删除~~"),"default export uses markdown syntax");
 req(md.contains("1. 一项")||md.contains("1.  一项"),"default export numbered list markdown");
 std::cerr<<"ok\n";return 0;
}
