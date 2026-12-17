#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
static void req(bool c,const QString&m){if(!c){std::cerr<<"FAIL "<<m.toStdString()<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text&&!a->menu())return a;return nullptr;}
static int tableWidth(QTextTable*t){int sum=0;for(int w:Markdown::widths(t))sum+=w;return sum;}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);preferences().setValue("fitLargeTables",true);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);req(d.start(),"start");d.resize(900,600);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("| 介质 | 来源 | 靶点 |\n|---|---|---|\n| 缓激肽 | 血浆激肽原 | B2R |\n","");app.processEvents();
 auto tables=Markdown::tables(page->document());req(tables.size()==1,"table exists");QTextTable*t=tables.first();
 req(!findAction(&d,"表格左对齐")&&!findAction(&d,"表格居中")&&!findAction(&d,"表格右对齐"),"table alignment options removed");
 Markdown::layoutTable(t,{380,380,380},10);page->reflowLayout();app.processEvents();
 auto original=Markdown::widths(t);int originalW=tableWidth(t);
 std::cerr<<"orig widths=";for(int w:original)std::cerr<<w<<",";std::cerr<<" total="<<originalW<<" max="<<page->viewport()->width()<<"\n";
 req(t->format().alignment()==Qt::AlignLeft,"table left aligned");
 auto*insertRight=findAction(&d,"右侧插列");auto*deleteCol=findAction(&d,"删列");req(insertRight&&deleteCol,"column actions");
 page->setTextCursor(t->cellAt(0,0).firstCursorPosition());app.processEvents();
 insertRight->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t->columns()==4,"column inserted");
 int afterInsert=tableWidth(t);std::cerr<<"after insert widths=";for(int w:Markdown::widths(t))std::cerr<<w<<",";std::cerr<<" total="<<afterInsert<<"\n";
 page->setTextCursor(t->cellAt(0,1).firstCursorPosition());app.processEvents();
 deleteCol->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t->columns()==3,"column deleted");
 auto restored=Markdown::widths(t);int restoredW=tableWidth(t);
 std::cerr<<"after delete widths=";for(int w:restored)std::cerr<<w<<",";std::cerr<<" total="<<restoredW<<"\n";
 req(qAbs(restoredW-originalW)<=2,"table width restored after insert/delete");
 for(int i=0;i<original.size()&&i<restored.size();++i)req(qAbs(restored[i]-original[i])<=2,"column width restored after insert/delete");
 req(t->format().alignment()==Qt::AlignLeft,"table remains left aligned");
 // Repeat sequence, still stable
 page->setTextCursor(t->cellAt(0,2).firstCursorPosition());app.processEvents();insertRight->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();page->setTextCursor(t->cellAt(0,3).firstCursorPosition());app.processEvents();deleteCol->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(qAbs(tableWidth(t)-originalW)<=2,"repeated insert/delete width restored");
 // Insert/delete at every column from both sides; widths must always return.
 for(int side=0;side<2;++side){
   auto*insert=findAction(&d,side==0?"左侧插列":"右侧插列");req(insert,"column insert action");
   for(int col=0;col<3;++col){
     t=Markdown::tables(page->document()).first();req(t&&t->columns()==3,"table before insert");
     page->setTextCursor(t->cellAt(0,col).firstCursorPosition());app.processEvents();
     insert->trigger();app.processEvents();page->reflowLayout();app.processEvents();
     t=Markdown::tables(page->document()).first();req(t&&t->columns()==4,QString("insert %1 col %2").arg(side==0?"left":"right").arg(col));
     int inserted=col+(side==0?0:1);
     page->setTextCursor(t->cellAt(0,inserted).firstCursorPosition());app.processEvents();
     deleteCol->trigger();app.processEvents();page->reflowLayout();app.processEvents();
     t=Markdown::tables(page->document()).first();req(t&&t->columns()==3,"column deleted in loop");
     auto cur=Markdown::widths(t);req(qAbs(tableWidth(t)-originalW)<=2,QString("loop width restored side=%1 col=%2").arg(side).arg(col));
     for(int i=0;i<original.size()&&i<cur.size();++i)req(qAbs(cur[i]-original[i])<=2,"loop column width restored");
     req(t->format().alignment()==Qt::AlignLeft,"left aligned after loop");
   }
 }
 // Width metadata must also survive a Markdown save/reload.
 QString md=Markdown::write(page->document());ed->load(md,"");page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t&&t->columns()==3,"table after markdown roundtrip");
 for(int i=0;i<original.size();++i)req(qAbs(Markdown::widths(t).value(i)-original.value(i))<=4,"width preserved after markdown roundtrip");
 req(t->format().alignment()==Qt::AlignLeft,"left aligned after markdown roundtrip");
 std::cerr<<"ok\n";return 0;
}
