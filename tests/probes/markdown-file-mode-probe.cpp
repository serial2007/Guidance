#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <QThread>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void wait(int ms){for(int i=0;i<ms/25;i++){QThread::msleep(25);QApplication::processEvents();}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("autoSave",true);preferences().setValue("undoLimit",50);
 QString dir=data.path()+"/store";QString mdpath=data.path()+"/note.md";{QFile f(mdpath);req(f.open(QIODevice::WriteOnly),"write md");f.write("# Title\n\ntext\n");f.close();}
 Diary d(dir,mdpath);req(d.start(),"start md");d.resize(1000,600);d.show();app.processEvents();wait(50);
 req(!QFile::exists(dir+"/diary.json"),"no diary created");
 req(d.windowTitle().contains("note.md"),"title file name");
 Tree*tree=nullptr;Branch*branch=nullptr;for(auto*w:d.findChildren<QTreeWidget*>()){if(auto*t=dynamic_cast<Tree*>(w))tree=t;if(auto*b=dynamic_cast<Branch*>(w))branch=b;}
 req(tree&&branch,"views exist");req(!tree->isVisible()&&!branch->isVisible(),"entry columns hidden");
 bool newHidden=true,newDisabled=true,autoHidden=true;for(auto*a:d.findChildren<QAction*>()){
  if(a->text()=="新建词条"){newHidden=a->isVisible()==false;newDisabled=a->isEnabled()==false;}
  if(a->text()=="自动保存")autoHidden=a->isVisible()==false;
 }
 req(newHidden&&newDisabled,"new entry action hidden disabled");
 req(autoHidden,"autosave action hidden");
 bool toolbtnNewVisible=false;for(auto*b:d.findChildren<QToolButton*>())if(b->text().contains("新建词条")&&b->isVisible())toolbtnNewVisible=true;
 std::cerr<<"toolbtnNewVisible="<<toolbtnNewVisible<<"\n";
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());
 QTextCursor c(page->document());c.movePosition(QTextCursor::End);page->setTextCursor(c);QTest::keyClicks(page,"EDITED");app.processEvents();
 req(d.windowTitle().contains("*"),"dirty title star");
 wait(600);
 QFile rf(mdpath);rf.open(QIODevice::ReadOnly);QString disk=QString::fromUtf8(rf.readAll());rf.close();
 req(disk=="# Title\n\ntext\n","no autosave in md mode");
 // Ctrl+S / save action
 QAction*saveAct=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="保存"){saveAct=a;break;}
 req(saveAct!=nullptr,"save action");saveAct->trigger();app.processEvents();
 QFile rf2(mdpath);rf2.open(QIODevice::ReadOnly);QString disk2=QString::fromUtf8(rf2.readAll());rf2.close();
 std::cerr<<"disk2=["<<disk2.toStdString()<<"] title="<<d.windowTitle().toStdString()<<"\n";
 req(disk2.contains("EDITED"),"manual save wrote file");req(!d.windowTitle().contains("*"),"title clean after save");
 // edit again and close -> warning; cancel then discard
 QTest::keyClicks(page,"X");app.processEvents();req(d.windowTitle().contains("*"),"dirty again");
 bool warned=false;QTimer::singleShot(150,[&]{auto*w=QApplication::activeModalWidget();if(!w)return;if(w->windowTitle().contains("未保存"))warned=true;for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="取消"){b->click();return;}});
 req(!d.close(),"close canceled");req(warned,"close warning shown");
 QTimer::singleShot(150,[&]{auto*w=QApplication::activeModalWidget();if(!w)return;for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="不保存"){b->click();return;}});
 req(d.close(),"close discard");
 std::cerr<<"ok\n";return 0;
}
