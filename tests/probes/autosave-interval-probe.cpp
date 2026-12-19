#include "tests/probe.h"
#include <QtTest/QTest>
#include <QThread>
#include <iostream>

namespace autosave_interval_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void wait(int ms){for(int i=0;i<ms/25;i++){QThread::msleep(25);QApplication::processEvents();}}
static void writeJsonFile(const QString&p,const QJsonObject&o){QDir().mkpath(QFileInfo(p).absolutePath());QFile f(p);req(f.open(QIODevice::WriteOnly),"open write");f.write(QJsonDocument(o).toJson());f.close();}
static QString readMd(const QString&p){QFile f(p);req(f.open(QIODevice::ReadOnly),"open read");return QString::fromUtf8(f.readAll());}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("autoSave",true);
 QString dir=data.path()+"/store";QDir().mkpath(dir+"/entries");
 writeJsonFile(dir+"/entries/Root.json",QJsonObject{{"title","Root"},{"body","hello"},{"rich",""}});
 writeJsonFile(dir+"/diary.json",QJsonObject{{"format",4},{"items",QJsonArray{QJsonObject{{"title","Root"},{"file","entries/Root.json"},{"kind","first"},{"id","f0"},{"parent",""}}}}});
 NotebookWindow d(dir);req(d.start(),"start");d.resize(900,500);d.show();app.processEvents();
 bool foundTimer=false;for(auto*t:d.findChildren<QTimer*>())if(t->interval()==5*60*1000&&!t->isSingleShot()&&t->isActive())foundTimer=true;
 req(foundTimer,"5 minute periodic timer active");
 QAction*intervalAct=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="自动保存间隔…")intervalAct=a;req(intervalAct!=nullptr,"interval menu action");
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());QTest::keyClicks(page,"X");app.processEvents();
 wait(600);
 req(readMd(dir+"/entries/Root.md")=="hello","no immediate disk write on edit");
 // close saves automatically even without timer elapsed
 d.close();app.processEvents();
 req(readMd(dir+"/entries/Root.md").contains("X"),"close saves auto-save changes");
 std::cerr<<"ok\n";return 0;
}
} // namespace autosave_interval_probe
