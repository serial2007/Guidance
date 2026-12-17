#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <QThread>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void wait(int ms){for(int i=0;i<ms/25;i++){QThread::msleep(25);QApplication::processEvents();}}
static void writeJsonFile(const QString&p,const QJsonObject&o){QDir().mkpath(QFileInfo(p).absolutePath());QFile f(p);req(f.open(QIODevice::WriteOnly),"open write");f.write(QJsonDocument(o).toJson());f.close();}
static QJsonObject readJsonFile(const QString&p){QFile f(p);f.open(QIODevice::ReadOnly);return QJsonDocument::fromJson(f.readAll()).object();}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("autoSave",false);preferences().setValue("undoLimit",50);preferences().setValue("fontQueue",QStringList{"宋体"});
 QString dir=data.path()+"/store";QDir().mkpath(dir+"/entries");QDir().mkpath(dir+"/assets");
 QFile asset(dir+"/assets/a.bin");req(asset.open(QIODevice::WriteOnly),"asset create");asset.write("ASSETDATA");asset.close();
 writeJsonFile(dir+"/entries/Root.json",QJsonObject{{"title","Root"},{"body","hello assets/a.bin"},{"rich",""}});
 writeJsonFile(dir+"/entries/Child.json",QJsonObject{{"title","Child"},{"body","child body"},{"rich",""}});
 QJsonArray items;
 items.append(QJsonObject{{"title","Root"},{"file","entries/Root.json"},{"kind","first"},{"id","f0"},{"parent",""}});
 items.append(QJsonObject{{"title","Child"},{"file","entries/Child.json"},{"kind","second"},{"id","s0"},{"owner","f0"},{"parent",""}});
 writeJsonFile(dir+"/diary.json",QJsonObject{{"format",4},{"items",items}});
 Diary d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();wait(50);
 Tree*tree=nullptr;Branch*branch=nullptr;for(auto*w:d.findChildren<QTreeWidget*>()){if(auto*t=dynamic_cast<Tree*>(w))tree=t;if(auto*b=dynamic_cast<Branch*>(w))branch=b;}req(tree&&branch,"views");
 // check snapshot exists & rollback button
 req(QFile::exists(dir+"/.rollback/diary.json"),"snapshot diary exists");
 req(QFile::exists(dir+"/.rollback/entries/Root.json"),"snapshot entry exists");
 QAction*saveAct=nullptr,*rollAct=nullptr;for(auto*a:d.findChildren<QAction*>()){if(a->text()=="保存")saveAct=a;if(a->text()=="回滚到启动版本")rollAct=a;}
 req(saveAct&&rollAct,"save/rollback actions exist");req(rollAct->isEnabled(),"rollback enabled");
 QAction*autoAction=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="自动保存")autoAction=a;req(autoAction!=nullptr,"autosave action");req(!autoAction->isChecked(),"autosave initial off");
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());
 // edit root: dirty marks root
 req(tree->topLevelItemCount()==1,"root tree");Item*rootItem=tree->topLevelItem(0);
 std::cerr<<"Dirty role="<<int(Dirty)<<" value type="<<rootItem->data(0,Dirty).typeId()<<" bool="<<rootItem->data(0,Dirty).toBool()<<" title="<<rootItem->text(0).toStdString()<<" count="<<tree->topLevelItemCount()<<"\n";
 req(!rootItem->data(0,Dirty).toBool(),"root clean initially");
 QTextCursor endc(page->document());endc.movePosition(QTextCursor::End);page->setTextCursor(endc);QTest::keyClicks(page,"X");app.processEvents();
 req(rootItem->data(0,Dirty).toBool(),"root dirty after edit");
 // branch second-level entry dirty + owner dirty: select branch child and edit
 // show owner branch populated
 branch->setCurrentItem(branch->topLevelItem(0));app.processEvents();
 Item*childItem=branch->topLevelItem(0);req(childItem!=nullptr,"child item");req(!childItem->data(0,Dirty).toBool(),"child clean");
 // edit child body via page
 QTextCursor ec(page->document());ec.movePosition(QTextCursor::End);page->setTextCursor(ec);QTest::keyClicks(page,"Y");app.processEvents();
 req(childItem->data(0,Dirty).toBool(),"child dirty");req(rootItem->data(0,Dirty).toBool(),"owner root dirty from child");
 // wait > autosave delay: disk must remain original because autoSave off
 wait(600);
 req(readJsonFile(dir+"/entries/Root.json")["body"].toString()=="hello assets/a.bin","manual save required root disk unchanged");
 req(readJsonFile(dir+"/entries/Child.json")["body"].toString()=="child body","manual save child disk unchanged");
 // click save button clears markers and writes disk
 saveAct->trigger();app.processEvents();
 req(!rootItem->data(0,Dirty).toBool()&&!childItem->data(0,Dirty).toBool(),"save clears dirty");
 req(readJsonFile(dir+"/entries/Root.json")["body"].toString().contains("X"),"save wrote root");
 req(readJsonFile(dir+"/entries/Child.json")["body"].toString().contains("Y"),"save wrote child");
 // now enable autosave and edit root, wait autosave; snapshot must stay original
 autoAction->setChecked(true);app.processEvents();req(preferences().value("autoSave").toBool(),"pref autosave on");
 // select root item
 tree->setCurrentItem(nullptr);app.processEvents();tree->setCurrentItem(rootItem);app.processEvents();
 QTextCursor c2(page->document());c2.movePosition(QTextCursor::End);page->setTextCursor(c2);QTest::keyClicks(page,"Z");app.processEvents();wait(600);
 req(!readJsonFile(dir+"/entries/Root.json")["body"].toString().contains("Z"),"autosave waits for configured interval");
 QTimer*periodic=nullptr;for(auto*t:d.findChildren<QTimer*>())if(t->interval()==5*60*1000&&!t->isSingleShot()&&t->isActive())periodic=t;
 req(periodic,"periodic autosave timer active");
 QMetaObject::invokeMethod(periodic,"timeout",Qt::DirectConnection);app.processEvents();
 req(readJsonFile(dir+"/entries/Root.json")["body"].toString().contains("Z"),"autosave timeout wrote root");
 req(readJsonFile(dir+"/.rollback/entries/Root.json")["body"].toString()=="hello assets/a.bin","snapshot unchanged after autosave");
 // rollback via action with auto modal confirm
 QTimer::singleShot(200,[&]{
   auto*w=QApplication::activeModalWidget();if(!w)return;
   for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="Yes"||b->text()=="&Yes"||b->text()=="是"){b->click();return;}
   qobject_cast<QMessageBox*>(w)->button(QMessageBox::Yes)->click();
 });
 rollAct->trigger();app.processEvents();
 req(readJsonFile(dir+"/entries/Root.json")["body"].toString()=="hello assets/a.bin","rollback restored disk root");
 req(readJsonFile(dir+"/entries/Child.json")["body"].toString()=="child body","rollback restored disk child");
 req(page->toPlainText()=="hello assets/a.bin","rollback reloaded editor");
 req(QFile::exists(dir+"/assets/a.bin"),"asset kept after rollback");
 req(tree->topLevelItem(0)->data(0,Dirty).toBool()==false,"dirty cleared after rollback");
 // close with autosave off + dirty: cancel warning then discard
 autoAction->setChecked(false);app.processEvents();
 QTextCursor c3(page->document());c3.movePosition(QTextCursor::End);page->setTextCursor(c3);QTest::keyClicks(page,"Q");app.processEvents();
 bool sawWarning=false;
 QTimer::singleShot(200,[&]{
   auto*w=QApplication::activeModalWidget();if(!w)return;
   if(w->windowTitle()=="未保存的更改")sawWarning=true;
   for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="取消"){b->click();return;}
 });
 bool closed=d.close();app.processEvents();
 req(!closed,"close canceled when unsaved");req(sawWarning,"unsaved warning shown");
 // close again choose 不保存
 QTimer::singleShot(200,[&]{
   auto*w=QApplication::activeModalWidget();if(!w)return;
   for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="不保存"){b->click();return;}
 });
 closed=d.close();app.processEvents();req(closed,"close discard succeeds");
 req(readJsonFile(dir+"/entries/Root.json")["body"].toString()=="hello assets/a.bin","discard did not save");
 std::cerr<<"ok\n";return 0;
}
