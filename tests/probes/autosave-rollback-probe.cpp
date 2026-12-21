#include "tests/probe.h"
#include <QtTest/QTest>
#include <QThread>
#include <iostream>

namespace autosave_rollback_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void wait(int ms){for(int i=0;i<ms/25;i++){QThread::msleep(25);QApplication::processEvents();}}
static void writeJsonFile(const QString&p,const QJsonObject&o){QDir().mkpath(QFileInfo(p).absolutePath());QFile f(p);req(f.open(QIODevice::WriteOnly),"open write");f.write(QJsonDocument(o).toJson());f.close();}
static QString readMd(const QString&p){QFile f(p);req(f.open(QIODevice::ReadOnly),"open read");return QString::fromUtf8(f.readAll());}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("autoSave",false);preferences().setValue("undoLimit",50);
 QString dir=data.path()+"/store";QDir().mkpath(dir+"/main/Root/assets");
 QFile asset(dir+"/main/Root/assets/a.bin");req(asset.open(QIODevice::WriteOnly),"asset create");asset.write("ASSETDATA");asset.close();
 req(MdStore::writeBytes(dir+"/main/Root/README.md", "hello assets/a.bin"),"root");
 const auto style = dir+"/main/Root/README.md.html";
 QTextDocument original;
 original.setHtml("<b>hello</b> assets/a.bin");
 const auto initialHtml = QByteArray("<!-- Guidance file version=\"")+MdStore::Version+
                          "\" sha256=\""+MdStore::hash("hello assets/a.bin")+"\" -->\n"+
                          RichDocument::write(&original).toUtf8();
 req(MdStore::writeBytes(style, initialHtml),"initial formatting");
 QDir().mkpath(dir+"/main/Root");
 req(MdStore::writeBytes(dir+"/main/Root/Child.md", "child body"),"child");
 QJsonArray items;
 items.append(QJsonObject{{"title","Root"},{"file","main/Root/README.md"},{"kind","first"},{"sourcePath","f0"},{"parent",""}});
 items.append(QJsonObject{{"title","Child"},{"file","main/Root/Child.md"},{"kind","second"},{"sourcePath","s0"},{"owner","f0"},{"parent",""}});
 createTestIndex(QDir(dir),items);
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();wait(50);
 Tree*tree=nullptr;Branch*branch=nullptr;for(auto*w:d.findChildren<QTreeWidget*>()){if(auto*t=dynamic_cast<Tree*>(w))tree=t;if(auto*b=dynamic_cast<Branch*>(w))branch=b;}req(tree&&branch,"views");
 // check snapshot exists & rollback button
 req(QDir(dir).entryList({".rollback-*"}, QDir::Dirs | QDir::Hidden).isEmpty(),"no synchronized snapshots");
 const QDir cache(AppCache::directory("rollback"));
 const auto prefix=AppCache::snapshotPrefix(QDir(dir));
 const auto snapshots=cache.entryList({prefix+"*"},QDir::Dirs);
 req(snapshots.size()==1,"per-window snapshot");
 const auto snap=cache.filePath(snapshots.first());
 req(QFile::exists(snap+"/notebook.json"),"snapshot notebook exists");
 req(QFile::exists(snap+"/main/Root/README.md"),"snapshot entry exists");
 const auto stale=cache.filePath(prefix+QString(32,'a'));
 req(QDir().mkdir(stale) && MdStore::writeBytes(stale+".lock","99999999\nGuidance\n\n"),"stale session");
 AppCache::reapSnapshots(cache);
 req(!QFileInfo::exists(stale) && QFileInfo::exists(snap),"only dead sessions reaped");
 {
   NotebookWindow other(dir);
   req(other.start(),"second window");
   AppCache::trimFormulas(QDir(AppCache::directory("formulas")));
   AppCache::reapSnapshots(cache);
   req(cache.entryList({prefix+"*"},QDir::Dirs).size()==2,"both live snapshots retained");
   req(other.close() && QFile::exists(snap+"/notebook.json"),"first snapshot survives second close");
 }
 QAction*saveAct=nullptr,*rollAct=nullptr;for(auto*a:d.findChildren<QAction*>()){if(a->text()=="保存")saveAct=a;if(a->text()=="回滚到启动版本")rollAct=a;}
 req(saveAct&&rollAct,"save/rollback actions exist");req(rollAct->isEnabled(),"rollback enabled");
 QAction*autoAction=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="自动保存")autoAction=a;req(autoAction!=nullptr,"autosave action");req(!autoAction->isChecked(),"autosave initial off");
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());
 // edit root: dirty marks root
 req(tree->entryCount()==1,"root tree");Item*rootItem=tree->entryAt(0);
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
 req(readMd(dir+"/main/Root/README.md")=="hello assets/a.bin","manual save required root disk unchanged");
 req(readMd(dir+"/main/Root/Child.md")=="child body","manual save child disk unchanged");
 // Saving the current page leaves the other draft untouched.
 saveAct->trigger();app.processEvents();
 req(rootItem->data(0,Dirty).toBool()&&!childItem->data(0,Dirty).toBool(),"save only clears child");
 req(readMd(dir+"/main/Root/README.md")=="hello assets/a.bin" && readMd(dir+"/main/Root/Child.md").contains("Y"),"save only writes child");
 for(auto *action:d.findChildren<QAction*>())if(action->text()=="全部保存")action->trigger();
 req(!rootItem->data(0,Dirty).toBool()&&!childItem->data(0,Dirty).toBool(),"save clears dirty");
 req(readMd(dir+"/main/Root/README.md").contains("X"),"save wrote root");
 req(readMd(dir+"/main/Root/Child.md").contains("Y"),"save wrote child");
 // now enable autosave and edit root, wait autosave; snapshot must stay original
 autoAction->setChecked(true);app.processEvents();req(preferences().value("autoSave").toBool(),"pref autosave on");
 // select root item
 tree->setCurrentItem(nullptr);app.processEvents();tree->setCurrentItem(rootItem);app.processEvents();
 QTextCursor c2(page->document());c2.movePosition(QTextCursor::End);page->setTextCursor(c2);QTest::keyClicks(page,"Z");app.processEvents();wait(600);
 req(!readMd(dir+"/main/Root/README.md").contains("Z"),"autosave waits for configured interval");
 QTimer*periodic=nullptr;for(auto*t:d.findChildren<QTimer*>())if(t->interval()==5*60*1000&&!t->isSingleShot()&&t->isActive())periodic=t;
 req(periodic,"periodic autosave timer active");
 QMetaObject::invokeMethod(periodic,"timeout",Qt::DirectConnection);app.processEvents();
 req(readMd(dir+"/main/Root/README.md").contains("Z"),"autosave timeout wrote root");
 req(readMd(snap+"/main/Root/README.md")=="hello assets/a.bin","snapshot unchanged after autosave");
 // rollback via action with auto modal confirm
 QTimer::singleShot(200,[&]{
   auto*w=QApplication::activeModalWidget();if(!w)return;
   for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="Yes"||b->text()=="&Yes"||b->text()=="是"){b->click();return;}
   qobject_cast<QMessageBox*>(w)->button(QMessageBox::Yes)->click();
 });
 rollAct->trigger();app.processEvents();
 req(readMd(dir+"/main/Root/README.md")=="**hello** assets/a.bin","rollback restored disk root");
 req(readMd(dir+"/main/Root/Child.md")=="child body","rollback restored disk child");
 req(page->toPlainText()=="hello assets/a.bin","rollback reloaded editor");
 req(!QFile::exists(style) && page->document()->find("hello").charFormat().fontWeight()>=QFont::Bold,
     "rollback restored formatting");
 req(QFile::exists(dir+"/main/Root/assets/a.bin"),"asset kept after rollback");
 req(tree->entryAt(0)->data(0,Dirty).toBool()==false,"dirty cleared after rollback");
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
 req(!QFileInfo::exists(snap) && !QFileInfo::exists(snap+".lock"),"session removed");
 req(readMd(dir+"/main/Root/README.md")=="**hello** assets/a.bin","discard did not save");
 std::cerr<<"ok\n";return 0;
}
} // namespace autosave_rollback_probe
