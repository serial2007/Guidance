#include "tests/probe.h"
#include <iostream>

namespace private_test {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void writeJsonFile(const QString&p,const QJsonObject&o){QDir().mkpath(QFileInfo(p).absolutePath());QFile f(p);req(f.open(QIODevice::WriteOnly),"write json");f.write(QJsonDocument(o).toJson());f.close();}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());
 QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());
 QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir+"/entries");
 auto writeEntry=[&](QString title,QString file){
   writeJsonFile(dir+"/"+file,QJsonObject{{"title",title},{"body",title},{"rich",""}});
 };
 writeEntry("Alpha","entries/Alpha.json");writeEntry("AlphaChild","entries/AlphaChild.json");
 writeEntry("Beta","entries/Beta.json");writeEntry("BetaChild","entries/BetaChild.json");
 auto rec=[&](QString title,QString file,QString id,QString parent,bool priv=false){
   QJsonObject o{{"title",title},{"file",file},{"kind","first"},{"id",id},{"parent",parent}};
   if(priv)o["private"]=true;return o;
 };
 QJsonArray items{rec("Alpha","entries/Alpha.json","f0","",true),
                  rec("AlphaChild","entries/AlphaChild.json","f1","f0"),
                  rec("Beta","entries/Beta.json","f2",""),
                  rec("BetaChild","entries/BetaChild.json","f3","f2")};
 writeJsonFile(dir+"/diary.json",QJsonObject{{"format",4},{"items",items}});
 {
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1100,650);d.show();app.processEvents();
 Tree *tree=nullptr;Branch *branch=nullptr;
 for(auto*w:d.findChildren<QTreeWidget*>())if((tree=dynamic_cast<Tree*>(w)))break;
 for(auto*w:d.findChildren<QTreeView*>())if((branch=dynamic_cast<Branch*>(w)))break;
 req(tree&&branch,"views");
 auto *alpha=tree->entryAt(0);auto *beta=tree->entryAt(1);
 req(alpha&&beta,"top items");
 req(alpha->text(0)=="Alpha"&&beta->text(0)=="Beta","order");
 req(alpha->data(0,Private).toBool(),"private flag loaded");
 req(tree->currentItem()==tree->recentPage && d.windowTitle().contains("最近的文件"),
     "do not fall back to the first private entry");
  req(!alpha->isExpanded(),"private collapsed on startup");
  auto *privacy = [&] {
    for(auto *action:d.findChildren<QAction*>())
      if(action->text()=="私密视图") return action;
    return static_cast<QAction*>(nullptr);
  }();
  req(privacy && !privacy->isChecked() && alpha->isHidden() && alpha->child(0)->isHidden(),
      "private entries and descendants start hidden");
  tree->jump('A');
  req(tree->currentItem()==tree->recentPage, "alphabet skips hidden entries");
  privacy->trigger();
  req(!alpha->isHidden() && !alpha->child(0)->isHidden(), "private view restores rows");
 req(beta->isExpanded(),"normal expanded on startup");
 int optCount=0;
 for(auto*b:d.findChildren<QToolButton*>()){
   if(b->text()!="选项")continue;
   auto*menu=b->findChild<QMenu*>();
   if(!menu)continue;
   bool e=false,c=false;
   for(auto*a:menu->actions()){if(a->text()=="全部展开")e=true;if(a->text()=="全部折叠")c=true;}
   if(e&&c)optCount++;
 }
 req(optCount==2,"two options buttons with expand/collapse menus");
 tree->expandItem(alpha);app.processEvents();req(alpha->isExpanded(),"manual expand");
 tree->setCurrentItem(alpha->child(0));app.processEvents();req(alpha->isExpanded(),"inside selection keeps expanded");
 tree->setCurrentItem(beta);app.processEvents();req(!alpha->isExpanded(),"outside selection collapses");
 tree->collapseItem(alpha);app.processEvents();
 tree->expandAllExceptPrivate();app.processEvents();
 req(!alpha->isExpanded(),"expand all skips private");req(beta->isExpanded(),"expand all expands normal");
 tree->collapseAll();app.processEvents();req(!alpha->isExpanded()&&!beta->isExpanded(),"collapse all");
 // Options menu actions trigger the same expand/collapse behavior.
 for(auto*b:d.findChildren<QToolButton*>()){
   if(b->text()!="选项")continue;
   auto*menu=b->findChild<QMenu*>();if(!menu)continue;
   for(auto*a:menu->actions())if(a->text()=="全部展开"){a->trigger();app.processEvents();}
 }
 req(beta->isExpanded()&&!alpha->isExpanded(),"options expand");
 for(auto*b:d.findChildren<QToolButton*>()){
   if(b->text()!="选项")continue;
   auto*menu=b->findChild<QMenu*>();if(!menu)continue;
   for(auto*a:menu->actions())if(a->text()=="全部折叠"){a->trigger();app.processEvents();}
 }
 req(!beta->isExpanded()&&!alpha->isExpanded(),"options collapse");
 tree->setCurrentItem(alpha->child(0));
 req(d.close() && preferences().value("lastEntryFile")==":recent","private first-level descendant");
 app.processEvents();
 }
 {NotebookWindow d2(dir);req(d2.start(),"restart");Tree *t2=nullptr;for(auto*w:d2.findChildren<QTreeWidget*>())if((t2=dynamic_cast<Tree*>(w)))break;req(t2,"t2");
  auto*a2=t2->entryAt(0);req(a2&&a2->text(0)=="Alpha"&&!a2->isExpanded()&&a2->data(0,Private).toBool(),"private persisted/collapsed after restart");d2.close();}
 std::cerr<<"ok\n";return 0;
}
} // namespace private_test
