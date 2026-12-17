#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction* findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
static Tree*findTree(QObject*o){for(auto*w:o->findChildren<QTreeWidget*>())if(auto*t=dynamic_cast<Tree*>(w))return t;return nullptr;}
static Branch*findBranch(QObject*o){for(auto*w:o->findChildren<QTreeWidget*>())if(auto*b=dynamic_cast<Branch*>(w))return b;return nullptr;}
static QTextEdit*findPage(QObject*o){for(auto*w:o->findChildren<QTextEdit*>())if(dynamic_cast<WritingPage*>(w))return w;return nullptr;}
static void commitTitle(Tree*tree,const QString&title){
 QApplication::processEvents();QLineEdit*edit=tree->viewport()->findChild<QLineEdit*>();
 if(!edit)edit=qobject_cast<QLineEdit*>(QApplication::focusWidget());
 if(edit){edit->setText(title);QTest::keyClick(edit,Qt::Key_Return);QApplication::processEvents();}
 else if(auto*it=tree->currentItem())it->setText(0,title);
}
static void waitFor(std::function<bool()> pred,std::function<void()> act,int tries=150){
 QTimer::singleShot(20,[=]{if(pred())act();else if(tries>0)waitFor(pred,act,tries-1);});
}
static QMenu*visibleMenuWithAction(const QString&text){for(auto*w:QApplication::topLevelWidgets())if(auto*m=qobject_cast<QMenu*>(w))if(m->isVisible())for(auto*a:m->actions())if(a->text()==text)return m;return nullptr;}
static QDialog*visibleDestDialog(QListWidget**listOut){for(auto*w:QApplication::topLevelWidgets())if(auto*d=qobject_cast<QDialog*>(w))if(d->isVisible())if(auto*l=d->findChild<QListWidget*>()){if(listOut)*listOut=l;return d;}return nullptr;}
static bool runContextAction(QTreeView*view,Item*item,const QString&actionText,const QString&destContains){
 bool sawMenu=false,sawDialog=false,chosen=false;
 waitFor([&]{
   if(auto*m=visibleMenuWithAction(actionText)){Q_UNUSED(m);return true;}
   for(auto*w:QApplication::topLevelWidgets())if(auto*m=qobject_cast<QMenu*>(w))if(m->isVisible()){static bool logged=false;if(!logged){logged=true;std::cerr<<"open menu actions:";for(auto*a:m->actions())std::cerr<<" ["<<a->text().toStdString()<<"]";std::cerr<<"\n";}}
   return false;
 }, [&]{
   sawMenu=true;QMenu*m=visibleMenuWithAction(actionText);if(!m)return;QAction*act=nullptr;for(auto*a:m->actions())if(a->text()==actionText)act=a;
   if(!act)return;
   waitFor([&]{QListWidget*l=nullptr;return visibleDestDialog(&l)!=nullptr;},[&]{
     QListWidget*list=nullptr;QDialog*dlg=visibleDestDialog(&list);if(!dlg||!list)return;sawDialog=true;
     int row=-1;for(int i=0;i<list->count();++i)if(list->item(i)->text().contains(destContains)){row=i;break;}
     if(row>=0){list->setCurrentRow(row);dlg->accept();chosen=true;}else{std::cerr<<"dest not found: "<<destContains.toStdString()<<" options:";for(int i=0;i<list->count();++i)std::cerr<<" ["<<list->item(i)->text().toStdString()<<"]";std::cerr<<"\n";dlg->reject();}
   });
   m->close();std::cerr<<"triggering "<<actionText.toStdString()<<"\n";act->trigger();
 });
 auto*tw=static_cast<QTreeWidget*>(view);QRect r=view->visualRect(tw->indexFromItem(item));QPoint p=r.center();QContextMenuEvent ev(QContextMenuEvent::Mouse,p,view->viewport()->mapToGlobal(p));
 QApplication::sendEvent(view->viewport(),&ev);QApplication::processEvents();
 return sawMenu&&sawDialog&&chosen;
}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);preferences().setValue("autoSave",true);preferences().sync();
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 {
 Diary d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();
 Tree*tree=findTree(&d);Branch*branch=findBranch(&d);auto*page=findPage(&d);req(tree&&branch&&page,"widgets");
 auto*add=findAction(&d,"词条");auto*addSecond=findAction(&d,"二级词条");req(add&&addSecond,"actions");
 add->trigger();commitTitle(tree,"Alpha");
 add->trigger();commitTitle(tree,"Beta");
 Item*alpha=nullptr,*beta=nullptr;for(int i=0;i<tree->topLevelItemCount();++i){auto*it=tree->topLevelItem(i);if(it->text(0)=="Alpha")alpha=it;if(it->text(0)=="Beta")beta=it;}
 req(alpha&&beta,"created Alpha/Beta");
 tree->setCurrentItem(alpha);app.processEvents();
 addSecond->trigger();commitTitle(tree,"Child");
 Item*child=branch->current();req(child&&child->text(0)=="Child","created Child");
 page->setFocus();app.processEvents();page->insertPlainText("child body");app.processEvents();
 // 1) copy second-level Child from Alpha to Beta top-level
 tree->setCurrentItem(alpha);app.processEvents();branch->selectItem(child);app.processEvents();
 bool ok=runContextAction(branch,child,"复制到……","Beta（顶层）");std::cerr<<"copy second="<<ok<<"\n";req(ok,"copy second-level action");
 req(tree->currentItem()==beta,"copy second switches owner");
 auto betaEntries=branch->entries(beta);req(betaEntries.size()==1,"copy second placed under Beta");
 Item*copiedChild=betaEntries.value(0);req(copiedChild->text(0)=="Child","copied child title");
 req(copiedChild->data(0,Body).toString().contains("child body"),"copied child body");
 req(copiedChild->data(0,EntryFile).toString().isEmpty(),"copied child gets new file");
 // 2) move copied Child from Beta back to Alpha top-level
 branch->selectItem(copiedChild);app.processEvents();
 ok=runContextAction(branch,copiedChild,"移动到……","Alpha（顶层）");std::cerr<<"move second="<<ok<<"\n";req(ok,"move second-level action");
 req(itemOwner(copiedChild)==alpha,"moved child owner Alpha");
 req(branch->entries(alpha).size()==2,"Alpha now has two second-level entries");
 req(copiedChild->parent()==nullptr,"moved child at top level");
 req(copiedChild->data(0,Body).toString().contains("child body"),"moved child body kept");
 // 3) copy first-level Alpha to Beta (with branch entries)
 tree->setCurrentItem(alpha);app.processEvents();
 ok=runContextAction(tree,alpha,"复制到……","Beta");std::cerr<<"copy first="<<ok<<"\n";req(ok,"copy first-level action");
 Item*copyAlpha=tree->currentItem();req(copyAlpha&&copyAlpha!=alpha&&copyAlpha->text(0)=="Alpha","copied first item selected");
 req(copyAlpha->parent()==beta,"copied first placed under Beta");
 req(branch->entries(copyAlpha).size()==2,"copied first clones branch entries");
 bool clonedBody=false;for(auto*e:branch->entries(copyAlpha))if(e->data(0,Body).toString().contains("child body"))clonedBody=true;
 req(clonedBody,"copied first branch body cloned");
 // 4) move copied first-level Alpha from Beta to root
 tree->setCurrentItem(copyAlpha);app.processEvents();
 ok=runContextAction(tree,copyAlpha,"移动到……","根目录");std::cerr<<"move first="<<ok<<"\n";req(ok,"move first-level action");
 req(copyAlpha->parent()==nullptr,"moved first at root");
 req(branch->entries(copyAlpha).size()==2,"moved first branch entries preserved");
 // save persistence
 std::cerr<<"closing...\n";d.close();app.processEvents();std::cerr<<"closed\n";
 }
 {Diary d2(dir);req(d2.start(),"restart");d2.show();app.processEvents();Tree*t2=findTree(&d2);Branch*b2=findBranch(&d2);
  QStringList titles;for(int i=0;i<t2->topLevelItemCount();++i)titles<<t2->topLevelItem(i)->text(0);
  std::cerr<<"restart top titles="<<titles.join(",").toStdString()<<"\n";
  req(titles.count("Alpha")==2,"copied/moved first persisted");
  int childBodies=0;for(int i=0;i<t2->topLevelItemCount();++i){auto*it=t2->topLevelItem(i);for(auto*e:b2->entries(it))if(e->data(0,Body).toString().contains("child body"))childBodies++;}
  std::cerr<<"restart child bodies="<<childBodies<<"\n";
  req(childBodies==4,"second-level copies persisted");
  d2.close();app.processEvents();}
 std::cerr<<"ok\n";return 0;
}
