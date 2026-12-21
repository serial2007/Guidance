#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace copy_move_entry_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction* findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
static Tree*findTree(QObject*o){for(auto*w:o->findChildren<QTreeWidget*>())if(auto*t=dynamic_cast<Tree*>(w))return t;return nullptr;}
static Branch*findBranch(QObject*o){for(auto*w:o->findChildren<QTreeWidget*>())if(auto*b=dynamic_cast<Branch*>(w))return b;return nullptr;}
static QTextEdit*findPage(QObject*o){for(auto*w:o->findChildren<QTextEdit*>())if(dynamic_cast<WritingPage*>(w))return w;return nullptr;}
static void commitTitle(QTreeWidget*tree,const QString&title){
 QApplication::processEvents();
 for(auto *edit:tree->viewport()->findChildren<QLineEdit*>()){
   if(!edit->isVisible())continue;
   edit->setText(title);QTest::keyClick(edit,Qt::Key_Return);QApplication::processEvents();
   return;
 }
 req(false,"title editor not visible");
}
static void waitFor(std::function<bool()> pred,std::function<void()> act,int tries=150){
 QTimer::singleShot(20,[=]{if(pred())act();else if(tries>0)waitFor(pred,act,tries-1);});
}
static QMenu*visibleMenuWithAction(const QString&text){for(auto*w:QApplication::topLevelWidgets())if(auto*m=qobject_cast<QMenu*>(w))if(m->isVisible())for(auto*a:m->actions())if(a->text()==text)return m;return nullptr;}
static QDialog*visibleDestDialog(QListWidget**listOut){for(auto*w:QApplication::topLevelWidgets())if(auto*d=qobject_cast<QDialog*>(w))if(d->isVisible())if(auto*l=d->findChild<QListWidget*>()){if(listOut)*listOut=l;return d;}return nullptr;}
static bool runContextAction(QTreeView*view,Item*item,const QString&actionText,const QString&destContains,
                             const QStringList &excluded={}){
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
      for(int i=0;i<list->count();++i)
        for(const auto &title:excluded)
          req(!list->item(i)->text().contains(title),"no destination in moved subtree");
      if(destContains.isEmpty()){dlg->reject();chosen=true;return;}
     int row=-1;for(int i=0;i<list->count();++i)if(list->item(i)->text().contains(destContains)){row=i;break;}
     if(row>=0){list->setCurrentRow(row);dlg->accept();chosen=true;}else{std::cerr<<"dest not found: "<<destContains.toStdString()<<" options:";for(int i=0;i<list->count();++i)std::cerr<<" ["<<list->item(i)->text().toStdString()<<"]";std::cerr<<"\n";dlg->reject();}
   });
   m->close();std::cerr<<"triggering "<<actionText.toStdString()<<"\n";act->trigger();
 });
 auto*tw=static_cast<QTreeWidget*>(view);QRect r=view->visualRect(tw->indexFromItem(item));QPoint p=r.center();QContextMenuEvent ev(QContextMenuEvent::Mouse,p,view->viewport()->mapToGlobal(p));
 QApplication::sendEvent(view->viewport(),&ev);QApplication::processEvents();
 return sawMenu&&sawDialog&&chosen;
}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);preferences().setValue("autoSave",true);preferences().sync();
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 {
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();
 Tree*tree=findTree(&d);Branch*branch=findBranch(&d);auto*page=findPage(&d);req(tree&&branch&&page,"widgets");
 auto*add=findAction(&d,"图鉴");auto*addSecond=findAction(&d,"词条");req(add&&addSecond,"actions");
 add->trigger();commitTitle(tree,"Alpha");
 add->trigger();commitTitle(tree,"Beta");
  Item*alpha=nullptr,*beta=nullptr;for(int i=0;i<tree->topLevelItemCount();++i){auto*it=tree->topLevelItem(i);if(it->text(0)=="Alpha")alpha=it;if(it->text(0)=="Beta")beta=it;}
  req(alpha&&beta,"created Alpha/Beta");
  auto *hidden = new Entry(beta,"HiddenOwner");
  hidden->setData(0,Private,true);
  branch->appendEntry(hidden,new Entry(nullptr,"HiddenNote"));
 tree->setCurrentItem(alpha);app.processEvents();
 addSecond->trigger();commitTitle(branch,"Child");
 Item*child=branch->current();req(child&&child->text(0)=="Child","created Child");
 page->setFocus();app.processEvents();page->insertPlainText("child body");app.processEvents();
 // 1) copy second-level Child from Alpha to Beta top-level
 tree->setCurrentItem(alpha);app.processEvents();branch->selectItem(child);app.processEvents();
  bool ok=runContextAction(branch,child,"复制到……","Beta（顶层）",{"HiddenOwner","HiddenNote"});std::cerr<<"copy second="<<ok<<"\n";req(ok,"copy second-level action");
 req(tree->currentItem()==beta,"copy second switches owner");
 auto betaEntries=branch->entries(beta);req(betaEntries.size()==1,"copy second placed under Beta");
 Item*copiedChild=betaEntries.value(0);req(copiedChild->text(0)=="Child","copied child title");
 req(copiedChild->data(0,Body).toString().contains("child body"),"copied child body");
  req(copiedChild->data(0,EntryFile).toString().isEmpty(),"copied child gets new file");
  req(!static_cast<WritingPage*>(page)->history.canUndo(),"copy starts with independent history");
  tree->setCurrentItem(alpha);branch->selectItem(child);
  QTest::keyClick(page,Qt::Key_Z,Qt::ControlModifier);
  req(page->toPlainText().isEmpty() && copiedChild->data(0,Body).toString().contains("child body"),
      "undo on original cannot affect copy");
  QTest::keyClick(page,Qt::Key_Y,Qt::ControlModifier);
  tree->setCurrentItem(beta);
 // 2) move copied Child from Beta back to Alpha top-level
 branch->selectItem(copiedChild);app.processEvents();
 ok=runContextAction(branch,copiedChild,"移动到……","Alpha（顶层）");std::cerr<<"move second="<<ok<<"\n";req(ok,"move second-level action");
 req(itemOwner(copiedChild)==alpha,"moved child owner Alpha");
 req(branch->entries(alpha).size()==2,"Alpha now has two second-level entries");
 req(copiedChild->parent()==nullptr,"moved child at top level");
 req(copiedChild->data(0,Body).toString().contains("child body"),"moved child body kept");
 // 3) copy first-level Alpha to Beta (with branch entries)
 tree->setCurrentItem(alpha);app.processEvents();
  ok=runContextAction(tree,alpha,"复制到……","Beta",{"HiddenOwner"});std::cerr<<"copy first="<<ok<<"\n";req(ok,"copy first-level action");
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
 {NotebookWindow d2(dir);req(d2.start(),"restart");d2.show();app.processEvents();Tree*t2=findTree(&d2);Branch*b2=findBranch(&d2);
  QStringList titles;for(int i=0;i<t2->topLevelItemCount();++i)titles<<t2->topLevelItem(i)->text(0);
  std::cerr<<"restart top titles="<<titles.join(",").toStdString()<<"\n";
  req(titles.count("Alpha")==1 && titles.count("Alpha 2")==1,"copied/moved first has a unique name");
  int childBodies=0;for(int i=0;i<t2->topLevelItemCount();++i){auto*it=t2->topLevelItem(i);for(auto*e:b2->entries(it))if(e->data(0,Body).toString().contains("child body"))childBodies++;}
  std::cerr<<"restart child bodies="<<childBodies<<"\n";
  req(childBodies==4,"second-level copies persisted");
   d2.close();app.processEvents();}
  QString entryFile;
  {
    NotebookWindow d(dir);req(d.start(),"start level change");d.show();app.processEvents();
    auto *t=findTree(&d);auto *b=findBranch(&d);auto *p=findPage(&d);
    auto *item=t->entryAt(0);
    t->setCurrentItem(item);item->setText(0,"Topic");
    auto *nested=new Entry(item,"Nested");
    auto *note=new Entry(nullptr,"Note");note->setData(0,Body,"nested note");
    b->appendEntry(nested,note);
    auto *sub=new Entry(nullptr,"Sub");b->appendEntry(nested,sub,note);
    nested->setData(0,Private,true);
    findAction(&d,"保存")->trigger();app.processEvents();
    entryFile=item->data(0,EntryFile).toString();
    req(!entryFile.isEmpty(),"file before level change");
    p->insertPlainText("unsaved ");
    QImage image(30,20,QImage::Format_RGB32);image.fill(Qt::yellow);
    QApplication::clipboard()->setImage(image);
    QTest::keyClick(p,Qt::Key_V,Qt::ControlModifier);
    auto before=p->toPlainText();
    req(before.contains(QChar::ObjectReplacementCharacter),"image before level change");
    req(runContextAction(t,item,"降低为词条","",{"Topic","Nested","Note"}),"cancel lower");
    req(t->currentItem()==item&&b->entries(item).size()==2,"cancel preserves both trees");
    req(runContextAction(t,item,"降低为词条","Beta（顶层）",{"Topic","Nested","Note"}),"lower");
    auto *beta=t->currentItem();
    req(beta->text(0)=="Beta"&&b->current()==item&&itemOwner(item)==beta,"lower selected");
    req(item->childCount()==3&&nested->parent()==item&&note->parent()==nested&&sub->parent()==note,
        "first and second descendants move together");
    req(itemOwner(sub)==beta&&b->entries(nested).isEmpty()&&b->entries(item).isEmpty(),"owner transfer");
    req(!nested->isExpanded()&&Tree::isPrivate(nested),"private subtree stays collapsed");
    req(p->toPlainText()==before&&item->data(0,Dirty).toBool(),"body and selection after lower");
    QTest::keyClick(p,Qt::Key_Z,Qt::ControlModifier);
    req(!p->toPlainText().contains(QChar::ObjectReplacementCharacter) &&
        p->toPlainText().contains("unsaved"),"undo image after lower");
    QTest::keyClick(p,Qt::Key_Y,Qt::ControlModifier);
    req(p->toPlainText()==before,"redo image after lower");
    req(d.close(),"save lower");
  }
  {
    NotebookWindow d(dir);req(d.start(),"restart after lower");d.show();app.processEvents();
    auto *t=findTree(&d);auto *b=findBranch(&d);auto *p=findPage(&d);
    auto *item=b->current();
    req(item&&item->text(0)=="Topic"&&item->data(0,EntryFile).toString()=="main/Beta/Topic.md","lower persisted");
    auto *beta=itemOwner(item);
    auto *nested = b->findItems("Nested", Qt::MatchExactly | Qt::MatchRecursive).value(0);
    req(item->childCount()==3 && nested && nested->parent()==item && Tree::isPrivate(nested),
        "private nested child persisted");
    req(p->toPlainText().contains("unsaved")&&p->toPlainText().contains(QChar::ObjectReplacementCharacter),"content persisted");
    p->moveCursor(QTextCursor::End);
    p->insertPlainText("promotion");
    req(runContextAction(b,item,"提升为图鉴","根目录"),"promote");
    QTest::keyClick(p,Qt::Key_Z,Qt::ControlModifier);
    req(!p->toPlainText().contains("promotion") && p->toPlainText().contains("unsaved"),
        "undo after promotion");
    req(t->currentItem()==item&&!isSecondLevel(item)&&!item->parent()&&b->owner()==item,"promote selected");
    req(b->entries(beta).isEmpty()&&b->entries(item).size()==3&&itemOwner(nested->child(0))==item,
        "promote children become own second-level entries");
    req(d.close(),"save promote");
  }
  {
    NotebookWindow d(dir);req(d.start(),"restart after promote");d.show();app.processEvents();
    auto *t=findTree(&d);auto *b=findBranch(&d);
    auto *item=t->currentItem();
    req(item&&item->text(0)=="Topic"&&item->data(0,EntryFile).toString().endsWith("/README.md"),"promotion persisted");
    auto *nested=b->findItems("Nested", Qt::MatchExactly).value(0);
    req(nested&&nested->childCount()&&nested->child(0)->data(0,Body).toString()=="nested note","child body persisted");
    req(nested->isHidden() && nested->child(0)->isHidden(), "private branch hidden after level changes");
    findAction(&d,"私密视图")->trigger();
    b->expandItem(nested);app.processEvents();
    req(runContextAction(b,nested->child(0),"提升为图鉴","Beta"),"promote nested entry");
    req(t->currentItem()->parent()&&t->currentItem()->parent()->text(0)=="Beta"&&
        b->entries(t->currentItem()).size()==1,"promote under another parent");
    req(d.close(),"save nested promotion");
  }
 std::cerr<<"ok\n";return 0;
}
} // namespace copy_move_entry_probe
