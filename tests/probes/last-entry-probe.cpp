#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace last_entry_probe {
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
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);preferences().setValue("autoSave",true);preferences().sync();
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 {
   NotebookWindow d(dir);req(d.start(),"start1");d.resize(1100,700);d.show();QApplication::processEvents();
   Tree*tree=findTree(&d);Branch*branch=findBranch(&d);req(tree&&branch,"widgets");
   auto*add=findAction(&d,"图鉴");auto*addSecond=findAction(&d,"词条");req(add&&addSecond,"actions");
   add->trigger();commitTitle(tree,"Alpha");
   add->trigger();commitTitle(tree,"Beta");
   req(d.windowTitle()=="Beta* - Guidance","new atlas title");
   Item*alpha=nullptr,*beta=nullptr;for(int i=0;i<tree->topLevelItemCount();++i){auto*it=tree->topLevelItem(i);if(it->text(0)=="Alpha")alpha=it;if(it->text(0)=="Beta")beta=it;}
   req(alpha&&beta,"created first items");
   tree->setCurrentItem(alpha);QApplication::processEvents();
   req(d.windowTitle()=="Alpha* - Guidance","switch atlas title");
    addSecond->trigger();commitTitle(branch,"Child");
   Item*child=branch->current();req(child&&child->text(0)=="Child","created second item");
   auto*page=findPage(&d);req(page,"page");page->setFocus();QApplication::processEvents();page->insertPlainText("child body");QApplication::processEvents();
   std::cerr<<"before close tree="<<tree->currentItem()->text(0).toStdString()<<" branch="<<(branch->current()?branch->current()->text(0):QString()).toStdString()<<" childFile="<<child->data(0,EntryFile).toString().toStdString()<<"\n";
   d.close();QApplication::processEvents();
   req(!child->data(0,EntryFile).toString().isEmpty(),"entry file assigned");
   std::cerr<<"saved lastEntryFile="<<preferences().value("lastEntryFile").toString().toStdString()<<"\n";
 }
 {
   NotebookWindow d(dir);req(d.start(),"start2");d.resize(1100,700);d.show();QApplication::processEvents();
   Tree*tree=findTree(&d);Branch*branch=findBranch(&d);auto*page=findPage(&d);
   std::cerr<<"restored tree="<<(tree->currentItem()?tree->currentItem()->text(0):QString()).toStdString()<<" branch="<<(branch->current()?branch->current()->text(0):QString()).toStdString()<<" body=["<<page->toPlainText().toStdString()<<"]\n";
   req(tree->currentItem()&&tree->currentItem()->text(0)=="Alpha","restored owner tree selection");
   req(branch->current()&&branch->current()->text(0)=="Child","restored second-level selection");
   req(page->toPlainText().contains("child body"),"restored last entry content");
   req(d.windowTitle()=="Child - Guidance","restored child title");
   d.close();QApplication::processEvents();
 }
 {
   NotebookWindow d(dir);req(d.start(),"start3");d.resize(1100,700);d.show();QApplication::processEvents();
   Tree*tree=findTree(&d);Branch*branch=findBranch(&d);
   req(tree->currentItem()&&tree->currentItem()->text(0)=="Alpha","reopen keeps owner");
   req(branch->current()&&branch->current()->text(0)=="Child","reopen keeps second-level");
   d.close();QApplication::processEvents();
 }
  {
    NotebookWindow d(dir);
    req(d.start(), "open expansion fixture");
    auto *tree = findTree(&d);
    auto *branch = findBranch(&d);
    auto *owner = tree->currentItem();
    auto *group = branch->current();
    new Entry(owner, "Nested");
    branch->appendEntry(owner, new Entry(nullptr, "Leaf"), group);
    auto *folded = new Entry(nullptr, "Folded");
    branch->appendEntry(owner, folded);
    branch->appendEntry(owner, new Entry(nullptr, "Hidden leaf"), folded);
    group->setText(0, "Renamed child");
    req(d.windowTitle()=="Renamed child* - Guidance","active entry renamed");
    owner->setText(0, "Other name");
    req(d.windowTitle()=="Renamed child* - Guidance","inactive rename keeps active title");
    owner->setText(0, "Alpha");
    findAction(&d, "保存")->trigger();
    req(d.windowTitle()=="Renamed child - Guidance","saved title clears dirty marker");
    owner->setExpanded(true);
    owner->setExpanded(false);
    folded->setExpanded(false);
    group->setExpanded(true);
    tree->setCurrentItem(tree->recentPage);
    tree->setCurrentItem(owner);
    req(group->isExpanded() && !folded->isExpanded(), "switch owner preserves independent folds");
    branch->selectItem(group);
    req(d.close(), "save expansion fixture");
  }
  {
    NotebookWindow d(dir);
    req(d.start(), "reopen expansion fixture");
    auto *tree = findTree(&d);
    auto *branch = findBranch(&d);
    req(tree->currentItem()->text(0) == "Alpha" && !tree->currentItem()->isExpanded(),
        "first column remembers collapse");
    auto *folded = branch->findItems("Folded", Qt::MatchExactly).value(0);
    req(branch->current() && branch->current()->text(0) == "Renamed child" &&
        branch->current()->isExpanded() && folded && !folded->isExpanded(),
        "second column restores only expanded nodes");
    branch->collapseAll();
    tree->setCurrentItem(tree->recentPage);
    tree->setCurrentItem(tree->findItems("Alpha", Qt::MatchExactly).first());
    req(!branch->topLevelItem(0)->isExpanded(), "collapse all survives owner switch");
    auto choose = [&](const QString &pane, const QString &name) {
      for (auto *button : d.findChildren<QToolButton *>())
        if (button->toolTip() == pane) {
          auto *action = findAction(button, name);
          req(action && action->isEnabled(), "expansion option");
          action->trigger();
          return;
        }
      req(false, "missing expansion menu");
    };
    choose("图鉴选项", "默认折叠");
    choose("词条选项", "默认展开");
    req(!tree->currentItem()->isExpanded() && branch->topLevelItem(0)->isExpanded() &&
        branch->topLevelItem(1)->isExpanded(), "different defaults apply immediately");
    choose("图鉴选项", "全部展开");
    choose("词条选项", "全部折叠");
    req(tree->currentItem()->isExpanded() && !branch->topLevelItem(0)->isExpanded(),
        "temporary changes override current display");
    d.close();
  }
  {
    NotebookWindow d(dir);
    req(d.start(), "reopen defaults");
    auto *tree = findTree(&d);
    auto *branch = findBranch(&d);
    tree->setCurrentItem(tree->findItems("Alpha", Qt::MatchExactly).first());
    req(!tree->currentItem()->isExpanded() && branch->topLevelItemCount() == 2 &&
        branch->topLevelItem(0)->isExpanded() && branch->topLevelItem(1)->isExpanded(),
        "explicit defaults survive one-off changes and reopening");
    d.close();
  }
  // Each possible private ancestor must prevent restoring the same target.
 for (int level = 0; level < 4; ++level) {
   const auto folder = data.filePath("privacy" + QString::number(level));
   QDir().mkpath(folder);
   dataDirectory() = folder;
   const auto last = RecentFiles(preferences(), folder + "/notebook.json").lastEntryKey();
   preferences().remove(last);
   QString file, key;
   {
     NotebookWindow d(folder);
     req(d.start(), "start privacy fixture");
     auto *tree = findTree(&d);
     auto *branch = findBranch(&d);
     auto *parent = new Entry(tree->invisibleRootItem(), "Parent");
     auto *owner = new Entry(parent, "Owner");
     auto *group = new Entry(nullptr, "Group");
     auto *leaf = new Entry(nullptr, "Hidden");
     branch->appendEntry(owner, group);
     branch->appendEntry(owner, leaf, group);
     tree->setCurrentItem(owner);
     branch->selectItem(leaf);
     findPage(&d)->insertPlainText("private body");
     findAction(&d, "保存")->trigger();
     file = leaf->data(0, EntryFile).toString();
     key = RecentFiles::entryKey(leaf);
     req(!file.isEmpty(), "saved private fixture");
     Item *chain[] = {parent, owner, group, leaf};
     chain[level]->setData(0, Private, true);
     req(d.close() && preferences().value(last) == ":recent", "private exit");
   }
   auto verify = [&] {
     NotebookWindow d(folder);
     req(d.start() && d.windowTitle().contains("最近的文件") &&
             findTree(&d)->currentItem()==findTree(&d)->recentPage && !findBranch(&d)->current() &&
             !findPage(&d)->toPlainText().contains("Hidden") &&
             preferences().value(last) == ":recent", "safe startup");
     for (const auto &name : preferences().allKeys())
       if (name.startsWith("recent/"))
         req(!preferences().value(name).toStringList().join('\n').contains(key),
             "no private history on disk");
     req(d.close(), "close recent");
   };
   verify();
   // Simulate a previous version that persisted both the path and a pin.
   preferences().setValue(last, file);
   RecentFiles stale(preferences(), folder + "/notebook.json");
   stale.visit(key);
   const auto id = QCryptographicHash::hash(key.toUtf8(), QCryptographicHash::Sha256).toHex();
   stale.activate("guidance:pin/" + QString::fromLatin1(id));
   verify();
 }
 std::cerr<<"ok\n";return 0;
}
} // namespace last_entry_probe
