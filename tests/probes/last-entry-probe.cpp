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
 QApplication::processEvents();
 QLineEdit*edit=tree->viewport()->findChild<QLineEdit*>();
 if(!edit)edit=qobject_cast<QLineEdit*>(QApplication::focusWidget());
 if(edit){edit->setText(title);QTest::keyClick(edit,Qt::Key_Return);QApplication::processEvents();}
 else if(auto*it=tree->currentItem())it->setText(0,title);
}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);preferences().setValue("autoSave",true);preferences().sync();
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 {
   Diary d(dir);req(d.start(),"start1");d.resize(1100,700);d.show();QApplication::processEvents();
   Tree*tree=findTree(&d);Branch*branch=findBranch(&d);req(tree&&branch,"widgets");
   auto*add=findAction(&d,"词条");auto*addSecond=findAction(&d,"二级词条");req(add&&addSecond,"actions");
   add->trigger();commitTitle(tree,"Alpha");
   add->trigger();commitTitle(tree,"Beta");
   Item*alpha=nullptr,*beta=nullptr;for(int i=0;i<tree->topLevelItemCount();++i){auto*it=tree->topLevelItem(i);if(it->text(0)=="Alpha")alpha=it;if(it->text(0)=="Beta")beta=it;}
   req(alpha&&beta,"created first items");
   tree->setCurrentItem(alpha);QApplication::processEvents();
   addSecond->trigger();commitTitle(tree,"Child");
   Item*child=branch->current();req(child&&child->text(0)=="Child","created second item");
   auto*page=findPage(&d);req(page,"page");page->setFocus();QApplication::processEvents();page->insertPlainText("child body");QApplication::processEvents();
   std::cerr<<"before close tree="<<tree->currentItem()->text(0).toStdString()<<" branch="<<(branch->current()?branch->current()->text(0):QString()).toStdString()<<" childFile="<<child->data(0,EntryFile).toString().toStdString()<<"\n";
   d.close();QApplication::processEvents();
   req(!child->data(0,EntryFile).toString().isEmpty(),"entry file assigned");
   std::cerr<<"saved lastEntryFile="<<preferences().value("lastEntryFile").toString().toStdString()<<"\n";
 }
 {
   Diary d(dir);req(d.start(),"start2");d.resize(1100,700);d.show();QApplication::processEvents();
   Tree*tree=findTree(&d);Branch*branch=findBranch(&d);auto*page=findPage(&d);
   std::cerr<<"restored tree="<<(tree->currentItem()?tree->currentItem()->text(0):QString()).toStdString()<<" branch="<<(branch->current()?branch->current()->text(0):QString()).toStdString()<<" body=["<<page->toPlainText().toStdString()<<"]\n";
   req(tree->currentItem()&&tree->currentItem()->text(0)=="Alpha","restored owner tree selection");
   req(branch->current()&&branch->current()->text(0)=="Child","restored second-level selection");
   req(page->toPlainText().contains("child body"),"restored last entry content");
   d.close();QApplication::processEvents();
 }
 {
   Diary d(dir);req(d.start(),"start3");d.resize(1100,700);d.show();QApplication::processEvents();
   Tree*tree=findTree(&d);Branch*branch=findBranch(&d);
   req(tree->currentItem()&&tree->currentItem()->text(0)=="Alpha","reopen keeps owner");
   req(branch->current()&&branch->current()->text(0)=="Child","reopen keeps second-level");
   d.close();QApplication::processEvents();
 }
 std::cerr<<"ok\n";return 0;
}
