#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QString md=data.path()+"/note.md";{QFile f(md);f.open(QIODevice::WriteOnly);f.write("# H1\n\ntext\n\n## H2\n");f.close();}
 Diary d(dir,md);req(d.start(),"start");d.resize(1000,600);d.show();app.processEvents();
 QListWidget*outline=nullptr;for(auto*l:d.findChildren<QListWidget*>())if(l->count()>0&&l->item(0)->text().contains("H1"))outline=l;
 req(outline!=nullptr,"outline has headings");req(outline->isVisible(),"outline visible in markdown mode");
 QAction*act=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="大纲")act=a;req(act&&act->isChecked(),"outline action checked");
 // normal mode optional
 QDir().mkpath(dir+"/normal");Diary d2(dir+"/normal");d.close();app.processEvents();req(d2.start(),"start normal");d2.resize(1000,600);d2.show();app.processEvents();
 QListWidget*out2=nullptr;for(auto*l:d2.findChildren<QListWidget*>())if(l->count()>0&&(l->item(0)->text().contains("H1")||l->item(0)->text().contains("无标题")))out2=l;
 req(out2&&!out2->isVisible(),"normal mode outline optional hidden default");
 for(auto*a:d2.findChildren<QAction*>())if(a->text()=="大纲"){a->trigger();break;}
 app.processEvents();req(out2->isVisible(),"normal mode outline can be enabled");
 std::cerr<<"ok\n";return 0;
}
