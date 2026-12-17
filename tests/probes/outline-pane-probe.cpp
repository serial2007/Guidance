#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QString md=data.path()+"/note.md";{QFile f(md);req(f.open(QIODevice::WriteOnly),"write md");f.write("# H1\n\ntext\n\n## H2\n\n### (a) $x(t)=e^{-at}u(-t),\\ a>0$\n\n### **(b)** $x$ and $y$\n\n### $z$\n");f.close();}
 Diary d(dir,md);req(d.start(),"start");d.resize(1000,600);d.show();app.processEvents();
 QListWidget*outline=nullptr;for(auto*l:d.findChildren<QListWidget*>())if(l->count()>0&&l->item(0)->text().contains("H1"))outline=l;
  req(outline!=nullptr,"outline has headings");req(outline->isVisible(),"outline visible in markdown mode");
  req(outline->count()==5 && outline->item(2)->text().trimmed()==R"((a) x(t)=e^{-at}u(-t),\ a>0)" &&
      outline->item(3)->text().trimmed()=="(b) x and y" && outline->item(4)->text().trimmed()=="z",
      "outline shows formula source without placeholders or delimiters");
  req(outline->item(2)->toolTip()==outline->item(2)->text().trimmed(),"full formula tooltip");
 auto verifyEdge = [&](Diary &window) {
   auto *split=window.findChild<QSplitter*>("outlineSplit");
   req(split && split->handle(1)->isVisible(),"outline resize handle");
   auto *handle=split->handle(1);
   const auto shot=handle->grab().toImage();
   req(shot.width()>=4 && shot.height()>50,"draggable width");
   for(int y=0; y<shot.height(); ++y)
     req(shot.pixelColor(shot.width()-1,y)==QColor("#b4b4b4"),"unbroken outline right border");
 };
 verifyEdge(d);
 QAction*act=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="大纲")act=a;req(act&&act->isChecked(),"outline action checked");
 // normal mode optional
 QDir().mkpath(dir+"/normal");Diary d2(dir+"/normal");d.close();app.processEvents();req(d2.start(),"start normal");d2.resize(1000,600);d2.show();app.processEvents();
 QListWidget*out2=nullptr;for(auto*l:d2.findChildren<QListWidget*>())if(l->count()>0&&(l->item(0)->text().contains("H1")||l->item(0)->text().contains("无标题")))out2=l;
 req(out2&&!out2->isVisible(),"normal mode outline optional hidden default");
 for(auto*a:d2.findChildren<QAction*>())if(a->text()=="大纲"){a->trigger();break;}
  app.processEvents();req(out2->isVisible(),"normal mode outline can be enabled");
 verifyEdge(d2);
 auto *split=d2.findChild<QSplitter*>("outlineSplit");
 split->setSizes({225,500});
 app.processEvents();
 verifyEdge(d2);
 std::cerr<<"ok\n";return 0;
}
