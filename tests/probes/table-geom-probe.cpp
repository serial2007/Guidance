#include "tests/probe.h"
#include <iostream>

namespace table_geom_probe {
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);NotebookWindow d(dir);d.start();d.resize(1200,700);d.show();app.processEvents();
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 ed->load("text\n","");QTextCursor tc(page->document());tc.movePosition(QTextCursor::End);tc.insertBlock();auto*t=tc.insertTable(2,3);for(int r=0;r<2;r++)for(int i=0;i<3;i++)t->cellAt(r,i).firstCursorPosition().insertText(QString("r%1c%2").arg(r).arg(i));Markdown::layoutTable(t,{100,150,200},5);page->reflowLayout();app.processEvents();
 auto fr=page->document()->documentLayout()->frameBoundingRect(t);
 std::cerr<<"frame doc x="<<fr.x()<<" y="<<fr.y()<<" w="<<fr.width()<<" h="<<fr.height()<<" right="<<fr.right()<<" bottom="<<fr.bottom()<<" scroll="<<page->horizontalScrollBar()->value()<<","<<page->verticalScrollBar()->value()<<" vp="<<page->viewport()->geometry().x()<<","<<page->viewport()->geometry().y()<<"\n";
 for(int r=0;r<2;r++){for(int c=0;c<3;c++){auto cr=page->cursorRect(t->cellAt(r,c).firstCursorPosition());std::cerr<<"cell("<<r<<","<<c<<") cursorRect "<<cr.x()<<","<<cr.y()<<" w="<<cr.width()<<" h="<<cr.height()<<" | ";}
  auto cr=page->cursorRect(t->cellAt(r,2).lastCursorPosition());std::cerr<<" last cursorRect "<<cr.x()<<","<<cr.y()<<"\n";}
 return 0;
}
} // namespace table_geom_probe
