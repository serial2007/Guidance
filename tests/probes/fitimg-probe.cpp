#include "tests/probe.h"
#include <iostream>

namespace fitimg_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction* findAction(QObject*r,const QString&t){for(auto*a:r->findChildren<QAction*>())if(a->text()==t)return a;return nullptr;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);NotebookWindow d(dir);req(d.start(),"start");d.resize(1200,700);d.show();app.processEvents();
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*fit=findAction(&d,"缩小超大图片");req(fit,"fit action");if(!fit->isChecked())fit->trigger();
 page->setSideLayout(0,16);app.processEvents();
 ed->load("hello\n","");QTextCursor c(page->document());c.movePosition(QTextCursor::End);c.insertBlock();QTextImageFormat im;im.setName("wide");im.setWidth(2000);im.setHeight(100);QImage q(2000,100,QImage::Format_ARGB32);q.fill(Qt::red);page->document()->addResource(QTextDocument::ImageResource,QUrl("wide"),q);c.insertImage(im);c.insertBlock();page->reflowLayout();app.processEvents();
 double w=-1;int pos=-1;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(it.fragment().charFormat().isImageFormat()){w=it.fragment().charFormat().toImageFormat().width();pos=it.fragment().position();}
 int vp=page->viewport()->width();int want=vp-32;
 std::cerr<<"fit="<<fit->isChecked()<<" vp="<<vp<<" want="<<want<<" w="<<w<<" hmax="<<page->horizontalScrollBar()->maximum()<<" vis="<<page->horizontalScrollBar()->isVisible()<<"\n";
 req(qAbs(w-want)<=1,"fit image width equals content width");
 QTextCursor a(page->document()),z(page->document());a.setPosition(pos);z.setPosition(pos+1);QRect ra=page->cursorRect(a),rz=page->cursorRect(z);int ix=qMin(ra.left(),rz.left());std::cerr<<"x="<<ix<<"\n";req(qAbs(ix-16)<=1,"fit image left content margin");
 req(page->horizontalScrollBar()->maximum()==0,"no hbar when fitted");
 fit->trigger();page->reflowLayout();app.processEvents();w=-1;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(it.fragment().charFormat().isImageFormat())w=it.fragment().charFormat().toImageFormat().width();
 std::cerr<<"after off w="<<w<<" hmax="<<page->horizontalScrollBar()->maximum()<<"\n";req(qAbs(w-2000)<1,"restored size when off");
 std::cerr<<"ok\n";return 0;
}
} // namespace fitimg_probe
