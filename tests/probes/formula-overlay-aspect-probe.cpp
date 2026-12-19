#include "tests/probe.h"
#include <iostream>

namespace formula_overlay_aspect_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1000,500);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("# 标题 $0.7V_{CC}$ 结尾\n","");page->reflowLayout();app.processEvents();
 QTextCharFormat cf;int pos=-1;
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto f=it.fragment().charFormat();if(FormulaMeta::isFormula(f)){cf=f;pos=it.fragment().position();break;}}
 req(pos>=0,"formula exists");
 const auto img=cf.toImageFormat();
 QTextCursor ca(page->document()),cb(page->document());ca.setPosition(pos);cb.setPosition(pos+1);QRect r1=page->cursorRect(ca),r2=page->cursorRect(cb);QRect frame(r1.left(),r1.top(),qRound(double(img.width())),qRound(double(img.height())));
 QRect cropRect(frame.left(),frame.top(),qRound(double(img.width())),qRound(double(img.height())));
 cropRect=cropRect.intersected(page->viewport()->rect());req(cropRect.width()>5&&cropRect.height()>5,"formula visible frame");
 QImage shot(page->viewport()->size(),QImage::Format_ARGB32);shot.fill(Qt::white);QPainter p(&shot);page->viewport()->render(&p);p.end();
 auto bboxRatio=[&](const QImage&im,int x0,int y0,int x1,int y1,double*outW,double*outH){int minx=99999,maxx=-1,miny=99999,maxy=-1;for(int y=qMax(0,y0);y<qMin(y1,im.height());++y)for(int x=qMax(0,x0);x<qMin(x1,im.width());++x){QColor c=im.pixelColor(x,y);if(c.red()<210||c.green()<210||c.blue()<210){minx=qMin(minx,x);maxx=qMax(maxx,x);miny=qMin(miny,y);maxy=qMax(maxy,y);}}req(maxx>=minx&&maxy>=miny,"formula ink found");*outW=maxx-minx+1;*outH=maxy-miny+1;return *outW / *outH;};
 double sw=0,sh=0;double shotRatio=bboxRatio(shot,cropRect.left(),cropRect.top(),cropRect.right()+1,cropRect.bottom()+1,&sw,&sh);
 const QString svg=Formula::mathjaxSvg(cf.property(FormulaMeta::Source).toString().trimmed(),false);
 QSvgRenderer renderer(svg.toUtf8());renderer.setAspectRatioMode(Qt::KeepAspectRatio);
 QImage ref(600,600,QImage::Format_ARGB32);ref.fill(Qt::white);QPainter rp(&ref);rp.setRenderHint(QPainter::Antialiasing,true);renderer.render(&rp,QRectF(0,0,600,600));rp.end();
 double rw=0,rh=0;double refRatio=bboxRatio(ref,0,0,600,600,&rw,&rh);
 std::cerr<<"shot ink="<<sw<<"x"<<sh<<" ratio="<<shotRatio<<" ref="<<rw<<"x"<<rh<<" ratio="<<refRatio<<"\n";
 req(qAbs(shotRatio-refRatio)/refRatio<0.08,"overlay formula aspect matches SVG");
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_overlay_aspect_probe
