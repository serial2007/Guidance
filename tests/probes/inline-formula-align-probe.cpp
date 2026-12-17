#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1200,400);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load(QStringLiteral("年的新生个体的数量为： $n = 0.9 \\cdot \\min(K_F, 2.5K_M)$\n"),"");page->reflowLayout();app.processEvents();
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
  if(auto*l=b.layout()){auto ln=l->lineAt(0);std::cerr<<"line h="<<ln.height()<<" asc="<<ln.ascent()<<" desc="<<ln.descent()<<" y="<<ln.y()<<"\n";}
  for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)){auto im=cf.toImageFormat();int fp=it.fragment().position();QTextCursor ca(page->document()),cb(page->document());ca.setPosition(fp);cb.setPosition(fp+1);QRect r1=page->cursorRect(ca),r2=page->cursorRect(cb);QRect r(r1.left(),r1.top(),r2.left()-r1.left(),r1.height());std::cerr<<"formula src="<<cf.property(FormulaMeta::Source).toString().toStdString()<<" img="<<im.width()<<"x"<<im.height()<<" rect="<<r.x()<<","<<r.y()<<","<<r.width()<<"x"<<r.height()<<" padT="<<cf.property(FormulaMeta::InlinePadTop).toDouble()<<" padB="<<cf.property(FormulaMeta::InlinePadBottom).toDouble()<<" desc="<<cf.property(FormulaMeta::DescentFraction).toDouble()<<" h10="<<cf.property(FormulaMeta::HeightAt10).toDouble()<<" valign="<<int(cf.verticalAlignment())<<"\n";}}
 }
 QImage img(page->viewport()->size(),QImage::Format_ARGB32);img.fill(Qt::white);QPainter p(&img);page->viewport()->render(&p);p.end();img.save("build/tmp/inline-formula-align.png");
 page->grab().save("build/tmp/inline-formula-align-grab.png");
 return 0;}
