#include "tests/probe.h"
#include <iostream>

namespace formula_width_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QString viewBox(const QString&svg){static QRegularExpression re("viewBox=\"([^\"]+)\"");auto m=re.match(svg);return m.hasMatch()?m.captured(1):QString();}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 std::cerr<<"diag platform="<<QGuiApplication::platformName().toStdString()<<" screenDpr="<<QGuiApplication::primaryScreen()->devicePixelRatio()<<" winDpr="<<page->window()->devicePixelRatioF()<<" viewportDpr="<<page->viewport()->devicePixelRatioF()<<"\n";
 QString md=QStringLiteral("按手册判据在整块上测：固定负载，其他输入置有效态，扫某个输入；输出满足 $V_{OH} \\ge V_{OH(\\min)}$ 的最大输入为 $V_{IL}$，输出满足 $V_{OL} \\le V_{OL(\\max)}$ 的最小输入为 $V_{IH}$。一次只扫一个输入，地址和使能要置成让输出随该输入变化的状态。");
 ed->load(md,"");page->reflowLayout();app.processEvents();
 int idx=0;
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){
  auto cf=it.fragment().charFormat();if(!FormulaMeta::isFormula(cf))continue;
  auto img=cf.toImageFormat();QString src=cf.property(FormulaMeta::Source).toString();QString asset=img.name();
  QString svg=Formula::mathjaxSvg(src,false);
  double fs=cf.property(FormulaMeta::FontSize).toDouble(),w10=cf.property(FormulaMeta::WidthAt10).toDouble(),h10=cf.property(FormulaMeta::HeightAt10).toDouble();
  double zoom=ZoomMeta::factor(page->document());
  QImage rendered=Formula::displayImage(page->document(),cf,QSize(qRound(img.width()),qRound(img.height())));
  std::cerr<<idx++<<" src=["<<src.toStdString()<<"] asset="<<asset.toStdString()<<" fs="<<fs<<" w10="<<w10<<" h10="<<h10<<" img="<<img.width()<<"x"<<img.height()<<" expected="<<w10*fs/10*zoom<<"x"<<h10*fs/10*zoom<<" viewBox="<<viewBox(svg).toStdString()<<" pad="<<cf.property(FormulaMeta::InlinePadTop).toDouble()<<","<<cf.property(FormulaMeta::InlinePadBottom).toDouble()<<" asc="<<cf.verticalAlignment()<<" rendered="<<rendered.width()<<"x"<<rendered.height()<<"\n";
 }
 // Simulate stale/squashed stored WidthAt10/HeightAt10 in an old document
 int fi=0;
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){
  auto cf=it.fragment().charFormat();if(!FormulaMeta::isFormula(cf))continue;
  if(fi==1||fi==3){
   QString src=cf.property(FormulaMeta::Source).toString();
   QTextCursor c(page->document());c.setPosition(it.fragment().position());c.setPosition(c.position()+1,QTextCursor::KeepAnchor);
   auto img=cf.toImageFormat();double fs=cf.property(FormulaMeta::FontSize).toDouble();double h10=cf.property(FormulaMeta::HeightAt10).toDouble();
   img.setProperty(FormulaMeta::WidthAt10,cf.property(FormulaMeta::WidthAt10).toDouble()*0.68);
   img.setWidth(img.width()*0.68);img.setHeight((h10+cf.property(FormulaMeta::InlinePadTop).toDouble()+cf.property(FormulaMeta::InlinePadBottom).toDouble())*fs/10.0);
   c.setCharFormat(img);
  }
  fi++;
 }
 page->reflowLayout();app.processEvents();
 fi=0;
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){
  auto cf=it.fragment().charFormat();if(!FormulaMeta::isFormula(cf))continue;
  QString src=cf.property(FormulaMeta::Source).toString();
  QTextCursor at(b);
  at.setPosition(it.fragment().position());
  at.setPosition(at.position()+1, QTextCursor::KeepAnchor);
  cf=page->viewpoint().displayFormat(at);
  req(FormulaMeta::isFormula(cf) && cf.stringProperty(FormulaMeta::Source)==src, "displayed formula source");
  QString svg=Formula::mathjaxSvg(src,false);QStringList vb=viewBox(svg).split(' ',Qt::SkipEmptyParts);
  double vw10=vb.size()==4?vb[2].toDouble()/75.0:0, vh10=vb.size()==4?vb[3].toDouble()/75.0:0;
  double w10=cf.property(FormulaMeta::WidthAt10).toDouble(),h10=cf.property(FormulaMeta::HeightAt10).toDouble();
  if(fi==1||fi==3){std::cerr<<"fixed"<<fi<<" stored+saved w10="<<w10<<" vs "<<vw10<<" h10="<<h10<<" vs "<<vh10<<"\n";req(qAbs(w10-vw10)<0.02,"intrinsic width restored");req(qAbs(h10-vh10)<0.02,"intrinsic height restored");}
  fi++;
 }
 req(fi==4,"all formulas after reflow");
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(!FormulaMeta::isFormula(cf))continue;auto im=cf.toImageFormat();QImage res=qvariant_cast<QImage>(page->document()->resource(QTextDocument::ImageResource,QUrl(im.name())));std::cerr<<"resource="<<res.width()<<"x"<<res.height()<<" dpr="<<res.devicePixelRatio()<<" logicalImg="<<im.width()<<"x"<<im.height()<<" viewportDpr="<<page->viewport()->devicePixelRatioF()<<"\n";break;}
 {int fi=0;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(!FormulaMeta::isFormula(cf))continue;if(fi==0||fi==1){int pos=it.fragment().position();QTextCursor a(page->document()),c(page->document());a.setPosition(pos);c.setPosition(pos+1);QRect r1=page->cursorRect(a),r2=page->cursorRect(c);auto im=cf.toImageFormat();std::cerr<<"rect"<<fi<<" r1="<<r1.x()<<","<<r1.y()<<","<<r1.width()<<"x"<<r1.height()<<" r2="<<r2.x()<<","<<r2.y()<<","<<r2.width()<<"x"<<r2.height()<<" img="<<im.width()<<"x"<<im.height()<<" valign="<<int(cf.verticalAlignment())<<"\n";}fi++;}}
 page->grab().save("build/tmp/formula-width-probe.png");
 std::cerr<<"saved\n";return 0;
}
} // namespace formula_width_probe
