#include "tests/probe.h"
#include <iostream>

namespace formula_load_reset_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("正文 $x^2$ 结束\n\n$$\n\\frac{1}{2}\n$$\n","");page->reflowLayout();app.processEvents();
 auto read=[&](){QList<QPair<double,QSizeF>> out;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if (FormulaMeta::isFormula(cf)) {
   QTextCursor at(b);
   at.setPosition(it.fragment().position());
   at.setPosition(at.position()+1, QTextCursor::KeepAnchor);
   const auto shown = page->viewpoint().displayFormat(at);
   req(FormulaMeta::isFormula(shown) && shown.stringProperty(FormulaMeta::Source)==cf.stringProperty(FormulaMeta::Source),
       "displayed formula source");
   out.append({cf.property(FormulaMeta::FontSize).toDouble(),QSizeF(shown.toImageFormat().width(),shown.toImageFormat().height())});
 }}return out;};
 auto before=read();req(before.size()==2,"two formulas");
 // distort stored initial dims and wanted properties, keeping font size/intrinsic metrics
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(!FormulaMeta::isFormula(cf))continue;QTextCursor fc(page->document());fc.setPosition(it.fragment().position());fc.setPosition(fc.position()+1,QTextCursor::KeepAnchor);auto img=cf.toImageFormat();img.setWidth(img.width()*3.5);img.setHeight(img.height()*2.5);img.setProperty(ImageMeta::WantedWidth,img.width());img.setProperty(ImageMeta::WantedHeight,img.height());img.setProperty(ZoomMeta::ImageWidth,img.width());img.setProperty(ZoomMeta::ImageHeight,img.height());fc.setCharFormat(img);}
 page->reflowLayout();app.processEvents();
 auto after=read();req(after.size()==before.size(),"formula count after reflow");
 for(int i=0;i<before.size();++i){
   std::cerr<<"formula"<<i<<" fs="<<after[i].first<<" before="<<before[i].second.width()<<"x"<<before[i].second.height()<<" after="<<after[i].second.width()<<"x"<<after[i].second.height()<<"\n";
   req(qAbs(after[i].first-before[i].first)<0.01,"font size preserved");
   req(qAbs(after[i].second.width()-before[i].second.width())<0.05,"width recomputed from font size");
   req(qAbs(after[i].second.height()-before[i].second.height())<0.5,"height recomputed from font size");
 }
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_load_reset_probe
