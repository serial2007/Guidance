#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QElapsedTimer>
#include <QThread>
#include <iostream>

namespace formula_paste_default_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction* findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
struct FInfo{QTextBlock block;int pos=0;QTextCharFormat cf;QTextImageFormat img;};
static QList<FInfo> formulas(WritingPage *page) {
  QList<FInfo> out;
  for (auto b=page->document()->begin(); b.isValid(); b=b.next())
    for (auto it=b.begin(); !it.atEnd(); ++it) {
      const auto frag=it.fragment();
      if (!FormulaMeta::isFormula(frag.charFormat())) continue;
      QTextCursor at(b);
      at.setPosition(frag.position());
      at.setPosition(frag.position()+1, QTextCursor::KeepAnchor);
      const auto cf=page->viewpoint().displayFormat(at);
      req(FormulaMeta::isFormula(cf) && cf.stringProperty(FormulaMeta::Source) ==
          frag.charFormat().stringProperty(FormulaMeta::Source), "projected formula matches body");
      out.append({b,frag.position(),cf,cf.toImageFormat()});
    }
  return out;
}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 Formula::prewarm();for(int i=0;i<80;i++){QThread::msleep(10);app.processEvents();}
 NotebookWindow d(dir);d.start();d.resize(1200,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());
 req(ed&&page,"widgets");
 const double bodyFont=page->document()->defaultFont().pointSizeF();
 std::cerr<<"bodyFont="<<bodyFont<<" zoom="<<page->document()->property("guidanceZoomFactor").toDouble()<<"\n";
 auto checkNatural=[&](const FInfo&f,const char*label){
   double fs=f.cf.property(FormulaMeta::FontSize).toDouble();
   double w10=f.cf.property(FormulaMeta::WidthAt10).toDouble();
   double h10=f.cf.property(FormulaMeta::HeightAt10).toDouble();
   double padTop10=f.cf.property(FormulaMeta::InlinePadTop).toDouble();
   double padBot10=f.cf.property(FormulaMeta::InlinePadBottom).toDouble();
   double zoom=ZoomMeta::factor(page->document());
   const bool display=f.cf.property(FormulaMeta::Display).toBool();
   double unit=fs/10.0*zoom;
   QSizeF natural=FormulaMeta::expectedDisplaySize(w10,h10,fs,zoom);
   double paddedH=(h10+padTop10+padBot10)*unit;
   std::cerr<<label<<" display="<<display<<" fs="<<fs<<" img="<<f.img.width()<<"x"<<f.img.height()<<" natural="<<natural.width()<<"x"<<natural.height()<<" pad="<<padTop10<<","<<padBot10<<" valign="<<int(f.cf.verticalAlignment())<<" wanted="<<f.img.hasProperty(ImageMeta::WantedWidth)<<" align="<<int(f.block.blockFormat().alignment())<<" hasAlign="<<f.block.blockFormat().hasProperty(QTextFormat::BlockAlignment)<<"\n";
   req(qAbs(fs-bodyFont)<0.01,"formula base font equals body font");
   req(qAbs(f.img.width()-natural.width())<=1.0,"formula width matches body font");
   req(qAbs(f.img.height()-paddedH)<=1.05,"formula height matches content plus baseline padding");
   req(!f.img.hasProperty(ImageMeta::WantedWidth)&&!f.img.hasProperty(ImageMeta::WantedHeight),"formula not image-fitted");
   if(!display){
     auto mode=f.cf.verticalAlignment();
     req(mode==QTextCharFormat::AlignTop||mode==QTextCharFormat::AlignBottom||mode==QTextCharFormat::AlignMiddle,"inline formula has baseline correction mode");
     // verify corrected math baseline sits on surrounding text baseline
     QFont base=page->document()->defaultFont();QFontMetricsF bm(base);
     double ba=bm.ascent(),bd=bm.descent();
     for(auto it=f.block.begin();!it.atEnd();++it){auto tcf=it.fragment().charFormat();if(tcf.isImageFormat()||it.fragment().text().isEmpty())continue;QFont q=base;if(tcf.hasProperty(QTextFormat::FontFamilies)){auto fam=tcf.fontFamilies().toStringList();if(!fam.isEmpty())q.setFamilies(fam);}if(tcf.fontPointSize()>0.01)q.setPointSizeF(tcf.fontPointSize());QFontMetricsF qm(q);ba=qMax(ba,qm.ascent());bd=qMax(bd,qm.descent());}
     double descFrac=f.cf.property(FormulaMeta::DescentFraction).toDouble();
     double contentH=h10*unit;
     double formulaBaselineFromTop=padTop10*unit+contentH*(1.0-descFrac);
     double lineBaseline=ba;
     if(auto*lay=f.block.layout()){
       int local=qBound(0,f.pos-f.block.position(),qMax(0,f.block.length()-1));
       QTextLine ln=lay->lineForTextPosition(local);
       if(ln.lineNumber()>=0) lineBaseline=ln.ascent();
     }
     double imgH=f.img.height();
     double rel=0;
     if(mode==QTextCharFormat::AlignTop) rel=-lineBaseline+formulaBaselineFromTop;
     else if(mode==QTextCharFormat::AlignBottom) rel=(lineBaseline-ba)+bd-imgH+formulaBaselineFromTop;
     else rel=(lineBaseline-ba)-(ba-bd)/2.0-imgH/2.0+formulaBaselineFromTop;
     std::cerr<<label<<" baseline rel="<<rel<<" lineAsc="<<lineBaseline<<" blockAsc="<<ba<<" desc="<<bd<<" contentH="<<contentH<<" descent="<<descFrac<<"\n";
     req(qAbs(rel)<=0.35,"inline formula baseline aligned with text");
   }
 };
 // 1) Markdown paste: inline + display
 ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
 QApplication::clipboard()->setText("正文 $x^2$ 结束\n\n$$\n\\int_0^1 x^2\\,dx = \\frac{1}{3}\n$$\n");
 page->pasteRich();app.processEvents();
 auto fs=formulas(page);
 req(fs.size()==2,"paste two formulas");
 req(!fs[0].cf.property(FormulaMeta::Display).toBool()&&fs[1].cf.property(FormulaMeta::Display).toBool(),"paste formula modes");
 checkNatural(fs[0],"inline");
 checkNatural(fs[1],"display");
 req(!fs[0].block.blockFormat().alignment().testFlag(Qt::AlignHCenter),"inline not centered");
 req(fs[1].block.blockFormat().alignment().testFlag(Qt::AlignHCenter),"pasted display formula centered");
 // 2) Wide display formula paste stays body-size and overflows rather than fitting width
 ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
 QString wideTex="\\displaystyle a";for(int i=0;i<45;i++)wideTex+=" \\qquad a";
 QString wideMd="$$\n"+wideTex+"\n$$\n";
 QApplication::clipboard()->setText(wideMd);
 page->pasteRich();app.processEvents();
 fs=formulas(page);
 req(fs.size()==1,"wide formula paste");
 checkNatural(fs[0],"wide-display");
 double viewportW=page->viewport()->width();
 double contentW=viewportW-2*16;
 int maxScroll=page->horizontalScrollBar()->maximum();
 std::cerr<<"wide naturalW="<<fs[0].img.width()<<" contentW~"<<contentW<<" viewport="<<viewportW<<" hmax="<<maxScroll<<"\n";
 req(fs[0].img.width()>contentW,"wide formula actually exceeds content width");
 req(fs[0].block.blockFormat().alignment().testFlag(Qt::AlignHCenter),"wide display formula centered");
 // 3) Toolbar display formula insertion defaults to centered and body font
 ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
 auto*disp=findAction(&d,"行外公式");req(disp,"display action");
 auto insertDisplay = [&] {
   page->setFocus();
   disp->trigger();
   auto *input = page->findChild<QPlainTextEdit*>("formulaSource");
   req(input && input->isVisible(),"display input");
   input->setPlainText("x^2");
   ed->flushContent();
   app.processEvents();
 };
 insertDisplay();
 fs=formulas(page);req(fs.size()==1,"inserted display formula");
 checkNatural(fs[0],"inserted-display");
 req(fs[0].block.blockFormat().alignment().testFlag(Qt::AlignHCenter),"inserted display formula centered");
 // 4) Explicit alignment is preserved on insertion
 ed->load("hello\n","");app.processEvents();
 {QTextCursor c(page->document()->begin());auto bf=c.blockFormat();bf.setAlignment(Qt::AlignRight);c.setBlockFormat(bf);page->setTextCursor(c);}
 insertDisplay();
 fs=formulas(page);req(fs.size()==1,"inserted display formula explicit align");
 req(fs[0].block.blockFormat().alignment().testFlag(Qt::AlignRight),"explicit alignment preserved");
 // 4b) Screenshot-like inline formulas with subscripts keep baseline aligned
 ed->load("输出满足 $V_{OH} \\ge V_{OH(\\min)}$ 的最大输入为 $V_{IL}$。\n","");app.processEvents();
 fs=formulas(page);
 req(fs.size()==2,"screenshot-style inline formulas parsed");
 for(auto &f:fs){
   req(!f.cf.property(FormulaMeta::Display).toBool(),"screenshot-style formula inline");
   checkNatural(f,"screenshot-inline");
   auto im=qvariant_cast<QImage>(page->document()->resource(QTextDocument::ImageResource,QUrl(f.img.name())));
   req(!im.isNull()&&!im.isNull(),"inline formula raster exists");
 }
 // 5) Formatted clipboard containing Markdown is recognized as Markdown
 ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
 {
   QMimeData *mime=new QMimeData;
   mime->setText("$$E=mc^2$$\n\n- item1\n- item2");
   mime->setHtml("<p><span style=\"font-size:20pt\">$$E=mc^2$$</span></p><p>- item1</p><p>- item2</p>");
   QApplication::clipboard()->setMimeData(mime);
   page->pasteRich();app.processEvents();
   fs=formulas(page);req(fs.size()==1,"formatted markdown formula parsed");
   req(fs[0].cf.property(FormulaMeta::Display).toBool(),"formatted display formula parsed");
   bool list1=false,list2=false;for(auto b=page->document()->begin();b.isValid();b=b.next()){if(b.textList()&&b.text()=="item1")list1=true;if(b.textList()&&b.text()=="item2")list2=true;}
   req(list1&&list2,"formatted markdown list parsed");
 }
 // 6) Explicit Paste as Markdown action ignores HTML formatting and parses Markdown
 ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
 {
   auto*pm=findAction(&d,"粘贴为 Markdown");req(pm,"paste as markdown action");
   QMimeData *mime=new QMimeData;
   mime->setText("# Title\n\n$$x^2$$\n\n- point");
   mime->setHtml("<h1 style=\"font-size:30pt\">Title</h1><p><i>$$x^2$$</i></p><p>- point</p>");
   QApplication::clipboard()->setMimeData(mime);
   pm->trigger();app.processEvents();
   bool heading=false,list=false;double maxFont=0;for(auto b=page->document()->begin();b.isValid();b=b.next()){
     if(b.text()=="Title"&&b.blockFormat().headingLevel()==1)heading=true;
     if(b.textList()&&b.text()=="point")list=true;
     for(auto it=b.begin();!it.atEnd();++it)if(it.fragment().charFormat().fontPointSize()>maxFont)maxFont=it.fragment().charFormat().fontPointSize();
   }
   fs=formulas(page);req(fs.size()==1,"paste-as-markdown formula");
   req(heading&&list,"paste-as-markdown structure");
   req(qAbs(maxFont - bodyFont * guidanceHeadingScale(1)) < 0.01,
       "paste-as-markdown uses the document heading scale instead of the HTML size");
 }
 // 7) Plain formatted clipboard without Markdown still keeps HTML formatting
 ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
 {
   QMimeData *mime=new QMimeData;
   mime->setText("plain formatted");
   mime->setHtml("<b>plain formatted</b>");
   QApplication::clipboard()->setMimeData(mime);
   page->pasteRich();app.processEvents();
   bool bold=false;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(it.fragment().text().contains("plain formatted")&&it.fragment().charFormat().fontWeight()>=QFont::Bold)bold=true;
   req(bold,"formatted non-markdown paste keeps html formatting");
 }
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_paste_default_probe
