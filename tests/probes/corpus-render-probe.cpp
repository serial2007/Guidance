#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>
#include <stdexcept>

namespace corpus_render_probe {
static void req(bool c,const QString&m){if(!c)throw std::runtime_error(m.toStdString());}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
static void setChecked(QAction*a,bool on){if(!a)return;if(a->isChecked()!=on)a->trigger();}
struct Stats{int blocks=0,formulas=0,codeBlocks=0,headings=0;};
static Stats stats(QTextDocument*doc){Stats s;for(auto b=doc->begin();b.isValid();b=b.next()){s.blocks++;if(b.blockFormat().headingLevel()>0)s.headings++;if(Markdown::code(b))s.codeBlocks++;for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf))s.formulas++;}}return s;}
static QString outsideCodeFences(const QString &md){
 QString out;QStringList lines=md.split('\n');QChar fenceChar;int fenceLen=0;
 for(const QString &line:lines){
  int p=0;while(p<line.size()&&p<3&&line.at(p)==' ')p++;
  int run=0;while(p+run<line.size()&&(line.at(p+run)=='`'||line.at(p+run)=='~'))run++;
  if(run>=3){QChar ch=line.at(p);bool restSpace=true;for(int k=p+run;k<line.size();++k)if(line.at(k)!=' '&&line.at(k)!='\t'&&line.at(k)!='\r'){restSpace=false;break;}
   if(fenceLen==0){fenceChar=ch;fenceLen=run;continue;}
   if(ch==fenceChar&&run>=fenceLen&&restSpace){fenceLen=0;continue;}
  }
  if(fenceLen==0)out+=line+'\n';
 }
 return out;
}
static double contrast(QColor a,QColor b){auto lum=[](QColor c){double r=c.redF(),g=c.greenF(),bl=c.blueF();auto f=[](double v){return v<=0.03928?v/12.92:std::pow((v+0.055)/1.055,2.4);};return 0.2126*f(r)+0.7152*f(g)+0.0722*f(bl);};double x=lum(a),y=lum(b);return (std::max(x,y)+0.05)/(std::min(x,y)+0.05);}
int run(int argc,char**argv) try {
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();
 preferences().setValue("fontSize",11);preferences().setValue("zoom",0);preferences().setValue("codeWrap",true);preferences().setValue("fitLargeImages",true);preferences().setValue("fitLargeTables",true);preferences().setValue("pureMarkdown",false);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1150,720);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 QToolButton*mode=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->isCheckable()&&(b->toolTip()=="源码"||b->toolTip()=="返回排版"))mode=b;req(mode,"source mode button");
 QAction*zoomIn=findAction(&d,"放大");QAction*zoomOut=findAction(&d,"缩小");QAction*zoomReset=findAction(&d,"恢复默认大小");req(zoomIn&&zoomOut&&zoomReset,"zoom actions");
 QAction*fitImg=findAction(&d,"缩小超大图片");QAction*fitTable=findAction(&d,"缩小过宽表格");QAction*codeWrap=findAction(&d,"自动换行");QAction*overflow=findAction(&d,"不换行（允许超出留白）");QAction*pure=findAction(&d,"Markdown");req(fitImg&&fitTable&&codeWrap&&overflow&&pure,"view actions");
 QString corpusDir=qEnvironmentVariableIsSet("GUIDANCE_CORPUS_DIR")?QString::fromUtf8(qgetenv("GUIDANCE_CORPUS_DIR")):QStringLiteral("build/tmp/corpus");
 QDir cdir(corpusDir);req(cdir.exists(),"corpus dir");
 QStringList files=cdir.entryList({"*.md","*.txt"},QDir::Files,QDir::Name);req(!files.isEmpty(),"corpus files");
 const QColor baseBg=page->palette().color(QPalette::Base),baseFg=page->palette().color(QPalette::Text);
 req(contrast(baseBg,baseFg)>4.5,"palette text contrast");
 auto checkInvariants=[&](const char*tag){
  auto*doc=page->document();Stats st=stats(doc);req(st.blocks>0,"blocks");
  const auto &view = page->viewpoint();
  const bool windowed = view.windowed();
  auto *const layout = doc->documentLayout();
  const int x = page->horizontalScrollBar()->value(), track = page->verticalScrollBar()->value();
  const auto anchor = view.hit(page->contentOrigin());
  const int y = view.caret(anchor).top();
  const auto selection = page->textCursor();
  if (!windowed) layout->documentSize();
  auto display = [&](int pos) {
    QTextCursor c(doc);
    c.setPosition(pos);
    c.setPosition(pos+1, QTextCursor::KeepAnchor);
    return view.displayFormat(c);
  };
  int visited = 0, formulas = 0;
  double lastTop = -1e9;
  for(auto b=doc->begin();b.isValid();b=b.next()){
    if (windowed && !view.visibleBlocks().contains(b.blockNumber())) {
      // Carry the last measured row into the next band. Re-read its top:
      // corrected estimates can change absolute coordinates across bands.
      const auto previous = b.previous();
      QTextCursor edge(previous.isValid() ? previous : b);
      if (previous.isValid())
        edge.setPosition(previous.position()+previous.length()-1);
      page->alignToViewportTop(edge, 0);
      const auto rows = view.visibleBlocks();
      req(layout == doc->documentLayout() && view.windowed() && rows.contains(b.blockNumber()),
          QString(tag)+" missing resident block "+QString::number(b.blockNumber()));
      if (previous.isValid()) {
        req(rows.contains(previous.blockNumber()), QString(tag)+" no overlap between measured bands");
        lastTop = layout->blockBoundingRect(previous).top();
      }
    }
    ++visited;
    const auto bf=view.displayBlockFormat(b);
    req(std::isfinite(bf.topMargin())&&std::isfinite(bf.bottomMargin()),QString(tag)+" finite margins");
    req(bf.topMargin()>=-0.01&&bf.bottomMargin()>=-0.01,QString(tag)+" nonnegative margins");
    const int lv=bf.headingLevel();if(lv>0){req(bf.topMargin()>0.01&&bf.bottomMargin()>0.01,QString(tag)+" heading spacing");}
    for(auto it=b.begin();!it.atEnd();++it){
      const auto frag=it.fragment();
      if(FormulaMeta::isFormula(frag.charFormat())){
        ++formulas;
        const auto cf=display(frag.position());
        req(FormulaMeta::isFormula(cf),QString(tag)+" formula missing from display");
        const auto im=cf.toImageFormat();const double fs=cf.property(FormulaMeta::FontSize).toDouble();
        req(std::isfinite(im.width())&&im.width()>0.5&&std::isfinite(im.height())&&im.height()>0.5,QString(tag)+" formula geometry");
        const double w10=cf.property(FormulaMeta::WidthAt10).toDouble(),h10=cf.property(FormulaMeta::HeightAt10).toDouble();
        req(w10>0&&h10>0,QString(tag)+" formula intrinsic metrics");
        const double zoom=view.displayZoom();const double expW=w10*fs/10.0*zoom;
        req(std::abs(im.width()-expW)<0.4,QString(tag)+" formula width matches font size");
        const double desc=cf.property(FormulaMeta::DescentFraction).toDouble();req(desc>=0.0&&desc<=1.0,QString(tag)+" formula descent");
        req(cf.property(FormulaMeta::InlinePadTop).toDouble()>=-0.01&&cf.property(FormulaMeta::InlinePadBottom).toDouble()>=-0.01,QString(tag)+" formula pads");
      }
    }
    if(Markdown::standaloneFormula(b)&&!QTextCursor(b).currentTable())
      req(bf.topMargin()>0.01&&bf.bottomMargin()>0.01,QString(tag)+" display formula spacing");
    if(Markdown::code(b)){
      const bool prev=Markdown::sameCodeBlock(b,b.previous()),next=Markdown::sameCodeBlock(b,b.next());
      req(prev ? bf.topMargin()<0.01 : bf.topMargin()>0.01,QString(tag)+" code block top spacing");
      req(next ? bf.bottomMargin()<0.01 : bf.bottomMargin()>0.01,QString(tag)+" code block bottom spacing");
    }
    const QRectF br=doc->documentLayout()->blockBoundingRect(b);
    req(std::isfinite(br.width())&&std::isfinite(br.height())&&br.height()>=0.0,QString(tag)+" block bounds finite");
    req(br.top()>=lastTop-100.0,QString(tag)+" block order");
    lastTop=br.top();
    if(auto*l=b.layout()){
      const QString txt=b.text();const bool needsLine=!txt.trimmed().isEmpty()||!b.textList();
      if(needsLine&&l->lineCount()==0)req(false,QString(tag)+" block has no lines: number="+QString::number(b.blockNumber())+" length="+QString::number(b.length())+" table="+QString::number(QTextCursor(b).currentTable()!=nullptr)+" text="+b.text().left(40)+" visible="+QString::number(b.isVisible())+" y="+QString::number(br.y())+" height="+QString::number(br.height()));
      for(int i=0;i<l->lineCount();++i){const auto ln=l->lineAt(i);req(std::isfinite(ln.height())&&ln.height()>0.0,QString(tag)+" line height");req(std::isfinite(ln.naturalTextWidth())&&ln.naturalTextWidth()>=0.0,QString(tag)+" line width");}
    }
  }
  req(visited==st.blocks && formulas==st.formulas,QString(tag)+" incomplete geometry scan");
  if (windowed) {
    if (!track) {
      page->verticalScrollBar()->setValue(0);
    } else {
      req(!anchor.isNull(),QString(tag)+" no original scroll anchor");
      page->alignToViewportTop(anchor, y, track);
    }
    page->horizontalScrollBar()->setValue(x);
    req(layout == doc->documentLayout() && view.windowed() &&
        page->textCursor().anchor() == selection.anchor() && page->textCursor().position() == selection.position(),
        QString(tag)+" geometry scan changed selection or document layout");
    req(!track ? page->verticalScrollBar()->value()==0 :
        !view.caret(anchor).isEmpty() && qAbs(view.caret(anchor).top()-y)<=1,
        QString(tag)+" geometry scan changed viewport");
  }
  const double docH=doc->size().height();req(std::isfinite(docH)&&docH>0.0,QString(tag)+" doc height");
  // Render readability: page must contain visible ink, no blank/collapsed view, and visible formulas must be drawn
  QImage shot(page->viewport()->size(),QImage::Format_ARGB32);shot.fill(baseBg);QPainter p(&shot);page->viewport()->render(&p);p.end();
  QColor bg=baseBg;int nonBg=0;for(int y=0;y<shot.height();y+=2)for(int x=0;x<shot.width();x+=2){if(shot.pixelColor(x,y)!=bg)nonBg++;}
   req(nonBg>20,QString(tag)+QString(" rendered visible content; scroll=%1,%2 viewport=%3x%4 height=%5 cursor=%6")
       .arg(page->horizontalScrollBar()->value()).arg(page->verticalScrollBar()->value())
       .arg(shot.width()).arg(shot.height()).arg(docH).arg(page->cursorRect().top()));
  int visibleFormulas=0,inkedFormulas=0;
  const auto rows=view.visibleBlocks();
  for(auto b=windowed ? doc->findBlockByNumber(rows.first) : doc->begin();
      b.isValid() && (!windowed || b.blockNumber()<rows.end); b=b.next()) {
    for(auto it=b.begin(); !it.atEnd(); ++it) {
      const auto frag=it.fragment();
      if(!FormulaMeta::isFormula(frag.charFormat())) continue;
      const auto image=display(frag.position()).toImageFormat();
      const auto crop=page->formulaFrame(frag.position(),image).toAlignedRect().intersected(shot.rect());
      if(crop.isEmpty()) continue;
      ++visibleFormulas;
      int dark=0;
      for(int yy=crop.top(); yy<=crop.bottom(); ++yy)
        for(int xx=crop.left(); xx<=crop.right(); ++xx)
          if(shot.pixelColor(xx,yy)!=baseBg) ++dark;
      if(dark>1) ++inkedFormulas;
    }
  }
  if(visibleFormulas>0)req(inkedFormulas>0,QString(tag)+" visible formula rendered");
 };
 int processed=0;
 for(const QString&name:files){
   QString path=cdir.filePath(name);QFile f(path);req(f.open(QIODevice::ReadOnly),QString("open ")+name);
   QString content=QString::fromUtf8(f.readAll());req(!content.trimmed().isEmpty(),QString("nonempty ")+name);
   QString tag=name;
   ed->load(content,"");page->reflowLayout();app.processEvents();
   Stats before=stats(page->document());req(before.blocks>0,QString(tag)+" loaded blocks");
   checkInvariants((tag+"|load").toUtf8().constData());
   // Markdown roundtrip
   auto formulaSources=[&](QTextDocument*d){QStringList out;for(auto b=d->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf))out<<(cf.property(FormulaMeta::Display).toBool()?"D:":"I:")+cf.property(FormulaMeta::Source).toString();}return out;};
   QStringList beforeSources=formulaSources(page->document());
   QString md=Markdown::write(page->document());req(!md.trimmed().isEmpty(),QString(tag)+" markdown output");
   ed->load(md,"");page->reflowLayout();app.processEvents();Stats afterMd=stats(page->document());
   req(afterMd.blocks>0,QString(tag)+" markdown roundtrip blocks");
   if(afterMd.formulas!=before.formulas){QFile df("build/tmp/corpus-fail-roundtrip.md");if(df.open(QIODevice::WriteOnly))df.write(md.toUtf8());QStringList afterSources=formulaSources(page->document());QMap<QString,int> counts;for(auto&x:beforeSources)counts[x]++;for(auto&x:afterSources)counts[x]--;std::cerr<<"FDBG before="<<before.formulas<<" after="<<afterMd.formulas<<" mdLen="<<md.size()<<"\n";for(auto it=counts.begin();it!=counts.end();++it)if(it.value()!=0)std::cerr<<"  diff "<<it.value()<<" ["<<it.key().toStdString()<<"]\n";}
   req(afterMd.formulas==before.formulas,QString(tag)+" markdown roundtrip formula count");
   checkInvariants((tag+"|md-roundtrip").toUtf8().constData());
   // Rich roundtrip
   QString rich=RichDocument::write(page->document());
   ed->load("",rich);page->reflowLayout();app.processEvents();Stats afterRich=stats(page->document());
   req(afterRich.blocks>0,QString(tag)+" rich roundtrip blocks");
   req(afterRich.formulas==before.formulas,QString(tag)+" rich roundtrip formula count");
   checkInvariants((tag+"|rich-roundtrip").toUtf8().constData());
   // Source toggle roundtrip
   QString richMd=Markdown::write(page->document());page->reflowLayout();app.processEvents();
   mode->click();app.processEvents();
   {auto*src=ed->findChild<QMarkdownTextEdit*>();req(src&&src->document()->blockCount()>0,QString(tag)+" source mode");
    for(auto b=src->document()->begin();b.isValid();b=b.next()){if(auto*l=b.layout())for(int i=0;i<l->lineCount();++i){req(l->lineAt(i).height()>0,QString(tag)+" source line height");}}}
   mode->click();app.processEvents();page->reflowLayout();app.processEvents();
   checkInvariants((tag+"|source-roundtrip").toUtf8().constData());
   // Copy/paste rich and plain and paste-as-Markdown
   QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
   page->copyRich();app.processEvents();auto*mime=QApplication::clipboard()->mimeData();req(mime&&mime->hasText()&&!mime->text().isEmpty(),QString(tag)+" clipboard text");
   req(mime->hasHtml(),QString(tag)+" clipboard html");
   int startLen=page->toPlainText().size();int oldFormulas=stats(page->document()).formulas;
   ed->load("","");page->reflowLayout();app.processEvents();page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
   int pastedLen=page->toPlainText().size();req(pastedLen>=qMax(1,startLen/2),QString(tag)+" rich paste content preserved");
   req(stats(page->document()).formulas==oldFormulas,QString(tag)+" rich paste formulas preserved");
   checkInvariants((tag+"|rich-paste").toUtf8().constData());
   QApplication::clipboard()->setText(richMd);
   ed->load("","");page->reflowLayout();app.processEvents();page->pasteMarkdown();app.processEvents();page->reflowLayout();app.processEvents();
   req(page->toPlainText().size()>=qMax(1,startLen/2),QString(tag)+" markdown paste preserved");
   req(stats(page->document()).formulas==oldFormulas,QString(tag)+" markdown paste formulas preserved");
   checkInvariants((tag+"|markdown-paste").toUtf8().constData());
   // Copy plain must not leave raw object replacement chars
   QTextCursor all2(page->document());all2.select(QTextCursor::Document);page->setTextCursor(all2);page->copyPlain();app.processEvents();
   QString plain=QApplication::clipboard()->text();req(!plain.contains(QChar::ObjectReplacementCharacter),QString(tag)+" plain copy resolves formulas");
   req(plain.trimmed().size()>=qMax(1,startLen/2),QString(tag)+" plain copy content preserved");
   // Pure Markdown toggle and clean output
   pure->trigger();app.processEvents();QString pureMd=Markdown::write(page->document(),true);
   const QString pureProse=outsideCodeFences(pureMd);
   req(!pureProse.contains(QRegularExpression("(?m)^<!--guidance"))&&!pureProse.contains(QRegularExpression("<span[^>]*\\bstyle\\s*=")),QString(tag)+" pure markdown clean");pure->trigger();app.processEvents();page->reflowLayout();app.processEvents();
   // Zoom and preserve rendering
   zoomIn->trigger();zoomIn->trigger();app.processEvents();page->reflowLayout();app.processEvents();checkInvariants((tag+"|zoom-in").toUtf8().constData());
   zoomOut->trigger();zoomOut->trigger();app.processEvents();page->reflowLayout();app.processEvents();
   zoomReset->trigger();app.processEvents();page->reflowLayout();app.processEvents();checkInvariants((tag+"|zoom-reset").toUtf8().constData());
   // All combinations of main layout/view options
   for(int wi=0;wi<2;wi++)for(int ti=0;ti<2;ti++)for(int ci=0;ci<2;ci++){
     setChecked(fitImg,wi);setChecked(fitTable,ti);setChecked(ci?codeWrap:overflow,true);page->reflowLayout();app.processEvents();
     checkInvariants((tag+QString("|opts-%1%2%3").arg(wi).arg(ti).arg(ci)).toUtf8().constData());
   }
   setChecked(fitImg,true);setChecked(fitTable,true);setChecked(codeWrap,true);page->reflowLayout();app.processEvents();
   // Formatting operation combinations + undo/redo
   QTextCursor all3(page->document());all3.select(QTextCursor::Document);page->setTextCursor(all3);app.processEvents();
   for(const QString&act: {QStringLiteral("加粗"),QStringLiteral("斜体"),QStringLiteral("下划线"),QStringLiteral("删除线")}){auto*a=findAction(&d,act);req(a,QString(tag)+" action "+act);a->trigger();app.processEvents();page->reflowLayout();app.processEvents();checkInvariants((tag+"|fmt-"+act).toUtf8().constData());}
   auto*clear=findAction(&d,"清除选中格式");req(clear,QString(tag)+" clear format");clear->trigger();app.processEvents();checkInvariants((tag+"|fmt-clear").toUtf8().constData());
   // Undo/redo safety
   {QTextCursor c(page->document());c.movePosition(QTextCursor::End);page->setTextCursor(c);c.insertText(QStringLiteral(" \u6d4b\u8bd5"));page->setTextCursor(c);app.processEvents();auto*u=findAction(&d,"撤销");auto*r=findAction(&d,"重做");req(u&&r,QString(tag)+" undo redo actions");u->trigger();app.processEvents();r->trigger();app.processEvents();page->reflowLayout();app.processEvents();checkInvariants((tag+"|undo-redo").toUtf8().constData());}
   std::cerr<<"PASS "<<name.toStdString()<<" blocks="<<before.blocks<<" formulas="<<before.formulas<<" code="<<before.codeBlocks<<"\n";
   processed++;
 }
 req(processed==files.size(),"all corpus files processed");
 std::cerr<<"ok corpus files="<<processed<<"\n";return 0;
} catch (const std::runtime_error &error) {
  std::cerr << "FAIL " << error.what() << '\n';
  return 1;
}
} // namespace corpus_render_probe
