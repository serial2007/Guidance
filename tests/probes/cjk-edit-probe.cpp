#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace cjk_edit_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QTextBlock findText(QTextDocument*doc,const QString&part,int nth=0){int n=0;for(auto b=doc->begin();b.isValid();b=b.next())if(b.text().contains(part)){if(n++==nth)return b;}return {};}
static qreal cjkWidth(QTextDocument*doc,const QTextBlock&b,const QString&text,const char*tag){
 int p=b.text().indexOf(text);req(p>=0,tag);
 auto*l=b.layout();req(l&&l->lineCount()>0,tag);auto ln=l->lineAt(0);
 qreal x0=ln.cursorToX(p),x1=ln.cursorToX(p+1),x2=ln.cursorToX(p+2),xa=ln.cursorToX(0),xb=ln.cursorToX(1);
 qreal cell=qAbs(xb-xa)>0.01?qAbs(xb-xa):QFontMetricsF(doc->defaultFont()).horizontalAdvance('0');
 std::cerr<<tag<<" x="<<x0<<","<<x1<<","<<x2<<" diff="<<(x1-x0)<<","<<(x2-x1)<<" cell="<<cell<<" lineH="<<ln.height()<<"\n";
 req(qAbs((x1-x0)-2*cell)<0.08||qAbs((x2-x1)-2*cell)<0.08,tag);
 return ln.height();
}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("正文 `A中中AB` 结束\n\n```cpp\nA中中AB\nAAB\n```\n","");page->reflowLayout();app.processEvents();
 // Typing Chinese and ASCII at end of code line
 QTextBlock cb;for(auto b=page->document()->begin();b.isValid();b=b.next())if(Markdown::code(b)&&b.text()==QStringLiteral("A中中AB")){cb=b;break;}req(cb.isValid(),"code block");
 QTextCursor c(cb);c.movePosition(QTextCursor::EndOfBlock);page->setTextCursor(c);page->setFocus();
 for(QChar ch:QStringLiteral("中B")){QKeyEvent ev(QEvent::KeyPress,0,Qt::NoModifier,QString(ch));QApplication::sendEvent(page,&ev);app.processEvents();}
 cb=page->document()->findBlock(cb.position());std::cerr<<"typed actual=["<<cb.text().toStdString()<<"]\n";req(cb.text()==QStringLiteral("A中中AB中B"),"typed text");
 auto chk=[&](const char*tag){QTextBlock b=findText(page->document(),"A中中AB中B");req(b.isValid(),tag);int p=b.text().indexOf(QStringLiteral("中"));auto ln=b.layout()->lineAt(0);qreal cell=ln.cursorToX(1)-ln.cursorToX(0);qreal c1=ln.cursorToX(p+1)-ln.cursorToX(p);qreal c2=ln.cursorToX(p+2)-ln.cursorToX(p+1);std::cerr<<tag<<" cell="<<cell<<" cjk="<<c1<<","<<c2<<" h="<<ln.height()<<"\n";req(qAbs(c1-2*cell)<0.08&&qAbs(c2-2*cell)<0.08,tag);};
 chk("typed code cjk");
 // ASCII after Chinese must be one cell and not carry CJK formatting
 {QTextBlock b=findText(page->document(),"A中中AB中B");QTextCursor bc(b);auto f=bc.blockCharFormat();req(!f.hasProperty(MonoMeta::Cjk),"block cjk cleared");for(auto it=b.begin();!it.atEnd();++it){QString t=it.fragment().text();auto cf=it.fragment().charFormat();if(t.contains('B')){req(!cf.hasProperty(MonoMeta::Cjk),"ascii not marked cjk");req(cf.fontLetterSpacing()==0||qAbs(cf.fontLetterSpacing())<0.01,"ascii no spacing");}}}
 // Rich/markdown roundtrip
 QString rich=RichDocument::write(page->document());QString md=Markdown::write(page->document());
 QTextDocument clean;
 req(RichDocument::read(&clean,rich),"read cleaned cache");
 auto cached=clean.find("中中").charFormat();
 req(cached.fontLetterSpacing()==0 && !cached.hasProperty(MonoMeta::Cjk) &&
     !cached.hasProperty(QTextFormat::FontFamilies),"rich cleaned fallback and spacing");
 req(!md.contains("<span"),"markdown no span");
 QString codePart=md.mid(md.indexOf("```"),md.indexOf("```",md.indexOf("```")+3)+3);
 std::cerr<<"md code=["<<codePart.toStdString()<<"]\n";
 ed->load(md,rich);app.processEvents();
 chk("after rich load");
 ed->load(md,QString());app.processEvents();
 chk("after md load");
 // Zoom via action
 QAction*zoomIn=nullptr,*zoomOut=nullptr;for(auto*a:d.findChildren<QAction*>()){if(a->text()=="放大")zoomIn=a;if(a->text()=="缩小")zoomOut=a;}
 req(zoomIn&&zoomOut,"zoom actions");
 for(int i=0;i<2;i++){zoomIn->trigger();app.processEvents();}
 const auto z=preferences().value("bodyZoomFactor").toDouble();
 req(z>1 && qAbs(z-page->viewpoint().displayZoom())<0.001,"body zoom saved and applied");
 {QTextBlock b=findText(page->document(),"A中中AB中B");req(b.isValid(),"zoomed code");auto ln=b.layout()->lineAt(0);qreal cell=ln.cursorToX(1)-ln.cursorToX(0);int p=b.text().indexOf(QStringLiteral("中"));qreal cw=ln.cursorToX(p+1)-ln.cursorToX(p);auto cf=b.begin().fragment().charFormat();for(auto it=b.begin();!it.atEnd();++it)if(it.fragment().text().contains(QStringLiteral("中")))cf=it.fragment().charFormat();std::cerr<<"zoomed cell="<<cell<<" cw="<<cw<<" base="<<cf.property(MonoMeta::BasePointSize).toDouble()<<" pt="<<cf.fontPointSize()<<"\n";req(qAbs(cw-2*cell)<0.1,"zoom width 2 cells");req(qAbs(cf.property(MonoMeta::BasePointSize).toDouble()-11)<0.1,"zoom base preserved");}
 for(int i=0;i<2;i++){zoomOut->trigger();app.processEvents();}
 chk("after zoom back");
 // Font size change on code block via size combo
 QTextBlock b=findText(page->document(),"A中中AB中B");QTextCursor bc(b);page->setTextCursor(bc);app.processEvents();
 QComboBox*size=nullptr;for(auto*combo:d.findChildren<QComboBox*>())if(combo->isEditable()&&combo->findText("11")>=0&&combo->findText("24")>=0){size=combo;break;}
 req(size,"size combo");size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 {QTextBlock bb=findText(page->document(),"A中中AB中B");auto ln=bb.layout()->lineAt(0);qreal cell=ln.cursorToX(1)-ln.cursorToX(0);int p=bb.text().indexOf(QStringLiteral("中"));qreal cw=ln.cursorToX(p+1)-ln.cursorToX(p);auto cf=bb.begin().fragment().charFormat();for(auto it=bb.begin();!it.atEnd();++it)if(it.fragment().text().contains(QStringLiteral("中")))cf=it.fragment().charFormat();std::cerr<<"size24 cell="<<cell<<" cw="<<cw<<" base="<<cf.property(MonoMeta::BasePointSize).toDouble()<<" pt="<<cf.fontPointSize()<<" h="<<ln.height()<<"\n";req(qAbs(cw-2*cell)<0.15,"size change maintains 2 cells");req(qAbs(cf.property(MonoMeta::BasePointSize).toDouble()-24)<0.1,"base size updated");req(cell>11,"font size grew");}
 // Insert wide glyphs into an originally ASCII inline run. The logical
 // paragraph may still carry the ASCII font when the grid is fitted.
 const auto padding = QStringLiteral("ordinary row\n\n").repeated(160);
 ed->load(padding + QStringLiteral("前言 `abcd` 结尾\n\n") + padding, {});
 app.processEvents();
 auto *doc = page->document();
 auto insert = doc->find("abcd");
 req(!insert.isNull() && insert.charFormat().fontFixedPitch(), "inline insertion point");
 const int start = insert.selectionStart();
 insert.setPosition(start+2);
 page->setTextCursor(insert);
 insert.insertText(QStringLiteral("注释"));
 auto checkInline = [&] {
   app.processEvents();
   const auto block = doc->findBlock(start);
   page->alignToViewportTop(QTextCursor(block), page->viewport()->height()/2);
   app.processEvents();
   req(block.text() == QStringLiteral("前言 ab注释cd 结尾") &&
       page->viewpoint().visibleBlocks().contains(block.blockNumber()), "edited inline paragraph visible");
   const int a = start - block.position();
   const auto line = block.layout()->lineForTextPosition(a);
   req(line.isValid(), "edited inline geometry");
   const qreal cell = line.cursorToX(a+1)-line.cursorToX(a);
   req(cell > 0, "positive inline advance");
   for (int i = 0; i <= 6; ++i) {
     if (i < 6) {
       const qreal advance = line.cursorToX(a+i+1)-line.cursorToX(a+i);
       req(qAbs(advance - (i == 2 || i == 3 ? 2 : 1)*cell) < 0.1, "inline CJK grid after insertion");
     }
     QTextCursor hit(block);
     hit.setPosition(start+i);
     req(page->cursorForPosition(page->cursorRect(hit).center()).position() == hit.position(),
         "inline caret and hit test agree");
   }
 };
 checkInline();
 zoomIn->trigger();
 checkInline();
 zoomOut->trigger();
 d.resize(940, 680);
 page->alignToViewportTop(QTextCursor(doc->lastBlock()), page->viewport()->height()/2);
 checkInline();
 std::cerr<<"ok\n";return 0;
}
} // namespace cjk_edit_probe
