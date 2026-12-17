#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void dumpBlock(QTextDocument*doc,const QTextBlock&b,const char*tag){
 std::cerr<<"== "<<tag<<" text=["<<b.text().toStdString()<<"]\n";
 for(auto it=b.begin();!it.atEnd();++it){auto f=it.fragment().charFormat();std::cerr<<" frag["<<it.fragment().text().toStdString()<<"] fam="<<f.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<f.fontPointSize()<<" ls="<<f.fontLetterSpacing()<<" ltype="<<int(f.fontLetterSpacingType())<<" fixed="<<f.fontFixedPitch()<<" cjk="<<f.property(MonoMeta::Cjk).toBool()<<" base="<<f.property(MonoMeta::BasePointSize).toDouble()<<"\n";}
 if(auto*l=b.layout()){std::cerr<<" lines="<<l->lineCount();for(int i=0;i<l->lineCount();++i){auto ln=l->lineAt(i);std::cerr<<" line"<<i<<" h="<<ln.height()<<" asc="<<ln.ascent()<<" desc="<<ln.descent()<<" nat="<<ln.naturalTextWidth();}std::cerr<<"\n";QString xs;auto ln=l->lineAt(0);for(int i=0;i<=b.text().size();++i)xs+=QString::number(i)+":"+QString::number(ln.cursorToX(i))+" ";std::cerr<<" xs="<<xs.toStdString()<<"\n";}
}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("codeFont","Hack");preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 {auto all=QFontDatabase::families();auto f=QStringLiteral("文泉驿等宽微米黑");std::cerr<<"db has="<<all.contains(f)<<" supports="<<MonoMetrics::supportsCjk(f)<<" count="<<all.size()<<"\n";QFont fh=QFontDatabase::systemFont(QFontDatabase::FixedFont);fh.setFamily("Hack");fh.setPointSizeF(11);fh.setFixedPitch(true);fh.setStyleHint(QFont::Monospace);QFontMetricsF fmh(fh);QFont fc(f);fc.setPointSizeF(11);QFontMetricsF fmc(fc);std::cerr<<"Hack fixed h="<<fmh.height()<<" asc="<<fmh.ascent()<<" desc="<<fmh.descent()<<" cell="<<fmh.horizontalAdvance('0')<<" | Wen h="<<fmc.height()<<" asc="<<fmc.ascent()<<" desc="<<fmc.descent()<<" z="<<fmc.horizontalAdvance(QStringLiteral("中"))<<"\n";}
 {auto m0=MonoMetrics::get(codeFontFamily(),11);std::cerr<<"before load metrics valid="<<m0.valid<<" cjk="<<m0.cjkFamily.toStdString()<<" scale="<<m0.scale<<" cell="<<m0.cell<<" ls="<<m0.letterSpacing<<" codeFam="<<codeFontFamily().toStdString()<<"\n";}
 ed->load("正文 `A中中AB` 结束\n\n```cpp\nA中中AB\nAAB\n```\n","");page->reflowLayout();app.processEvents();
 {auto m0=MonoMetrics::get(codeFontFamily(),11);std::cerr<<"after load metrics valid="<<m0.valid<<" cjk="<<m0.cjkFamily.toStdString()<<" scale="<<m0.scale<<" cell="<<m0.cell<<" ls="<<m0.letterSpacing<<" codeFam="<<codeFontFamily().toStdString()<<"\n";}
 auto*mono=new QFont(codeFontFamily());mono->setPointSizeF(11);QFontMetricsF mm(*mono);
 std::cerr<<"mono "<<codeFontFamily().toStdString()<<" cell="<<mm.horizontalAdvance('0')<<" h="<<mm.height()<<" sp="<<mm.lineSpacing()<<"\n";
 bool checkedCode=false,checkedInline=false;
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
   const bool code=Markdown::code(b);
   if(code || b.text().contains("A中中AB")){
     dumpBlock(page->document(),b,code?"code":"inline");
     auto*l=b.layout();req(l&&l->lineCount()>0,"layout");
     if(code){
       if(b.text()==QStringLiteral("AAB")) continue;
       checkedCode=true;
       auto ln=l->lineAt(0);
       QList<qreal> x;for(int i=0;i<=6;++i)x<<ln.cursorToX(i);
       qreal c=x[1]-x[0];
       std::cerr<<"code xs: ";for(auto v:x)std::cerr<<v<<" ";std::cerr<<" cell="<<c<<"\n";
       req(qAbs((x[2]-x[1])-2*c)<0.05,"code CJK width 2 cells");
       req(qAbs((x[3]-x[2])-2*c)<0.05,"code CJK2 width 2 cells");
       req(qAbs((x[4]-x[3])-c)<0.05,"code ascii width cell");
       if(b.next().isValid() && b.next().text()=="AAB"){qreal asciiH=b.next().layout()->lineAt(0).height();std::cerr<<" codeH="<<ln.height()<<" asciiH="<<asciiH<<"\n";req(qAbs(ln.height()-asciiH)<0.05,"code line height mono");}
     }else{
       checkedInline=true;
       req(b.text().contains(QStringLiteral("中中")),"inline text");
       // find fragment containing CJK and verify its advance via cursorToX positions
       int start=b.position();
       QTextCursor c1(page->document()),c2(page->document()),c3(page->document());
       int p=b.text().indexOf(QStringLiteral("中"));
       c1.setPosition(start+p); c2.setPosition(start+p+1); c3.setPosition(start+p+2);
       qreal x1=page->cursorRect(c1).left(),x2=page->cursorRect(c2).left(),x3=page->cursorRect(c3).left();
       std::cerr<<"inline x: "<<x1<<","<<x2<<","<<x3<<" diff="<<(x2-x1)<<","<<(x3-x2)<<" crh="<<page->cursorRect(c1).height()<<"\n";
       int pA=b.text().indexOf('A');QTextCursor ca(page->document()),cb(page->document());ca.setPosition(start+pA);cb.setPosition(start+pA+1);qreal cellInl=page->cursorRect(cb).left()-page->cursorRect(ca).left();
       req(qAbs((x2-x1)-2*cellInl)<1.1,"inline CJK width 2 cells");
       req(qAbs((x3-x2)-2*cellInl)<1.1,"inline CJK2 width 2 cells");
       if(page->cursorRect(c1).height()>36) req(false,"inline line height sane");
     }
   }
 }
 req(checkedCode&&checkedInline,"both contexts");
 // Source mode check
 auto*src=static_cast<QMarkdownTextEdit*>(ed->findChild<QPlainTextEdit*>());req(src,"source");
 QToolButton*mode=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->isCheckable()&&(b->toolTip()=="源码"||b->toolTip()=="返回排版"))mode=b;req(mode,"mode");
 mode->click();app.processEvents();
 QTextBlock sb;
 for(auto b=src->document()->begin();b.isValid();b=b.next())if(b.text()==QStringLiteral("A中中AB")){sb=b;break;}
 req(sb.isValid(),"source code line");
 std::cerr<<"source font="<<src->font().family().toStdString()<<" pt="<<src->font().pointSizeF()<<" text=["<<sb.text().toStdString()<<"]\n";
 for(QTextBlock b=src->document()->begin();b.isValid();b=b.next()){for(auto it=b.begin();!it.atEnd();++it){auto f=it.fragment().charFormat();(void)f;}}
 // additional formats live on layout, inspect them and cursor positions
 if(auto*l=sb.layout()){std::cerr<<"src fmt ranges="<<l->formats().size()<<"\n";for(auto&r:l->formats()){if(r.format.hasProperty(QTextFormat::FontLetterSpacing)||r.format.hasProperty(QTextFormat::FontFamilies))std::cerr<<"  range "<<r.start<<","<<r.length<<" fam="<<r.format.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<r.format.fontPointSize()<<" ls="<<r.format.fontLetterSpacing()<<"\n";}}
 auto srcLine=[&](const QTextBlock&b){auto*l=b.layout();req(l&&l->lineCount()>0,"source layout");return l->lineAt(0);};
 QTextBlock sa;for(auto b=src->document()->begin();b.isValid();b=b.next())if(b.text()==QStringLiteral("AAB")){sa=b;break;}
 req(sa.isValid(),"source ascii line");
 auto sl=srcLine(sb);auto sal=srcLine(sa);
 QList<qreal> sx;for(int i=0;i<=6;++i)sx<<sl.cursorToX(i);
 qreal sc=sx[1]-sx[0];
 std::cerr<<"source xs:";for(auto v:sx)std::cerr<<" "<<v;std::cerr<<" cell="<<sc<<" heights="<<sl.height()<<","<<sal.height()<<"\n";
 req(qAbs((sx[2]-sx[1])-2*sc)<0.1,"source CJK width 2 cells");
 req(qAbs((sx[3]-sx[2])-2*sc)<0.1,"source CJK2 width 2 cells");
 req(qAbs((sx[4]-sx[3])-sc)<0.1,"source ascii cell");
 req(qAbs(sl.height()-sal.height())<0.1,"source line height mono");
 mode->click();app.processEvents();
 // Formula editor check
 ed->load("$$\n\\text{中文}\n$$\n","");page->reflowLayout();app.processEvents();
 QTextCursor fc;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(FormulaMeta::isFormula(it.fragment().charFormat())){fc=QTextCursor(page->document());fc.setPosition(it.fragment().position());fc.setPosition(fc.position()+1,QTextCursor::KeepAnchor);}
 req(fc.hasSelection(),"formula exists");
 int fp=fc.selectionStart();QTextCursor a(page->document()),z(page->document());a.setPosition(fp);z.setPosition(fp+1);QRect ra=page->cursorRect(a),rz=page->cursorRect(z);QPoint click((ra.left()+rz.left())/2,ra.top()+qMax(ra.height(),rz.height())/2);
 bool seen=false;
 QTimer::singleShot(150,[&]{
  auto*dlg=qobject_cast<QDialog*>(QApplication::activeModalWidget());if(!dlg)return;seen=true;
  FormulaSourceEdit*edit=nullptr;for(auto*w:dlg->findChildren<QPlainTextEdit*>())if((edit=dynamic_cast<FormulaSourceEdit*>(w)))break;if(!edit){dlg->reject();return;}
  std::cerr<<"formula editor font="<<edit->font().family().toStdString()<<" pt="<<edit->font().pointSizeF()<<" text=["<<edit->toPlainText().toStdString()<<"]\n";
  auto b=edit->document()->begin();req(b.text().contains(QStringLiteral("中文")),"formula has cjk");
  if(auto*l=b.layout()){std::cerr<<"formula fmt ranges="<<l->formats().size()<<"\n";for(auto&r:l->formats()){if(r.format.hasProperty(QTextFormat::FontLetterSpacing)||r.format.hasProperty(QTextFormat::FontFamilies))std::cerr<<"  range "<<r.start<<","<<r.length<<" fam="<<r.format.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<r.format.fontPointSize()<<" ls="<<r.format.fontLetterSpacing()<<"\n";}}
  int p=b.text().indexOf(QStringLiteral("中"));
  auto*l=b.layout();req(l&&l->lineCount()>0,"formula layout");
  auto fl=l->lineAt(0);QList<qreal> fx;for(int i=0;i<=b.text().size();++i)fx<<fl.cursorToX(i);
  qreal cell=fx[1]-fx[0];
  std::cerr<<"formula lineH="<<fl.height()<<" cell="<<cell<<" cjkDiff="<<(fx[p+1]-fx[p])<<","<<(fx[p+2]-fx[p+1])<<"\n";
  QTextDocument tpure;tpure.setDefaultFont(edit->document()->defaultFont());QTextCursor tc(&tpure);tc.insertText("AAB");tpure.documentLayout()->documentSize();qreal pureH=tpure.begin().layout()->lineAt(0).height();
  req(qAbs((fx[p+1]-fx[p])-2*cell)<0.1,"formula CJK width 2 cells");
  req(qAbs((fx[p+2]-fx[p+1])-2*cell)<0.1,"formula CJK2 width 2 cells");
  req(qAbs(fl.height()-pureH)<0.1,"formula line height mono");
  dlg->reject();
 });
 QTest::mouseDClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,click);app.processEvents();
 req(seen,"formula dialog opened");
 std::cerr<<"ok\n";return 0;
}
