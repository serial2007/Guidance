#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);preferences().setValue("codeFont","Hack");
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1200,500);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 QString raw="always @(*) begin\n    if (!WE)\n        mem[waddr] = din; // WE=0 时透明写入，\nWE=1 时保持\nend";
 QApplication::clipboard()->setText(raw);ed->load("","");page->setTextCursor(QTextCursor(page->document()));page->pasteRich();app.processEvents();
 auto dump=[&](const char*tag){std::cerr<<"== "<<tag<<" zoom="<<ZoomMeta::factor(page->document())<<" docDef="<<page->document()->defaultFont().pointSizeF()<<"\n";for(auto b=page->document()->begin();b.isValid();b=b.next()){auto bcf=QTextCursor(b).blockCharFormat();std::cerr<<" blk["<<b.text().left(16).toStdString()<<"] bcfPt="<<bcf.fontPointSize()<<" bcfZM="<<bcf.property(ZoomMeta::PointSize).toDouble()<<" lineH="<<(b.layout()&&b.layout()->lineCount()?b.layout()->lineAt(0).height():-1)<<" ";for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();auto t=it.fragment().text();if(t.contains(QStringLiteral("时"))||t.contains("always")||t.contains("WE=1")){std::cerr<<" ["<<t.left(6).toStdString()<<"] fam="<<cf.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<cf.fontPointSize()<<" base="<<cf.property(MonoMeta::BasePointSize).toDouble()<<" cjk="<<cf.property(MonoMeta::Cjk).toBool()<<" ls="<<cf.fontLetterSpacing();}}std::cerr<<"\n";}};
 dump("initial");
 // Select all text (document is only code block) and use size combo 24 then 6 then 11
 QComboBox*size=nullptr;for(auto*c:d.findChildren<QComboBox*>())if(c->isEditable()&&c->findText("24")>=0&&c->findText("11")>=0){size=c;break;}req(size,"size");
 QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();page->reflowLayout();app.processEvents();dump("select all size24");
 size->setCurrentText("6");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();page->reflowLayout();app.processEvents();dump("select all size6");
 size->setCurrentText("11");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();page->reflowLayout();app.processEvents();dump("select all size11");
 // Cursor only in block, use grow/shrink actions
 QTextCursor c(page->document()->findBlockByNumber(2));page->setTextCursor(c);app.processEvents();
 auto*grow=findAction(&d,"增大字号");req(grow,"grow");
 for(int i=0;i<3;i++){grow->trigger();app.processEvents();}page->reflowLayout();app.processEvents();dump("cursor grow x3");
 for(int i=0;i<3;i++){auto*sh=findAction(&d,"减小字号");sh->trigger();app.processEvents();}page->reflowLayout();app.processEvents();dump("cursor shrink x3");
 auto*zoomIn=findAction(&d,"放大");auto*zoomOut=findAction(&d,"缩小");req(zoomIn&&zoomOut,"zoom actions");
 for(int i=0;i<3;i++){zoomIn->trigger();app.processEvents();}page->reflowLayout();app.processEvents();dump("zoom in x3");
 for(int i=0;i<3;i++){zoomOut->trigger();app.processEvents();}page->reflowLayout();app.processEvents();dump("zoom out x3");
 QTextCursor allz(page->document());allz.select(QTextCursor::Document);page->setTextCursor(allz);app.processEvents();
 size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();page->reflowLayout();app.processEvents();dump("zoom0 select all size24 again");
 QImage img(page->viewport()->size(),QImage::Format_ARGB32);img.fill(Qt::white);QPainter p(&img);page->viewport()->render(&p);p.end();img.save("build/tmp/code-resize-probe.png");
 return 0;}
