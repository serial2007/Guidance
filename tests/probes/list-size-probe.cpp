#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace list_size_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1200,500);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 QString md=QStringLiteral("1. 按手册判据在整块上测：固定负载，其他输入置有效态，扫某个输入；输出满足 $V_{OH} \\ge V_{OH(\\min)}$ 的最大输入为 $V_{IL}$，输出满足 $V_{OL} \\le V_{OL(\\max)}$ 的最小输入为 $V_{IH}$。一次只扫一个输入，地址和使能要置成让输出随该输入变化的状态。");
 ed->load(md,"");page->reflowLayout();app.processEvents();
 QComboBox*size=nullptr;for(auto*c:d.findChildren<QComboBox*>())if(c->isEditable()&&c->findText("24")>=0&&c->findText("11")>=0){size=c;break;}
 req(size,"size");
 auto dump=[&](const char*tag){std::cerr<<tag<<" sizeCombo=["<<size->currentText().toStdString()<<"]\n";for(auto b=page->document()->begin();b.isValid();b=b.next()){
   auto bcf=QTextCursor(b).blockCharFormat();std::cerr<<" block list="<<(b.textList()!=nullptr)<<" bcfPt="<<bcf.fontPointSize()<<" lineH="<<b.layout()->lineAt(0).height()<<" asc="<<b.layout()->lineAt(0).ascent()<<" desc="<<b.layout()->lineAt(0).descent()<<"\n";
   for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf))std::cerr<<"  F fs="<<FormulaMeta::displayFontSize(cf,ZoomMeta::factor(page->document()))<<" img="<<cf.toImageFormat().width()<<"x"<<cf.toImageFormat().height()<<" descFrac="<<cf.property(FormulaMeta::DescentFraction).toDouble()<<" padT="<<cf.property(FormulaMeta::InlinePadTop).toDouble()<<"\n";else{std::cerr<<"  T ["<<it.fragment().text().left(8).toStdString()<<"] pt="<<cf.fontPointSize()<<" auto="<<cf.property(FontMeta::AutoFamily).toBool()<<"\n";}}
  }};
 QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();page->reflowLayout();app.processEvents();
 dump("after set24");
 all=QTextCursor(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 size->setCurrentText("11");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();page->reflowLayout();app.processEvents();
 dump("after set11");
 QString out=Markdown::write(page->document());std::cerr<<"md=["<<out.toStdString()<<"]\n";
 req(out.contains("font-size:11pt") && !out.contains("font-size:24pt"),"explicit 11 kept even at default size");
 page->selectAll();
 size->setCurrentText("<默认>");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 const auto reset = Markdown::write(page->document());
 if(reset.contains("style=")) qFatal("unexpected CSS after size reset: %s",qPrintable(reset));
 all=QTextCursor(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();ed->refreshContext();
 req(size->currentText()=="11","uniform 11 display");
 // Make first text 24 only but keep formula 11 -> mixed displays 11+
 QTextCursor first(page->document());first.setPosition(3);first.setPosition(5,QTextCursor::KeepAnchor);page->setTextCursor(first);app.processEvents();
 size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 all=QTextCursor(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();ed->refreshContext();
 std::cerr<<"mixed size=["<<size->currentText().toStdString()<<"]\n";req(size->currentText()=="11+","mixed shows 11+");
 std::cerr<<"ok\n";return 0;
}
} // namespace list_size_probe
