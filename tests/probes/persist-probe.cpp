#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace persist_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction* findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);NotebookWindow d(dir);d.start();d.resize(1200,700);d.show();app.processEvents();
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 QString lastBody,lastRich;int calls=0;ed->edited=[&](const QString&b,const QString&r){lastBody=b;lastRich=r;++calls;};
 ed->load("hello $latex$ world\n","");app.processEvents();
 // find formula
 QTextCursor fc(page->document());int pos=-1;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(FormulaMeta::isFormula(it.fragment().charFormat()))pos=it.fragment().position();
 req(pos>=0,"formula?");fc.setPosition(pos);fc.setPosition(pos+1,QTextCursor::KeepAnchor);
 double w0=fc.charFormat().toImageFormat().width();double fs0=fc.charFormat().property(FormulaMeta::FontSize).toDouble();
 page->setTextCursor(fc);
 auto*grow=findAction(&d,"增大字号");
 grow->trigger();app.processEvents();QThread::msleep(50);app.processEvents();
 QTextCursor fc2(page->document());fc2.setPosition(pos);fc2.setPosition(pos+1,QTextCursor::KeepAnchor);
 double w1v=fc2.charFormat().toImageFormat().width();double fs1=fc2.charFormat().property(FormulaMeta::FontSize).toDouble();
 std::cerr<<"grow calls="<<calls<<" w "<<w0<<"->"<<w1v<<" fs "<<fs0<<"->"<<fs1<<" richlen="<<lastRich.size()<<"\n";
 // print formulas meta in lastRich
 int mi=lastRich.lastIndexOf("\n<!--Guidance:");if(mi>=0){QByteArray b64=lastRich.mid(mi+14).chopped(3).toLatin1();QJsonArray arr=QJsonDocument::fromJson(QByteArray::fromBase64(b64)).array();for(auto v:arr)if(v.toObject().contains("formulas"))std::cerr<<"meta="<<QJsonDocument(v.toObject()).toJson(QJsonDocument::Compact).toStdString()<<"\n";}
 // simulate drag resize on handle
 QTextCursor aa(page->document()),zz(page->document());aa.setPosition(pos);zz.setPosition(pos+1);QRect ra=page->cursorRect(aa),rz=page->cursorRect(zz);
 QRect ir(qMin(ra.left(),rz.left()),ra.top(),qAbs(rz.left()-ra.left()),qMax(ra.height(),rz.height()));
 QPoint c0(ir.right(),ir.bottom());QPoint c1=c0+QPoint(40,20);
 int beforeDrag=calls;
 QTest::mouseClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,ir.center());
 QTest::mousePress(page->viewport(),Qt::LeftButton,Qt::NoModifier,c0);
 QTest::mouseMove(page->viewport(),c1);
 QTest::mouseRelease(page->viewport(),Qt::LeftButton,Qt::NoModifier,c1);
 app.processEvents();QThread::msleep(50);app.processEvents();
 QTextCursor fd(page->document());fd.setPosition(pos);fd.setPosition(pos+1,QTextCursor::KeepAnchor);
 std::cerr<<"drag calls "<<beforeDrag<<"->"<<calls<<" w="<<fd.charFormat().toImageFormat().width()<<" fs="<<fd.charFormat().property(FormulaMeta::FontSize).toDouble()<<"\n";
 // direct char format change and process
 QTextCursor fc3(page->document());fc3.setPosition(pos);fc3.setPosition(pos+1,QTextCursor::KeepAnchor);auto nf=fc3.charFormat().toImageFormat();FormulaMeta::setBaseFontSize(nf,fs1*1.5,ZoomMeta::factor(page->document()));int before=calls;fc3.setCharFormat(nf);app.processEvents();QThread::msleep(50);app.processEvents();
 std::cerr<<"direct fmt change calls "<<before<<"->"<<calls<<"\n";
 // reload from last saved rich and check
 if(!lastRich.isEmpty()){ed->load(lastBody,lastRich);app.processEvents();QTextCursor r(page->document());for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(FormulaMeta::isFormula(it.fragment().charFormat())){std::cerr<<"after reload disp="<<it.fragment().charFormat().toImageFormat().width()<<" fs="<<it.fragment().charFormat().property(FormulaMeta::FontSize).toDouble()<<"\n";}}
 return 0;
}
} // namespace persist_probe
