#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QTextCursor formulaCursor(QTextDocument*doc){for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){if(FormulaMeta::isFormula(it.fragment().charFormat())){QTextCursor c(doc);c.setPosition(it.fragment().position());c.setPosition(c.position()+1,QTextCursor::KeepAnchor);return c;}}return {};}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("$$\nx^2\n$$\n","");page->reflowLayout();app.processEvents();
 QTextCursor fc=formulaCursor(page->document());req(fc.hasSelection(),"formula exists");
 int pos=fc.selectionStart();QTextCursor a(page->document()),z(page->document());a.setPosition(pos);z.setPosition(pos+1);QRect ra=page->cursorRect(a),rz=page->cursorRect(z);QPoint click((ra.left()+rz.left())/2,ra.top()+qMax(ra.height(),rz.height())/2);
 double baseSize=codeFont().pointSizeF();if(baseSize<=0.1)baseSize=11.0;
 int call=0;double firstFont=0;QSize firstSize;
 for(int pass=0;pass<2;pass++){
  bool seen=false;double seenFont=0;QSize seenSize;QString zoomText;
  QTimer::singleShot(150,[&]{
    auto*dlg=qobject_cast<QDialog*>(QApplication::activeModalWidget());if(!dlg)return;seen=true;
    FormulaSourceEdit*edit=nullptr;for(auto*w:dlg->findChildren<QPlainTextEdit*>())if((edit=dynamic_cast<FormulaSourceEdit*>(w)))break;if(!edit)return;
    seenFont=edit->font().pointSizeF();seenSize=dlg->size();
    QLabel*zoomLabel=nullptr;for(auto*l:dlg->findChildren<QLabel*>())if(l->text().endsWith("%"))zoomLabel=l;
    if(pass==0){
      if(zoomLabel)zoomText=zoomLabel->text();
      // ctrl+wheel up twice
      for(int i=0;i<2;i++){
        QPointF vp(edit->viewport()->width()/2.0,edit->viewport()->height()/2.0);
        QWheelEvent ev(vp,edit->viewport()->mapToGlobal(vp.toPoint()),QPoint(),QPoint(0,120),Qt::NoButton,Qt::ControlModifier,Qt::NoScrollPhase,false);
        QApplication::sendEvent(edit->viewport(),&ev);app.processEvents();
      }
      // also click '+' once
      for(auto*b:dlg->findChildren<QPushButton*>())if(b->text()=="+"){b->click();break;}
      dlg->resize(620,340);app.processEvents();
      firstFont=edit->font().pointSizeF();firstSize=dlg->size();
      seenFont=firstFont;seenSize=firstSize;
      dlg->accept();
    }else{
      dlg->reject();
    }
  });
  QTest::mouseDClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,click);app.processEvents();
  req(seen,"dialog opened");
  std::cerr<<"pass="<<pass<<" font="<<seenFont<<" size="<<seenSize.width()<<"x"<<seenSize.height()<<" zoomText="<<zoomText.toStdString()<<"\n";
  if(pass==0){
    req(seenFont>baseSize+0.1,"formula editor font zoomed");
    req(qAbs(seenFont-(baseSize+3.0))<0.01,"wheel twice and + once adds 3pt");
    req(seenSize.width()==620&&seenSize.height()==340,"dialog resized");
  }else{
    req(qAbs(seenFont-firstFont)<0.01,"font size persisted");
    req(seenSize==firstSize,"dialog size persisted");
  }
 }
 double savedFont=preferences().value("formulaEditorFontSize").toDouble();QSize savedSize=preferences().value("formulaDialogSize").toSize();
 std::cerr<<"prefs font="<<savedFont<<" size="<<savedSize.width()<<"x"<<savedSize.height()<<"\n";
 req(qAbs(savedFont-firstFont)<0.01,"font preference saved");
 req(savedSize==firstSize,"size preference saved");
 std::cerr<<"ok\n";return 0;
}
