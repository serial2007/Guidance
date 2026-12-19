#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace formula_auto_dialog_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 auto*inl=findAction(&d,"行内公式");auto*disp=findAction(&d,"行外公式");req(inl&&disp,"actions");
 auto findFormula=[&](bool*isDisplay){for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)){if(isDisplay)*isDisplay=cf.property(FormulaMeta::Display).toBool();return cf.property(FormulaMeta::Source).toString();}}return QString();};
 for(int mode=0;mode<2;mode++){
  ed->load(mode==0?"正文 ":"","");app.processEvents();
  if(mode==1)page->setTextCursor(QTextCursor(page->document()));
  QString typed=mode==0?"x^2":"\\frac{1}{2}";
  const auto original = page->toPlainText();
  const auto size = page->document()->size();
  (mode==0?inl:disp)->trigger();app.processEvents();
  auto *edit=page->findChild<QPlainTextEdit*>("formulaSource");
  req(edit && edit->isVisible() && !QApplication::activeModalWidget(),"floating editor auto opened");
  req(edit->textCursor().selectedText()=="latex","placeholder selected for direct typing");
  edit->setPlainText(typed);
  std::cerr << size.width() << "x" << size.height() << " -> " << page->document()->size().width()
            << "x" << page->document()->size().height() << " text=" << page->toPlainText().toStdString() << '\n';
  req(page->toPlainText()==original && page->document()->size()==size,"no reflow while editing");
  QTest::keyClick(edit,Qt::Key_Return,Qt::ControlModifier);
  req(!edit->isVisible(),"accepted");
  bool dispF=false;QString src=findFormula(&dispF);
  std::cerr<<" formula src=["<<src.toStdString()<<"] display="<<dispF<<"\n";
  req(src==typed,"formula source accepted");
  req(dispF==(mode==1),"display mode preserved");
 }
 // A canceled virtual insertion never creates a placeholder in the document.
 ed->load("","");app.processEvents();
 inl->trigger();app.processEvents();
 auto *edit=page->findChild<QPlainTextEdit*>("formulaSource");
 req(edit && edit->isVisible(),"editor opened on cancel test");
 QTest::keyClick(edit, Qt::Key_Escape);
 req(page->toPlainText().isEmpty() && !page->history.canUndo(),"cancel leaves no placeholder or undo");
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_auto_dialog_probe
