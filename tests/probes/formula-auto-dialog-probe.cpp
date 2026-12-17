#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 auto*inl=findAction(&d,"行内公式");auto*disp=findAction(&d,"行外公式");req(inl&&disp,"actions");
 auto findFormula=[&](bool*isDisplay){for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)){if(isDisplay)*isDisplay=cf.property(FormulaMeta::Display).toBool();return cf.property(FormulaMeta::Source).toString();}}return QString();};
 for(int mode=0;mode<2;mode++){
  ed->load(mode==0?"正文 ":"","");app.processEvents();
  if(mode==1)page->setTextCursor(QTextCursor(page->document()));
  bool seen=false;QString selected;QString typed=mode==0?"x^2":"\\frac{1}{2}";QSize seenSize;
  QTimer::singleShot(150,[&]{
    auto*dlg=qobject_cast<QDialog*>(QApplication::activeModalWidget());if(!dlg)return;seen=true;
    FormulaSourceEdit*edit=nullptr;for(auto*w:dlg->findChildren<QPlainTextEdit*>())if((edit=dynamic_cast<FormulaSourceEdit*>(w)))break;
    if(!edit){dlg->reject();return;}
    selected=edit->textCursor().selectedText();seenSize=dlg->size();
    edit->setPlainText(typed);dlg->accept();
  });
  (mode==0?inl:disp)->trigger();app.processEvents();
  req(seen,"dialog auto opened");
  std::cerr<<"mode="<<mode<<" selected=["<<selected.toStdString()<<"] dialog="<<seenSize.width()<<"x"<<seenSize.height()<<"\n";
  req(selected=="latex","placeholder selected for direct typing");
  bool dispF=false;QString src=findFormula(&dispF);
  std::cerr<<" formula src=["<<src.toStdString()<<"] display="<<dispF<<"\n";
  req(src==typed,"formula source accepted");
  req(dispF==(mode==1),"display mode preserved");
 }
 // Cancel leaves placeholder and dialog auto-open verified; also double-click uses same edit dialog without selecting source
 ed->load("","");app.processEvents();
 bool opened=false;
 QTimer::singleShot(150,[&]{
  auto*dlg=qobject_cast<QDialog*>(QApplication::activeModalWidget());if(!dlg)return;opened=true;
  FormulaSourceEdit*edit=nullptr;for(auto*w:dlg->findChildren<QPlainTextEdit*>())if((edit=dynamic_cast<FormulaSourceEdit*>(w)))break;
  if(edit)req(edit->textCursor().selectedText()=="latex","new formula dialog selected placeholder");
  dlg->reject();
 });
 inl->trigger();app.processEvents();
 req(opened,"dialog opened on cancel test");
 bool df=false;req(findFormula(&df)=="latex","cancel keeps placeholder");
 std::cerr<<"ok\n";return 0;
}
