#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontQueue",QStringList{"宋体"});preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("# 一级标题\n\n正文\n\n## 二级标题\n\n正文\n\n```\ncode\n```\n\n### 三级标题\n\n### 四级标题\n\n##### 五级标题\n\n###### 六级标题\n","");page->reflowLayout();app.processEvents();
 int lastTop=9999;
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
   int lv=b.blockFormat().headingLevel();if(lv<=0)continue;
   int top=qRound(b.blockFormat().topMargin()),bot=qRound(b.blockFormat().bottomMargin());
   std::cerr<<"H"<<lv<<" top="<<top<<" bottom="<<bot<<"\n";
   req(top>0&&bot>0,"heading auto margins");
   if(lv<=lastTop) lastTop=top; // just print monotonic maybe
   req(top>=bot,"heading top >= bottom");
 }
 // Heading action applies spacing immediately
 ed->load("正文段落","");page->setTextCursor(QTextCursor(page->document()->begin()));app.processEvents();
 findAction(&d,"标题 1")->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 auto b0=page->document()->begin();req(b0.blockFormat().headingLevel()==1,"heading action level");
 req(b0.blockFormat().topMargin()>0&&b0.blockFormat().bottomMargin()>0,"heading action spacing");
 // Rich roundtrip preserves heading spacing
 QString rich=RichDocument::write(page->document());ed->load("",rich);app.processEvents();
 b0=page->document()->begin();req(b0.blockFormat().headingLevel()==1,"rich heading restored");
 req(b0.blockFormat().topMargin()>0&&b0.blockFormat().bottomMargin()>0,"rich heading spacing");
 // Code block runs get outer spacing but no gaps between lines
 ed->load("前文\n\n```\nline1\nline2\n```\n\n后文\n","");page->reflowLayout();app.processEvents();
 {QList<QTextBlock> cb;for(auto b=page->document()->begin();b.isValid();b=b.next())if(Markdown::code(b))cb<<b;req(cb.size()==2,"two code lines");
  req(cb[0].blockFormat().topMargin()>0,"code block top gap");
  req(cb[0].blockFormat().bottomMargin()<0.5,"no gap between code lines");
  req(cb[1].blockFormat().topMargin()<0.5,"no top gap on second code line");
  req(cb[1].blockFormat().bottomMargin()>0,"code block bottom gap");}
 // Display formula blocks get spacing before and after
 ed->load("前文\n\n$$\nx^2\n$$\n\n后文\n","");page->reflowLayout();app.processEvents();
 {bool found=false;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)&&cf.property(FormulaMeta::Display).toBool()){req(b.blockFormat().topMargin()>0,"display formula top gap");req(b.blockFormat().bottomMargin()>0,"display formula bottom gap");found=true;break;}}req(found,"display formula exists");}
 // Switching back to normal clears extra heading margins
 ed->load("标题文本","");page->setTextCursor(QTextCursor(page->document()->begin()));findAction(&d,"标题 1")->trigger();app.processEvents();
 QTextCursor c(page->document()->begin());page->setTextCursor(c);app.processEvents();findAction(&d,"正文")->trigger();app.processEvents();
 auto bf=page->document()->begin().blockFormat();req(bf.headingLevel()==0,"normal style resets level");
 req(bf.topMargin()<1,"normal style top margin reset");
 std::cerr<<"ok\n";return 0;
}
