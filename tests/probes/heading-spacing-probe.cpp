#include "tests/probe.h"
#include <iostream>

namespace heading_spacing_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();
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
  const QString original =
    "**遇到的问题**\n\n"
    "- 但 stream 同步时报 `507015`,日志显示 MTE DDR 地址越界\n"
    "- 判断：问题在 kernel workspace 使用方式 \n\n"
    "**解决方案**\n\n"
    "- 参考官方 `ops-math` 中结构相近的 `math/add_lora`\n"
    "- NTT kernel 使用了用户 workspace， tiling 阶段只包含用户 workspace 大小";
  ed->setPureMarkdownMode(true);
  auto verify = [&] {
    app.processEvents();
    auto *doc = page->document();
    auto c = doc->find("解决方案");
    auto b = c.block();
    req(!c.isNull() && c.charFormat().fontWeight()>=QFont::Bold &&
        !b.textList() && b.previous().textList() && b.next().textList(),
        "bold paragraph between two lists");
    auto gap = [&](const QTextBlock &line) {
      auto *layout=doc->documentLayout();
      const auto rect = layout->blockBoundingRect(line);
      // Qt's bounding rect ends at the last glyph box. The rest of its
      // 125% line height is leading, not extra space between list items.
      const auto step = LayoutMeta::bodyStep(line);
      const auto bottom = step ? rect.top() + line.layout()->lineCount() * step : rect.bottom();
      return layout->blockBoundingRect(line.next()).top() - bottom;
    };
    const auto lineHeight = QFontMetricsF(doc->defaultFont()).height();
    req(gap(b.previous())>=lineHeight*0.45 && gap(b)>=lineHeight*0.45,
        "visible separation before and after solution");
    req(qAbs(gap(b.previous().previous()) - 2) < 0.5 && qAbs(gap(b.next()) - 2) < 0.5,
        "compact inside lists");
    req(Markdown::write(doc,true).contains("\n\n**解决方案**\n\n- "), "keep both source blank lines");
  };
  ed->load(original,"");
  verify();
  page->selectAll();
  page->copyRich();
  ed->load("","");
  page->pasteRich();
  verify();
  auto *raw=findAction(&d,"源码");
  raw->trigger();
  req(ed->findChild<QMarkdownTextEdit*>()->toPlainText().contains("\n\n**解决方案**\n\n- "),
      "source view keeps both gaps");
  raw->trigger();
  verify();
  const auto saved=ed->currentMarkdown();
  ed->load(saved,RichDocument::write(page->document()));
  verify();
  ed->load(saved,"");
  verify();
  const QString equation=R"(x(t)=e^{-at}u(-t),\ a>0)";
  const auto heading="### (a) $"+equation+"$";
  const auto checkMath=[&](int level) {
    app.processEvents();
    auto *doc=page->document();
    const auto text=doc->find("(a)");
    req(!text.isNull() && text.blockFormat().headingLevel()==level,"math heading level");
    const auto math=doc->find(QString(QChar::ObjectReplacementCharacter)).charFormat();
    const double points=text.charFormat().fontPointSize();
    req(FormulaMeta::isFormula(math) && math.stringProperty(FormulaMeta::Source)==equation,
        "original editable equation");
    req(points>0 && qAbs(FormulaMeta::displayFontSize(math,ZoomMeta::factor(doc))-points)<0.01 &&
        qAbs(math.toImageFormat().width()-math.doubleProperty(FormulaMeta::WidthAt10)*points/10)<0.1,
        "rendered formula follows heading text size");
  };
  ed->load(heading,"");
  checkMath(3);
  QWheelEvent zoom({}, {}, {}, QPoint(0,120*5), Qt::NoButton, Qt::ControlModifier,
                   Qt::NoScrollPhase,false);
  app.sendEvent(page->viewport(),&zoom);
  req(ZoomMeta::factor(page->document())>1,"heading zoom applied");
  checkMath(3);
  ed->load(heading,RichDocument::write(page->document()));
  checkMath(3);
  QWheelEvent reset({}, {}, {}, QPoint(0,-120*5), Qt::NoButton, Qt::ControlModifier,
                    Qt::NoScrollPhase,false);
  app.sendEvent(page->viewport(),&reset);
  checkMath(3);
  page->setTextCursor(QTextCursor(page->document()));
  findAction(&d,"标题 1")->trigger();
  checkMath(1);
  findAction(&d,"正文")->trigger();
  checkMath(0);
  page->undoWithCursor();
  checkMath(1);
  ed->load("","");
  app.clipboard()->setText(heading);
  page->pasteRich();
  checkMath(3);
  raw->trigger();
  raw->trigger();
  checkMath(3);
 std::cerr<<"ok\n";return 0;
}
} // namespace heading_spacing_probe
