#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace inline_formula_align_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1200,400);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
  auto displayed=[&](int pos) {
    QTextCursor at(page->document());
    at.setPosition(pos);
    at.setPosition(pos+1,QTextCursor::KeepAnchor);
    const auto cf=page->viewpoint().displayFormat(at);
    req(FormulaMeta::isFormula(cf) && cf.stringProperty(FormulaMeta::Source)==
        at.charFormat().stringProperty(FormulaMeta::Source),"displayed formula matches body");
    return cf.toImageFormat();
  };
  // The view style must change actual TeX metrics and the painted SVG
  // together, without changing delimiters, history or display ownership.
  auto *full=d.findChild<QAction *>("fullHeightInlineFormulas");
  req(full && full->isCheckable() && !full->isChecked(),"full-height view default");
  const auto viewFraction=QStringLiteral("\\frac{a+b}{c+d}");
  const auto compact=Formula::renderAsset(viewFraction,false);
  const auto tall=Formula::renderAsset(viewFraction,true);
  req(tall.heightAt10>compact.heightAt10,"viewFraction fixture has distinct styles");
  for (int padding : {0,100}) {
    const auto text="left $"+viewFraction+"$ right\n\n$$"+viewFraction+"$$\n\n|A|B|\n|---|---|\n|$"+viewFraction+"$|cell|\n\n"+
        QStringLiteral("other words\n\n").repeated(padding);
    ed->loadFile(text,{});
    page->reflowLayout();
    app.processEvents();
    const auto original=page->document()->toRawText();
    const auto depth=page->history.snapshot().past.size();
    auto verifyStyle=[&](bool large) {
      app.processEvents();
      page->viewport()->grab();
      int seen=0;
      for(auto b=page->document()->begin();b.isValid();b=b.next()){
        for(auto it=b.begin();!it.atEnd();++it){
          auto part=it.fragment();
          if(!FormulaMeta::isFormula(part.charFormat()))continue;
          const auto f=displayed(part.position());
          const bool block=seen==1;
          const auto &expected=(large||block)?tall:compact;
          req(f.boolProperty(FormulaMeta::Display)==block,"changed authored display kind");
          req(qAbs(f.doubleProperty(FormulaMeta::HeightAt10)-expected.heightAt10)<0.01 &&
              qAbs(f.doubleProperty(FormulaMeta::WidthAt10)-expected.widthAt10)<0.01,
              "stale formula metrics after toggle");
          req(Formula::formulaSvgForVector(page->document(),f)==
              Formula::flattenExtenders(Formula::documentSvg(viewFraction,large||block)),"stale vector style");
          ++seen;
        }
      }
      req(seen==3 && page->document()->toRawText()==original && !ed->hasPendingEdits() &&
          page->history.snapshot().past.size()==depth && ed->currentMarkdown()==text,
          "toggle changed document or history");
    };
    verifyStyle(false);
    for(int i=0;i<2;++i){
      full->trigger();verifyStyle(true);
      full->trigger();verifyStyle(false);
    }
  }
 ed->load(QStringLiteral("年的新生个体的数量为： $n = 0.9 \\cdot \\min(K_F, 2.5K_M)$\n"),"");page->reflowLayout();app.processEvents();
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
  if(auto*l=b.layout()){auto ln=l->lineAt(0);std::cerr<<"line h="<<ln.height()<<" asc="<<ln.ascent()<<" desc="<<ln.descent()<<" y="<<ln.y()<<"\n";}
  for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)){int fp=it.fragment().position();auto im=displayed(fp);cf=im;QTextCursor ca(page->document()),cb(page->document());ca.setPosition(fp);cb.setPosition(fp+1);QRect r1=page->cursorRect(ca),r2=page->cursorRect(cb);QRect r(r1.left(),r1.top(),r2.left()-r1.left(),r1.height());std::cerr<<"formula src="<<cf.property(FormulaMeta::Source).toString().toStdString()<<" img="<<im.width()<<"x"<<im.height()<<" rect="<<r.x()<<","<<r.y()<<","<<r.width()<<"x"<<r.height()<<" padT="<<cf.property(FormulaMeta::InlinePadTop).toDouble()<<" padB="<<cf.property(FormulaMeta::InlinePadBottom).toDouble()<<" desc="<<cf.property(FormulaMeta::DescentFraction).toDouble()<<" h10="<<cf.property(FormulaMeta::HeightAt10).toDouble()<<" valign="<<int(cf.verticalAlignment())<<"\n";}}
 }
 QImage img(page->viewport()->size(),QImage::Format_ARGB32);img.fill(Qt::white);QPainter p(&img);page->viewport()->render(&p);p.end();img.save("build/tmp/inline-formula-align.png");
 page->grab().save("build/tmp/inline-formula-align-grab.png");
  const QString input = R"(### 图 P8.3(a)

极点为 $s=-1,1$，可能 ROC 为 $$
\mathrm{Re}\{s\}<-1,\qquad -1<\mathrm{Re}\{s\}<1,\qquad \mathrm{Re}\{s\}>1
$$)";
  ed->setPureMarkdownMode(true);
  ed->load(input,"");
  d.resize(1740,650);
  page->setSideLayout(0,16);
  app.processEvents();
  auto block=page->document()->find("ROC").block();
  QList<int> positions;
  for(auto it=block.begin();!it.atEnd();++it) {
    auto frag=it.fragment();
    if(!FormulaMeta::isFormula(frag.charFormat())) continue;
    req(displayed(frag.position()).hasProperty(FormulaMeta::InlinePadTop),"mixed math uses text baseline");
    positions.append(frag.position());
  }
  req(positions.size()==2,"both formulas in same paragraph");
  req(Markdown::write(page->document(),true).contains("$$\\mathrm{Re}"),"keep display math delimiters");
  auto cursor=[&](int pos) {
    QTextCursor c(page->document());
    c.setPosition(pos);
    return c;
  };
  auto drag=[&](int pos,bool clickFirst) {
    auto old=displayed(pos);
    auto r=page->cursorRect(cursor(pos));
    QPoint edge(r.x()+qRound(old.width())-2,r.center().y());
    if(clickFirst)
      QTest::mouseClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,(r.center()+edge)/2);
    QTest::mousePress(page->viewport(),Qt::LeftButton,Qt::NoModifier,edge);
    QTest::mouseMove(page->viewport(),edge+QPoint(36,0));
    QTest::mouseRelease(page->viewport(),Qt::LeftButton,Qt::NoModifier,edge+QPoint(36,0));
    app.processEvents();
    auto after=displayed(pos);
    req(old==after,"formula edge drags must not change size or style");
  };
  for(int pos:positions) drag(pos,true);
  req(!page->history.canUndo(),"blocked drags leave no history");
  page->setTextCursor(cursor(0));
  page->viewport()->grab().save("build/tmp/formula-roc.png");
  ed->setPureMarkdownMode(false);
  drag(positions.first(),false);
  auto first=page->cursorRect(cursor(positions.first())).center();
  auto last=page->cursorRect(cursor(positions.first()+1)).center();
  QTest::mouseClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,(first+last)/2);
  drag(positions.last(),false);
  req(!page->history.canUndo(),"drag near another formula must not create an edit");
  for(int pos:positions) drag(pos,true);
  req(!page->history.canUndo() && ed->currentMarkdown()==input,"dragging a formula leaves source and history alone");
  QTest::mouseClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,(first+last)/2);
  const auto selected=page->textCursor();
  req(selected.selectionStart()==positions.first() && selected.selectionEnd()==positions.first()+1,
      "single click selects only the formula for formatting");
  const auto clicked=page->viewport()->grab().toImage();
  page->clearImageSelection();
  req(page->viewport()->grab().toImage()==clicked,"formula selection has no picture grips");
  const auto before=displayed(positions.first());
  for(auto *action:d.findChildren<QAction*>())
    if(action->text()=="增大字号"){action->trigger();break;}
  app.processEvents();
  req(displayed(positions.first()).width()>before.width(),"font size still scales a selected formula");
  ed->load("H $H$ H $$H$$ H", "");
  page->reflowLayout();
  app.processEvents();
  page->clearFocus();
  const auto pixels=page->viewport()->grab().toImage();
  const auto scale=pixels.devicePixelRatio();
  QList<int> bottoms;
  for(int i=0;i<page->document()->begin().text().size();++i){
    if(page->document()->characterAt(i).isSpace()) continue;
    const auto r=page->cursorRect(cursor(i));
    const auto end=page->cursorRect(cursor(i+1));
    int last=-1;
    for(int y=qMax(0,qRound(r.top()*scale));y<qMin(pixels.height(),qRound((r.bottom()+1)*scale));++y)
      for(int x=qRound(r.x()*scale);x<qRound(end.x()*scale);++x)
        if(qGray(pixels.pixel(x,y))<160) last=y;
    req(last>=0,"text and formulas rendered");
    bottoms.append(last);
  }
  req(bottoms.size()==5,"two mixed formulas surrounded by text");
  req(qAbs(bottoms[1]-bottoms[3])<=scale && qAbs(bottoms[1]-bottoms[2])<=2*scale,
      "inline and display capitals share painted text baseline");
  for (const auto &math : {QString("latex"), QString("\\frac{1}{2}")}) {
    ed->load("`int main()`\n$"+math+"$\nnext", "");
    app.processEvents();
    auto formula=page->document()->find(QString(QChar::ObjectReplacementCharacter));
    req(!formula.isNull(), "formula on its own line");
    const auto block=formula.block();
    const auto position=formula.selectionStart();
    auto measure=[&] {
      app.processEvents();
      auto cf=displayed(position);
      const auto frame=page->formulaFrame(position,cf);
      const auto h=cf.doubleProperty(FormulaMeta::HeightAt10);
      const auto base=cf.doubleProperty(FormulaMeta::InlinePadTop)+h*(1-cf.doubleProperty(FormulaMeta::DescentFraction));
      const auto y=frame.y()+frame.height()*base/FormulaMeta::totalHeightAt10(cf,h);
      const auto next=page->cursorRect(QTextCursor(block.next())).top();
      const auto line=block.layout()->lineAt(0);
      std::cerr<<"math="<<qPrintable(math)<<" y="<<y<<" next="<<next<<" top="<<frame.top()
               <<" height="<<line.height()<<" ascent="<<line.ascent()<<" pad="<<base<<" frame="<<frame.height()<<"\n";
      return QPointF(y,next);
    };
    auto same=[](QPointF a,QPointF b) {return qAbs(a.x()-b.x())<=1 && qAbs(a.y()-b.y())<=1;};
    const auto alone=measure();
    page->setTextCursor(cursor(position+1));
    page->setCurrentCharFormat({});
    QTest::keyClick(page,Qt::Key_H);
    const auto withText=measure();
    QTest::keyClick(page,Qt::Key_Backspace);
    const auto removed=measure();
    req(same(alone,withText) && same(removed,withText),"inline math retains text baseline and line advance without text");
  }
  const QString table = R"(| inline | display |
|---|---|
| $s$ | $$s$$ |
| $H$ | $$H$$ |
| text | $$\frac{1}{2}$$ |)";
  ed->load(table, "");
  page->reflowLayout();
  app.processEvents();
  auto *grid=Markdown::tables(page->document()).value(0);
  req(grid && grid->rows()==4,"table with formula-only cells");
  auto frameInCell=[&](int row,int column) {
    const auto cell=grid->cellAt(row,column).firstCursorPosition();
    const auto image=displayed(cell.position());
    const auto frame=page->formulaFrame(cell.position(),image);
    const auto caret=page->cursorRect(cell);
    req(qAbs(caret.top()-frame.top())<=1 && qAbs(caret.height()-frame.height())<=1,
        "caret follows the displayed formula line box");
    return qMakePair(frame,Formula::inkRect(image,frame));
  };
  for (int row : {1,2}) {
    const auto left=frameInCell(row,0);
    const auto right=frameInCell(row,1);
    req(qAbs(left.first.height()-right.first.height())<=1 &&
        qAbs(left.second.bottom()-right.second.bottom())<=1,
        "small equations share a natural line and baseline across display modes");
  }
  const auto fraction=frameInCell(3,1);
  req(qAbs(fraction.first.height()-fraction.second.height())<=1,
      "large display equation retains its intrinsic height");
  return 0;}
} // namespace inline_formula_align_probe
