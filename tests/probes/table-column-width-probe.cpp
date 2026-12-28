#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace table_column_width_probe {
static void req(bool c,const QString&m){if(!c){std::cerr<<"FAIL "<<m.toStdString()<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text&&!a->menu())return a;return nullptr;}
static int tableWidth(QTextTable*t){int sum=0;for(int w:Markdown::widths(t))sum+=w;return sum;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);preferences().setValue("fitLargeTables",true);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);req(d.start(),"start");d.resize(900,600);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("| 介质 | 来源 | 靶点 |\n|---|---|---|\n| 缓激肽 | 血浆激肽原 | B2R |\n","");app.processEvents();
 auto tables=Markdown::tables(page->document());req(tables.size()==1,"table exists");QTextTable*t=tables.first();
 auto *left=findAction(&d,"表格左对齐"), *center=findAction(&d,"表格居中"), *right=findAction(&d,"表格右对齐");
  auto *bar=d.findChild<QToolBar*>("tableToolGroup");
 auto *fill=findAction(bar,"铺满"), *fit=findAction(bar,"自适应");
 req(left && center && right && fill && fit,"table layout commands");
 Markdown::layoutTable(t,{380,380,380},10);page->reflowLayout();app.processEvents();
 auto original=Markdown::widths(t);int originalW=tableWidth(t);
 std::cerr<<"orig widths=";for(int w:original)std::cerr<<w<<",";std::cerr<<" total="<<originalW<<" max="<<page->viewport()->width()<<"\n";
 req(!t->format().hasProperty(QTextFormat::BlockAlignment),"no authored table alignment");
 auto*insertRight=findAction(&d,"右侧插列");auto*deleteCol=findAction(&d,"删列");req(insertRight&&deleteCol,"column actions");
 page->setTextCursor(t->cellAt(0,0).firstCursorPosition());app.processEvents();
 insertRight->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t->columns()==4,"column inserted");
 int afterInsert=tableWidth(t);std::cerr<<"after insert widths=";for(int w:Markdown::widths(t))std::cerr<<w<<",";std::cerr<<" total="<<afterInsert<<"\n";
 page->setTextCursor(t->cellAt(0,1).firstCursorPosition());app.processEvents();
 deleteCol->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t->columns()==3,"column deleted");
 auto restored=Markdown::widths(t);int restoredW=tableWidth(t);
 std::cerr<<"after delete widths=";for(int w:restored)std::cerr<<w<<",";std::cerr<<" total="<<restoredW<<"\n";
 req(qAbs(restoredW-originalW)<=2,"table width restored after insert/delete");
 for(int i=0;i<original.size()&&i<restored.size();++i)req(qAbs(restored[i]-original[i])<=2,"column width restored after insert/delete");
 req(!t->format().hasProperty(QTextFormat::BlockAlignment),"no alignment saved by resizing");
 // Repeat sequence, still stable
 page->setTextCursor(t->cellAt(0,2).firstCursorPosition());app.processEvents();insertRight->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();page->setTextCursor(t->cellAt(0,3).firstCursorPosition());app.processEvents();deleteCol->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(qAbs(tableWidth(t)-originalW)<=2,"repeated insert/delete width restored");
 // Insert/delete at every column from both sides; widths must always return.
 for(int side=0;side<2;++side){
   auto*insert=findAction(&d,side==0?"左侧插列":"右侧插列");req(insert,"column insert action");
   for(int col=0;col<3;++col){
     t=Markdown::tables(page->document()).first();req(t&&t->columns()==3,"table before insert");
     page->setTextCursor(t->cellAt(0,col).firstCursorPosition());app.processEvents();
     insert->trigger();app.processEvents();page->reflowLayout();app.processEvents();
     t=Markdown::tables(page->document()).first();req(t&&t->columns()==4,QString("insert %1 col %2").arg(side==0?"left":"right").arg(col));
     int inserted=col+(side==0?0:1);
     page->setTextCursor(t->cellAt(0,inserted).firstCursorPosition());app.processEvents();
     deleteCol->trigger();app.processEvents();page->reflowLayout();app.processEvents();
     t=Markdown::tables(page->document()).first();req(t&&t->columns()==3,"column deleted in loop");
     auto cur=Markdown::widths(t);req(qAbs(tableWidth(t)-originalW)<=2,QString("loop width restored side=%1 col=%2").arg(side).arg(col));
     for(int i=0;i<original.size()&&i<cur.size();++i)req(qAbs(cur[i]-original[i])<=2,"loop column width restored");
     req(!t->format().hasProperty(QTextFormat::BlockAlignment),"no alignment saved after loop");
   }
 }
 // Width metadata must also survive a Markdown save/reload.
 QString md=Markdown::write(page->document());ed->load(md,"");page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t&&t->columns()==3,"table after markdown roundtrip");
 for(int i=0;i<original.size();++i)req(qAbs(Markdown::widths(t).value(i)-original.value(i))<=4,"width preserved after markdown roundtrip");
  req(!t->format().hasProperty(QTextFormat::BlockAlignment),"implicit alignment after markdown roundtrip");
  d.resize(1400,720);
  ed->load("| A | B | C |\n|---|---|---|\n| a | Medium width | c |\n| d | e | f |","");
  auto select=[&]{
    page->setSideLayout(0,56);
    t=Markdown::tables(page->document()).first();
    page->setTextCursor(t->cellAt(1,1).firstCursorPosition());
    page->setFocus();
    app.processEvents();
  };
  select();
  auto *view=page->viewport();
  // Locate painted borders independently of Qt's frame, which includes margins.
  auto grid=[&] {
    app.processEvents();
    auto img=view->grab().toImage();
    const auto dpr=img.devicePixelRatio();
    QList<int> xs,ys;
    for (int y=0;y<img.height();++y) {
      int run=0;
      for (int x=0;x<img.width() && run<50*dpr;++x)
        run=qGray(img.pixel(x,y))<80 ? run+1 : 0;
      if (run>=50*dpr && (ys.isEmpty() || y/dpr>ys.last()+2))
        ys<<qRound(y/dpr);
    }
    req(ys.size()==4,"four horizontal borders");
    for (int x=0;x<img.width();++x) {
      int n=0;
      for(int y=qRound(ys.first()*dpr);y<qRound(ys.last()*dpr);++y)
        n+=qGray(img.pixel(x,y))<80;
      if(n>(ys.last()-ys.first()-4)*dpr && (xs.isEmpty() || x/dpr>xs.last()+2))
        xs<<qRound(x/dpr);
    }
    req(xs.size()==4,"four vertical borders");
    std::cerr<<"viewport="<<view->width()<<" grid="<<xs[0]<<","<<xs[1]<<","<<xs[2]<<","<<xs[3]
             <<" rows="<<ys[0]<<","<<ys[1]<<","<<ys[2]<<","<<ys[3]<<" margin="<<t->format().leftMargin()<<"\n";
    req(xs.first()>=55 && xs.last()<=view->width()-55,"borders within margins");
    return qMakePair(xs,ys);
  };
  auto drag=[&](QPoint pos,QPoint delta) {
    LayoutTrace::Sample trace;
    QScopedValueRollback<LayoutTrace::Sample *> guard(LayoutTrace::current, &trace);
    QTest::mousePress(view,Qt::LeftButton,Qt::NoModifier,pos);
    QTest::mouseMove(view,pos+delta/2);
    QTest::mouseMove(view,pos+delta);
    QTest::mouseRelease(view,Qt::LeftButton,Qt::NoModifier,pos+delta);
    app.processEvents();
    if (page->viewpoint().windowed())
      req(!trace.clones && !trace.partitions, "drag did not copy or reindex the document");
  };
  left->trigger(); // Keep the near edge fixed for this drag sequence.
  fill->trigger();
  const auto full=grid();
  req(full.first.last()-full.first.first()>=view->width()-118,"fill text width");
  const int y=(full.second[1]+full.second[2])/2;
  drag({full.first[1],y},{22,0});
  auto changed=grid();
  req(changed.first[1]==full.first[1]+22 && changed.first[2]==full.first[2],"resize interior column");
  drag({changed.first.last(),y},{-48,0});
  const auto narrow=grid();
  req(narrow.first.last()==changed.first.last()-48 && narrow.first[2]==changed.first[2],"last column only");
  page->undoWithCursor();
  select();
  req(grid()==changed,"one undo for drag");
  page->redoWithCursor();
  select();
  req(grid()==narrow,"redo column drag");
  const int x=(narrow.first[2]+narrow.first[3])/2;
  drag({x,narrow.second[1]},{0,24});
  auto tall=grid();
  req(tall.second[1]==narrow.second[1]+24 && tall.second.last()==narrow.second.last()+24,"first row only");
  drag({x,tall.second.last()},{0,18});
  auto taller=grid();
  req(taller.second[2]==tall.second[2] && taller.second.last()==tall.second.last()+18,"last row only");
  page->undoWithCursor();
  select();
  req(grid()==tall,"one undo for the entire last-row drag");
  page->redoWithCursor();
  select();
  req(grid()==taller,"redo restores only the last row padding");
  fit->trigger();
  auto compact=grid();
  req(compact.first.last()<narrow.first.last() && Markdown::widths(t)[1]>Markdown::widths(t)[0],"content fit");
  QTest::keyClicks(page,"growing");
  auto grown=grid();
  req(grown.first.last()>compact.first.last(),"content fit follows editing");
  const auto textAlignment=Markdown::columnAlignment(t);
  center->trigger();
  auto centered=grid();
  req(qAbs(centered.first.first()+centered.first.last()-view->width())<=4,"center table");
  right->trigger();
  auto aligned=grid();
  req(qAbs(aligned.first.last()-view->width()+56)<=4 && Markdown::columnAlignment(t)==textAlignment,"right align without changing text");
  const auto rich=RichDocument::write(page->document());
  const auto saved=Markdown::write(page->document());
  for (bool html : {false,true}) {
    ed->load(html?QString():saved,html?rich:QString());
    select();
    req(t->format().alignment()==Qt::AlignRight && t->format().boolProperty(TableMeta::ContentFit) &&
        Markdown::rowExtra(t,0)==24 && Markdown::rowExtra(t,2)==18,"table layout survives reload");
    grid();
  }
  left->trigger();
  req(grid().first.first()<=59,"left align");
  for (const QString &attrs : {QString(), QString(" width=\"100%\""), QString(" width=\"501\"")}) {
    ed->load({},{});
    auto *mime=new QMimeData;
    const auto cell=attrs.isEmpty() ? QString() : QString(" width=\"25%\"");
    mime->setHtml("<table"+attrs+"><tr><td"+cell+" style=\"padding: 12px\">A</td><td>B</td><td>C</td></tr>"
                  "<tr><td>a</td><td>b</td><td>c</td></tr><tr><td>d</td><td>e</td><td>f</td></tr></table>");
    QApplication::clipboard()->setMimeData(mime);
    page->pasteRich();
    t=Markdown::tables(page->document()).first();
    const auto pasted=grid();
    const int total=pasted.first.last()-pasted.first.first();
    req(total==(attrs.contains("501") ? 501 : full.first.last()-full.first.first()),"pasted table width"+attrs);
    if (!cell.isEmpty())
      req(qAbs(pasted.first[1]-pasted.first[0]-total/4.0)<=1,"preserve partial HTML column widths");
    const int mid=(pasted.second[1]+pasted.second[2])/2;
    drag({pasted.first[1],mid},{23,0});
    const auto resized=grid();
    req(resized.first[1]==pasted.first[1]+23 && resized.first.last()==pasted.first.last(),
        "drag painted divider of pasted HTML table"+attrs);
    drag({resized.first.last(),mid},{-31,0});
    const auto narrower=grid();
    req(narrower.first.last()-narrower.first.first()==resized.first.last()-resized.first.first()-31 &&
        qAbs(narrower.first.first()+narrower.first.last()-view->width())<=4,
        "shrink pasted table around the center"+attrs);
    drag({resized.first[1]+10,resized.second[1]},{0,18});
    req(grid().second[1]==resized.second[1]+18,"drag pasted table row"+attrs);
  }
  ed->setPureMarkdownMode(true);
  select();
  for (auto *a:{left,center,right,fill,fit,findAction(&d,"尺寸")})
    req(a && !a->isEnabled(),"pure Markdown disables layout");
  for (auto name:{"合并选中单元格","拆分合并的单元格"}) req(!findAction(&d,name),name);
  for (auto name:{"分页符","单元格底色…"})
    req(!findAction(&d,name)->isEnabled(),name);
  req(insertRight->isEnabled() && findAction(&d,"列居中")->isEnabled(),"keep Markdown table operations");
  const auto locked=grid();
  drag({locked.first.last(),locked.second[1]+10},{35,0});
  drag({locked.first.first()+10,locked.second[1]},{0,20});
   req(grid()==locked && !Markdown::write(page->document(),true).contains("guidance-tables"),"pure Markdown prevents resizing");
   auto *shrink=findAction(&d,"缩小过宽表格");
   req(shrink && shrink->isChecked(),"shrink initially enabled");
   shrink->trigger();
   const QString wide="| 甲 | 乙 | 丙 |\n|---|---|---|\n|"+
       QString("长列").repeated(25)+"|"+QString("text ").repeated(18)+"|"+QString("测试").repeated(21)+"|";
   ed->load(wide,{});
   select();
   auto *horizontal=page->horizontalScrollBar();
   auto unwrapped=[&] {
     app.processEvents();
     page->document()->documentLayout()->documentSize();
     req(tableWidth(t)>view->width() && horizontal->maximum()>0,"natural columns overflow horizontally");
     for(int col=0;col<3;++col)
       req(t->cellAt(1,col).firstCursorPosition().block().layout()->lineCount()==1,"wide content stays on one line");
   };
   unwrapped();
   const auto natural=Markdown::widths(t);
   const auto source=Markdown::write(page->document(),true);
   shrink->trigger();app.processEvents();
   req(tableWidth(t)<=view->width()-112 && !horizontal->maximum(),"re-enable fit to margins");
   shrink->trigger();
   unwrapped();
   req(natural==Markdown::widths(t) && source==Markdown::write(page->document(),true),
       "view preference restores widths without editing markdown");
   ed->setPureMarkdownMode(false);
   select();
   fit->trigger();
   unwrapped();
   for(auto *align:{center,right,left}) {
     align->trigger();
     unwrapped();
     const auto frame=page->document()->documentLayout()->frameBoundingRect(t);
     const double origin=frame.left()-t->format().cellPadding()-1.5;
     const double x=origin-horizontal->value();
     const double end=x+tableWidth(t);
     req(qAbs(align==center ? x+end-view->width() : align==right ? end-view->width()+56 : x-56)<=4,
         "overflow anchored to selected alignment");
     page->viewpoint().scrollAcross(horizontal->maximum());
     req(origin+tableWidth(t)-horizontal->value()<=view->width()+2,"rightmost column reachable");
   }
   ed->load("| A | B | C |\n|---|---|---|\n| a | b | c |\n| d | e | f |",{});
   select();
   const auto filled=grid();
   drag({filled.first.last(),filled.second[1]+10},{32,0});
   req(tableWidth(t)>view->width()-100,"last column can cross margin when shrink is off");
   const auto manual=Markdown::baseWidths(t);
   auto cell=t->cellAt(1,0).firstCursorPosition();
   cell.insertText(QString("内容").repeated(100));
   unwrapped();
   req(Markdown::baseWidths(t)==manual,"natural overflow preserves manual widths");
   page->undoWithCursor();
   select();
   req(Markdown::widths(t)==manual,"undo growth restores manual widths");
 std::cerr<<"ok\n";return 0;
}
} // namespace table_column_width_probe
