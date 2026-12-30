#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace table_interaction_probe {
static void req(bool c,const QString&m){if(!c){std::cerr<<"FAIL "<<m.toStdString()<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text&&!a->menu())return a;return nullptr;}
static int tableWidth(QTextTable*t){int sum=0;for(int w:Markdown::widths(t))sum+=w;return sum;}
static int countFormulas(QTextDocument*doc){int n=0;for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(FormulaMeta::isFormula(it.fragment().charFormat()))n++;return n;}
static QStringList formulaSources(QTextDocument*doc){QStringList out;for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf))out<<cf.property(FormulaMeta::Source).toString();}return out;}
static QList<QTextBlock> cellBlocks(QTextTable*t,int r,int c){QList<QTextBlock> out;auto cell=t->cellAt(r,c);int last=cell.lastCursorPosition().position();for(auto b=t->document()->findBlock(cell.firstCursorPosition().position());b.isValid()&&b.position()<=last;b=b.next())out<<b;return out;}
static void typeKeys(QWidget*w,const QString&s){for(QChar ch:s){QKeyEvent e(QEvent::KeyPress,0,Qt::NoModifier,QString(ch));QApplication::sendEvent(w,&e);}QApplication::processEvents();}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 const TestFonts fonts;fonts.apply();
 preferences().setValue("fontSize",11);preferences().setValue("zoom",0);preferences().setValue("codeWrap",true);preferences().setValue("fitLargeTables",true);preferences().setValue("fitLargeImages",true);preferences().setValue("pureMarkdown",false);preferences().setValue("autoSave",false);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1150,720);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 const auto multi = QStringLiteral("|     |     |     |\n|-----|-----|-----|\n|  fd&#x2029;ggg   |     |     |\n|     |     |     |");
 auto command = [&](const QString &name) {
   auto *action=findAction(&d,name);
   req(action && action->isEnabled(),name);
   action->trigger();
   app.processEvents();
 };
 // A stop after a structural block is a navigation target, never an edit.
 const auto grid=QStringLiteral("|  |  |\n|---|---|\n|  |  |");
 const auto fence=QStringLiteral("~~~md\nA\n\n~~~");
 for (const auto &raw : {grid,multi,grid+"\n\n"+grid,fence,fence+"\n",fence+"\n\n"+fence}) {
   for (int action=0;action<3;++action) {
     ed->loadFile(raw,{});
     page->setFocus();
     app.processEvents();
     auto *doc=page->document();
     auto *table=Markdown::tables(doc).value(0);
     auto edge=doc->firstBlock();
     while (Markdown::sameCodeBlock(edge,edge.next())) edge=edge.next();
     const int at=table ? table->lastPosition()+1 : edge.position()+edge.length();
     page->setTextCursor(table ? table->firstCursorPosition() : QTextCursor(doc->firstBlock()));
     app.processEvents();
     if (!action) {
       auto p=page->cursorRect(QTextCursor(edge)).bottomLeft()+QPoint(8,12);
       if (table) p=page->cursorRect(QTextCursor(doc->findBlock(at))).center()+QPoint(8,0);
       else if (edge.next().isValid())
         p.setY((page->cursorRect(QTextCursor(edge)).bottom()+page->cursorRect(QTextCursor(edge.next())).top())/2);
       QTest::mouseClick(page->viewport(),Qt::LeftButton,{},p);
     } else QTest::keyClick(page,action==1 ? Qt::Key_Enter : Qt::Key_Return,Qt::ControlModifier);
     app.processEvents();
     const auto out=page->textCursor();
     const auto tag=QString(" exit %1 %2").arg(action).arg(raw);
     req(!out.hasSelection() && out.position()==at && out.atBlockStart() &&
         !out.currentTable() && !Markdown::verbatim(out.block()),"outside"+tag);
     req(!ed->hasPendingEdits() && !page->history.canUndo() && ed->currentMarkdown()==raw,"navigation"+tag);
     QTest::keyClicks(page,"XYZ");
     const auto written=ed->currentMarkdown();
     const auto left=table ? (raw==multi ? multi : grid) : fence;
     req(written.startsWith(left) && written.count("XYZ")==1 &&
         (raw.count(left)==1 ? written.endsWith("XYZ") : written.endsWith(left)),"typed outside"+tag);
     int steps=0;
     while (page->history.canUndo()) {
       req(++steps<=3 && ed->stepHistory(false),"undo"+tag);
     }
     req(steps && ed->currentMarkdown()==raw,"original"+tag);
     while (steps--) req(ed->stepHistory(true),"redo"+tag);
     req(ed->currentMarkdown()==written,"restored"+tag);
   }
 }
 const auto mixedFence=QStringLiteral("~~~md\n")+grid+"\n\n~~~";
 for (const auto &after : QStringList{"","\n\n"+mixedFence,"\n\n---"}) {
   const auto raw="before\n\n"+mixedFence+after;
   for (const auto &input : QStringList{"","\n","one\ntwo"}) {
     ed->loadFile(raw,{});
     page->setFocus();
     app.processEvents();
     auto display=[&]{
       QString shape;
       for(auto b=page->document()->begin();b.isValid();b=b.next())
         shape+=Markdown::code(b)?'C':Markdown::sourceLine(b)?'E':Markdown::horizontalRule(b)?'H':'P';
       return qMakePair(page->document()->toRawText(),shape);
     };
     const auto initial=display();
     page->setTextCursor(QTextCursor(page->document()->begin().next()));
     QTest::keyClick(page,Qt::Key_Return,Qt::ControlModifier);
     app.processEvents();
     if (input=="\n") QTest::keyClick(page,Qt::Key_Return);
     else if (!input.isEmpty()) {
       QApplication::clipboard()->setText(input);
       QTest::keyClick(page,Qt::Key_V,Qt::ControlModifier);
     }
     app.processEvents();
     page->moveCursor(QTextCursor::Start);
     app.processEvents();
     const auto saved=ed->currentMarkdown();
     const auto stable=display();
     if (input.isEmpty()) req(saved==raw && stable==initial && !page->history.canUndo(),"unused code stop");
     else req(saved.startsWith("before\n\n"+mixedFence) && saved.endsWith(after),"intact fence pair");
     ed->loadFile(saved,{});
     app.processEvents();
     const auto reopened=display();
     if (stable!=reopened) qWarning()<<"stop mismatch"<<raw<<input<<saved<<stable<<reopened;
     req(stable==reopened,"code stop differs on reopen");
   }
 }
 bool lostStyle=false;
 for(bool pure : {false,true}) for(bool staged : {false,true}) {
   ed->load(multi,{});
   ed->setPureMarkdownMode(pure);
   app.processEvents();
   const auto current=[&] { return Markdown::tables(page->document()).value(0); };
   auto select=[&](const QString &word) {
     const auto c=page->document()->find(word);
     req(c.hasSelection() && c.currentTable(),"target in a cell");
     page->setTextCursor(c);
     page->setFocus();
   };
   select("fd");
   command("居中");
   if (staged) ed->flushContent();
   select("ggg");
   if (!pure) command("右对齐");
   command("加粗");
   const auto verify=[&] {
     auto *grid=current();
     if (!grid || grid->columns()!=3 || grid->rows()!=3) return false;
     const auto blocks=cellBlocks(grid,1,0);
     return blocks.size()==2 && blocks[0].text()=="fd" && blocks[1].text()=="ggg" &&
         blocks[0].blockFormat().alignment().testFlag(Qt::AlignHCenter) &&
         blocks[1].blockFormat().alignment().testFlag(pure ? Qt::AlignHCenter : Qt::AlignRight) &&
         blocks[1].begin().fragment().charFormat().fontWeight()>=QFont::Bold &&
         grid->cellAt(0,0).firstCursorPosition().blockFormat().alignment().testFlag(Qt::AlignHCenter)==pure;
   };
   req(verify(),"live alignment and formatting");
   const auto expected=Markdown::write(page->document(),pure);
   const auto saved=ed->currentMarkdown();
   const auto bytes = ed->fileVersion().encode(QStringConverter::Utf8,false);
   const QString path = data.filePath("formatted-table.md");
   QByteArray disk;
   req(bytes && MdStore::writeBytes(path,bytes->bytes()) && MdStore::readBytes(path,disk) &&
       disk==saved.toUtf8(),"written table bytes");
   ed->load(QString::fromUtf8(disk),{});
   app.processEvents();
   if (!verify()) {
     qWarning()<<"lost cell style"<<pure<<staged<<expected<<saved<<page->toPlainText();
     lostStyle=true;
   }
 }
 req(!lostStyle,"cell paragraph alignment and character style on reopen");
 ed->setPureMarkdownMode(false);
 const QString centered = "|Original|B|\n|:---:|---|\n|fd&#x2029;ggg|keep &amp; spaces|\n|Other|**same**|";
 ed->load(centered,{});
 page->setTextCursor(page->document()->find("ggg"));
 command("右对齐");
 const auto changed = ed->currentMarkdown();
 req(changed == QString(centered).replace("ggg","<p style=\"text-align:right\">ggg</p>"),
     "one paragraph must not rewrite other cells, the separator or entity spelling: "+changed);
 ed->load(changed,{});
 req(page->document()->find("fd").blockFormat().alignment().testFlag(Qt::AlignHCenter) &&
     page->document()->find("ggg").blockFormat().alignment().testFlag(Qt::AlignRight),
     "column default and individual paragraph alignment survive together");
 auto*fitTables=findAction(&d,"缩小过宽表格");req(fitTables,"fit action");
 auto*zoomIn=findAction(&d,"放大");auto*zoomReset=findAction(&d,"恢复默认大小");req(zoomIn&&zoomReset,"zoom actions");
 QToolButton*mode=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->isCheckable()&&(b->toolTip()=="源码"||b->toolTip()=="返回排版"))mode=b;req(mode,"mode button");
 const QString richTable=QString::fromUtf8(
  "# 表格上方标题\n\n"
  "表格上方正文 $a^2+b^2=c^2$。\n\n"
  "| 科目 | 日期 | 公式 | 说明 |\n"
  "| --- | --- | --- | --- |\n"
  "| 操作系统原理 | 2027-1-3 | $V_{OH} \\ge V_{IL}$ | 含 `inline_code` 与 **粗体** |\n"
  "| 模拟集成电路设计 | 2027-1-6 | $\\frac{a+b}{c}$ | 中文说明文字用于自动换行测试重复内容重复内容 |\n"
  "| 计算机组成 | 2027-1-8 | $x^2$ | 普通单元格 |\n"
  "| 计算机网络原理 | 2027-1-15 | $n = 0.9 \\cdot \\min(K_F, 2.5K_M)$ | 含 `均为低有效` |\n\n"
  "表格下方正文。\n\n"
  "$$\ny = x^2\n$$\n\n"
  "```python\nprint(\"table\")\n```\n");
 auto checkInvariants=[&](const QString&tag){
  auto*doc=page->document();
  const double zoom=ZoomMeta::factor(doc);
  for(auto b=doc->begin();b.isValid();b=b.next()){
    const auto bf=b.blockFormat();
    const bool inTable=QTextCursor(b).currentTable()!=nullptr;
    if(bf.headingLevel()>0)req(bf.topMargin()>0.01&&bf.bottomMargin()>0.01,tag+" heading spacing");
    for(auto it=b.begin();!it.atEnd();++it){
      auto frag=it.fragment();auto cf=frag.charFormat();
      if(FormulaMeta::isFormula(cf)){
        const auto im=cf.toImageFormat();const double w10=cf.property(FormulaMeta::WidthAt10).toDouble();
        const double h10=cf.property(FormulaMeta::HeightAt10).toDouble();const double fs=cf.property(FormulaMeta::FontSize).toDouble();
        req(std::isfinite(im.width())&&im.width()>0.5&&std::isfinite(im.height())&&im.height()>0.5,tag+" formula geometry");
        req(w10>0&&h10>0,tag+" formula metrics");
        req(std::abs(im.width()-w10*fs/10.0*zoom)<0.4,tag+" formula width");
        req(cf.property(FormulaMeta::InlinePadTop).toDouble()>=-0.01&&cf.property(FormulaMeta::InlinePadBottom).toDouble()>=-0.01,tag+" formula pads");
      } else if(!cf.isImageFormat()&&!frag.text().trimmed().isEmpty()){
        req(cf.objectType()!=QTextFormat::TableCellObject&&cf.objectType()!=QTextFormat::TableObject,tag+" text fragment no cell object");
        if(!bf.headingLevel() || inTable){
          if(cf.fontFixedPitch()){
            req(!cf.fontFamilies().toStringList().isEmpty(),tag+" code family");
            if(!cf.property(MonoMeta::Cjk).toBool())
              req(cf.fontFamilies().toStringList().contains(fonts.mono),tag+" inline code font");
          } else {
            const QStringList fam=cf.fontFamilies().toStringList();
            req(!fam.isEmpty(),tag+" normal text has explicit script font");
            const QString f0=fam.value(0);
            req(f0==fonts.primary||f0==fonts.latin,tag+" normal text script family ["+f0+"]");
          }
        }
      }
    }
    if(Markdown::standaloneFormula(b)&&!inTable)req(bf.topMargin()>0.01&&bf.bottomMargin()>0.01,tag+" display formula spacing");
    if(Markdown::code(b)&&!inTable){
      const bool prev=Markdown::sameCodeBlock(b,b.previous()),next=Markdown::sameCodeBlock(b,b.next());
      if(!prev)req(bf.topMargin()>0.01,tag+" code top spacing");
      if(!next)req(bf.bottomMargin()>0.01,tag+" code bottom spacing");
    }
    const QRectF br=doc->documentLayout()->blockBoundingRect(b);
    req(std::isfinite(br.width())&&std::isfinite(br.height())&&br.height()>=0,tag+" block bounds");
    if(auto*l=b.layout()){for(int i=0;i<l->lineCount();++i){req(std::isfinite(l->lineAt(i).height())&&l->lineAt(i).height()>0,tag+" line height");}}
  }
  for(auto*t:Markdown::tables(doc)){
    req(!t->format().hasProperty(QTextFormat::BlockAlignment),tag+" table has no explicit alignment");
    const QRectF fr=doc->documentLayout()->frameBoundingRect(t);
    req(std::isfinite(fr.width())&&std::isfinite(fr.height())&&fr.width()>10&&fr.height()>10,tag+" table frame bounds");
  }
  const double docH=doc->size().height();req(std::isfinite(docH)&&docH>0,tag+" doc height");
  QImage shot(page->viewport()->size(),QImage::Format_ARGB32);shot.fill(page->palette().color(QPalette::Base));QPainter p(&shot);page->viewport()->render(&p);p.end();
  const QColor bg=page->palette().color(QPalette::Base);int nonBg=0;for(int y=0;y<shot.height();y+=3)for(int x=0;x<shot.width();x+=3)if(shot.pixelColor(x,y)!=bg)nonBg++;
  req(nonBg>20,tag+" visible rendering");
 };
 // 1) Load rich doctable + surrounding elements; roundtrips.
 ed->load(richTable,"");page->reflowLayout();app.processEvents();
 req(Markdown::tables(page->document()).size()==1,"load one table");
 auto*t=Markdown::tables(page->document()).first();req(t->rows()==5&&t->columns()==4,"load table shape");
 int baseFormulas=countFormulas(page->document());req(baseFormulas>=6,"load formulas count");
 auto baseSources=formulaSources(page->document());
 checkInvariants("load-table");
 bool sawCjkCode=false;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(cf.fontFixedPitch()&&cf.property(MonoMeta::Cjk).toBool())sawCjkCode=true;}
 req(sawCjkCode,"table inline code CJK metrics");
 QString md=Markdown::write(page->document());
 ed->load(md,"");page->reflowLayout();app.processEvents();
 req(Markdown::tables(page->document()).size()==1&&Markdown::tables(page->document()).first()->columns()==4,"md roundtrip table");
 req(countFormulas(page->document())==baseFormulas,"md roundtrip formulas");
 checkInvariants("md-roundtrip");
 QString rich=RichDocument::write(page->document());
 ed->load("",rich);page->reflowLayout();app.processEvents();
 req(Markdown::tables(page->document()).size()==1&&Markdown::tables(page->document()).first()->columns()==4,"rich roundtrip table");
 req(countFormulas(page->document())==baseFormulas,"rich roundtrip formulas");
 req(formulaSources(page->document())==baseSources,"rich roundtrip formula sources");
 checkInvariants("rich-roundtrip");
 // Source mode roundtrip
 mode->click();app.processEvents();mode->click();app.processEvents();page->reflowLayout();app.processEvents();
 req(Markdown::tables(page->document()).size()==1&&countFormulas(page->document())==baseFormulas,"source roundtrip table");
 checkInvariants("source-roundtrip");
 // Zoom roundtrip
 zoomIn->trigger();zoomIn->trigger();app.processEvents();page->reflowLayout();app.processEvents();checkInvariants("zoom-in-table");
 zoomReset->trigger();app.processEvents();page->reflowLayout();app.processEvents();checkInvariants("zoom-reset-table");
 // Pure markdown preserves table content
 ed->load(richTable,"");page->reflowLayout();app.processEvents();
 QString pureMd=Markdown::write(page->document(),true);
 req(pureMd.contains(QString::fromUtf8("| 操作系统原理 |"))||pureMd.contains(QString::fromUtf8("操作系统原理")),"pure md table content");
 {QString outside;bool fenced=false;for(const QString&line:pureMd.split('\n')){if(line.startsWith("```"))fenced=!fenced;if(!fenced)outside+=line+'\n';}
  req(!outside.contains("style=")&&!outside.contains("guidance-tables")&&!outside.contains("guidance-formulas"),"pure md table clean");}
 // 2) Typed table: first character of each cell must get its script font.
 ed->load("","");page->reflowLayout();app.processEvents();
 {QTextCursor c(page->document());auto*nt=c.insertTable(4,2);Markdown::layoutTable(nt,{180,180},5);page->reflowLayout();app.processEvents();
  QStringList cells={QString::fromUtf8("操作系统原理"),"2027-1-3",QString::fromUtf8("模拟集成电路设计"),"2027-1-6",QString::fromUtf8("计算机组成"),"2027-1-8",QString::fromUtf8("计算机网络原理"),"2027-1-15"};
  for(int r=0;r<4;++r)for(int col=0;col<2;++col){auto cell=nt->cellAt(r,col);page->setTextCursor(cell.firstCursorPosition());page->setFocus();app.processEvents();typeKeys(page,cells[r*2+col]);}
  nt=Markdown::tables(page->document()).first();req(nt&&nt->rows()==4&&nt->columns()==2,"typed table shape");
  for(int r=0;r<4;++r)for(int col=0;col<2;++col){QString text;for(auto b:cellBlocks(nt,r,col))text+=b.text();req(text==cells[r*2+col],"typed cell text");}
  for(auto b=page->document()->begin();b.isValid();b=b.next()){
    const QString text=b.text();if(text.isEmpty())continue;bool westernOnly=true;bool cjkOnly=true;for(QChar ch:text){const ushort u=ch.unicode();if(u<0x250)cjkOnly=false;else westernOnly=false;}
    for(auto it=b.begin();!it.atEnd();++it){auto frag=it.fragment();auto cf=frag.charFormat();req(cf.objectType()==QTextFormat::NoObject,"typed char no table object");
      if(!frag.text().trimmed().isEmpty()){
        if(westernOnly)req(cf.fontFamilies().toStringList()==QStringList{fonts.latin},QString("typed western font first=[%1] cell=[%2]").arg(frag.text().left(3)).arg(text));
        else if(cjkOnly)req(cf.fontFamilies().toStringList()==QStringList{fonts.primary},QString("typed CJK font [%1]").arg(frag.text().left(3)));
      }
    }
  }
  // Mixed script typed into one cell
  page->setTextCursor(nt->cellAt(0,0).lastCursorPosition());typeKeys(page,QString::fromUtf8("型号A-2027"));
  QTextBlock mb;for(auto b:cellBlocks(nt,0,0))mb=b;
  bool sawCjk=false,sawWest=false;for(auto it=mb.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();QString txt=it.fragment().text();if(txt.contains(QString::fromUtf8("型号"))){sawCjk=true;req(cf.fontFamilies().toStringList()==QStringList{fonts.primary},"mixed script CJK");}if(txt.contains("A-2027")){sawWest=true;req(cf.fontFamilies().toStringList()==QStringList{fonts.latin},"mixed script western");}}
  req(sawCjk&&sawWest,"mixed script split");
  QImage shot(page->viewport()->size(),QImage::Format_ARGB32);shot.fill(Qt::white);QPainter p(&shot);page->viewport()->render(&p);p.end();
 }
  // Real keyboard and IME commit with the configured 11 + 6 point zoom.
  for(int i=0;i<6;++i) zoomIn->trigger();
  ed->load("| 科目 | 日期 |\n|---|---|\n|  |  |\n","");
  t=Markdown::tables(page->document()).first();
  page->setTextCursor(t->cellAt(1,0).firstCursorPosition());
  QInputMethodEvent ime;
  ime.setCommitString("实验2");
  QApplication::sendEvent(page,&ime);
  QTest::keyClick(page,Qt::Key_Tab);
  req(t->cellAt(page->textCursor()).column()==1,"tab reaches date cell");
  QTest::keyClicks(page,"2027-1-3");
  auto checkDate=[&]{
    auto *table=Markdown::tables(page->document()).first();
    auto date=table->cellAt(1,1).firstCursorPosition().block();
    req(date.text()=="2027-1-3","date intact");
    req(date.layout()->lineCount()>0,"date rendered");
    for(auto it=date.begin();!it.atEnd();++it)
      req(it.fragment().charFormat().fontFamilies().toStringList()==QStringList{fonts.latin},"all digits use western font");
    const auto glyphs=date.layout()->glyphRuns(0,1);
    req(!glyphs.isEmpty()&&glyphs.first().rawFont().familyName()==QRawFont::fromFont(QFont(fonts.latin)).familyName(),"first 2 rendered glyph font");
    auto subject=table->cellAt(1,0).firstCursorPosition().block();
    req(subject.text()=="实验2","ime commit intact");
    req(subject.begin().fragment().charFormat().fontFamilies().toStringList()==QStringList{fonts.primary},"IME CJK");
    req(table->cellAt(1,0).lastCursorPosition().charFormat().fontFamilies().toStringList()==QStringList{fonts.latin},"IME western");
  };
  page->reflowLayout();app.processEvents();checkDate();
  ed->load("",RichDocument::write(page->document()));app.processEvents();checkDate();
  zoomReset->trigger();app.processEvents();
  // 3) Empty-cell formatting and typing.
 ed->load("| A | B |\n|---|---|\n|  |  |\n","");page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t&&t->rows()==2&&t->columns()==2,"format table");
 page->setTextCursor(t->cellAt(1,0).firstCursorPosition());page->setFocus();app.processEvents();
 {auto*bold=findAction(&d,"加粗");req(bold,"bold action");bold->trigger();app.processEvents();}
 typeKeys(page,"Abc");app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();
 {auto bs=cellBlocks(t,1,0);req(!bs.isEmpty(),"format cell typed block");bool ok=false;for(auto it=bs.first().begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(it.fragment().text().contains("Abc")){ok=cf.fontWeight()>=QFont::Bold&&cf.fontFamilies().toStringList()==QStringList{fonts.latin};}}req(ok,"bold typed first char has script font");}
 // Size combo in another empty cell
 QComboBox*size=nullptr;for(auto*c:d.findChildren<QComboBox*>())if(c->isEditable()&&c->findText("11")>=0&&c->findText("24")>=0){size=c;break;}
 req(size,"size combo");
 page->setTextCursor(t->cellAt(1,1).firstCursorPosition());page->setFocus();app.processEvents();
 size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 typeKeys(page,"2027");app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();
 {bool ok=false;for(auto b:cellBlocks(t,1,1))for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(it.fragment().text().contains("2027")){ok=cf.fontFamilies().toStringList()==QStringList{fonts.latin}&&qAbs(cf.fontPointSize()-24.0)<0.2;}}req(ok,"size formatted typed cell font");}
 // 4) Table actions with formulas + undo/redo.
 ed->load(richTable,"");page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();
 Markdown::layoutTable(t,{150,100,180,220},8);page->reflowLayout();app.processEvents();
 auto origWidths=Markdown::widths(t);int origW=tableWidth(t);int f0=countFormulas(page->document());
 page->setTextCursor(t->cellAt(1,2).firstCursorPosition());app.processEvents();
 {auto*ins=findAction(&d,"右侧插列");auto*del=findAction(&d,"删列");req(ins&&del,"col actions");
  ins->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  t=Markdown::tables(page->document()).first();req(t->columns()==5,"interaction col inserted");req(countFormulas(page->document())==f0,"formula preserved after col insert");checkInvariants("col-insert-table");
  page->setTextCursor(t->cellAt(1,3).firstCursorPosition());app.processEvents();del->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  t=Markdown::tables(page->document()).first();req(t->columns()==4,"interaction col deleted");
  auto w=Markdown::widths(t);req(qAbs(tableWidth(t)-origW)<=2,"interaction width restored");for(int i=0;i<origWidths.size();++i)req(qAbs(w.value(i)-origWidths.value(i))<=2,"interaction col width restored");checkInvariants("col-delete-table");
 }
 // Row insert/delete preserves width/formulas/fonts
 {auto*ins=findAction(&d,"下方插行");auto*del=findAction(&d,"删行");req(ins&&del,"row actions");
  page->setTextCursor(t->cellAt(2,1).firstCursorPosition());app.processEvents();ins->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  t=Markdown::tables(page->document()).first();req(t->rows()==6,"row inserted");req(countFormulas(page->document())==f0,"formula preserved after row insert");req(qAbs(tableWidth(t)-origW)<=2,"width preserved after row insert");
  page->setTextCursor(t->cellAt(3,1).firstCursorPosition());app.processEvents();del->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  t=Markdown::tables(page->document()).first();req(t->rows()==5,"row deleted");req(countFormulas(page->document())==f0,"formula preserved after row delete");checkInvariants("row-ops-table");
 }
 // Undo/redo around a column insert
 {auto*ins=findAction(&d,"右侧插列");page->setTextCursor(Markdown::tables(page->document()).first()->cellAt(0,0).firstCursorPosition());app.processEvents();ins->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  req(Markdown::tables(page->document()).first()->columns()==5,"undo pre insert col");
  auto*u=findAction(&d,"撤销"),*r=findAction(&d,"重做");req(u&&r,"undo redo actions");u->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  req(Markdown::tables(page->document()).first()->columns()==4,"undo restored columns");checkInvariants("undo-table");
  r->trigger();app.processEvents();page->reflowLayout();app.processEvents();req(Markdown::tables(page->document()).first()->columns()==5,"redo restored col");checkInvariants("redo-table");
 }
 // 5) Paste markdown/rich/plain into table cells.
 ed->load("| A | B |\n|---|---|\n| x | y |\n","");page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();
 page->setTextCursor(t->cellAt(1,0).firstCursorPosition());page->setFocus();app.processEvents();
 QApplication::clipboard()->setText(QString::fromUtf8("**粗体** 与 $x^2$ 和 `code`"));page->pasteMarkdown();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();req(t->rows()==2&&t->columns()==2,"paste md kept table shape");req(countFormulas(page->document())==1,"paste md formula in cell");checkInvariants("paste-md-table");
 {QMimeData*m=new QMimeData;m->setText("2027-1-3");m->setHtml("<b>2027-1-3</b>");QApplication::clipboard()->setMimeData(m);}
 page->setTextCursor(t->cellAt(1,1).firstCursorPosition());page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
 t=Markdown::tables(page->document()).first();bool richCellFont=false;for(auto b:cellBlocks(t,1,1))for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(it.fragment().text().contains("2027"))richCellFont=cf.fontFamilies().toStringList().contains(fonts.latin);}
 req(richCellFont,"paste rich cell script font");checkInvariants("paste-rich-table");
 page->setTextCursor(Markdown::tables(page->document()).first()->cellAt(1,0).firstCursorPosition());QApplication::clipboard()->setText("2027-1-3");page->pastePlain();app.processEvents();page->reflowLayout();app.processEvents();
 checkInvariants("paste-plain-table");
 // 6) Fit large tables + insert/delete restore base widths
 ed->load("| H1 | H2 |\n|---|---|\n| a | b |\n","");page->reflowLayout();app.processEvents();
  t=Markdown::tables(page->document()).first();
  const QList<int> logical{900,500};
  Markdown::layoutTable(t,logical,8);
  fitTables->setChecked(true);
  page->reflowLayout();app.processEvents();t=Markdown::tables(page->document()).first();
  double maxW=page->viewport()->width();
  req(tableWidth(t)<=maxW+2.5,"fit large table fits viewport");
  const auto fitted=Markdown::widths(t);
  const auto initialSize=d.size();
  for(int width:{910,1460,initialSize.width()}){
    d.resize(width,initialSize.height());app.processEvents();page->reflowLayout();
    req(Markdown::baseWidths(t)==logical,"resize preserves logical width");
    // frameBoundingRect starts at the first cell's text and includes both
    // outer margins in its width. Measure the last cell's edge instead.
    auto last=t->cellAt(0,t->columns()-1).firstCursorPosition().block();
    const auto edge=page->document()->documentLayout()->blockBoundingRect(last).right()+t->format().cellPadding()+1;
    req(edge<=page->viewport()->width()+1,"actual table fits");
  }
  if(page->viewport()->width()!=maxW){
    d.resize(d.width()+int(maxW)-page->viewport()->width(),initialSize.height());
    app.processEvents();page->reflowLayout();
  }
  req(page->viewport()->width()==maxW&&Markdown::widths(t)==fitted,
      QString("no rounding drift at same viewport: %1 -> %2").arg(maxW).arg(page->viewport()->width()));
  ed->load(Markdown::write(page->document()),"");app.processEvents();
  req(Markdown::baseWidths(Markdown::tables(page->document()).first())==logical,"markdown retains logical widths");
  ed->load("",RichDocument::write(page->document()));app.processEvents();
  fitTables->trigger();app.processEvents();page->reflowLayout();app.processEvents();t=Markdown::tables(page->document()).first();
  req(Markdown::widths(t)==logical&&t->format().cellPadding()==8,"rich roundtrip restores base widths and padding");
 fitTables->trigger();app.processEvents();page->reflowLayout();app.processEvents();t=Markdown::tables(page->document()).first();
 {auto*ins=findAction(&d,"右侧插列");page->setTextCursor(t->cellAt(0,0).firstCursorPosition());app.processEvents();ins->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  t=Markdown::tables(page->document()).first();req(t->columns()==3,"fit col inserted");
  page->setTextCursor(t->cellAt(0,1).firstCursorPosition());app.processEvents();findAction(&d,"删列")->trigger();app.processEvents();page->reflowLayout();app.processEvents();
  t=Markdown::tables(page->document()).first();req(t->columns()==2,"fit col deleted");req(tableWidth(t)<=maxW+2.5,"fit col delete still fits");
  fitTables->trigger();app.processEvents();page->reflowLayout();app.processEvents();t=Markdown::tables(page->document()).first();
   req(Markdown::widths(t)==logical,"fit insert/delete restores base widths");}
  fitTables->setChecked(true);
  ed->load("| H1 | H2 |\n|---|---|\n| a | b |\n","");
  t=Markdown::tables(page->document()).first();
  page->setTextCursor(t->cellAt(1,0).firstCursorPosition());
  findAction(&d,"右侧插列")->trigger();
  page->setTextCursor(t->cellAt(1,1).firstCursorPosition());
  findAction(&d,"删列")->trigger();app.processEvents();
  req(Markdown::baseWidths(t)==QList<int>{0,0},"automatic columns stay automatic");
  QImage photo(1800,900,QImage::Format_RGB32);photo.fill(Qt::blue);
  QApplication::clipboard()->setImage(photo);
  page->setTextCursor(t->cellAt(1,0).lastCursorPosition());
  QTest::keyClick(page,Qt::Key_V,Qt::ControlModifier);app.processEvents();
  auto image=t->cellAt(1,0).lastCursorPosition();
  auto img=image.charFormat().toImageFormat();
  req(img.isValid()&&img.width()>0&&img.width()<Markdown::widths(t).first()&&qAbs(img.width()-2*img.height())<=1,"image fits cell and preserves aspect");
  image.movePosition(QTextCursor::PreviousCharacter,QTextCursor::KeepAnchor);
  page->setTextCursor(image);QTest::keyClick(page,Qt::Key_C,Qt::ControlModifier);
  req(QApplication::clipboard()->image().size()==photo.size(),"cell copy original pixels");
  auto selection=t->cellAt(1,0).firstCursorPosition();
  selection.setPosition(t->cellAt(1,1).lastCursorPosition().position(),QTextCursor::KeepAnchor);
  page->setTextCursor(selection);
  req(!findAction(&d,"合并选中单元格") && !findAction(&d,"拆分合并的单元格"),"no merge or split actions");
  req(t->cellAt(1,0)!=t->cellAt(1,1) && page->toPlainText().count(QChar::ObjectReplacementCharacter)==1,
      "independent cells preserve image");
  ed->load(Markdown::write(page->document()),"");app.processEvents();
  req(Markdown::tables(page->document()).first()->columns()==2&&page->toPlainText().count(QChar::ObjectReplacementCharacter)==1,"image in markdown table");
 // 7) Delete table action keeps surrounding elements alive.
 ed->load(richTable,"");page->reflowLayout();app.processEvents();t=Markdown::tables(page->document()).first();
 page->setTextCursor(t->cellAt(1,0).firstCursorPosition());app.processEvents();
 findAction(&d,"删除表格")->trigger();app.processEvents();page->reflowLayout();app.processEvents();
 req(Markdown::tables(page->document()).isEmpty(),"delete table removes table");
  req(page->toPlainText().contains("表格上方正文")&&page->toPlainText().contains("表格下方正文"),"surrounding text");
  req(countFormulas(page->document())==2,"surrounding formulas");
  req(Markdown::code(page->document()->find("print").block()),"surrounding code");
 checkInvariants("delete-table");
 // 8) Rectangular selections remove complete rows/columns only.
 ed->load("before\n\n| A | B | C |\n|---|---|---|\n| x | y | z |\n| p | q | r |\n\nafter","");
 t=Markdown::tables(page->document()).first();
 Markdown::layoutTable(t,{110,140,170},6);
 auto selectCells=[&](int r,int c,int endRow,int endCol){
   auto cursor=t->cellAt(r,c).firstCursorPosition();
   cursor.setPosition(t->cellAt(endRow,endCol).lastCursorPosition().position(),QTextCursor::KeepAnchor);
   page->setTextCursor(cursor);
 };
 selectCells(1,2,1,0);
 QTest::keyClick(page,Qt::Key_Delete);
 req(t->rows()==2&&t->columns()==3&&t->cellAt(1,0).firstCursorPosition().block().text()=="p",
     "delete reverse row selection");
 QTest::keyClick(page,Qt::Key_Z,Qt::ControlModifier);
 t=Markdown::tables(page->document()).first();
 req(t->rows()==3&&!page->textCursor().hasSelection()&&page->toPlainText().contains("y"),
     "undo restores row without selecting text");
 selectCells(0,1,2,1);
 QTest::keyClick(page,Qt::Key_Backspace);
 req(t->columns()==2&&t->rows()==3&&t->cellAt(1,1).firstCursorPosition().block().text()=="z"&&
     Markdown::baseWidths(t)==QList<int>{110,170},"backspace column preserves other widths");
 QTest::keyClick(page,Qt::Key_Z,Qt::ControlModifier);
 t=Markdown::tables(page->document()).first();
 selectCells(1,0,1,1);
 QTest::keyClick(page,Qt::Key_Delete);
 req(t->columns()==3&&t->rows()==3&&t->cellAt(1,0).firstCursorPosition().block().text().isEmpty()&&
     t->cellAt(1,1).firstCursorPosition().block().text().isEmpty()&&
     t->cellAt(1,2).firstCursorPosition().block().text()=="z","partial selection clears only selected cells");
 page->setTextCursor(t->cellAt(1,2).firstCursorPosition());
 QTest::keyClick(page,Qt::Key_A,Qt::ControlModifier);
 req(page->textCursor().hasComplexSelection(),"select all inside table");
 QTest::keyClick(page,Qt::Key_Delete);
 req(Markdown::tables(page->document()).isEmpty()&&page->toPlainText().contains("before")&&
     page->toPlainText().contains("after"),"delete selected table only");
 QTest::keyClick(page,Qt::Key_Z,Qt::ControlModifier);
 req(Markdown::tables(page->document()).size()==1&&!page->textCursor().hasSelection(),
     "undo restores table without selecting text");
 findAction(&d,"全选")->trigger();
 req(page->textCursor().hasComplexSelection(), "select all inside restored table");
 findAction(&d,"全选")->trigger();
 req(page->textCursor().selectionStart()==0&&page->textCursor().selectionEnd()==page->document()->characterCount()-1,
     "second select all includes surrounding document");
 ed->load("before\n\nafter","");
 auto cursor=page->document()->find("after");
 cursor.clearSelection();
 cursor.movePosition(QTextCursor::StartOfBlock);
 t=cursor.insertTable(1,1);
 t->firstCursorPosition().insertText("cell");
 selectCells(0,0,0,0);
 QTest::keyClick(page,Qt::Key_Backspace);
 req(Markdown::tables(page->document()).size()==1&&!page->toPlainText().contains("cell"),
     "deleting text in a single cell keeps the table");
 QTest::keyClick(page,Qt::Key_A,Qt::ControlModifier);
 QTest::keyClick(page,Qt::Key_Backspace);
 req(Markdown::tables(page->document()).isEmpty()&&page->toPlainText().contains("before")&&
     page->toPlainText().contains("after"),"select all removes even an empty one-cell table");
 std::cerr<<"ok\n";return 0;
}
} // namespace table_interaction_probe
