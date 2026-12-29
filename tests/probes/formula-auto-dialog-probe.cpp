#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace formula_auto_dialog_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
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
 const QString header = "#include <$x$$";
 const QString fence = "```";
 const auto sample = header+"\n"+fence+"x$dsds$\n\n\n\n"+fence;
 ed->load(sample,{});
 app.processEvents();
 const auto damaged = page->document()->begin();
 req(Markdown::sourceLine(damaged) && damaged.text()==header && !Markdown::code(damaged),
     "trailing unmatched marker must keep the entire source line");
 req(Markdown::code(damaged.next()) && damaged.next().blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)=="x$dsds$" &&
     page->document()->blockCount()==4 && !page->toPlainText().contains("dsds"),
     "the next fence keeps its language and blank payload");

 // The same damaged line can precede a valid fence, a formula or
 // a heading. No syntax on the broken row can capture another row.
 const QStringList defects{"$", "``", "before `unterminated", "**unclosed", "~~unclosed",
     "[link](url", "![alt](path", "<span style=\"color:red\">open", "<table>",
     "#include <$x$$", "```#include <iostream>", "~~~~cpp", "$$", "\\[", "| A | B"};
 for (const auto &defect : defects) {
   const QString text = defect+"\n**正常** $z$\n\n## 末尾";
   ed->load(text,{});
   app.processEvents();
   const auto bad = page->document()->begin();
   if (!Markdown::sourceLine(bad) || bad.text()!=defect || !bad.next().isValid() ||
       Markdown::sourceLine(bad.next()) || Markdown::code(bad.next()) || findFormula(nullptr)!="z" ||
       page->document()->lastBlock().blockFormat().headingLevel()!=2 || ed->currentMarkdown()!=text) {
     qWarning() << "invalid line" << defect << page->toPlainText() << findFormula(nullptr);
     req(false,"unmatched markup crossed a physical source line");
   }
 }
 const QString sequence = "$\n``\n**断开\n\\$5 `$literal` $v$\n\n"+fence+"cpp\n$\n"+fence;
 ed->load(sequence,{});
 app.processEvents();
 auto e = page->document()->begin();
 req(Markdown::sameVerbatim(e,e.next()) && Markdown::sameVerbatim(e.next(),e.next().next()) &&
     !Markdown::sourceLine(e.next().next().next()) && findFormula(nullptr)=="v" &&
     Markdown::code(page->document()->lastBlock()), "literal rows join without absorbing escaped markup or code");
 if (qEnvironmentVariableIsSet("GUIDANCE_LINE_SHOT"))
   page->viewport()->grab().save(qEnvironmentVariable("GUIDANCE_LINE_SHOT"));
 for (bool opening : {false,true}) {
   const auto half = QStringLiteral("``");
   const auto initial = QString("ggg\n")+(opening?half:fence)+"\ndsds\n"+(opening?fence:half)+"\n尾";
   const auto paired = QString("ggg\n")+fence+"\ndsds\n"+fence+"\n尾";
   ed->load(initial,{});
   auto target=page->document()->findBlockByNumber(opening?1:3);
   req(Markdown::sourceLine(target), "unpaired delimiter editable as source");
   page->setTextCursor(QTextCursor(target));
   page->moveCursor(QTextCursor::EndOfBlock);
   QTest::keyClicks(page,"`");
   app.processEvents();
   req(Markdown::sourceLine(target),"typing a fence must not reparse on every key");
   page->moveCursor(QTextCursor::End);
   app.processEvents();
   auto check=page->document()->find("dsds").block();
   req(Markdown::code(check) && check.previous().text()=="ggg" && check.next().text()=="尾" &&
       ed->currentMarkdown()==paired, "matching the other end must restore the whole fenced range");
   req(ed->stepHistory(false) && ed->currentMarkdown()==initial &&
       Markdown::sourceLine(page->document()->begin().next()),"undo closing a source fence");
   req(ed->stepHistory(true) && ed->currentMarkdown()==paired &&
       Markdown::code(page->document()->find("dsds").block()),"redo closing a source fence");
 }
 // Moving inside an error row never launches a source parse. Check the
 // edit path in a long document without requiring a particular CPU speed.
 {
   const auto padding=QStringLiteral("normal **text**\n\n").repeated(400);
   ed->load(padding+"$broken\n\n"+padding,{});
   app.processEvents();
   auto point=page->document()->find("broken");
   point.clearSelection();
   page->setTextCursor(point);
   app.processEvents();
   LayoutTrace::Sample work;
   QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current,&work);
   QTest::keyClicks(page,"abcd");
   QTest::keyClick(page,Qt::Key_Left);
   QTest::keyClick(page,Qt::Key_Right);
   app.processEvents();
   req(!work.parse && !work.partitions && !work.clones && !work.fullTexts &&
       page->textCursor().block().text()=="$brokenabcd","source-only input performed document-wide work");
 }
 // Removing an inline delimiter in source mode must not let the next
 // object steal it. Only that physical line loses its rich commands.
 const QString previous = "**上行**\n", following = "\n下行 $y$";
 const QString broken = "大多数都是$sxxx的是当时的 **重点**";
 const QString fixed = QString(broken).replace("sxxx","sxxx$");
 ed->load(previous + fixed + following, {});
 ed->showSource(true);
 auto *source = ed->findChild<QMarkdownTextEdit *>();
 auto hole = source->document()->find("sxxx");
 hole.clearSelection();
 ed->setEditingCursor(hole);
 QTest::keyClick(source, Qt::Key_Delete);
 ed->showSource(false);
 app.processEvents();
 auto *bold = findAction(&d,"加粗");
 auto row = page->document()->find("sxxx");
 req(!row.isNull() && row.block().text()==broken, "damaged row must display its exact source");
 row.clearSelection();
 page->setTextCursor(row);
 req(!inl->isEnabled() && !disp->isEnabled() && bold && !bold->isEnabled(),"damaged row must allow text only");
 inl->trigger();
 QTest::keyClick(page, Qt::Key_B, Qt::ControlModifier);
 req(!ed->editingFormula() && !page->currentCharFormat().font().bold(),"commands cannot alter damaged row");
 auto *mime = new QMimeData;
 mime->setText("**text**");
 mime->setHtml("<strong>text</strong>");
 mime->setImageData(QImage(4,4,QImage::Format_RGB32));
 app.clipboard()->setMimeData(mime);
 page->pasteRich();
 req(page->textCursor().block().text()==QString(broken).replace("sxxx","sxxx**text**") &&
     !page->textCursor().block().text().contains(QChar::ObjectReplacementCharacter),
     "rich clipboard cannot create an object on a damaged row");
 page->undoWithCursor();
 row=page->document()->find("sxxx");
 row.clearSelection();
 page->setTextCursor(row);
 QTest::keyClicks(page, "$");
 app.processEvents();
 req(page->textCursor().block().text()==fixed && !inl->isEnabled(), "no conversion while typing in repaired row");
 page->moveCursor(QTextCursor::End);
 app.processEvents();
 req(inl->isEnabled() && !page->document()->find("重点").isNull() &&
     page->document()->find("重点").charFormat().fontWeight()>=QFont::Bold &&
     page->document()->find("sxxx").isNull(), "leaving the repaired line restores rich content");
 req(ed->currentMarkdown()==previous+fixed+following, "repair preserves the source outside the edit");
 req(ed->stepHistory(false) && ed->currentMarkdown()==previous+broken+following &&
     Markdown::sourceLine(page->document()->find("sxxx").block()), "single undo restores the literal line");
 req(ed->stepHistory(true) && ed->currentMarkdown()==previous+fixed+following &&
     !Markdown::sourceLine(page->document()->find("重点").block()), "single redo restores the repaired line");
 ed->load(previous+broken+following, {});
 page->setTextCursor(page->document()->find("sxxx"));
 page->moveCursor(QTextCursor::EndOfBlock);
 QTest::keyClicks(page,"$x$");
 app.processEvents();
 req(!ed->editingFormula() && page->textCursor().block().text()==broken+"$x$", "delimiters are literal inside damaged rows");
 const auto savedBroken = ed->currentMarkdown();
 req(savedBroken == previous+broken+"$x$"+following,"text only edit preserves delimiters");
 ed->load(savedBroken,{});
 req(page->document()->find("sxxx").block().text()==broken+"$x$" &&
     page->document()->find("上行").charFormat().fontWeight()>=QFont::Bold && findFormula(nullptr)=="y",
     "reopen retains literal and neighboring formatted rows");
 for (const auto &pending : QStringList{"$", "``"}) {
   ed->load("head\n\ntail",{});
   page->setTextCursor(page->document()->find("head"));
   page->moveCursor(QTextCursor::EndOfBlock);
   QTest::keyClicks(page,pending);
   req(!Markdown::sourceLine(page->textCursor().block()),"pending delimiter interrupts input");
   page->moveCursor(QTextCursor::End);
   app.processEvents();
   req(Markdown::sourceLine(page->document()->begin()) &&
       ed->currentMarkdown()=="head"+pending+"\n\ntail","abandoned delimiter becomes literal on leaving");
 }

 // Verify the actual object and its two carets, including the first frame
 // after accepting a draft. The logical block need not own screen margins.
 auto flush = [&] { for (int i = 0; i < 3; ++i) app.processEvents(); };
 const QString heading = "741.3 输入输出与进程调度";
 const QString tex = "dsdsdsdsmdmdmddmdmd";
 auto object = [&] {
   const auto found = page->document()->find(QString(QChar::ObjectReplacementCharacter));
   req(!found.isNull() && found.charFormat().boolProperty(FormulaMeta::Display) &&
       found.charFormat().stringProperty(FormulaMeta::Source) == tex, "standalone formula");
   return found;
 };
 auto aligned = [&](Qt::Alignment alignment, const char *stage) {
   const auto found = object();
   const auto frame = page->formulaFrame(found.selectionStart(), found.charFormat().toImageFormat());
   const auto area = page->textColumn();
   QTextCursor left(found.block()), right(found.block());
   right.movePosition(QTextCursor::EndOfBlock);
   const auto a = page->cursorRect(left), b = page->cursorRect(right);
   const qreal x = area.left() + (area.width() - frame.width()) *
       (alignment == Qt::AlignLeft ? 0. : alignment == Qt::AlignRight ? 1. : .5);
   if (frame.isEmpty() || !frame.intersects(QRectF(page->viewport()->rect())) ||
       qAbs(frame.left() - x) > 2 || qAbs(a.left() - frame.left()) > 1 ||
       qAbs(b.left() - frame.right()) > 2 || a.top() != b.top()) {
     qWarning() << stage << "column" << area << "formula" << frame << "expected" << x << "carets" << a << b;
     qFatal("standalone formula outside its column or inconsistent carets");
   }
 };
 auto *percent = d.findChild<QLineEdit *>("zoomPercent");
 req(percent, "zoom control");
 for (const bool longBody : {false, true}) {
   QTest::mouseDClick(percent, Qt::LeftButton);
   QTest::keyClicks(percent, longBody ? "161" : "100");
   QTest::keyClick(percent, Qt::Key_Return);
   flush();
   const auto source = QStringLiteral("颇长的普通正文，包含 CPU 和 DMA 等内容。\n\n").repeated(longBody ? 180 : 0) +
       "previous\n\n## " + heading + "\n\nfollowing";
   for (const QString &label : QStringList{"", "两端对齐", "左对齐", "右对齐", "居中"}) {
     const bool typed = label.isEmpty();
     const bool afterHeading = label == "居中";
     const auto expected = label == "左对齐" ? Qt::AlignLeft :
                           label == "右对齐" ? Qt::AlignRight : Qt::AlignHCenter;
     auto load = [&](const QString &md) {
       ed->loadFile(md, {});
       ed->setPureMarkdownMode(typed);
       page->setSideLayout(0, 45);
       page->setFocus();
       flush();
     };
     load(source);
     auto cursor = page->document()->find(heading);
     req(!cursor.isNull(), "heading before formula insertion");
     cursor = QTextCursor(afterHeading ? cursor.block() : cursor.block().previous());
     cursor.movePosition(QTextCursor::EndOfBlock);
     ed->setEditingCursor(cursor);
     page->alignToViewportCenter(cursor);
     flush();
     QTest::keyClick(page, Qt::Key_Return);
     flush();
     req(page->textCursor().block().text().isEmpty() &&
         qAbs(page->cursorRect().left() - page->textColumn().left()) <= 1, "new paragraph margin");
     if (typed) {
       QTest::keyClicks(page, "$$");
     } else {
       auto *align = findAction(d.findChild<QToolBar *>("formatToolbar"), label);
       req(align && align->isEnabled(), "explicit alignment");
       align->trigger();
       disp->trigger();
     }
     flush();
     req(edit->isVisible(), "display input before or after heading");
     QTest::keyClicks(edit, tex);
     if (typed) QTest::keyClicks(edit, "$$");
     else QTest::keyClick(edit, Qt::Key_Return, Qt::ControlModifier);
     aligned(expected, "immediate");
     flush();
     page->viewport()->grab();
     aligned(expected, "painted");
     const auto version = ed->fileVersion();
     req(!ed->hasPendingEdits(), "display formula still pending after save");
     const auto saved = version.text();
     req(!typed || !saved.contains("text-align:"), "default display alignment leaked to Markdown");
     load(saved);
     const auto reopened = object();
     page->alignToViewportCenter(reopened);
     flush();
     aligned(expected, "reopened");
     const auto title = page->document()->find(heading).block();
     req(title.blockFormat().headingLevel() == 2 &&
         (afterHeading ? title.next() : title.previous()) == reopened.block(), "heading displaced by formula");
   }
 }
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_auto_dialog_probe
