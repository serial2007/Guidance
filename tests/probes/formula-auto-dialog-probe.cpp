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
