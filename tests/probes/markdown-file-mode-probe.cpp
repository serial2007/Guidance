#include "tests/formulaactivation.h"
#include <QtTest/QTest>
#include <QThread>
#include <iostream>

namespace markdown_file_mode_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void wait(int ms){for(int i=0;i<ms/25;i++){QThread::msleep(25);QApplication::processEvents();}}

static void checkFenceWindows(Editor *editor, MarkdownSourceEdit *src) {
  // The complete reference keeps both ends and one interior repetition.
  // Jump into the middle first so no previously painted opener is available.
  QString large, referenceText;
  struct Target { int row, reference; };
  QList<Target> targets;
  QList<int> unseen;
  int longRow = 0, shortRow = 0;
  auto fixed = [&](const QString &s) {
    large += s;
    referenceText += s;
    longRow += s.count('\n');
    shortRow += s.count('\n');
  };
  auto run = [&](const QString &opener, const QString &line, const QString &end) {
    const Target start{longRow, shortRow};
    fixed(opener);
    constexpr int copies = 2048;
    targets.append({longRow + copies/2, shortRow+1});
    targets.append(start);
    unseen.append(longRow + copies/4);
    large += line.repeated(copies);
    referenceText += line.repeated(3);
    longRow += copies;
    shortRow += 3;
    if (!end.isEmpty()) {
      targets.append({longRow, shortRow});
      fixed(end);
      targets.append({longRow-2, shortRow-2});
    }
  };
  run("````cpp\n/* begin\n", "int one;\n", "*/\n````\n# After ticks\n\n");
  run("~~~~~cpp\n", "int two;\n", "~~~~~~\n# After tildes\n\n");
  // Native-only language, including an open comment across the jump.
  // Reopening the same marker without a language must reset its state.
  run("~~~forth\n/*\n", "dup 1 +\n", "*/\n~~~\n# Native end\n\n");
  run("~~~\n", "dup 1 +\n", "~~~\n# Plain end\n\n");
  run("````cpp\n", "int open;\n", {});
  targets.append({longRow-1, shortRow-1});

  QPlainTextEdit reference;
  reference.setFont(src->font());
  reference.setPlainText(referenceText);
  MarkdownHighlighter syntax(reference.document());
  syntax.setSourceContrast(true);
  syntax.refreshTextFormats(src->font().pointSizeF());
  syntax.rehighlight();

  LayoutTrace::Sample work;
  QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
  editor->loadFile(large, {});
  auto *doc = src->document();
  req(editor->inSource() && src->syntaxWindow() && doc->blockCount() == longRow+1,
      "long named or native-only fences disabled syntax windows");
  for (const auto &target : std::as_const(targets)) {
    src->viewpoint().scrollTo(qMax(0, target.row-3));
    QApplication::processEvents();
    src->viewport()->repaint();
    const auto visible = src->viewpoint().visibleBlocks();
    const auto actual = doc->findBlockByNumber(target.row);
    const auto expected = reference.document()->findBlockByNumber(target.reference);
    // Prism uses a fresh generation number for each independent scan.
    const bool sameState = actual.userState() == expected.userState() ||
                           (actual.userState() >= 600 && expected.userState() >= 600);
    if (!visible.contains(target.row) || !sameState || actual.text() != expected.text() ||
        actual.layout()->formats() != expected.layout()->formats())
      qFatal("source fence row %d differs from full row %d (states %d/%d)",
             target.row, target.reference, actual.userState(), expected.userState());
    req(work.highlightRows < 512 && src->syntaxWindow(), "source jump replayed a fence");
    work.highlightRows = 0;
    for (int n : std::as_const(unseen)) {
      const auto block = doc->findBlockByNumber(n);
      req(block.userState() == MarkdownHighlighter::NoState && !block.userData() &&
          block.layout()->formats().isEmpty(), "a jump highlighted an unseen code row");
    }
  }
  req(editor->currentMarkdown() == large && !editor->hasPendingEdits(),
      "syntax projection changed source or dirtied the file");
}

static void checkFileViewChoice(bool global) {
  QTemporaryDir root;
  const auto a = root.filePath("ModeA.md"), b = root.filePath("ModeB.md"), c = root.filePath("ModeC.md");
  const auto index = root.filePath("notebook.json");
  const QByteArray initial = "# Original\r\n\r\n__keep__  spaces\r\n";
  const QByteArray changed = "# Reloaded\r\n\r\n__keep__  spaces\r\n";
  const QByteArray styled = "<span style=\"color:#326499\">Styled</span>\r\n";
  req(MdStore::writeBytes(a, initial) && MdStore::writeBytes(b, initial) &&
      MdStore::writeBytes(c, styled), "write independent mode fixtures");
  preferences().setValue("pureMarkdown", global);
  {
    NotebookWindow book(root.path());
    req(book.start(), "start mode notebook");
    Tree *tree = nullptr;
    Branch *branch = nullptr;
    for (auto *item : book.findChildren<QTreeWidget *>()) {
      if (auto *t = dynamic_cast<Tree *>(item)) tree = t;
      if (auto *t = dynamic_cast<Branch *>(item)) branch = t;
    }
    req(tree && branch, "notebook views");
    auto *owner = new Entry(tree->invisibleRootItem(), "Book");
    auto *leaf = new Entry(nullptr, "ModeEntry");
    branch->appendEntry(owner, leaf);
    tree->setCurrentItem(owner);
    branch->selectItem(leaf);
    book.findChild<QTextEdit *>()->insertPlainText("Notebook text");
    req(book.close(), "save mode notebook");
  }
  RecentFiles(preferences(), index).visitFile(c, index);
  RecentFiles(preferences(), index).visitFile(b, index);
  NotebookWindow file(root.path(), a);
  req(file.start(), "start mode file");
  file.resize(1450, 780);
  file.show();
  QApplication::processEvents();
  auto *page = dynamic_cast<WritingPage *>(file.findChild<QTextEdit *>());
  auto *src = file.findChild<QMarkdownTextEdit *>();
  auto *mode = file.findChild<QToolButton *>("markdownModeButton");
  auto *recent = file.findChild<QToolButton *>("recentFilesButton");
  req(page && src && mode && recent, "file controls");
  auto action = [&](const QString &name) -> QAction * {
    for (auto *item : file.findChildren<QAction *>())
      if (item->text() == name) return item;
    req(false, "missing file action");
    return nullptr;
  };
  auto verify = [&](bool pure, const char *where) {
    QApplication::processEvents();
    req(page->pureMarkdown == pure && action("Markdown")->isChecked() == pure &&
        mode->text() == (pure ? "Markdown" : "默认视图"), where);
    req(preferences().value("pureMarkdown").toBool() == global, "file changed the notebook view preference");
  };
  auto click = [&](Qt::MouseButton button, bool pure) {
    req(mode->isVisible() && mode->isEnabled(), "file view button unavailable");
    QTest::mouseClick(mode, button);
    verify(pure, "status bar and active view disagree");
  };
  auto bytes = [](const QString &path, const QByteArray &expected) {
    QByteArray data;
    req(MdStore::readBytes(path, data) && data == expected, "display choice rewrote file bytes");
  };
  auto visit = [&](const QString &label) {
    recent->click();
    QApplication::processEvents();
    auto target = page->document()->find(label);
    req(!target.isNull(), "missing recent page target");
    target.setPosition(target.selectionStart()+1);
    const auto pt = page->cursorRect(target).center();
    req(!page->anchorAt(pt).isEmpty(), "recent page target has no link");
    QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, pt);
    QApplication::processEvents();
  };
  verify(true, "plain file did not choose Markdown");
  click(Qt::LeftButton, false);
  action("源码")->trigger();
  QApplication::processEvents();
  req(src->isVisible(), "mode test opens source");
  const auto selected = src->document()->find("keep");
  src->setTextCursor(selected);
  click(Qt::RightButton, true);
  click(Qt::LeftButton, false);
  req(src->isVisible() && src->textCursor().selectedText() == "keep", "mode reset the active source");
  action("源码")->trigger();
  action("保存")->trigger();
  bytes(a, initial);
  action("只读模式")->trigger();
  req(page->isReadOnly(), "enter file read-only");
  click(Qt::LeftButton, true);
  click(Qt::RightButton, false);
  req(page->isReadOnly() && MdStore::writeBytes(a, changed), "external edit while read-only");
  action("只读模式")->trigger();
  verify(false, "reloading the same file lost the selected view");
  req(!page->isReadOnly() && page->toPlainText().contains("Reloaded"), "file was not reloaded");
  recent->click();
  QApplication::processEvents();
  click(Qt::LeftButton, true);
  recent->click();
  verify(false, "recent page changed the current file view");
  req(page->toPlainText().contains("Reloaded"), "recent page did not return to file A");
  visit("ModeB.md");
  verify(true, "file B inherited the manual choice for A");
  req(file.windowTitle().contains("ModeB.md"), "open file B from recent");
  visit("ModeC.md");
  verify(false, "styled file did not choose default view");
  click(Qt::RightButton, true);
  action("保存")->trigger();
  bytes(c, styled);
  visit("ModeEntry");
  verify(global, "returning to the notebook lost its preference");
  req(page->toPlainText().contains("Notebook text"), "recent entry did not open");
  bytes(a, changed);
  bytes(b, initial);
  req(file.close(), "close file mode fixture");
}

int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("autoSave",true);preferences().setValue("undoLimit",50);
 const auto priorView = preferences().value("pureMarkdown");
 checkFileViewChoice(true);
 checkFileViewChoice(false);
 if (priorView.isValid()) preferences().setValue("pureMarkdown", priorView);
 else preferences().remove("pureMarkdown");
 {
   const auto path=data.filePath("long.md");
   const auto body=QStringLiteral("# Long\r\n") + QStringLiteral("alpha 中文\r\n").repeated(10000) +
                   QStringLiteral("```cpp\r\n# example\r\n```\r\n# **End**");
   req(MdStore::writeBytes(path,body.toUtf8()),"write long source");
   NotebookWindow file(data.path(),path);
   req(file.start(),"open long source");
   file.show();
   auto *src=dynamic_cast<MarkdownSourceEdit *>(file.findChild<QMarkdownTextEdit*>());
   Editor *editor=nullptr;
   for(auto *w:file.findChildren<QWidget*>())if((editor=dynamic_cast<Editor*>(w)))break;
   req(editor && !editor->inSource() && editor->currentMarkdown()==body,"length preserves body view and source");
   editor->showSource(true);
   req(editor->inSource() && src->document()->blockCount()==10005,"all lines editable on explicit switch");
   auto *tree=file.findChild<QTreeWidget*>("headingOutline");
   req(tree && tree->topLevelItemCount()==2 && tree->topLevelItem(1)->text(0)=="End",
       "outline ready before highlighting reaches the tail, ignoring headings in fences");
   auto *doc=src->document();
   src->setTextCursor(QTextCursor(doc->findBlockByNumber(5000)));
   src->setFocus();
   QApplication::clipboard()->setText("X\nY");
   QTest::keyClick(src,Qt::Key_V,Qt::ControlModifier);
   req(file.windowTitle().contains('*') && doc->blockCount()==10006,"source edit immediately dirty");
   QTest::keyClick(src,Qt::Key_Z,Qt::ControlModifier);
   req(editor->currentMarkdown()==body,"undo before highlighting completes");
   QTest::keyClick(src,Qt::Key_Y,Qt::ControlModifier);
   for(auto *a:file.findChildren<QAction*>())if(a->text()=="保存"){a->trigger();break;}
   auto expected=body;
   expected.insert(body.indexOf("alpha")+4999*QStringLiteral("alpha 中文\r\n").size(),"X\r\nY");
   QFile saved(path);
   req(saved.open(QIODevice::ReadOnly) && saved.readAll()==expected.toUtf8(),"preserve all lines and CRLF");
   auto *raw=dynamic_cast<MarkdownSourceEdit *>(src);
   app.processEvents();
   const auto unseen=doc->findBlockByNumber(7500);
   req(raw && raw->syntaxWindow() && unseen.layout()->formats().isEmpty() &&
       doc->lastBlock().layout()->formats().isEmpty(),"saving did not paint through the tail");
   src->viewpoint().scrollTo(src->verticalScrollBar()->maximum()-5);
   app.processEvents();
   src->viewport()->repaint();
   req(raw->viewpoint().visibleBlocks().contains(doc->lastBlock().blockNumber()) &&
       MarkdownHighlighter::isHeading(doc->lastBlock().userState()) &&
       !doc->lastBlock().layout()->formats().isEmpty() && unseen.layout()->formats().isEmpty(),
       "first visible tail frame restores the edited heading without visiting the gap");
   req(!file.windowTitle().contains('*') && editor->currentMarkdown()==expected,"highlight is not an edit");
   auto range=QTextCursor(doc->findBlockByNumber(5000));
   range.setPosition(doc->findBlockByNumber(5003).position(),QTextCursor::KeepAnchor);
   src->setTextCursor(range);
   src->insertPlainText("\n\n甲🌱\u00a0乙\n\n");
   const auto replaced=editor->currentMarkdown();
   req(replaced.contains("\r\n\r\n甲🌱\u00a0乙\r\n\r\n"),"empty lines, surrogate pair and nonbreaking space");
   QTest::keyClick(src,Qt::Key_Z,Qt::ControlModifier);
   req(editor->currentMarkdown()==expected,"undo multiline source replacement");
   QTest::keyClick(src,Qt::Key_Y,Qt::ControlModifier);
   req(editor->currentMarkdown()==replaced,"redo multiline source replacement");
   QTest::keyClick(src,Qt::Key_Z,Qt::ControlModifier);
   req(editor->currentMarkdown()==expected,"restore original source before switching");
   for(auto *a:file.findChildren<QAction*>())if(a->text()=="保存"){a->trigger();break;}
   editor->showSource(false);
   auto *page=dynamic_cast<WritingPage*>(file.findChild<QTextEdit*>());
   req(!editor->inSource() && page->document()->find("Yalpha").block().isValid(),"render current long source");
   editor->loadFile(body,{});
   editor->loadFile("# small",{});
   wait(50);
   req(!editor->inSource() && page->toPlainText()=="small","replace pending large file with normal preview");
   editor->showSource(true);
   checkFenceWindows(editor, raw);
   req(file.close(),"close long source");
 }
 for (const auto &name : QStringList{"笔记.txt","debug.LOG","README","config.ini","main.cpp"}) {
   const auto path = data.filePath(name);
   const bool utf16 = name.endsWith(".txt");
   const auto encoding = utf16 ? QStringConverter::Utf16LE : QStringConverter::Utf8;
   QStringEncoder out(encoding, utf16 ? QStringConverter::Flag::WriteBom : QStringConverter::Flag::Stateless);
   const QByteArray bytes = out.encode(QStringLiteral("# 标题\r\n\r\n**重要**"));
   req(MdStore::writeBytes(path,bytes),"write text");
   auto open = documentArgument({"Guidance",path});
   req(open==path,"command line accepts text by content");
   NotebookWindow text(data.path(),open);
   req(text.start(),"open plain text");
   auto *page = dynamic_cast<WritingPage *>(text.findChild<QTextEdit *>());
   req(page && page->pureMarkdown && page->document()->begin().blockFormat().headingLevel()==1 &&
       page->document()->find("重要").charFormat().fontWeight()>=QFont::Bold,"render text as Markdown");
   page->moveCursor(QTextCursor::End);
   page->insertPlainText("X");
   for(auto *a:text.findChildren<QAction *>())
     if(a->text()=="保存"){a->trigger();break;}
   QFile saved(path);
   req(saved.open(QIODevice::ReadOnly),"same file");
   const auto updated=saved.readAll();
   QStringDecoder decode(encoding);
   const QString value=decode.decode(updated);
   req(value.contains("X") && value.contains("**") && value.contains("\r\n") &&
       updated.startsWith(bytes.left(2)) && !QFile::exists(path+".md"),"retain suffix, encoding and CRLF");
   req(text.close(),"close text");
 }
 const auto binary=data.filePath("binary.txt");
 req(MdStore::writeBytes(binary,QByteArray("a\0b",3)),"write binary");
 NotebookWindow binaryWindow(data.path(),binary);
 QTimer::singleShot(0, [] {
   auto *box=qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
   req(box && box->windowTitle()=="读取失败","reject binary");
   box->accept();
 });
 req(!binaryWindow.start(),"binary is not text");
 QString dir=data.path()+"/store";QString mdpath=data.path()+"/note.md";{QFile f(mdpath);req(f.open(QIODevice::WriteOnly),"write md");f.write("# Title\n\ntext\n");f.close();}
 NotebookWindow d(dir,mdpath);req(d.start(),"start md");d.resize(1000,600);d.show();app.processEvents();wait(50);
 req(!QFile::exists(dir+"/notebook.json"),"no notebook created");
 req(d.windowTitle().contains("note.md"),"title file name");
 Tree*tree=nullptr;Branch*branch=nullptr;for(auto*w:d.findChildren<QTreeWidget*>()){if(auto*t=dynamic_cast<Tree*>(w))tree=t;if(auto*b=dynamic_cast<Branch*>(w))branch=b;}
 req(tree&&branch,"views exist");req(!tree->isVisible()&&!branch->isVisible(),"entry columns hidden");
 bool newHidden=true,newDisabled=true,autoHidden=true;for(auto*a:d.findChildren<QAction*>()){
  if(a->text()=="新建图鉴"){newHidden=a->isVisible()==false;newDisabled=a->isEnabled()==false;}
  if(a->text()=="自动保存")autoHidden=a->isVisible()==false;
 }
 req(newHidden&&newDisabled,"new entry action hidden disabled");
 req(autoHidden,"autosave action hidden");
 bool toolbtnNewVisible=false;for(auto*b:d.findChildren<QToolButton*>())if(b->text().contains("新建图鉴")&&b->isVisible())toolbtnNewVisible=true;
 std::cerr<<"toolbtnNewVisible="<<toolbtnNewVisible<<"\n";
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());
 QTextCursor c(page->document());c.movePosition(QTextCursor::End);page->setTextCursor(c);QTest::keyClicks(page,"EDITED");app.processEvents();
 req(d.windowTitle().contains("*"),"dirty title star");
 wait(600);
  QFile rf(mdpath);req(rf.open(QIODevice::ReadOnly),"read md");QString disk=QString::fromUtf8(rf.readAll());rf.close();
 req(disk=="# Title\n\ntext\n","no autosave in md mode");
 // Ctrl+S / save action
 QAction*saveAct=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="保存"){saveAct=a;break;}
 req(saveAct!=nullptr,"save action");saveAct->trigger();app.processEvents();
  QFile rf2(mdpath);req(rf2.open(QIODevice::ReadOnly),"read saved md");QString disk2=QString::fromUtf8(rf2.readAll());rf2.close();
 std::cerr<<"disk2=["<<disk2.toStdString()<<"] title="<<d.windowTitle().toStdString()<<"\n";
  req(disk2.contains("EDITED"),"manual save wrote file");req(!d.windowTitle().contains("*"),"title clean after save");
  QTest::keyClicks(page,"$x");
  auto *input = page->findChild<QPlainTextEdit *>("formulaSource");
  req(input && input->isVisible(), "floating formula before save");
  input->setPlainText("x^2");
  saveAct->trigger();app.processEvents();
  req(!input->isVisible() && rf2.open(QIODevice::ReadOnly) && rf2.readAll().contains("$x^2$"),
      "manual save commits floating input");
  rf2.close();
  passAndOpenFormula(page,Qt::Key_Left);
  req(input->isVisible(),"edit saved object");
  input->setPlainText("x^3");
  saveAct->trigger();app.processEvents();
  req(rf2.open(QIODevice::ReadOnly) && rf2.readAll().contains("$x^3$"),"save formula-only change in clean file");
  rf2.close();
  QImage picture(96,54,QImage::Format_RGB32);picture.fill(Qt::cyan);
  QApplication::clipboard()->setImage(picture);
  QTest::keyClick(page,Qt::Key_V,Qt::ControlModifier);app.processEvents();
  saveAct->trigger();app.processEvents();
  QFile saved(mdpath);req(saved.open(QIODevice::ReadOnly),"open saved Markdown");
  const auto savedText=QString::fromUtf8(saved.readAll());
  auto match=QRegularExpression(R"(!\[[^\]]*\]\((assets/[a-z0-9]+\.png)\))").match(savedText);
  req(match.hasMatch(),"relative markdown asset");
  req(QImage(data.filePath(match.captured(1))).convertToFormat(picture.format())==picture,"saved beside markdown");
  req(!QFile::exists(dir+"/"+match.captured(1)),"independent of notebook");
  saved.close();
 // edit again and close -> warning; cancel then discard
 QTest::keyClicks(page,"X");app.processEvents();req(d.windowTitle().contains("*"),"dirty again");
 bool warned=false;QTimer::singleShot(150,[&]{auto*w=QApplication::activeModalWidget();if(!w)return;if(w->windowTitle().contains("未保存"))warned=true;for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="取消"){b->click();return;}});
 req(!d.close(),"close canceled");req(warned,"close warning shown");
 QTimer::singleShot(150,[&]{auto*w=QApplication::activeModalWidget();if(!w)return;for(auto*b:w->findChildren<QPushButton*>())if(b->text()=="不保存"){b->click();return;}});
  req(d.close(),"close discard");
  NotebookWindow reopen(dir,mdpath);req(reopen.start(),"reopen Markdown");
  reopen.show();app.processEvents();
  auto *view=dynamic_cast<WritingPage*>(reopen.findChild<QTextEdit*>());
  req(view&&view->toPlainText().contains(QChar::ObjectReplacementCharacter),"reopen image");
  QTextCursor formula;
  for(auto b=view->document()->begin();b.isValid();b=b.next())
    for(auto it=b.begin();!it.atEnd();++it){
      const auto cf=it.fragment().charFormat();
      if(FormulaMeta::isFormula(cf)){
        req(cf.stringProperty(FormulaMeta::Source)=="x^3","reopen edited formula");
        formula=QTextCursor(view->document());
        formula.setPosition(it.fragment().position());
      }
      else if(cf.isImageFormat())req(view->imageForFormat(cf).convertToFormat(picture.format())==picture,"reopen Markdown pixels");
    }
  req(!formula.isNull(),"formula present after reopening");
  view->insertPlainText("local edit");
  view->setTextCursor(formula);
  passAndOpenFormula(view,Qt::Key_Right);
  auto *draft=view->findChild<QPlainTextEdit*>("formulaSource");
  req(draft && draft->isVisible(),"edit before save conflict");
  draft->setPlainText("x^4");
  QFile external(mdpath);
  req(external.open(QIODevice::WriteOnly) && external.write("external") == 8, "external edit");
  external.close();
  bool conflict = false;
  QTimer::singleShot(0, [&] {
    if (auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget())) {
      conflict = box->text().contains("外部修改");
      box->accept();
    }
  });
  for (auto *a : reopen.findChildren<QAction *>())
    if (a->text() == "保存") {
      a->trigger();
      break;
    }
  req(conflict && reopen.windowTitle().endsWith(" (冲突) - Guidance") && external.open(QIODevice::ReadOnly) &&
          external.readAll() == "external" && view->toPlainText().contains("local edit") &&
          Markdown::write(view->document(),true).contains("$x^4$"),
      "keep both versions on standalone save conflict");
  view->undoWithCursor();
  req(Markdown::write(view->document(),true).contains("$x^3$"),"failed save preserves undo");
  view->redoWithCursor();
  req(Markdown::write(view->document(),true).contains("$x^4$"),"failed save preserves redo");
  std::cerr<<"ok\n";return 0;
}
} // namespace markdown_file_mode_probe
