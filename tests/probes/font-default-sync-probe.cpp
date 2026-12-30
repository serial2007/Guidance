#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace font_default_sync_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 // Keep the desktop's font search path; the test dictionary and preferences
 // are isolated independently of XDG_DATA_HOME.
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;QApplication app(argc,argv);app.setApplicationName("Test");
 const TestFonts fonts;fonts.apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 const QString links = "[版本 v2](notes.md)\n\n| 代码入口 |\n|---|\n| [v1 官方原解](v1.md) |\n| [demo.py](demo.py) |\n";
 const QString latinLink = QFontDatabase::families().contains("Times New Roman")
     ? QStringLiteral("Times New Roman") : fonts.latin;
 preferences().setValue("englishFontOverride", latinLink);
 ed->load(links, "");
 auto verifyLinks = [&] {
   for (const auto &label : {"v1", "官方原解", "demo.py", "v2"}) {
     const auto hit = page->document()->find(label);
     const auto f = hit.charFormat();
     const QString name(label);
     const bool chinese = name == "官方原解";
     const auto expected = name == "v2" ? "notes.md" : name == "demo.py" ? "demo.py" : "v1.md";
     req(!hit.isNull() && f.isAnchor() && f.anchorHref() == expected, "link destination retained");
     req(f.boolProperty(FontMeta::AutoFamily) &&
         f.fontFamilies().toStringList() == QStringList{chinese ? fonts.primary : latinLink},
         "links in tables and paragraphs respect both default fonts");
   }
 };
 verifyLinks();
 for (bool pure : {true, false}) {
   const auto saved = Markdown::write(page->document(), pure);
   req(saved.contains("[版本 v2](notes.md)"), "mixed paragraph link remains intact");
   req(saved.contains("[v1 官方原解](v1.md)") && saved.count("](v1.md)") == 1,
       "mixed link remains one Markdown link");
   ed->load(saved, "");
   verifyLinks();
 }

 fonts.apply();
 ed->load("中文 English 测试\n","");page->reflowLayout();app.processEvents();
 auto *family=d.findChild<QComboBox *>("fontFamily");
 auto *size=d.findChild<QComboBox *>("fontSize");
 req(family&&size,"combos");
 for(auto *combo:{family,size}){
   req(combo->itemText(0)=="<默认>" && combo->itemText(1)=="字体选项…","default and font options first");
   bool opened=false;
   QTimer::singleShot(0, &d, [&]{
     auto *dialog=qobject_cast<QDialog *>(app.activeModalWidget());
     req(dialog && dialog->windowTitle()=="字体选项","shared font options dialog");
     opened=true;
     dialog->reject();
   });
   combo->activated(1);
   req(opened,"font options unavailable");
 }
 const QString mono=fonts.otherMono;
 req(family->findText(mono)>=0,"user font in ordinary font list");
 req(isMonospaceFamily(mono)&&!isMonospaceFamily(fonts.latin),"actual character widths");
 bool verified=false;
 QTimer::singleShot(0,[&]{
   auto *dlg=qobject_cast<QDialog*>(app.activeModalWidget());
   req(dlg,"font options opened");
   int labels=0;
   for(auto *label:dlg->findChildren<QLabel*>()) {
     req(!label->text().startsWith("代码示例") && !label->text().contains("Aa 123"),
         "font options omit sample rows");
     if(label->text()=="默认等宽字体") ++labels;
   }
   req(labels==1 && dlg->findChildren<QGroupBox*>().isEmpty(),"one code font label");
   if(auto *button=dlg->findChild<QPushButton*>("chooseCodeFont")){
     req(button->text()=="选择…","compact font selector");
     QTimer::singleShot(0,[&]{
       auto *picker=qobject_cast<QDialog*>(app.activeModalWidget());
       auto *list=picker->findChild<QListWidget*>();
       auto matches=list->findItems(mono,Qt::MatchExactly);
       req(!matches.isEmpty(),"user font in code list");
       list->setCurrentItem(matches.first());
       for(auto *label:picker->findChildren<QLabel*>())
         if(label->text().startsWith("代码示例") && QFontInfo(label->font()).family()==mono)
           verified=true;
       picker->accept();
     });
     button->click();
     bool updated=false;
     for(auto *label:dlg->findChildren<QLabel*>())
       updated |= label->text()==mono;
     req(updated,"selected family displayed");
   }
   dlg->reject();
 });
 for(auto *a:d.findChildren<QAction*>())if(a->text()=="字体和字号"){a->trigger();break;}
 req(verified,"code preview uses selected family");
 std::cerr<<"regular and mono lists: "<<mono.toStdString()<<"\n";
 std::cerr<<"family count="<<family->count()<<" first=["<<family->itemText(0).toStdString()<<"] defaultIndex="<<family->findText("<默认>")<<"\n";
 req(family->findText("<默认>")>=0,"default item exists");
 // caret in default body should show default/size 11
 QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 ed->refreshContext();
 std::cerr<<"uniform default family=["<<family->currentText().toStdString()<<"] size=["<<size->currentText().toStdString()<<"]\n";
 req(family->currentText()==fonts.primary+"+"+fonts.latin,"default family shown");
 req(size->currentText()=="11","uniform size shown");
 family->setCurrentText(mono);QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 QString md=Markdown::write(page->document());
 req(md.contains("font-family:"+mono),"custom font creates css");
 req(family->currentText()==mono,"combo shows chosen font");
 // Apply default format
 all=QTextCursor(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 family->setCurrentText("<默认>");QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 md=Markdown::write(page->document());
 std::cerr<<"after default md=["<<md.toStdString()<<"] family=["<<family->currentText().toStdString()<<"]\n";
 req(!md.contains("<span")&&!md.contains("style="),"default format clears css");
 req(family->currentText()==fonts.primary+"+"+fonts.latin,"combo shows default");
 bool anyAuto=false;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){if(it.fragment().charFormat().property(FontMeta::AutoFamily).toBool())anyAuto=true;}
 req(anyAuto,"default format marked");
 // Mixed fonts: custom on first part, default on second
 QTextCursor part=page->textCursor();part.setPosition(0);part.setPosition(2,QTextCursor::KeepAnchor);page->setTextCursor(part);app.processEvents();
 family->setCurrentText(mono);QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 QTextCursor sel(page->document());sel.select(QTextCursor::Document);page->setTextCursor(sel);app.processEvents();
 ed->refreshContext();
 std::cerr<<"mixed family shows=["<<family->currentText().toStdString()<<"]\n";
 req(family->currentText().isEmpty(),"mixed fonts blank");
 // Mixed sizes: set first part 24, rest 11
 part=QTextCursor(page->document());part.setPosition(0);part.setPosition(2,QTextCursor::KeepAnchor);page->setTextCursor(part);app.processEvents();
 size->setCurrentText("24");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 sel=QTextCursor(page->document());sel.select(QTextCursor::Document);page->setTextCursor(sel);app.processEvents();
 ed->refreshContext();
 std::cerr<<"mixed size shows=["<<size->currentText().toStdString()<<"] lineEdit=["<<size->lineEdit()->text().toStdString()<<"]\n";
 req(size->currentText()=="11+","mixed size shows min+");
 // Apply 11 to whole mixed selection -> uniform 11
 size->setCurrentText("11");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 ed->refreshContext();
 std::cerr<<"after apply 11 size=["<<size->currentText().toStdString()<<"]\n";
 req(size->currentText()=="11","uniform size after apply");
 for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){double pts=it.fragment().charFormat().fontPointSize();if(pts>0.1)req(qAbs(pts-11)<0.05,"all fragments 11");}
 // Resetting a family must not reset an explicitly chosen size.
 all=QTextCursor(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 family->setCurrentText("<默认>");QTest::keyClick(family->lineEdit(),Qt::Key_Return);app.processEvents();
 md=Markdown::write(page->document());
 std::cerr<<"final md=["<<md.toStdString()<<"]\n";
 req(!md.contains("font-family:") && md.contains("font-size:11pt"),"family reset preserves explicit size");
 page->selectAll();
 size->setCurrentText("<默认>");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 req(!Markdown::write(page->document()).contains("style="),"resetting both fields clears CSS");
 preferences().setValue("codeFont",fonts.mono);
 auto choose=[&](const QString &name){
   family->setCurrentText(name);
   QTest::keyClick(family->lineEdit(),Qt::Key_Return);
   app.processEvents();
 };
 {
  ed->setPureMarkdownMode(false);
  ed->load("fixed automatic", {});
  page->setTextCursor(page->document()->find("fixed"));
  choose(fonts.latin);
  const auto styled = ed->currentMarkdown();
  req(styled.contains("font-family:" + fonts.latin), "explicit matching family serialized");
  auto setLatin = [&](const QString &name) {
    preferences().setValue("englishFontOverride", name);
    for (auto *w : QApplication::allWidgets())
      if (auto *office = dynamic_cast<Office *>(w))
        office->refreshDefaultFonts();
    app.processEvents();
  };
  auto face = [&](const QString &word) { return page->document()->find(word).charFormat().fontFamilies().toStringList().first(); };
  setLatin(fonts.otherLatin);
  req(face("fixed")==fonts.latin && face("automatic")==fonts.otherLatin, "equal family stays pinned");
  ed->load(styled, {});
  req(face("fixed")==fonts.latin && face("automatic")==fonts.otherLatin, "reopened family still pinned");
  page->setTextCursor(page->document()->find("fixed"));
  choose("<默认>");
  req(face("fixed")==fonts.otherLatin && !ed->currentMarkdown().contains("font-family:"),
      "default item alone resumes inheritance");
  setLatin(fonts.latin);
  req(face("fixed")==fonts.latin && face("automatic")==fonts.latin, "cleared font tracks next change");
 }
 {
  ed->setPureMarkdownMode(false);
  ed->load("", "");
  auto *web = new QMimeData;
  web->setHtml("<div style=\"font-family:'Web Sans',sans-serif;font-size:18px\">"
               "<h2>一、基本定義</h2><p>在<strong>資料結構</strong>中</p>"
               "<ul><li><strong>線性表</strong>：元素按順序排列</li>"
               "<li>非線性結構</li></ul><h2>二、核心特徵</h2>"
               "<ol><li><strong>有序性</strong>與關聯性 ABC</li></ol></div>");
  app.clipboard()->setMimeData(web);
  page->pasteRich();
  app.processEvents();
  auto webFont = [](QTextCharFormat f) {
    FontMeta::restoreFamilies(f);
    return f.fontFamilies().toStringList().contains("Web Sans");
  };
  req(webFont(page->document()->find("有序性").charFormat()), "rich paste imports web font");
  page->setTextCursor(page->document()->find("有序性"));
  choose("<默认>");
  ed->load(Markdown::write(page->document()), RichDocument::write(page->document()));
  app.processEvents();
  auto item = page->document()->find("有序性");
  req(item.charFormat().boolProperty(FontMeta::AutoFamily) && !webFont(item.charFormat()) &&
      webFont(item.blockCharFormat()) && webFont(page->document()->find("關聯性").charFormat()),
      "partial reset preserves marker and unselected web font after reopening");
  page->setFocus();
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  choose("<默认>");
  auto verifyDefault = [&] {
    auto *doc = page->document();
    for (const auto &word : {"基本定義", "資料結構", "線性表", "排列", "非線性結構", "有序性", "ABC"}) {
      const auto hit = doc->find(word);
      const auto f = hit.charFormat();
      const auto expected = QString(word) == "ABC" ? fonts.latin : fonts.primary;
      req(!hit.isNull() && f.boolProperty(FontMeta::AutoFamily) &&
          f.fontFamilies().toStringList() == QStringList{expected}, word);
    }
    req(doc->find("線性表").charFormat().fontWeight() >= QFont::Bold &&
        doc->find("有序性").charFormat().fontWeight() >= QFont::Bold, "web emphasis preserved");
    const auto bullet = doc->find("線性表"), number = doc->find("有序性");
    req(bullet.currentList() && number.currentList() &&
        bullet.blockCharFormat().fontFamilies().toStringList() == QStringList{fonts.primary} &&
        number.blockCharFormat().fontFamilies().toStringList() == QStringList{fonts.latin},
        "bullet and number use their respective default fonts");
  };
  verifyDefault();
  const auto webMd = Markdown::write(page->document());
  const auto webRich = RichDocument::write(page->document());
  req(!webMd.contains("Web Sans") && !webRich.contains("Web Sans"), "no residual web CSS");
  ed->load(webMd, webRich);
  app.processEvents();
  verifyDefault();
 }
 {
  const auto requested = qEnvironmentVariable("GUIDANCE_TEST_FONTS").split(';');
  const auto primary = requested.size() == 3 ? requested[0] : fonts.primary;
  const auto latin = requested.size() == 3 ? requested[1] : fonts.latin;
  preferences().setValue("fontQueue", QStringList{primary});
  preferences().setValue("englishFontOverride", latin);
  preferences().setValue("codeFont", requested.value(2, fonts.mono));
  ed->load("", "");
  const QString missing = QFontDatabase::hasFamily("Google Sans Text")
      ? "Guidance Missing Web Typeface" : "Google Sans Text";
  QMimeData mime;
  mime.setHtml(QString("<p>架<span style=\"font-family:'%1',sans-serif;background-color:#000000;"
                       "color:#1f1f1f\">構設計（Structured Design）</span></p>").arg(missing));
  page->pasteMime(&mime, WritingPage::Paste::Rich);
  app.processEvents();
  auto verifyWeb = [&] {
    d.activateWindow();
    app.processEvents();
    auto *doc = page->document();
    const auto zh = doc->find("構設計").charFormat();
    const auto en = doc->find("Structured").charFormat();
    req(zh.fontFamilies().toStringList() == QStringList{primary} &&
        en.fontFamilies().toStringList() == QStringList{latin}, "local script fallback");
    req(zh.background().color() == QColor("#000000") && zh.background().style() != Qt::NoBrush &&
        en.foreground().color() == QColor("#1f1f1f"), "native highlight and foreground");
    const auto md = Markdown::write(doc);
    req(md.count("font-family:" + missing) == 1 && md.contains("color:#1f1f1f") &&
        !md.contains("（无效）"), "logical web family with inline colors");
    page->setTextCursor(doc->find("構設計（Structured Design）"));
    page->setFocus();
    app.processEvents();
    auto *field = dynamic_cast<ElidedLineEdit *>(family->lineEdit());
    req(field && field->displayLabel().startsWith("（无效）" + missing) &&
        field->text().startsWith(missing), "invalid family label is display-only");
    QTest::mouseClick(field, Qt::LeftButton);
    app.processEvents();
    req(field->hasFocus() && field->displayLabel() == field->text() &&
        field->text().startsWith(missing), "editable name");
    page->setFocus();
    std::unique_ptr<QMimeData> copy(page->selectionMime(true));
    const auto html = copy->html();
    req(html.contains(missing) && html.contains("sans-serif") && !html.contains("（无效）") &&
        html.contains("background-color:#000000") && html.contains("color:#1f1f1f"),
        "external HTML restores original web font stack and native colors");
    return copy;
  };
  auto copy = verifyWeb();
  ed->showSource(true);
  const auto source = ed->findChild<QMarkdownTextEdit *>()->toPlainText();
  req(source.contains("color:#1f1f1f") && source.contains("構設計（Structured Design）"),
      "source includes web colors without script boundaries");
  ed->showSource(false);
  ed->load(Markdown::write(page->document()), RichDocument::write(page->document()));
  verifyWeb();
  ed->load("", "");
  page->pasteMime(copy.get(), WritingPage::Paste::Rich);
  verifyWeb();
  choose("<默认>");
  req(!Markdown::write(page->document()).contains(missing) && !RichDocument::write(page->document()).contains(missing),
      "explicit default removes the original web family");
  for (auto *button : d.findChildren<QAction *>())
    if (button->text() == "高亮") {
      req(button->isChecked(), "imported highlight is active");
      button->trigger();
      break;
    }
  std::unique_ptr<QMimeData> edited(page->selectionMime(true));
  req(!edited->html().contains("background-color:#000000") && edited->html().contains("color:#1f1f1f") &&
      !edited->html().contains(missing), "external copy respects subsequent edits");
  fonts.apply();
 }
 for(bool block : {true,false}){
   ed->load(block ? "```cpp\nAB中C\nnext\n```\n" : "`AB中C` body", "");
   auto *doc=page->document();
   QTextCursor c(doc);
   c.setPosition(1);
   page->setTextCursor(c);
   app.processEvents();
   req(!family->isEnabled() && size->isEnabled(),"only size can be changed on a code unit");
   const auto initial = doc->begin().begin().fragment().charFormat().fontFamilies();
   auto verify=[&]{
     auto *current=page->document();
     auto b=current->begin();
     current->documentLayout()->blockBoundingRect(b);
     auto line=b.layout()->lineAt(0);
     auto f=b.begin().fragment().charFormat();
     req(!f.hasProperty(MonoMeta::Family) && f.fontFixedPitch() && f.fontFamilies()==initial,"code keeps configured family");
     req(qAbs((line.cursorToX(3)-line.cursorToX(2))-(line.cursorToX(2)-line.cursorToX(0)))<0.15,"CJK exactly two cells");
     if(block)req(b.next().begin().fragment().charFormat().fontFamilies()==initial,"whole block");
     else req(!current->find("body").charFormat().fontFixedPitch(),"ordinary text unaffected");
   };
   verify();
   auto mixed=doc->find("AB");
   mixed.setPosition(doc->characterCount()-1,QTextCursor::KeepAnchor);
   page->setTextCursor(mixed);app.processEvents();
   if(!block) {
     choose(fonts.latin);
     req(doc->find("body").charFormat().fontFamilies().toStringList().contains(fonts.latin),"only the ordinary part accepts a family");
     verify();
     page->undoWithCursor();app.processEvents();
     verify();
     page->redoWithCursor();app.processEvents();
     verify();
   }
   const auto cache=RichDocument::write(doc);
   const auto source=Markdown::write(doc);
   ed->load(source, cache);app.processEvents();
   verify();
   c=QTextCursor(page->document());c.setPosition(1);page->setTextCursor(c);
   req(!family->isEnabled(),"reloaded code family is still protected");
 }
 ed->setPureMarkdownMode(true);
 ed->load("```\n\n```\n", "");
 app.processEvents();
 req(Markdown::code(page->textCursor().block()) && family->isEnabled() && size->isEnabled(),
     "empty code block font controls in Markdown");
 choose(mono);
 QTest::keyClicks(page,"AB");
 QInputMethodEvent ime;
 ime.setCommitString("中");
 QApplication::sendEvent(page,&ime);
 QTest::keyClick(page,Qt::Key_Return);
 QTest::keyClicks(page,"next");
 req(page->document()->find("中").charFormat().stringProperty(MonoMeta::Family).isEmpty() &&
     page->document()->find("next").charFormat().stringProperty(MonoMeta::Family).isEmpty() &&
     preferences().value("fontQueue").toStringList().contains(mono),
     "Markdown font is a default, not a local code style");
 req(!Markdown::write(page->document(),true).contains("font-family"),"no font css");
 ed->load("| aa | bb |\n|---|---|\n| `code` | body |\n", "");
 page->setTextCursor(page->document()->find("code"));
 choose(mono);
 req(page->document()->find("code").charFormat().stringProperty(MonoMeta::Family).isEmpty() &&
     !page->document()->find("body").charFormat().fontFixedPitch(),"no cell-local font");
 page->selectAll();
 req(family->isEnabled() && size->isEnabled(),"mixed Markdown uses default font controls");
 const auto before=ed->currentMarkdown();
 size->setCurrentText("19");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();
 req(preferences().value("fontSize").toDouble()==19 && ed->currentMarkdown()==before &&
     !page->history.canUndo(),"default size leaves Markdown and history intact");
 std::cerr<<"ok\n";return 0;
}
} // namespace font_default_sync_probe
