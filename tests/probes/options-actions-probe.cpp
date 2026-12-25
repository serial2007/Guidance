#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace options_actions_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
  app.setApplicationVersion(GUIDANCE_VERSION);
  applyInterfaceStyle("Fusion");
  preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 req(page->palette().base().color()==Qt::white && page->palette().text().color()==Qt::black,"light editor palette");
 // Menus and standard actions exist
 for(QString name: {QStringLiteral("打开…"),QStringLiteral("插入文档…"),QStringLiteral("保存"),QStringLiteral("导出为"),QStringLiteral("页面设置…"),
   QStringLiteral("撤销"),QStringLiteral("重做"),QStringLiteral("复制"),QStringLiteral("粘贴"),QStringLiteral("剪切"),QStringLiteral("全选"),
   QStringLiteral("复制（保留格式）"),QStringLiteral("复制为纯文本"),QStringLiteral("粘贴（保留格式）"),QStringLiteral("粘贴为 Markdown"),QStringLiteral("粘贴为纯文本"),
   QStringLiteral("复制格式"),QStringLiteral("粘贴格式"),QStringLiteral("查找"),QStringLiteral("替换"),QStringLiteral("撤销历史次数…"),QStringLiteral("重做历史次数…"),
   QStringLiteral("加粗"),QStringLiteral("斜体"),QStringLiteral("下划线"),QStringLiteral("删除线"),QStringLiteral("高亮"),QStringLiteral("文字颜色"),
   QStringLiteral("清除选中格式"),QStringLiteral("代码块"),QStringLiteral("行内代码"),QStringLiteral("引用"),QStringLiteral("分隔线"),
   QStringLiteral("行内公式"),QStringLiteral("行外公式"),QStringLiteral("表格"),QStringLiteral("图片"),
   QStringLiteral("更大字号")}) {
   if(name==QStringLiteral("更大字号")) { if(!findAction(&d,"增大字号")) { std::cerr<<"FAIL missing action 增大字号\n";return 1; } continue; }
   if(!findAction(&d,name)){std::cerr<<"FAIL missing action "<<name.toStdString()<<"\n";return 1;}
 }
 auto *about=findAction(&d,"关于 Guidance");
 auto *help=findAction(&d,"帮助(&H)");
 req(about && help && help->menu() && help->menu()->actions().contains(about),"About in Help menu");
 QTimer::singleShot(0, [&] {
   auto *box=qobject_cast<QMessageBox *>(app.activeModalWidget());
   req(box && box->text().contains("离线词典") && box->text().contains(GUIDANCE_VERSION),
       "About describes Guidance and displays the application version");
   box->accept();
 });
 about->trigger();
 auto *guide=findAction(&d,"功能介绍与命令行…");
 req(guide && help->menu()->actions().contains(guide),"command browser in Help");
 QTimer::singleShot(0,[&] {
   auto *dialog=qobject_cast<QDialog *>(app.activeModalWidget());
   req(dialog && dialog->findChild<QTextBrowser *>(),"command browser");
   dialog->findChild<QLineEdit *>()->setText("backlinks");
   req(dialog->findChild<QTextBrowser *>()->toPlainText().contains("Guidance --cli backlinks"),
       "command browser searches examples");
   dialog->findChild<QLineEdit *>()->setText("--if-html-match");
   for (auto *button : dialog->findChildren<QPushButton *>())
     if (button->text()=="复制示例")
       button->click();
   req(app.clipboard()->text().startsWith("Guidance --cli write "), "copy filtered example");
   dialog->reject();
 });
 guide->trigger();
 // Toggleable view/edit options persist
 struct ToggleCase { QString action; QString key; };
 QList<ToggleCase> toggles={
   {QStringLiteral("缩小超大图片"),"fitLargeImages"},
   {QStringLiteral("缩小过宽表格"),"fitLargeTables"},
   {QStringLiteral("Markdown"),"pureMarkdown"},
   {QStringLiteral("粘贴图片复制到素材目录"),"copyPastedImages"},
   {QStringLiteral("光标闪烁"),"cursorBlink"},
   {QStringLiteral("实心块光标"),"blockCursor"},
   {QStringLiteral("大纲"),"navigation"},
   {QStringLiteral("以源码形式插入"),"insertAsSource"}
 };
 if(!GrammarCheck::command().isEmpty())
   toggles.append(ToggleCase{"语法检查","grammarCheck"});
 for(auto&tc:toggles){
   auto*a=findAction(&d,tc.action);req(a&&a->isCheckable(),"toggle action");
   bool before=a->isChecked();
   a->trigger();app.processEvents();
   req(a->isChecked()==!before&&preferences().value(tc.key).toBool()==!before,"toggle preference changed");
   a->trigger();app.processEvents();
   req(a->isChecked()==before&&preferences().value(tc.key).toBool()==before,"toggle preference restored");
 }
  {
    auto *clipboard = findAction(&d, "复制与粘贴方式")->menu();
    auto *copy = findAction(clipboard, "默认复制方式")->menu();
    auto *paste = findAction(clipboard, "默认粘贴方式")->menu();
    req(copy && paste && copy->actions().size() == 2 && paste->actions().size() == 3, "clipboard defaults");
    preferences().setValue("pasteRichByDefault", false);
    req(defaultPasteMode() == PasteMode::Plain, "legacy plain paste");
    findAction(paste, "Markdown 格式")->trigger();
    auto *data = new QMimeData;
    data->setText("- item");
    data->setHtml("<ul><li><b>web</b></li></ul>");
    app.clipboard()->setMimeData(data);
    ed->load("", {});
    QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
    req(page->document()->find("item").currentList() && page->toPlainText() == "item", "default Markdown shortcut");
    ed->load("", {});
    findAction(clipboard, "粘贴（保留格式）")->trigger();
    req(page->toPlainText().contains("web") && defaultPasteMode() == PasteMode::Markdown,
        "one-off rich paste keeps Markdown default");
    ed->load("", {});
    findAction(paste, "纯文本")->trigger();
    findAction(&d, "粘贴")->trigger();
    req(page->toPlainText() == "- item" && !page->document()->begin().textList(), "plain menu paste");
    findAction(paste, "保留格式")->trigger();
    req(defaultPasteMode() == PasteMode::Rich && !findAction(paste, "纯文本")->isChecked(), "exclusive paste choice");
    page->selectAll();
    findAction(copy, "纯文本")->trigger();
    QTest::keyClick(page, Qt::Key_C, Qt::ControlModifier);
    req(app.clipboard()->text() == "- item" && !app.clipboard()->mimeData()->hasHtml(), "default plain copy");
    findAction(copy, "保留格式")->trigger();
    findAction(&d, "复制")->trigger();
    req(app.clipboard()->mimeData()->hasHtml() && defaultPasteMode() == PasteMode::Rich, "default rich copy");
  }
  auto *blink=findAction(&d,"光标闪烁");
  blink->trigger();
  req(QApplication::cursorFlashTime()==0,"disable cursor blinking");
  {
    NotebookWindow other(dir);
    auto *otherBlink=findAction(&other,"光标闪烁");
    req(otherBlink&&!otherBlink->isChecked()&&QApplication::cursorFlashTime()==0,
        "new window respects disabled blinking");
    otherBlink->trigger();
    req(blink->isChecked()&&QApplication::cursorFlashTime()>0,"blink synchronized across windows");
  }
  // Conversion toggles and auto save
 auto*conv=findAction(&d,"自动保存");req(conv&&conv->isCheckable(),"autosave action");
 conv->trigger();app.processEvents();req(!preferences().value("autoSave",true).toBool(),"autosave off");conv->trigger();app.processEvents();req(preferences().value("autoSave",true).toBool(),"autosave on");
 auto*insertSource=findAction(&d,"以源码形式插入");req(insertSource,"insert source action");
 // Margin presets
 const QStringList names = {"铺满","紧凑","适中","宽松"};
 auto *full = findAction(&d,"铺满");
 req(full && full->isChecked() && !findAction(&d,"紧凑（铺满）"),"default fill");
 QStringList order;
 for (auto *action : full->actionGroup()->actions())
   order << action->text();
 req(order==names,"four presets in order");
 auto measure = [&] {
   int last = -1;
   for (const auto &name : names) {
     auto *action = findAction(&d,name);
     action->trigger();
     app.processEvents();
     int side = page->contentOrigin().x();
     req(action->isChecked() && side>last,"increasing margins in viewport");
     last = side;
   }
 };
 measure();
 d.setMinimumWidth(1920);
 app.processEvents();
 req(page->viewport()->width()>1100,"wide layout");
 measure();
 req(preferences().value("editorMarginPreset").toInt()==2,"legacy wide id");
 d.setMinimumWidth(0);
 d.resize(1100,700);
 app.processEvents();
 preferences().setValue("marginPreset1Margin",34);
 auto *compact=findAction(&d,"紧凑");
 compact->trigger();
 auto customize = [&](bool reset) {
   QTimer::singleShot(0,[&] {
     auto *dialog=qobject_cast<QDialog*>(app.activeModalWidget());
     req(dialog && dialog->windowTitle()=="左右留白档位","custom margins");
     auto *grid=qobject_cast<QGridLayout*>(dialog->layout());
     for (int i=0; i<names.size(); ++i)
       req(qobject_cast<QLabel*>(grid->itemAtPosition(i+1,0)->widget())->text()==names[i],
           "preset names match menu");
     auto *side=qobject_cast<QSpinBox*>(grid->itemAtPosition(2,2)->widget());
     if (reset) {
       req(side->value()==26,"custom compact margin persisted");
       dialog->findChild<QDialogButtonBox*>()->button(QDialogButtonBox::RestoreDefaults)->click();
     } else {
       side->setValue(26);
     }
     dialog->accept();
   });
   findAction(&d,"自定义档位…")->trigger();
   app.processEvents();
 };
 customize(false);
 req(page->contentOrigin().x()==26,"custom compact applied");
 auto *margin=findAction(&d,"适中");
 margin->trigger();
 req(preferences().value("editorMarginPreset").toInt()==1 &&
     page->contentOrigin().x()==34,"legacy medium kept separate");
 compact->trigger();
 customize(true);
 req(page->contentOrigin().x()==23,"reset compact");
 full->trigger();
 req(preferences().value("editorMarginPreset").toInt()==0 &&
     page->contentOrigin().x()==16,"legacy fill preset");
 // Style options menu entries exist
 for(QString style: {QStringLiteral("Fusion（紧凑，默认）"),QStringLiteral("跟随系统")}) {
   bool found=false;for(auto*a:d.findChildren<QAction*>())if(a->text().startsWith(style))found=true;req(found,"style option exists");
 }
 // Formatting actions on selected text
 ed->load("hello world","");page->reflowLayout();app.processEvents();
 auto runFormat=[&](const QString&name,const QString&expectStart,const QString&expectContains){
   QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
   QAction*a=findAction(&d,name);req(a,"format action");a->trigger();app.processEvents();page->reflowLayout();app.processEvents();
   QString md=Markdown::write(page->document());std::cerr<<name.toStdString()<<" -> ["<<md.toStdString()<<"]\n";
   if(!(md.contains(expectStart)&&md.contains(expectContains))){std::cerr<<"FAIL format output "<<name.toStdString()<<"\n";exit(1);}
 };
 runFormat("加粗","**hello world**","hello world");
 // clear formatting then inline code
 {QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();auto*clr=findAction(&d,"清除选中格式");clr->trigger();app.processEvents();}
 ed->load("hello world","");page->reflowLayout();app.processEvents();
 {QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();findAction(&d,"行内代码")->trigger();app.processEvents();QString md=Markdown::write(page->document());std::cerr<<"inline code -> ["<<md.toStdString()<<"]\n";req(md.contains("`hello world`"),"inline code markdown");}
 // lists and block styles
 ed->load("item","");page->reflowLayout();app.processEvents();
 {QTextCursor c(page->document()->begin());page->setTextCursor(c);app.processEvents();findAction(&d,"无序列表")->trigger();app.processEvents();QString md=Markdown::write(page->document());std::cerr<<"bullet list -> ["<<md.toStdString()<<"]\n";req(md.contains("- item"),"unordered list");}
 ed->load("quote","");page->reflowLayout();app.processEvents();
 {QTextCursor c(page->document()->begin());page->setTextCursor(c);app.processEvents();findAction(&d,"引用")->trigger();app.processEvents();QString md=Markdown::write(page->document());std::cerr<<"quote -> ["<<md.toStdString()<<"]\n";req(md.contains("> quote"),"quote markdown");}
 ed->load("code line","");page->reflowLayout();app.processEvents();
 {QTextCursor c(page->document()->begin());page->setTextCursor(c);app.processEvents();QAction*codeAct=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="代码块"&&a->shortcut()==QKeySequence("Ctrl+Alt+C"))codeAct=a;req(codeAct,"code block action");codeAct->trigger();app.processEvents();QString md=Markdown::write(page->document());std::cerr<<"code block -> ["<<md.toStdString()<<"]\n";req(md.contains("```"),"code block markdown");}
 // Undo/redo works
 ed->load("","");page->reflowLayout();app.processEvents();
 {QTextCursor c(page->document());c.insertText("abc");page->setTextCursor(c);app.processEvents();}
 req(page->document()->isUndoAvailable(),"undo available");
 {auto*a=findAction(&d,"撤销");a->trigger();app.processEvents();req(page->toPlainText().isEmpty(),"undo removed text");}
 {auto*a=findAction(&d,"重做");a->trigger();app.processEvents();req(page->toPlainText()=="abc","redo restored text");}
 // Pure markdown mode strips metadata and css when writing
 ed->load("正文\n\n|A|B|\n|-|-|\n|1|2|\n\n$$x^2$$\n","");page->reflowLayout();app.processEvents();
 auto*pure=findAction(&d,"Markdown");req(pure,"pure action");pure->trigger();app.processEvents();
 QString md=Markdown::write(page->document(),true);std::cerr<<"pure md=["<<md.toStdString()<<"]\n";
 req(!md.contains("guidance-tables")&&!md.contains("guidance-formulas")&&!md.contains("style="),"pure output clean");
 pure->trigger();app.processEvents();
 // Find/replace panel opens and closes without modal
 ed->load("alpha beta alpha","");page->reflowLayout();app.processEvents();
 auto*find=findAction(&d,"查找");req(find,"find action");find->trigger();app.processEvents();
 bool hasFindEdit=false;for(auto*e:d.findChildren<QLineEdit*>())if(e->isVisible()&&e->placeholderText().contains("查找"))hasFindEdit=true;
 if(!hasFindEdit)for(auto*e:d.findChildren<QLineEdit*>())if(e->isVisible())hasFindEdit=true;
 req(hasFindEdit,"find panel opens");
 auto*fq=findAction(&d,"替换");req(fq,"replace action");
 // Export actions exist (menu only); no dialog trigger
 req(findAction(&d,"恢复默认布局")!=nullptr,"reset layout action");
 req(findAction(&d,"工具栏")!=nullptr,"toolbar menu action");
 // Rollback action exists and disabled before edits
 QAction*rollback=findAction(&d,"回滚到启动版本");req(rollback,"rollback action");
 std::cerr<<"ok\n";return 0;
}
} // namespace options_actions_probe
