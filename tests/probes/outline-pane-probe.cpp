#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
#include <QtTest/QTest>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QString md=data.path()+"/note.md";{QFile f(md);req(f.open(QIODevice::WriteOnly),"write md");f.write("# H1\n\ntext\n\n## H2\n\n### (a) $x(t)=e^{-at}u(-t),\\ a>0$\n\n### **(b)** $x$ and $y$\n\n### $z$\n");f.close();}
 Diary d(dir,md);req(d.start(),"start");d.resize(1000,600);d.show();app.processEvents();
 auto *outline = d.findChild<QTreeWidget *>("headingOutline");
 req(outline && outline->isVisible(), "outline visible in markdown mode");
 auto *root = outline->topLevelItem(0);
 req(outline->topLevelItemCount() == 1 && root->text(0) == "H1" &&
     root->childCount() == 1 && root->isExpanded(), "top-level heading");
 auto *branch = root->child(0);
 req(branch->text(0) == "H2" && branch->isExpanded() && branch->childCount() == 3,
     "nested section with three headings");
 req(branch->child(0)->text(0) == R"((a) x(t)=e^{-at}u(-t),\ a>0)" &&
     branch->child(1)->text(0) == "(b) x and y" && branch->child(2)->text(0) == "z",
     "outline shows formula source without placeholders or delimiters");
 req(branch->child(0)->toolTip(0) == branch->child(0)->text(0), "full formula tooltip");
 auto trigger = [&](QString name) {
   for (auto *action : d.findChildren<QAction *>())
     if (action->text() == name) {
       action->trigger();
       app.processEvents();
       return;
     }
   req(false, "missing outline action");
 };
 auto *page = d.findChild<QTextEdit *>();
 QTest::mouseClick(outline->viewport(), Qt::LeftButton, {},
                   outline->visualItemRect(branch).center());
 req(page->textCursor().selectedText() == "H2", "click jumps to heading");
 branch->setExpanded(false);
 req(root->isExpanded() && !branch->isExpanded(), "fold only one branch");
 trigger("全部折叠");
 req(!root->isExpanded() && !branch->isExpanded(), "collapse all");
 trigger("全部展开");
 req(root->isExpanded() && branch->isExpanded(), "expand all");
 trigger("默认折叠");
 req(!root->isExpanded() && !preferences().value("outlineExpanded").toBool(), "save collapsed default");
 trigger("全部展开");
 req(root->isExpanded() && !preferences().value("outlineExpanded").toBool(), "one-off expansion");
 trigger("源码");
 req(outline->topLevelItemCount() == 1 && outline->topLevelItem(0)->childCount() == 1 &&
     outline->topLevelItem(0)->isExpanded(), "source outline tracks hierarchy");
 auto *src = d.findChild<QMarkdownTextEdit *>();
 outline->itemClicked(outline->topLevelItem(0)->child(0), 0);
 req(src->textCursor().selectedText() == "## H2", "source jumps to heading line");
 trigger("源码");
 if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
   outline->parentWidget()->grab().save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/outline.png");
 auto verifyEdge = [&](Diary &window) {
   auto *split=window.findChild<QSplitter*>("outlineSplit");
   req(split && split->handle(1)->isVisible(),"outline resize handle");
   auto *handle=split->handle(1);
   const auto shot=handle->grab().toImage();
   req(shot.width()>=4 && shot.height()>50,"draggable width");
   for(int y=0; y<shot.height(); ++y)
     req(shot.pixelColor(shot.width()-1,y)==QColor("#b4b4b4"),"unbroken outline right border");
 };
 verifyEdge(d);
 QAction*act=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="大纲")act=a;req(act&&act->isChecked(),"outline action checked");
 act->trigger();
 req(!preferences().contains("navigation"),"file outline toggle leaves library preference alone");
 req(d.close(), "close with outline hidden");
 {
   Diary reopened(dir, md);
   req(reopened.start(), "reopen standalone");
   reopened.show();
   app.processEvents();
   auto *pane = reopened.findChild<QTreeWidget *>("headingOutline");
   req(pane && !pane->isVisible(), "standalone respects saved hidden outline");
   reopened.close();
 }
 // normal mode optional
 QDir().mkpath(dir+"/normal");Diary d2(dir+"/normal");app.processEvents();req(d2.start(),"start normal");d2.resize(1000,600);d2.show();app.processEvents();
 auto *out2 = d2.findChild<QTreeWidget *>("headingOutline");
 req(out2&&!out2->isVisible(),"normal mode outline optional hidden default");
 for(auto*a:d2.findChildren<QAction*>())if(a->text()=="大纲"){a->trigger();break;}
  app.processEvents();req(out2->isVisible(),"normal mode outline can be enabled");
 verifyEdge(d2);
 {
   const auto txt=data.filePath("another.txt");
   req(MdStore::writeBytes(txt,"# Text"),"create txt");
   Diary other(dir,txt);
   req(other.start(),"open txt");
   other.show();
   app.processEvents();
   req(!other.findChild<QTreeWidget *>("headingOutline")->isVisible() && out2->isVisible(),
       "TXT uses MD sidebar settings while normal window stays visible");
   other.close();
 }
 Editor *editor = nullptr;
 for (auto *widget : d2.findChildren<QWidget *>())
   if ((editor = dynamic_cast<Editor *>(widget))) break;
 req(editor, "editor");
 const QString nested = "# A\n\n### Duplicate\n\n#### Nested\n\n## Duplicate\n\n### Child\n\n# B\n";
 editor->load(nested, {});
 req(out2->topLevelItemCount() == 2 && !out2->topLevelItem(0)->isExpanded() &&
     out2->topLevelItem(0)->childCount() == 2, "new document respects default and skipped levels");
 auto *first = out2->topLevelItem(0);
 first->setExpanded(true);
 first->child(1)->setExpanded(true);
 auto *body = d2.findChild<QTextEdit *>();
 QTextCursor cursor(body->document());
 cursor.movePosition(QTextCursor::EndOfBlock);
 cursor.insertText(" renamed");
 QTest::qWait(250);
 first = out2->topLevelItem(0);
 req(first->text(0) == "A renamed" && first->isExpanded() &&
     !first->child(0)->isExpanded() && first->child(1)->isExpanded(), "preserve independent folds on edit");
 for (auto *action : d2.findChildren<QAction *>())
   if (action->text() == "默认展开") action->trigger();
 editor->load(nested, {});
 req(out2->topLevelItem(0)->isExpanded() && out2->topLevelItem(0)->child(0)->isExpanded() &&
     preferences().value("outlineExpanded").toBool(), "restore expanded default");
 auto *split=d2.findChild<QSplitter*>("outlineSplit");
 split->setSizes({225,500});
 app.processEvents();
 verifyEdge(d2);
 std::cerr<<"ok\n";return 0;
}
