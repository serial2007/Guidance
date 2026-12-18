#define main appMain
#include "main.cpp"
#undef main
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 const TestFonts fonts;fonts.apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("1. 第一项\n2. 第二项\n\n- 项目\n","");page->reflowLayout();app.processEvents();
 int dec=0,bul=0;
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
   if(!b.textList())continue;
   auto style=b.textList()->format().style();auto cf=QTextCursor(b).blockCharFormat();
   std::cerr<<"list text=["<<b.text().toStdString()<<"] style="<<int(style)<<" markerFont="<<cf.fontFamilies().toStringList().join(",").toStdString()<<" auto="<<cf.property(FontMeta::AutoFamily).toBool()<<"\n";
   if(style==QTextListFormat::ListDecimal){dec++;req(cf.fontFamilies().toStringList()==QStringList{fonts.latin},"decimal marker Latin");req(cf.property(FontMeta::AutoFamily).toBool(),"decimal marker auto");}
   if(style==QTextListFormat::ListDisc){bul++;req(cf.fontFamilies().toStringList()==QStringList{fonts.primary},"bullet marker primary");}
 }
  req(dec==2&&bul==1,"list block counts");
  auto *ol = findAction(&d, "有序列表"), *ul = findAction(&d, "无序列表");
  auto *bar = d.findChild<QToolBar *>("formatToolbar");
  req(ol && ul && bar, "list commands");
  auto *ordered = qobject_cast<QToolButton *>(bar->widgetForAction(ol));
  auto *unordered = qobject_cast<QToolButton *>(bar->widgetForAction(ul));
  auto state = [&](bool numbered, bool bullets) {
    app.processEvents();
    req(ordered && unordered && ordered->isChecked() == numbered &&
        unordered->isChecked() == bullets, "list buttons match current paragraphs");
  };
  state(true, false);
  auto items = page->document()->find("项目");
  page->setTextCursor(items);
  state(false, true);
  items.setPosition(0, QTextCursor::KeepAnchor);
  page->setTextCursor(items);
  state(true, false); // Ends at the start of the first bullet.
  items.setPosition(page->document()->characterCount() - 1);
  items.setPosition(0, QTextCursor::KeepAnchor);
  page->setTextCursor(items);
  state(false, false);
 // Enter creates a new list item with the same marker font.
 QTextBlock first=page->document()->begin();QTextCursor c(first);c.movePosition(QTextCursor::EndOfBlock);page->setTextCursor(c);page->setFocus();app.processEvents();
 QTest::keyClick(page,Qt::Key_Return);app.processEvents();
 QTextBlock nb=page->textCursor().block();
 auto ncf=QTextCursor(nb).blockCharFormat();
 std::cerr<<"after enter list="<<(nb.textList()!=nullptr)<<" markerFont="<<ncf.fontFamilies().toStringList().join(",").toStdString()<<" auto="<<ncf.property(FontMeta::AutoFamily).toBool()<<"\n";
  req(nb.textList()!=nullptr,"enter keeps list");
  state(true, false);
 req(ncf.fontFamilies().toStringList()==QStringList{fonts.latin},"new item marker inherits Latin font");
 for(QChar ch:QString("新项")){QKeyEvent press(QEvent::KeyPress,0,Qt::NoModifier,QString(ch));QApplication::sendEvent(page,&press);app.processEvents();}app.processEvents();
 bool typed=false;for(auto it=nb.begin();!it.atEnd();++it){if(it.fragment().text().contains("新")){typed=true;req(it.fragment().charFormat().fontFamilies().toStringList()==QStringList{fonts.primary},"typed Chinese gets primary font");}}
 req(typed,"typed text exists");
 // toolbar list creation
 ed->load("测试\n","");page->reflowLayout();app.processEvents();
  state(false, false);
  QTextCursor tc(page->document()->begin());page->setTextCursor(tc);ol->trigger();
  state(true, false);
 QTextBlock lb=page->document()->begin();req(lb.textList()&&lb.textList()->format().style()==QTextListFormat::ListDecimal,"toolbar creates decimal list");
 std::cerr<<"toolbar markerFont="<<QTextCursor(lb).blockCharFormat().fontFamilies().toStringList().join(",").toStdString()<<"\n";
  req(QTextCursor(lb).blockCharFormat().fontFamilies().toStringList()==QStringList{fonts.latin},"toolbar decimal marker Latin");
  unordered->click();
  state(false, true);
  unordered->click();
  state(false, false);
  req(!page->textCursor().currentList(), "click checked button removes list");
  page->undoWithCursor();
  state(false, true);
  page->redoWithCursor();
  state(false, false);
  ed->load("```sh\necho hello\n```", {});
  ol->trigger();
  state(false, false);
  req(Markdown::code(page->textCursor().block()), "blocked command keeps code");
  ed->loadFile("- [ ] first\n  - [x] nested\n- ordinary\n- [ ] " +
               QStringLiteral("wrapped ").repeated(60), {});
  page->reflowLayout();
  app.processEvents();
  using Mark = QTextBlockFormat::MarkerType;
  const auto firstTask = page->document()->find("first").block();
  const auto nested = page->document()->find("nested").block();
  const auto ordinary = page->document()->find("ordinary").block();
  const auto wrapped = page->document()->find("wrapped").block();
  auto start = [&](QTextBlock b) { return page->cursorRect(QTextCursor(b)); };
  auto click = [&](QPoint p) {
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, p);
  };
  req(firstTask.blockFormat().marker() == Mark::Unchecked &&
      nested.blockFormat().marker() == Mark::Checked, "load task markers");
  const QPoint edge = start(firstTask).topLeft() + QPoint(-22, 1);
  click(edge);
  req(firstTask.blockFormat().marker() == Mark::Checked &&
      Markdown::write(page->document()).contains("[x] first"), "click outer edge checks task");
  const QPoint box = start(nested).center() - QPoint(10, 0);
  auto *view = page->viewport();
  QMouseEvent move(QEvent::MouseMove, box, view->mapToGlobal(box), Qt::NoButton, Qt::NoButton, {});
  app.sendEvent(view, &move);
  req(page->viewport()->cursor().shape() == Qt::PointingHandCursor, "task hover");
  QTest::mousePress(view, Qt::LeftButton, Qt::NoModifier, box);
  QTest::mouseRelease(view, Qt::LeftButton, Qt::NoModifier, edge);
  req(firstTask.blockFormat().marker() == Mark::Checked &&
      nested.blockFormat().marker() == Mark::Checked, "release on another task cancels click");
  click(box);
  req(nested.blockFormat().marker() == Mark::Unchecked, "uncheck nested task");
  QTest::mouseDClick(view, Qt::LeftButton, Qt::NoModifier, box);
  QTest::mouseRelease(view, Qt::LeftButton, Qt::NoModifier, box);
  req(nested.blockFormat().marker() == Mark::Checked && !page->textCursor().hasSelection(),
      "second press in a double click toggles immediately");
  click(box);
  req(nested.blockFormat().marker() == Mark::Unchecked, "third rapid click toggles again");
  click(start(nested).center() + QPoint(3, 0));
  click(start(ordinary).center() - QPoint(10, 0));
  req(wrapped.layout()->lineCount() > 1, "task wraps");
  click(start(wrapped).center() + QPoint(-10, start(wrapped).height()));
  req(nested.blockFormat().marker() == Mark::Unchecked &&
      ordinary.blockFormat().marker() == Mark::NoMarker &&
      wrapped.blockFormat().marker() == Mark::Unchecked, "ignore text, bullets and continuation lines");
  page->undoWithCursor();
  req(page->document()->find("nested").block().blockFormat().marker() == Mark::Checked,
      "undo task click");
 // default formatting Markdown export should use Markdown syntax without CSS spans
 ed->load("# 标题\n\n**粗体** 和 *斜体* 以及 ~~删除~~ 和 `code`\n\n1. 一项\n2. 二项\n\n- 无序号\n","");page->reflowLayout();app.processEvents();
 QString md=Markdown::write(page->document());
 std::cerr<<"default markdown output:\n"<<md.toStdString()<<"\n";
 req(!md.contains("style="),"default export has no css style");
 req(!md.contains("<span"),"default export has no css span");
 req(md.contains("# 标题")&&md.contains("**粗体**")&&md.contains("*斜体*")&&md.contains("~~删除~~"),"default export uses markdown syntax");
 req(md.contains("1. 一项")||md.contains("1.  一项"),"default export numbered list markdown");
 std::cerr<<"ok\n";return 0;
}
