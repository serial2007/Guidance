#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace list_marker_product_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QAction*findAction(QObject*root,const QString&text){for(auto*a:root->findChildren<QAction*>())if(a->text()==text)return a;return nullptr;}
static void taskWriteback(QApplication &app, Editor *editor, WritingPage *page, QToolButton *button) {
  using Mark = QTextBlockFormat::MarkerType;
  enum class Input { Mouse, Button, Space };
  auto open = [&](const QString &text, int row) {
    editor->loadFile(text, {});
    page->setFocus();
    editor->setEditingCursor(QTextCursor(page->document()->findBlockByNumber(row)));
    app.processEvents();
  };
  auto toggle = [&](Input input, int row, Mark expected) {
    const auto b = page->document()->findBlockByNumber(row);
    if (input == Input::Mouse) {
      const auto box = page->cursorRect(QTextCursor(b)).center() - QPoint(10, 0);
      req(page->viewport()->rect().contains(box), "task must be visible for a mouse click");
      QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, box);
    } else if (input == Input::Button) {
      button->click();
    } else {
      button->setFocus();
      QTest::keyClick(button, Qt::Key_Space);
    }
    app.processEvents();
    req(b.blockFormat().marker() == expected, "task gesture changed the wrong marker");
  };
  auto save = [&](const QString &expected, const char *operation) {
    LayoutTrace::Sample work;
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    const auto version = editor->fileVersion();
    req(!editor->hasPendingEdits(), "task change still pending after save");
    const auto bytes = version.encode(QStringConverter::Utf8, false);
    if (!bytes || bytes->bytes() != expected.toUtf8() || work.clones || work.parse)
      qWarning() << operation << "clones" << work.clones << "parse ns" << work.parse
                 << "expected" << expected.toUtf8().left(160)
                 << "actual" << (bytes ? bytes->bytes().left(160) : QByteArray());
    req(bytes && bytes->bytes() == expected.toUtf8(), operation);
    req(!work.clones && !work.parse, "task marker save rebuilt the document");
  };
  auto replay = [&](bool redo) {
    QTest::keyClick(page, redo ? Qt::Key_Y : Qt::Key_Z, Qt::ControlModifier);
    app.processEvents();
  };
  // The marker occupies no visible text units. Neither the following line
  // ending nor the neighbouring marker is part of a checkbox operation.
  for (auto input : {Input::Mouse, Input::Button, Input::Space}) {
    for (bool empty : {false, true}) {
      const auto original = empty ? QStringLiteral("- [ ] first\r\n- [ ] \n- [X] last\r\n")
                                  : QStringLiteral("- [ ] first\n  - [ ]   nested\r\n- [X] last\n");
      auto checked = original;
      checked[checked.indexOf("[ ]", original.indexOf('\n'))+1] = u'x';
      open(original, 1);
      toggle(input, 1, Mark::Checked);
      save(checked, "task check changed spacing, line endings or a neighbour");
      replay(false);
      save(original, "undo after saving a task");
      replay(true);
      save(checked, "redo across a saved undo");
      if (input == Input::Mouse) {
        toggle(input, 1, Mark::Unchecked);
        save(original, "uncheck must restore the item without changing its neighbours");
      }
    }
  }
  const auto upper = QStringLiteral("  *   [X]   first \n  *   [X]   other\n");
  open(upper, 0);
  toggle(Input::Mouse, 0, Mark::Unchecked);
  save(QString(upper).replace("[X]   first", "[ ]   first"), "uncheck an uppercase marker");
  replay(false);
  save(upper, "undo must recover the original uppercase X");

  // A marker change and a new sibling have adjacent body coordinates.
  // The distant cell has a separate owner, even with no final newline.
  const auto table = QStringLiteral("| A | B |\n|---|---|\n| abc | xyz |");
  open("- [ ] first\n- [ ] second\n\n" + table, 0);
  toggle(Input::Mouse, 0, Mark::Checked);
  QTextCursor end(page->document()->begin());
  end.movePosition(QTextCursor::EndOfBlock);
  editor->setEditingCursor(end);
  QTest::keyClick(page, Qt::Key_Return);
  QTest::keyClick(page, Qt::Key_N);
  app.processEvents();
  const auto tables = Markdown::tables(page->document());
  req(tables.size() == 1, "task split displaced the table");
  editor->setEditingCursor(tables.first()->cellAt(1, 0).lastCursorPosition());
  QTest::keyClick(page, Qt::Key_Q);
  app.processEvents();
  const auto list = QStringLiteral("- [x] first\n- [ ] n\n- [ ] second\n\n");
  const auto changed = list + QString(table).replace("abc", "abcq");
  save(changed, "task, sibling and cell must keep separate source ranges");
  replay(false);
  save(list + table, "undo only the final cell edit");
  replay(true);
  save(changed, "redo only the final cell edit");
}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 const TestFonts fonts;fonts.apply();preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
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
  for (auto *button : {ordered, unordered}) {
    ed->load("", {});
    page->setFocus();
    QTest::keyClick(page, Qt::Key_Tab);
    button->click();
    auto verify = [&] {
      const auto b = page->document()->begin();
      req(b.textList() && b.textList()->format().indent() == 2 &&
          b.blockFormat().indent() == 0 && !b.text().startsWith('\t'), "tab indents the list marker");
    };
    verify();
    const auto prefix = button == ordered ? "\t1. " : "\t- ";
    const auto empty = Markdown::write(page->document(), true);
    req(empty.startsWith(prefix), "empty item retains leading tab");
    page->undoWithCursor();
    req(!page->textCursor().currentList() && page->toPlainText() == "\t", "undo restores literal tab");
    page->redoWithCursor();
    verify();
    QTest::keyClicks(page, "one");
    QTest::keyClick(page, Qt::Key_Return);
    QTest::keyClicks(page, "two");
    const auto saved = ed->currentMarkdown();
    req(saved.startsWith(prefix) && saved.contains(button == ordered ? "\n\t2. " : "\n\t- two") &&
        !saved.contains("style=") && saved.count('\t') == 2, "save one real tab before each marker");
    const auto rich = RichDocument::write(page->document());
    for (const auto &cache : {QString(), rich}) {
      ed->load(saved, cache);
      verify();
      req(page->toPlainText() == "one\ntwo" && Markdown::write(page->document(), true) == saved,
          "ordered and unordered tab lists reopen without relying on CSS");
    }
    ed->load(empty, {});
    verify();
  }
  ed->load("", {});
  page->setPlainText("top\n\tone\n\t\ttwo\n\tthree\nend");
  page->selectAll();
  unordered->click();
  const auto hierarchy = QStringLiteral("- top\n\t- one\n\t\t- two\n\t- three\n- end\n");
  req(Markdown::write(page->document()) == hierarchy, "selected lines retain individual depths");
  ed->load(hierarchy, {});
  req(Markdown::write(page->document()) == hierarchy, "nested tabs round trip");
  auto tab = [](auto *view, bool back = false) {
    QTest::keyClick(view, Qt::Key_Tab, back ? Qt::ShiftModifier : Qt::NoModifier);
  };
  page->setTextCursor(page->document()->find("two"));
  tab(page, true);
  req(Markdown::write(page->document()).contains("\n\t- two\n"), "outdent one nested item");
  tab(page);
  req(Markdown::write(page->document()) == hierarchy, "reindent one nested item");
  const QString plain = "first\nsecond\nthird";
  const QString indented = "\tfirst\n\tsecond\nthird";
  auto indentLines = [&](auto *view) {
    ed->load(plain, {});
    view->setFocus();
    QTextCursor range(view->document()->findBlockByNumber(2));
    range.setPosition(0, QTextCursor::KeepAnchor);
    view->setTextCursor(range);
    tab(view);
    req(view->toPlainText() == indented && ed->currentMarkdown() == indented,
        "reverse selection excludes the next paragraph and saves literal tabs");
    tab(view, true);
    req(view->toPlainText() == plain && ed->currentMarkdown() == plain, "Shift+Tab removes one level");
    view->moveCursor(QTextCursor::Start);
    tab(view);
    tab(view);
    req(ed->currentMarkdown() == "\t\t" + plain, "two literal tabs");
    tab(view, true);
    req(ed->currentMarkdown() == "\t" + plain, "one level remains");
  };
  indentLines(page);
  ed->load("", {});
  tab(page);
  QTest::keyClicks(page, "- [x] done");
  req(ed->currentMarkdown().startsWith("\t- [x] done"), "Tab before a typed task marker");
  ed->load(indented, {});
  req(page->toPlainText() == indented && Markdown::bodyLine(page->document()->begin()) &&
      Markdown::write(page->document(), true) == indented, "body tabs survive Markdown reload");
  ed->showSource(true);
  indentLines(ed->findChild<QMarkdownTextEdit *>());
  ed->showSource(false);
  req(page->toPlainText() == "\t" + plain, "source tab returns to a body paragraph");
  ed->load("```\n\t- literal\n\t1. literal\n```", {});
  req(!page->document()->begin().textList() && Markdown::code(page->document()->begin()) &&
      page->toPlainText().trimmed().startsWith("- literal"), "fence protects literal tab markers");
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
  auto *insert = d.findChild<QToolBar *>("insertToolbar");
  auto *task = findAction(&d, "任务列表：待办 / 完成 / 普通列表");
  req(insert && task, "task command");
  auto *taskButton = qobject_cast<QToolButton *>(insert->widgetForAction(task));
  auto taskState = [&](bool on) {
    app.processEvents();
    req(taskButton && !taskButton->isDown() && taskButton->isChecked() == on,
        "task button matches only actual tasks");
  };
  page->setTextCursor(QTextCursor(firstTask));
  taskState(true);
  page->setTextCursor(QTextCursor(nested));
  taskState(true);
  page->setTextCursor(QTextCursor(ordinary));
  taskState(false);
  QTextCursor range(ordinary);
  range.setPosition(firstTask.position(), QTextCursor::KeepAnchor);
  page->setTextCursor(range);
  taskState(true);
  range.setPosition(ordinary.position() + 1);
  range.setPosition(firstTask.position(), QTextCursor::KeepAnchor);
  page->setTextCursor(range);
  taskState(false);
  page->setTextCursor(QTextCursor(firstTask));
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
  ed->load("body\nnext", {});
  taskState(false);
  for (auto marker : {Mark::Unchecked, Mark::Checked, Mark::NoMarker}) {
    taskButton->click();
    taskState(marker != Mark::NoMarker);
    req(page->textCursor().blockFormat().marker() == marker, "task cycle");
  }
  page->undoWithCursor();
  taskState(true);
  page->redoWithCursor();
  taskState(false);
  taskButton->click();
  unordered->click();
  taskState(false);
  req(!page->textCursor().currentList() && page->textCursor().blockFormat().marker() == Mark::NoMarker,
      "removing the list clears its task marker");
  unordered->click();
  taskState(false);
  req(page->textCursor().blockFormat().marker() == Mark::NoMarker, "ordinary bullet does not revive task");
  taskWriteback(app, ed, page, taskButton);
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
} // namespace list_marker_product_probe
