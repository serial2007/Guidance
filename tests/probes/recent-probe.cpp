#include "tests/probe.h"
#include <QtTest/QTest>
#include "tests/testfonts.h"

namespace recent_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}
class StartupWatcher : public QObject {
  bool eventFilter(QObject *object, QEvent *event) override {
    if (event->type() == QEvent::Show)
      if (auto *bar = qobject_cast<QToolBar *>(object))
        check(!bar->isWindow(), "toolbar shown as a window during startup");
    return false;
  }
};
static QByteArray readFile(const QString &name) {
  QFile file(name);
  check(file.open(QIODevice::ReadOnly), "read file");
  return file.readAll();
}
static QAction *action(QObject &d, QString name) {
  for (auto *act : d.findChildren<QAction *>())
    if (act->text()==name)
      return act;
  fprintf(stderr, "missing %s\n", qPrintable(name));
  std::exit(1);
}
static QPoint point(QTextEdit *page, const QString &text) {
  auto hit = page->document()->find(text);
  check(!hit.isNull(), "link text present");
  hit.setPosition(hit.selectionStart()+1);
  return page->cursorRect(hit).center();
}
static void click(QTextEdit *page, const QString &text, Qt::KeyboardModifiers mods = {}) {
  auto pos = point(page, text);
  check(!page->anchorAt(pos).isEmpty(), "real Markdown hyperlink");
  QTest::mouseClick(page->viewport(),Qt::LeftButton,mods,pos);
  QApplication::processEvents();
}
static void saveAs(NotebookWindow &d, const QString &file) {
  QTimer::singleShot(0,&d,[file] {
    auto *dialog = qobject_cast<QFileDialog *>(QApplication::activeModalWidget());
    check(dialog && dialog->acceptMode()==QFileDialog::AcceptSave,"save as dialog");
    dialog->setDirectory(QFileInfo(file).absolutePath());
    for (auto *view:dialog->findChildren<QAbstractItemView *>())
      if (qobject_cast<QFileSystemModel *>(view->model()))
        view->clearSelection();
    dialog->selectFile(file);
    dialog->findChild<QLineEdit *>("fileNameEdit")->setText(QFileInfo(file).fileName());
    const auto target=dialog->selectedFiles().value(0);
    if (target!=file)
      fprintf(stderr,"save as selected [%s] expected [%s]\n",qPrintable(target),qPrintable(file));
    check(target==file,"save as selected destination");
    QMetaObject::invokeMethod(dialog,"accept");
  });
  action(d,"另存为…")->trigger();
  check(QFile::exists(file),"saved a copy");
}
int run(int argc,char **argv) {
  QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc,argv);
  const TestFonts fonts;
  fonts.apply();
#ifdef Q_OS_WIN
  check(RecentFiles::displayPath("C:/Users/Chen/notes/ans.md","C:/Users/Chen") ==
            R"(C:\Users\Chen\notes\ans.md)" &&
        RecentFiles::displayPath(R"(C:\Users\Chen\笔记 1.md)",R"(C:\Users\chen\)") ==
            R"(C:\Users\Chen\笔记 1.md)" &&
        RecentFiles::displayPath("C:/User/notes/ans.md","C:/Users/chen") ==
            R"(C:\User\notes\ans.md)" &&
        RecentFiles::displayPath("//server/share/notes.md","//server/share") ==
            R"(\\server\share\notes.md)", "full Windows drive and UNC paths");
#else
  check(RecentFiles::displayPath("/home/chen/notes/ans.md","/home/chen/") == "~/notes/ans.md" &&
        RecentFiles::displayPath("/home/chen2/notes/ans.md","/home/chen") == "/home/chen2/notes/ans.md",
        "shorten home at directory boundary only");
#endif
  QTimer::singleShot(16000,&app,[] {
    if(auto *modal=QApplication::activeModalWidget()) {
      fprintf(stderr,"modal: %s\n",qPrintable(modal->windowTitle()));
      if(auto *dialog=qobject_cast<QFileDialog *>(modal))
        fprintf(stderr,"file: %s\n",qPrintable(dialog->selectedFiles().value(0)));
    }
    check(false,"unexpected modal");
  });
  QTemporaryDir root;
  dataDirectory()=root.path();
  preferences().setValue("navigation",false);
  preferences().setValue("pureMarkdown",false);
  const auto doc = root.filePath("测试 [a]_.md");
  const auto copy = root.filePath("copy.md");
  check(MdStore::writeBytes(doc,"# Original\n\nbody"),"fixture");
  {
    // A temporary underline on the recent list used to outlive its document.
    QTemporaryDir store;
    const auto old = store.filePath("我的的笔记.md");
    const auto target = store.filePath("ans.md");
    const auto fixture = qEnvironmentVariable("GUIDANCE_RECENT_FIXTURE");
    const auto bytes = fixture.isEmpty() ? QByteArray("# Test\n\n$x(t)$\n\n$$X(s)=1$$\n")
                                         : readFile(fixture);
    check(MdStore::writeBytes(old, "before") && MdStore::writeBytes(target, bytes), "recent files");
    const auto index = store.filePath("notebook.json");
    RecentFiles(preferences(), index).visitFile(target, index);
    NotebookWindow d(store.path(),old);
    check(d.start(), "open old file");
    d.resize(1450,780);
    d.show();
    auto *clock=d.findChild<QToolButton*>("recentFilesButton");
    check(clock && clock->isVisible() && clock->toolButtonStyle()==Qt::ToolButtonIconOnly &&
          !clock->icon().isNull() && clock->accessibleName()=="最近的文件", "recent clock");
    auto *page=d.findChild<QTextEdit *>();
    page->setTextCursor(page->document()->find("fore"));
    clock->click();
    app.processEvents();
    check(page->toPlainText().contains("ans.md"), "clock opens recent files");
    QTest::keyClick(page, Qt::Key_Right);
    clock->click();
    app.processEvents();
    check(page->toPlainText()=="before" && page->textCursor().selectedText()=="fore",
          "second click skips recent-page cursor moves and restores original selection");
    clock->click();
    app.processEvents();
    QTextEdit::ExtraSelection issue;
    issue.cursor = page->document()->find("的的");
    issue.format.setUnderlineStyle(QTextCharFormat::WaveUnderline);
    check(!issue.cursor.isNull(), "recent list has text to underline");
    page->setExtraSelections({issue});
    issue.cursor = {};
    QPointer<QTextDocument> recent = page->document();
    click(page,"ans.md");
    check(d.windowTitle().contains("ans.md") && page->extraSelections().isEmpty(),
          "switch releases previous selection cursors");
    QCoreApplication::sendPostedEvents(nullptr, QEvent::DeferredDelete);
    check(!recent, "old document released");
    for (const auto &issue : page->extraSelections())
      check(issue.cursor.document() == page->document(), "selection targets current document");
    check(readFile(target)==bytes, "opening a recent document preserves its bytes");
    check(d.close(), "close recent test");
  }
  {
    StartupWatcher watcher;
    app.installEventFilter(&watcher);
    NotebookWindow d(root.path());
    check(d.start(),"start");
    app.removeEventFilter(&watcher);
    QTimer::singleShot(0, &d, [] {
      auto *dialog = qobject_cast<QFileDialog *>(QApplication::activeModalWidget());
      check(dialog && dialog->windowTitle() == "打开", "open dialog caption");
      dialog->reject();
    });
    action(d, "打开…")->trigger();
    d.resize(1500,780);
    d.show();
    app.processEvents();
    auto *page = d.findChild<QTextEdit *>();
    {
      QTextEdit *links=page;
      Markdown::read(links->document(), "[example](https://example.org) plain");
      links->setFocus();
      app.processEvents();
      auto *view=links->viewport();
      auto hover = [&](const QString &label) {
        const auto pos = point(links, label);
        QTest::mouseMove(view, pos);
        QMouseEvent move(QEvent::MouseMove, pos, view->mapToGlobal(pos), Qt::NoButton, Qt::NoButton, {});
        app.sendEvent(view, &move);
      };
      auto *ctrlLinks=action(d,"按住 Ctrl 单击打开超链接");
      check(!ctrlLinks->isChecked(),"Ctrl requirement defaults off");
      ctrlLinks->trigger();
      hover("example");
      check(view->cursor().shape()==Qt::IBeamCursor,"editable link with Ctrl required");
      auto *status = d.findChild<QLabel *>("editorStatus");
      check(status && status->text().contains("字符    https://example.org"),"hover URL after count");
      QTest::keyPress(links,Qt::Key_Control);
      check(view->cursor().shape()==Qt::PointingHandCursor,"stationary Ctrl over ordinary link");
      QTest::keyRelease(links,Qt::Key_Control);
      check(view->cursor().shape()==Qt::IBeamCursor,"stationary Ctrl release restores caret");
      hover("plain");
      check(!status->text().contains("example.org"),"clear location outside link");
      links->clear();
    }
    Tree *tree=nullptr;
    Branch *branch=nullptr;
    for(auto *v:d.findChildren<QTreeWidget *>()) {
      if(auto *t=dynamic_cast<Tree *>(v))tree=t;
      if(auto *b=dynamic_cast<Branch *>(v))branch=b;
    }
    check(tree && branch && tree->isHeaderHidden() && tree->topLevelItem(0)==tree->recentPage &&
          tree->recentPage->text(0)=="最近的文件" && !(tree->recentPage->flags() & Qt::ItemIsEditable),
          "recent page is the first tree row");
    auto firstInk=[](QWidget *view, QRect area) {
      const auto image=view->grab(area).toImage();
      for(int x=0;x<image.width();++x)
        for(int y=0;y<image.height();++y)
          if(qGray(image.pixel(x,y))<130) return x;
      return -1;
    };
    tree->clearSelection();
    app.processEvents();
    const auto pinned=tree->visualItemRect(tree->recentPage);
    const auto first=tree->visualItemRect(tree->entryAt(0));
    check(pinned.left()==first.left() && pinned.height()==first.height() &&
          pinned.bottom()+1==first.top(), "same row geometry without a header gap");
    const auto pinnedX=firstInk(tree->viewport(),pinned);
    const auto rowX=firstInk(tree->viewport(),first);
    fprintf(stderr,"tree starts header=%d item=%d\n",pinnedX,rowX);
    if(qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
      tree->grab().save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS")+"/recent-tree.png");
    check(pinnedX>=0 && pinnedX==rowX,
          "pinned and ordinary titles start on the same pixel");
    auto *owner=new Entry(tree->invisibleRootItem(),"公开");
    auto *child=new Entry(nullptr,"LongName中文");
    branch->appendEntry(owner,child);
    tree->setCurrentItem(owner);
    branch->selectItem(child);
    page->insertPlainText("childBody");
    auto *clock=d.findChild<QToolButton*>("recentFilesButton");
    page->setTextCursor(page->document()->find("Body"));
    clock->click();
    clock->click();
    check(branch->current()==child && page->textCursor().selectedText()=="Body",
          "clock returns to the selected entry and its position");
    auto *privateItem=new Entry(nullptr,"secret");
    auto *desc=new Entry(nullptr,"hiddenChild");
    privateItem->setData(0,Private,true);
    branch->appendEntry(owner,privateItem);
    branch->appendEntry(owner,desc,privateItem);
    action(d,"私密视图")->trigger();
    branch->selectItem(desc);
    auto *ancestor=new Entry(tree->invisibleRootItem(),"privateAncestor");
    auto *nested=new Entry(ancestor,"privateOwner");
    ancestor->setData(0,Private,true);
    auto *hidden=new Entry(nullptr,"hiddenByOwner");
    branch->appendEntry(nested,hidden);
    tree->setCurrentItem(nested);
    branch->selectItem(hidden);
    action(d,"保存")->trigger();
    tree->sortAbout();
    check(tree->topLevelItem(0)==tree->recentPage &&
          !readFile(root.filePath("notebook.json")).contains("最近的文件"), "first after sort, excluded from storage");
    QTest::mouseClick(tree->viewport(),Qt::LeftButton,{},tree->visualItemRect(tree->recentPage).center());
    app.processEvents();
    action(d,"私密视图")->trigger();
    const auto body=page->toPlainText();
    fprintf(stderr,"%s\n",qPrintable(body));
    check(body.contains("公开/LongName中文") && body.count("LongName中文")==1 &&
          !body.contains("hidden") && !body.contains("private") &&
          !body.contains("secret"), "no private descendants or owners");
    for (const auto &label : {"LongName", "中文", "删除", "固定"}) {
      const auto format = page->document()->find(label).charFormat();
      const bool latin = QString(label) == "LongName";
      check(format.boolProperty(FontMeta::AutoFamily) &&
            format.fontFamilies().toStringList() == QStringList{latin ? fonts.latin : fonts.primary},
            "recent links follow the document's default script fonts");
      if (latin)
        check(format.foreground().color() == Qt::black, "black path text");
    }
    for (auto label:{"LongName中文","删除","固定"}) {
      const auto pos=point(page,label);
      check(page->viewport()->rect().contains(pos) && (QString(label) == "LongName中文"
            ? page->anchorAt(pos).startsWith("main/") : page->anchorAt(pos).startsWith("guidance:")),
            "recent target in view");
      auto *view=page->viewport();
      QMouseEvent hover(QEvent::MouseMove,pos,view->mapToGlobal(pos),Qt::NoButton,Qt::NoButton,{});
      app.sendEvent(view,&hover);
      check(page->viewport()->cursor().shape()==Qt::PointingHandCursor,"recent links need no Ctrl");
      const auto status = d.findChild<QLabel *>("editorStatus")->text();
      check(!status.contains("guidance:") &&
            status.contains("公开/LongName中文") == (QString(label) == "LongName中文"),
            "hover shows public location only for open links");
    }
    check(!action(d,"词条")->isEnabled() && tree->currentItem()==tree->recentPage &&
          !branch->owner() && !action(*tree,"删除图鉴")->isEnabled(), "temporary row has no children or delete");
    check(!action(d,"Markdown")->isChecked() && !preferences().value("pureMarkdown").toBool(),
          "recent does not enable Markdown");
    auto table=Markdown::tables(page->document()).value(0);
    check(table && table->rows()>=2 && table->format().border()==0,"borderless aligned list");
    check(page->cursorRect(table->cellAt(0,0).firstCursorPosition()).top()>=6,"space above the first row");
    for (int col:{1,2})
      check(page->cursorRect(table->cellAt(0,col).firstCursorPosition()).left() ==
            page->cursorRect(table->cellAt(1,col).firstCursorPosition()).left(),"aligned link columns");
    if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
      d.grab().save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS")+"/recent.png");
    click(page,"删除",Qt::ControlModifier);
    check(!page->toPlainText().contains("LongName中文") && branch->entries(owner).contains(child),
          "delete only removes history");
    tree->setCurrentItem(owner);
    branch->selectItem(child);
    action(d,"最近的文件")->trigger();
    app.processEvents();
    click(page,"固定");
    check(page->toPlainText().contains("取消固定"),"pinned");
    check(!action(d,"Markdown")->isChecked(),"refresh does not change editing mode");
    click(page,"LongName中文",Qt::ControlModifier);
    check(branch->current()==child && page->toPlainText()=="childBody","ctrl click opens child");
    check(page->viewport()->cursor().shape()==Qt::IBeamCursor,"no hand after leaving recent page");
    check(!action(d,"Markdown")->isChecked(),"return to library formatting");
    child->setText(0,"Renamed");
    check(!d.windowTitle().contains("最近的文件"), "left recent page");
    action(d,"保存")->trigger();
    action(d,"最近的文件")->trigger();
    check(page->toPlainText().contains("Renamed") && page->toPlainText().contains("取消固定"),
          "rename preserves pin");
    action(d,"源码")->trigger();
    auto *source=d.findChild<QMarkdownTextEdit *>();
    check(source->isVisible() && source->toPlainText().contains("guidance:pin/") &&
          source->toPlainText().contains("](main/公开/Renamed.md)") &&
          !source->toPlainText().contains("guidance:open/"),"portable page link in editable source");
    source->moveCursor(QTextCursor::End);
    source->insertPlainText("\n\nmanual edits");
    saveAs(d,root.filePath("recent.md"));
    check(readFile(root.filePath("recent.md")).contains("manual edits"),"save as keeps edits");
    check(d.close(),"close transient page");
    check(!readFile(root.filePath("notebook.json")).contains("manual edits"),"not persisted");
  }
  {
    NotebookWindow d(root.path());
    check(d.start(),"reopen");
    d.show();
    app.processEvents();
    auto *page=d.findChild<QTextEdit *>();
    check(d.windowTitle().contains("最近的文件") && page->toPlainText().contains("取消固定") &&
          !page->toPlainText().contains("manual edits") && !action(d,"Markdown")->isChecked(),
          "restore recent page and pins without changing editing mode");
    click(page,"Renamed");
    check(page->toPlainText()=="childBody","open after restart");
    d.close();
  }
  {
    preferences().setValue("firstColumnVisible",true);
    NotebookWindow preview(root.path(),doc);
    check(preview.start(),"start preview");
    preview.show();
    action(preview,"最近的文件")->trigger();
    app.processEvents();
    Tree *tree = nullptr;
    Branch *branch = nullptr;
    for (auto *view : preview.findChildren<QTreeWidget *>()) {
      if (auto *t=dynamic_cast<Tree *>(view)) tree=t;
      if (auto *b=dynamic_cast<Branch *>(view)) branch=b;
    }
    auto *item = tree->findItems("公开",Qt::MatchExactly).value(0);
    check(item && branch->entries(item).isEmpty(), "preview contains only titles");
    QTest::mouseClick(tree->viewport(), Qt::LeftButton, {}, tree->visualItemRect(item).center());
    app.processEvents();
    auto *selected = tree->currentItem();
    check(selected && selected->text(0)=="公开" && branch->owner()==selected &&
          !branch->entries(selected).isEmpty() &&
          branch->entries(selected).first()->data(0,Body).toString()=="childBody" &&
          !tree->findItems("privateAncestor",Qt::MatchExactly).first()->isExpanded(),
          "preview click loads actual entry and keeps private folders collapsed");
    check(preview.close(),"close preview");
  }
  {
    preferences().setValue("secondColumnVisible",false);
    preferences().setValue("outlineWidth",190);
    preferences().setValue("markdownOutlineWidth",280);
    NotebookWindow d(root.path(),doc);
    check(d.start(),"file mode");
    d.setMinimumSize(1440,770);
    d.show();
    app.processEvents();
    auto *page=d.findChild<QTextEdit *>();
    auto *columns=qobject_cast<QSplitter *>(d.centralWidget());
    auto *outline=d.findChild<QSplitter *>("outlineSplit")->widget(0);
    auto *second=d.findChild<QToolButton *>("secondColumnVisible");
    check(outline->isVisible() && outline->width()==280 && !columns->widget(0)->isVisible() &&
          !columns->widget(1)->isVisible(),"file outline and columns independent of library");
    page->moveCursor(QTextCursor::End);
    page->insertPlainText("unsaved");
    const auto modeBefore=action(d,"Markdown")->isChecked();
    action(d,"最近的文件")->trigger();
    app.processEvents();
    check(action(d,"Markdown")->isChecked()==modeBefore,"recent keeps file editing mode");
    check(!outline->isVisible() && !action(d,"大纲")->isChecked() &&
          columns->widget(0)->isVisible() && !columns->widget(1)->isVisible() && second->isVisible(),
          "recent shares normal sidebar visibility");
    Tree *tree=nullptr;
    for(auto *w:d.findChildren<QTreeWidget *>())
      if(auto *t=dynamic_cast<Tree *>(w))tree=t;
    check(tree && tree->editTriggers()==QAbstractItemView::NoEditTriggers &&
          !tree->findItems("公开",Qt::MatchExactly).isEmpty() &&
          tree->findItems("privateAncestor",Qt::MatchExactly).value(0) &&
          tree->findItems("privateAncestor",Qt::MatchExactly).first()->isHidden(),
          "file recent pane previews public titles only");
    action(d,"大纲")->trigger();
    second->click();
    app.processEvents();
    check(columns->widget(1)->isVisible() && preferences().value("navigation").toBool() &&
          preferences().value("secondColumnVisible").toBool(), "recent writes normal settings");
    check(outline->width()==190, "recent uses normal width");
    action(d,"大纲")->trigger();
    QToolButton *back=nullptr;
    for(auto *b:d.findChildren<QToolButton *>())
      if(b->text()=="返回到当前文件")back=b;
    check(back && back->isVisible() && page->toPlainText().count("测试 [a]_.md")==1 &&
          page->toPlainText().contains("Renamed") && !page->toPlainText().contains("hidden"),
          "file mode has back and filtered history");
#ifdef Q_OS_WIN
    check(page->toPlainText().contains(QDir::toNativeSeparators(QFileInfo(doc).canonicalFilePath())),
          "recent page renders the entire path including drive and user directory");
#endif
    page->insertPlainText("temporary");
    const auto temporary=page->document()->baseUrl().toLocalFile();
    QImage image(31,22,QImage::Format_RGB32);
    image.fill(Qt::magenta);
    app.clipboard()->setImage(image);
    QTest::keyClick(page,Qt::Key_V,Qt::ControlModifier);
    const auto asset=QRegularExpression("assets/[a-z0-9]+\\.png")
                         .match(Markdown::write(page->document(),true)).captured();
    check(!asset.isEmpty() && QFileInfo::exists(QDir(temporary).filePath(asset)) &&
          !QFileInfo::exists(root.filePath(asset)),"temporary assets isolated from open file");
    QTimer::singleShot(0,&d,[] {
      auto *dialog=qobject_cast<QFileDialog *>(QApplication::activeModalWidget());
      check(dialog,"save transient page prompts for destination");
      dialog->reject();
    });
    action(d,"保存")->trigger();
    check(back->isVisible() && page->toPlainText().contains("temporary") &&
          !readFile(doc).contains("temporary"),"cancel keeps temporary page and original file");
    back->click();
    app.processEvents();
    check(outline->isVisible() && outline->width()==280 && !second->isVisible() &&
          !columns->widget(0)->isVisible() && !columns->widget(1)->isVisible(),
          "return restores file outline and hides library columns");
    check(!QDir(temporary).exists(),"temporary assets discarded");
    check(page->toPlainText().contains("unsaved") && !page->toPlainText().contains("temporary") &&
          d.windowTitle().contains('*') && !back->isVisible(),"back restores unsaved file");
    QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
    check(!page->toPlainText().contains("unsaved"),"back restores undo");
    page->insertPlainText("copyOnly");
    saveAs(d, copy);
    check(!readFile(doc).contains("copyOnly") && readFile(copy).contains("copyOnly") &&
          d.windowTitle().startsWith("copy.md"),"save as changes target");
    action(d,"源码")->trigger();
    auto *source=d.findChild<QMarkdownTextEdit *>();
    source->moveCursor(QTextCursor::End);
    const auto old=source->toPlainText();
    source->insertPlainText("\n\n**source draft**");
    action(d,"最近的文件")->trigger();
    check(page->isVisible() && back->isVisible(),"recent always renders on entry");
    back->click();
    check(source->isVisible() && source->toPlainText().contains("**source draft**"),"return to raw edits");
    QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier);
    check(source->toPlainText()==old,"return to raw undo");
    action(d,"保存")->trigger();
    action(d,"源码")->trigger();
    check(QFile::remove(root.filePath("recent.md")),"delete external file");
    action(d,"最近的文件")->trigger();
    app.processEvents();
    QTimer::singleShot(0,&d,[] {
      auto *box=qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
      check(box && box->windowTitle()=="读取失败","missing file message");
      box->accept();
    });
    click(page,"recent.md");
    check(back->isVisible() && page->toPlainText().contains("recent.md"),"missing file keeps list and back");
    click(page,"测试 [a]_.md");
    check(d.windowTitle().contains("测试 [a]_.md") && page->toPlainText().contains("Original"),
          "open another recent file");
    action(d,"最近的文件")->trigger();
    app.processEvents();
    QLockFile busy(AppCache::lockPath(root.filePath("notebook.json")));
    check(busy.tryLock(),"file window does not hold index lock");
    click(page,"Renamed");
    check(page->isEnabled() && page->toPlainText()=="childBody" && !page->isReadOnly(),
          "index lock does not prevent opening an entry");
    busy.unlock();
    action(d,"最近的文件")->trigger();
    app.processEvents();
    click(page,"Renamed");
    check(page->toPlainText()=="childBody", "file to entry");
    check(!action(d,"大纲")->isChecked() && !action(d,"Markdown")->isChecked() &&
          page->frameShape()==QFrame::NoFrame && page->styleSheet().isEmpty() &&
          action(d,"自动保存")->isVisible(),"restore library layout, preferences and actions");
    check(tree && tree->currentItem() && tree->isVisible(),"tree restored");
    tree->currentItem()->setData(0,Private,true);
    action(d,"保存")->trigger();
    action(d,"最近的文件")->trigger();
    check(!page->toPlainText().contains("Renamed") && !page->toPlainText().contains("公开"),
          "privatizing owner drops both owner and pinned child");
    d.close();
  }
  {
    QTemporaryDir other;
    {
      NotebookWindow second(other.path());
      check(second.start(), "open another notebook");
      second.findChild<QTextEdit *>()->insertPlainText("second notebook");
      check(second.close(), "save second notebook");
    }
    QLockFile busy(AppCache::lockPath(root.filePath("notebook.json")));
    check(busy.tryLock(), "hold first index lock");
    NotebookWindow launcher(root.path());
    check(launcher.start(), "locked notebook starts on recent page");
    launcher.show();
    app.processEvents();
    auto *page = launcher.findChild<QTextEdit *>();
    const auto link = "Notebook: " + RecentFiles::displayPath(other.path());
    check(launcher.windowTitle().contains("最近的文件") &&
          page->toPlainText().contains(link) && action(launcher,"打开日记本…")->isVisible(),
          "locked startup exposes shared notebook links and picker");
    const auto first = Markdown::tables(page->document()).first()->cellAt(0, 0).firstCursorPosition();
    const auto row = page->cursorRect(first);
    // The caret can be shorter than the cell's line box. Check the
    // frame itself for a preceding blank row, independent of glyph ascent.
    const auto frame = page->document()->documentLayout()->frameBoundingRect(first.currentTable());
    check(row.top() >= 0 && frame.top() < page->document()->begin().layout()->lineAt(0).height(),
          "no empty row above recent files");
    click(page,link);
    check(launcher.isVisible() && page->toPlainText()=="second notebook" && busy.isLocked(),
          "switch notebook in the locked startup window");
    busy.unlock();
    action(launcher,"最近的文件")->trigger();
    app.processEvents();
    click(page,"Notebook: " + RecentFiles::displayPath(root.path()));
    QLockFile released(AppCache::lockPath(other.filePath("notebook.json")));
    check(launcher.isVisible() && released.tryLock() && busy.tryLock(),
           "both notebooks remain available after switching");
    check(launcher.close(), "close notebook window");
  }
  {
    QSettings prefs(root.filePath("order.ini"), QSettings::IniFormat);
    RecentFiles files(prefs, "index.json"), books(prefs, {});
    files.visit("file:/first.md");
    books.visit("notebook:/middle");
    files.visit("file:/last.md");
    RecentFiles restored(prefs, "index.json"), shared(prefs, {});
    auto list = restored.markdown({}, {}, nullptr, &shared);
    check(list.contains("last.md") && list.indexOf("last.md") < list.indexOf("Notebook:") &&
          list.indexOf("Notebook:") < list.indexOf("first.md"), "mixed history survives reload");
    books.visit("notebook:/middle");
    shared.refresh();
    list = restored.markdown({}, {}, nullptr, &shared);
    check(list.indexOf("Notebook:") < list.indexOf("last.md"), "reopened notebook moves to top");
  }
  {
    QTemporaryDir store;
    check(store.isValid(), "scroll fixture");
    const auto file = store.filePath("active.md");
    check(MdStore::writeBytes(file, "active"), "scroll fixture file");
    RecentFiles history(preferences(), store.filePath("notebook.json"));
    for (int i = 0; i < 48; ++i)
      history.visit("file:" + store.filePath(QString("row-%1.md").arg(i)));
    NotebookWindow window(store.path(), file);
    check(window.start(), "open scroll fixture");
    window.resize(1180, 540);
    window.show();
    action(window, "最近的文件")->trigger();
    app.processEvents();
    auto *page = window.findChild<QTextEdit *>();
    auto *bar = page->verticalScrollBar();
    for (const int column : {2, 1}) {
      auto *table = Markdown::tables(page->document()).value(0);
      check(table && table->rows() >= 48, "long recent list");
      const int row = table->rows() / 2;
      auto c = table->cellAt(row, column).firstCursorPosition();
      c.movePosition(QTextCursor::NextCharacter);
      const auto label = table->cellAt(row, 0).firstCursorPosition().block().text();
      bar->setValue(bar->value() + page->cursorRect(c).center().y() - page->viewport()->height() / 2);
      app.processEvents();
      const auto at = page->cursorRect(c).center();
      const int top = bar->value();
      check(top > 0 && page->viewport()->rect().contains(at) &&
            page->anchorAt(at).startsWith(column == 2 ? "guidance:pin/" : "guidance:delete/"),
            "visible recent action in middle of list");
      QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, at);
      app.processEvents();
      check(column == 2 ? page->toPlainText().contains("取消固定") : !page->toPlainText().contains(label),
            "recent action changed list");
      check(bar->value() == top, "refresh moved recent viewport");
    }
    check(window.close(), "close scroll fixture");
  }
  RecentFiles recent(preferences(),root.filePath("other.json"));
  recent.visit("file:/pinned.md");
  auto pin=QRegularExpression("guidance:pin/[a-f0-9]+").match(recent.markdown({})).captured();
  recent.activate(pin);
  for(int i=0;i<110;++i) recent.visit("file:/test"+QString::number(i)+".md");
  auto list=recent.markdown({});
  check(list.count("guidance:pin/")==100 && !list.contains("guidance:open/") && list.contains("pinned.md") &&
        !list.contains("test10.md") && list.contains("test109.md"),"100 total with pins retained");
  recent.activate(pin);
  check(!recent.markdown({}).contains("取消固定"),"unpin");
  const auto managed=root.filePath("main/公开/Renamed.md");
  check(QFileInfo::exists(managed),"private entry file");
  recent.visitFile(managed,root.filePath("notebook.json"));
  check(!recent.markdown({}).contains("Renamed.md"),"opening private file directly doesn't leak path");
  return 0;
}
} // namespace recent_probe
