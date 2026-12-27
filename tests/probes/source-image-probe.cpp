#include "tests/probe.h"
#include <QtTest/QTest>

namespace source_image_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", reason);
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc,argv);
  QTemporaryDir dir;
  dataDirectory()=dir.path();
  QImage pixels(23,17,QImage::Format_RGB32);
  pixels.fill(Qt::cyan);
  const auto root=dir.filePath("中文 目录");
  const auto base=QUrl::fromLocalFile(root+"/");
  const auto asset=Formatting::saveAsset(pixels,base);
  const auto file=ImageFiles::localPath(base,asset);
  const auto other=ImageFiles::localPath(base,"assets/图%20(2).png");
  check(!file.isEmpty() && pixels.save(other),"images");
  const auto first="![]("+asset+")";
  const QString second="![图](assets/图%20(2).png \"title\")";
  const auto input=first+" "+second+"\n\n`"+first+"`\n\n```md\n"+first+"\n```\n\n[link](target)\n\n```rust\n// note\n```";
  Editor editor;
  editor.resize(1250,640);
  editor.setAssetDirectory(root);
  editor.load(input,"");
  editor.show();
  editor.showSource(true);
  app.processEvents();
  auto *src=dynamic_cast<MarkdownSourceEdit *>(editor.findChild<QMarkdownTextEdit *>());
  auto *page=dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  check(src && page,"editors");
  auto position=[&](int pos) {
    QTextCursor c(src->document());
    c.setPosition(pos);
    const auto rect=src->cursorRect(c);
    return rect.center()+QPoint(1,0);
  };
  auto color=[&](int pos) {
    const auto block=src->document()->findBlock(pos);
    const auto local=pos-block.position();
    for(const auto &r:block.layout()->formats())
      if(r.start<=local && r.start+r.length>local)
        return r.format.foreground().color();
    return QColor();
  };
  for (int i=0;i<first.size();++i)
    check(color(i)==QColor("#c21870"),"entire empty-alt image is pink");
  const auto text=src->toPlainText();
  check(color(text.lastIndexOf("target")).lightness()<130,"dark link markup");
  check(color(text.lastIndexOf("note"))==QColor("#505967"),"source code comment contrast");
  check(src->imageAt(position(text.indexOf('`')+4)).isEmpty() &&
        src->imageAt(position(text.lastIndexOf(first)+4)).isEmpty(),"literal examples aren't images");
  QTextBrowser receiver;
  QList<QUrl> opened;
  QObject::connect(&receiver,&QTextBrowser::anchorClicked,[&](const QUrl &url) { opened<<url; });
  QDesktopServices::setUrlHandler("file",&receiver,"anchorClicked");
#ifdef Q_OS_LINUX
  // Keep the source link checks on the Qt fallback, with no host launcher.
  const auto savedPath = qgetenv("PATH");
  qputenv("PATH", dir.path().toLocal8Bit());
#endif
  const auto pos=position(11);
  src->setFocus();
  QTest::mouseMove(src->viewport(),pos);
  QTest::keyPress(src,Qt::Key_Control);
  check(src->viewport()->cursor().shape()==Qt::PointingHandCursor,"Ctrl points at source image");
  QTest::keyRelease(src,Qt::Key_Control);
  check(src->viewport()->cursor().shape()==Qt::PointingHandCursor,"image remains clickable without Ctrl");
  auto hover=[&](QPoint pt, Qt::KeyboardModifiers mods = Qt::ControlModifier) {
    auto *view=src->viewport();
    QMouseEvent move(QEvent::MouseMove,pt,view->mapToGlobal(pt),Qt::NoButton,Qt::NoButton,mods);
    app.sendEvent(view,&move);
    return view->cursor().shape();
  };
  const auto link=position(text.lastIndexOf("link")+1);
  const QPoint blank(src->viewport()->width()-8,link.y());
  check(hover(link)==Qt::PointingHandCursor && hover(blank)==Qt::IBeamCursor,
        "Ctrl hover ends at the last source link character");
  check(hover(position(text.indexOf('`')+4))==Qt::IBeamCursor &&
        hover(position(text.lastIndexOf(first)+4))==Qt::IBeamCursor,
        "Markdown embedded inside code stays literal under Ctrl");
  QStringList urls;
  QObject::connect(src,&QMarkdownTextEdit::urlClicked,[&](QString url){urls<<url;});
  QTest::mouseClick(src->viewport(),Qt::LeftButton,Qt::ControlModifier,blank);
  check(urls.isEmpty(),"no source link in empty space");
  QTest::mouseClick(src->viewport(),Qt::LeftButton,Qt::ControlModifier,link);
  check(urls==QStringList{"target"},"Ctrl click opens source hyperlink once");
  check(hover(pos,{})==Qt::PointingHandCursor && hover(link,{})==Qt::PointingHandCursor,
        "images and links share the plain hover cursor");
  auto *view=src->viewport();
  QTest::keyClick(src,Qt::Key_Right);
  check(view->cursor().shape()==Qt::IBeamCursor,"keyboard editing kept the source link pointer");
  check(hover(link,{})==Qt::PointingHandCursor,"hover before middle drag");
  QTest::mousePress(view,Qt::MiddleButton,{},link);
  QTest::mouseRelease(view,Qt::MiddleButton,{},blank);
  check(view->cursor().shape()==Qt::IBeamCursor,"middle release restored a stale link pointer");
  const auto end=position(17);
  QTest::mousePress(view,Qt::LeftButton,{},pos);
  QMouseEvent drag(QEvent::MouseMove,end,view->mapToGlobal(end),Qt::NoButton,Qt::LeftButton,{});
  app.sendEvent(view,&drag);
  QTest::mouseRelease(view,Qt::LeftButton,{},end);
  check(src->textCursor().hasSelection() && opened.isEmpty(),"drag selects the image path without opening");
  QTest::mouseClick(view,Qt::LeftButton,{},position(5));
  check(opened==QList<QUrl>{QUrl::fromLocalFile(file)} && page->imageFiles.wasOpened(file) &&
        urls==QStringList{"target"},"plain click opens the image exactly once without following a text link");
  opened.clear();
  preferences().setValue("linksRequireCtrl",true);
  check(hover(pos,{})==Qt::IBeamCursor && hover(link,{})==Qt::IBeamCursor,
        "Ctrl preference applies to images and links together");
  QTest::mouseClick(src->viewport(),Qt::LeftButton,{},pos);
  check(opened.isEmpty(),"plain click edits text when Ctrl is required");
  QTest::mouseClick(src->viewport(),Qt::LeftButton,Qt::ControlModifier,pos);
  check(opened==QList<QUrl>{QUrl::fromLocalFile(file)} && page->imageFiles.wasOpened(file),"ctrl opens actual file once");
  preferences().setValue("linksRequireCtrl",false);
  const auto next=position(first.size()+3);
  QTest::mouseClick(src->viewport(),Qt::LeftButton,{},next);
  check(opened.size()==2 && opened.last().toLocalFile()==other,"second reference with title and parentheses");
  QTimer::singleShot(0,&editor,[&] {
    auto *menu=qobject_cast<QMenu *>(app.activePopupWidget());
    check(menu,"source menu");
    QHash<QString,QAction *> items;
    for(auto *a:menu->actions()) items.insert(a->text(),a);
    for(auto key:{"复制图片","打开图片","打开方式","打开所在目录","复制为纯文本"})
      check(items.contains(key),key);
    items["复制图片"]->trigger();
    items["打开所在目录"]->trigger();
    menu->close();
  });
  QContextMenuEvent menu(QContextMenuEvent::Mouse,pos,src->viewport()->mapToGlobal(pos));
  app.sendEvent(src->viewport(),&menu);
  check(opened.size()==3 && opened.last().toLocalFile()==QFileInfo(file).absolutePath(),"folder");
  check(app.clipboard()->image().convertToFormat(pixels.format())==pixels,"copy original pixels");
  check(src->toPlainText()==text,"image commands preserve source");
  pixels.fill(Qt::yellow);
  check(pixels.save(file),"external edit");
  check(QTest::qWaitFor([&] {
    const auto image=page->document()->resource(QTextDocument::ImageResource,QUrl(asset)).value<QImage>();
    return image.convertToFormat(pixels.format())==pixels;
  },5000),"edit while viewing source refreshes rendered image");
  src->setPlainText("![](assets/missing.png)\n\\![]("+asset+")\n![](<assets/图 (2).png>)\n"
                    "![](assets/图%20\\(2\\).png)");
  src->highlighter()->rehighlight();
  app.processEvents();
  const auto source=src->toPlainText();
  QTest::mouseClick(src->viewport(),Qt::LeftButton,Qt::ControlModifier,position(6));
  check(opened.size()==3 && src->imageAt(position(source.indexOf(asset)+1)).isEmpty(),
        "missing and escaped images do not open");
  for (int i:{2,3}) {
    const auto block=src->document()->findBlockByNumber(i);
    QTest::mouseClick(src->viewport(),Qt::LeftButton,Qt::ControlModifier,position(block.position()+5));
    check(opened.size()==i+2 && opened.last().toLocalFile()==other,"spaced or escaped destination");
  }
  QDesktopServices::unsetUrlHandler("file");
#ifdef Q_OS_LINUX
  qputenv("PATH", savedPath);
#endif
  return 0;
}
} // namespace source_image_probe
