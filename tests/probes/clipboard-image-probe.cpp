#include "tests/probe.h"
#include <QtTest/QTest>
#include <QTcpServer>
#include <QTcpSocket>
#include <iostream>

namespace clipboard_image_probe {
static void req(bool c,const QString&m){if(!c){std::cerr<<"FAIL "<<m.toStdString()<<"\n";exit(1);}}
struct ImgInfo{int pos;QTextCharFormat cf;};
static QList<ImgInfo> imagesIn(QTextDocument*doc){QList<ImgInfo> out;for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(cf.isImageFormat()&&!FormulaMeta::isFormula(cf))out.append({it.fragment().position(),cf});}return out;}
static QByteArray pngBytes(const QImage&img){QByteArray bytes;QBuffer b(&bytes);b.open(QIODevice::WriteOnly);req(img.save(&b,"PNG"),"encode png");return bytes;}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);preferences().setValue("zoom",0);preferences().setValue("fitLargeImages",true);preferences().setValue("copyPastedImages",true);preferences().setValue("pureMarkdown",false);preferences().setValue("autoSave",false);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);req(d.start(),"start");d.resize(1150,720);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 auto key=[&](Qt::Key key){page->setFocus();QTest::keyClick(page,key,Qt::ControlModifier);app.processEvents();};
 auto action=[&](const QString &name){
   for(auto*a:d.findChildren<QAction*>())if(a->text()==name&&!a->menu())return a;
   req(false,"missing "+name);return static_cast<QAction*>(nullptr);
 };
 auto expectImageFile=[&]{
   const auto *mime=app.clipboard()->mimeData();
   req(mime && mime->hasImage() && !mime->data("image/png").isEmpty() &&
       !mime->hasText() && !mime->hasHtml() && !mime->hasFormat("text/markdown"),
       "single image must not advertise competing text formats");
 };
 auto storedImage=[&]{
   auto imgs=imagesIn(page->document());req(imgs.size()==1,"one image required");
   auto name=imgs.first().cf.toImageFormat().name();
   req(name.startsWith("assets/")&&name.endsWith(".png"),"local PNG reference: "+name.left(100));
   return QImage(dir+"/main/今天/"+name).convertToFormat(QImage::Format_ARGB32);
 };
 if(qEnvironmentVariableIsSet("GUIDANCE_TEST_EXTERNAL_IMAGE")){
   const auto expected=QApplication::clipboard()->image().convertToFormat(QImage::Format_ARGB32);
   req(!expected.isNull(),"external clipboard pixels");
   std::cerr<<"external "<<QApplication::clipboard()->mimeData()->formats().join(",").toStdString()<<" size="<<expected.width()<<"x"<<expected.height()<<"\n";
   key(Qt::Key_V);
   req(storedImage()==expected,"external paste exact pixels");
   page->selectAll();key(Qt::Key_C);
   QProcess reader;reader.start("xclip",{"-selection","clipboard","-o","-t","image/png"});
   QEventLoop loop;
   QObject::connect(&reader,&QProcess::finished,&loop,&QEventLoop::quit);
   QTimer::singleShot(5000,&loop,&QEventLoop::quit);
   loop.exec();
   auto received=QImage::fromData(reader.readAllStandardOutput()).convertToFormat(QImage::Format_ARGB32);
   req(received==expected,"separate process received identical png");
   std::cerr<<"external ok\n";return 0;
 }
 QImage shot(160,90,QImage::Format_ARGB32);shot.fill(QColor("#2266cc"));{QPainter p(&shot);p.fillRect(10,10,60,30,QColor("#ffcc33"));p.fillRect(80,40,60,30,QColor("#ffffff"));p.end();}
  const QByteArray png=pngBytes(shot);
  {
    ed->load("","");
    auto *data=new QMimeData;
    data->setData("application/x-qt-windows-mime;value=\"PNG\"",png);
    QApplication::clipboard()->setMimeData(data);
    key(Qt::Key_V);
    req(storedImage()==shot,"Windows named PNG MIME");
    page->selectAll();action("复制")->trigger();
    expectImageFile();
    req(QApplication::clipboard()->image().convertToFormat(shot.format())==shot,"toolbar copy");
    ed->load("","");
    auto *web=new QMimeData;
    web->setImageData(shot);
    web->setHtml("<img src='https://example.invalid/图.png'>");
    action("粘贴图片复制到素材目录")->setChecked(false);
    QApplication::clipboard()->setMimeData(web);
    key(Qt::Key_V);
    auto refs=imagesIn(page->document());
    req(refs.size()==1&&QUrl(refs.first().cf.toImageFormat().name()).host()=="example.invalid","linked web image");
    page->selectAll();key(Qt::Key_C);
    req(QApplication::clipboard()->image().convertToFormat(shot.format())==shot,"linked web image available to copy");
    action("粘贴图片复制到素材目录")->setChecked(true);
  }
  {
    // Windows can advertise both an opaque DIB preview and a lossless PNG.
    ed->load("","");
    auto transparent = shot;
    transparent.setPixelColor(0,0,QColor(45,110,223,80));
    auto *mixed = new QMimeData;
    mixed->setImageData(shot);
    mixed->setData("application/x-qt-windows-mime;value=\"PNG\"",pngBytes(transparent));
    QApplication::clipboard()->setMimeData(mixed);
    key(Qt::Key_V);
    req(storedImage()==transparent,"Windows PNG keeps alpha when a bitmap preview is also offered");
    key(Qt::Key_V);
    const auto md = Markdown::write(page->document(),true);
    req(md.count("](assets/")==2,"two identical screenshots survive serialization");
    ed->load(md,"");
    req(page->toPlainText().count(QChar::ObjectReplacementCharacter)==2,"reopen both images");

    ed->load("before after","");
    ed->showSource(true);
    auto *source=ed->findChild<QMarkdownTextEdit *>();
    auto cursor=source->textCursor();
    cursor.setPosition(7);
    source->setTextCursor(cursor);
    QTest::keyClick(source,Qt::Key_V,Qt::ControlModifier);
    req(source->toPlainText().startsWith("before ![](assets/")&&source->toPlainText().endsWith(".png)after"),
        "screenshot pasted at source caret");
    QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier);
    req(source->toPlainText()=="before after","source paste is one undo");
    QTest::keyClick(source,Qt::Key_Y,Qt::ControlModifier);
    ed->showSource(false);
    req(storedImage()==transparent,"source screenshot renders without loss");
  }
  {
    QTcpServer server;
    req(server.listen(QHostAddress::LocalHost),"local image server");
    int requests=0;
    QByteArray requestLine;
    QObject::connect(&server,&QTcpServer::newConnection,&server,[&]{
      auto *socket=server.nextPendingConnection();
      QObject::connect(socket,&QTcpSocket::readyRead,socket,[&,socket]{
        if(!socket->canReadLine())return;
        requestLine=socket->readLine();
        socket->readAll();++requests;
        if(requestLine.contains("/missing.png")){
          socket->write("HTTP/1.1 404 Not Found\r\nConnection: close\r\nContent-Length: 0\r\n\r\n");
          socket->disconnectFromHost();
          return;
        }
        socket->write("HTTP/1.1 200 OK\r\nContent-Type: image/png\r\nConnection: close\r\nContent-Length: "+
                      QByteArray::number(png.size())+"\r\n\r\n"+png);
        socket->disconnectFromHost();
      });
    });
    const auto url=QString("http://127.0.0.1:%1/test.png").arg(server.serverPort());
    ed->load("","");
    auto *html=new QMimeData;html->setHtml("<img src='"+url+"'>");
    QApplication::clipboard()->setMimeData(html);key(Qt::Key_V);
    req(storedImage()==shot && requests==1,"HTML download pixels, one request");
    ed->load("","");
    auto *relative = new QMimeData;
    relative->setHtml("<base href='../img/'><img src='test.png'>");
    relative->setData("application/x-qt-windows-mime;value=\"HTML Format\"",
                      "Version:1.0\r\nSourceURL:"+url.toUtf8()+"/index.html\r\n<html>");
    QApplication::clipboard()->setMimeData(relative);
    key(Qt::Key_V);
    req(storedImage()==shot && requests==2 && requestLine.startsWith("GET /img/test.png "),
        "resolve relative image with Windows clipboard source URL");
    ed->load("","");
    ed->showSource(true);
    auto *source=ed->findChild<QMarkdownTextEdit *>();
    QTest::keyClick(source,Qt::Key_V,Qt::ControlModifier);
    req(source->toPlainText().contains("](assets/")&&requests==3,"web image pasted as Markdown source");
    ed->showSource(false);
    req(storedImage()==shot,"web image from source reopens locally");
    action("粘贴图片复制到素材目录")->setChecked(false);
    ed->load("","");
    auto *linked=new QMimeData;linked->setHtml("<img src='"+url+"'>");linked->setImageData(shot);
    QApplication::clipboard()->setMimeData(linked);key(Qt::Key_V);
    const auto md=ed->currentMarkdown();
    req(requests==3&&md.contains(url),"use clipboard pixels for linked URL");
    ed->load(md,"");
    auto refs=imagesIn(page->document());
    req(refs.size()==1,"reopen linked URL");
    QElapsedTimer timer;timer.start();
    while(page->imageForFormat(refs.first().cf).isNull()&&timer.elapsed()<3000)
      QTest::qWait(10);
    req(requests==4&&page->imageForFormat(refs.first().cf).convertToFormat(shot.format())==shot,
        "linked URL reloaded once without asset copy");
    req(!page->history.canUndo(),"download is not an edit");
    action("粘贴图片复制到素材目录")->setChecked(true);
    ed->load("","");
    auto *missing = new QMimeData;
    const auto absent = QUrl(url).resolved(QUrl("missing.png")).toString();
    missing->setHtml("<img src='"+absent+"'>");
    QApplication::clipboard()->setMimeData(missing);
    key(Qt::Key_V);
    req(ed->currentMarkdown().contains(absent) && requests==5,
        "failed web download retains original URL");
  }
  // 1) Spectacle-like raw image/png only clipboard (no text, no HTML)
 {
  auto*m=new QMimeData;m->setData("image/png",png);QApplication::clipboard()->setMimeData(m);app.processEvents();
  ed->load("前文 ","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  key(Qt::Key_V);req(storedImage()==shot,"screenshot exact pixels");
  auto imgs=imagesIn(page->document());req(imgs.size()==1,"raw png screenshot inserted");
  auto im=imgs.first().cf.toImageFormat();req(im.width()>0&&im.height()>0,"pasted image has dimensions");
  req(!im.name().isEmpty()&&QFile::exists(dir+"/main/今天/"+im.name()),"pasted image saved to asset");
  QImage stored(dir+"/main/今天/"+im.name());req(stored.size()==shot.size(),"pasted image size preserved");
 }
 // 2) screenshot clipboard with image/png + empty HTML img (typical browser/screenshot hybrid)
 {
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  auto*m=new QMimeData;m->setData("image/png",png);m->setHtml("<img src=\"file:///nonexistent.png\">");QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  req(storedImage()==shot,"image preferred over empty html img");
 }
 // 3) web image copy: image/png + HTML/plain containing only image reference
 {
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  auto*m=new QMimeData;m->setData("image/png",png);m->setText("image.png");m->setHtml("<img src=\"https://example.com/a.png\" alt=\"a.png\">");QApplication::clipboard()->setMimeData(m);app.processEvents();
  action("粘贴")->trigger();app.processEvents();
  req(storedImage()==shot,"web image pixels");
 }
 // Browser clipboard text can be just a caption or an inaccessible blob
 // URL. The HTML and the PNG are other representations of the same item.
 {
   const auto oldMode=preferences().value("pasteMode");
   preferences().setValue("pasteMode","markdown");
   for(bool pixels:{false,true}) {
     ed->load("","");
     auto *data=new QMimeData;
     const auto ref=pixels ? QString("blob:https://example.invalid/temporary") :
                             "data:image/png;base64,"+QString::fromLatin1(png.toBase64());
     data->setHtml("<figure><img src='"+ref+"'><figcaption>说明</figcaption></figure>");
     data->setText("说明");
     if(pixels)data->setData("image/png",png);
     app.clipboard()->setMimeData(data);
     key(Qt::Key_V);
     req(storedImage()==shot && page->toPlainText().count("说明")==1,"Markdown paste lost image or caption");
     key(Qt::Key_Z);
     req(page->document()->isEmpty(),"image and caption undo together");
   }
   if(oldMode.isValid())preferences().setValue("pasteMode",oldMode);
   else preferences().remove("pasteMode");
 }
 // 4) local file URL image paste
 {
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  QString pngPath=dir+"/local-shot.png";req(shot.save(pngPath),"save local png");
  auto*m=new QMimeData;m->setUrls({QUrl::fromLocalFile(pngPath)});QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  req(storedImage()==shot,"local image URL imported");
  const auto path=dir+"/main/今天/assets/原图 中文.png";
  req(shot.save(path),"existing asset");
  for(bool copy:{false,true}){
   action("粘贴图片复制到素材目录")->setChecked(copy);
   for(const auto &file:{path,pngPath}){
    for(bool html:{false,true}){
     ed->load("","");auto*data=new QMimeData;
     auto url=QUrl::fromLocalFile(file);
     if(html)data->setHtml("<img src=\""+url.toString(QUrl::FullyEncoded)+"\">");
     else data->setUrls({url});
     data->setImageData(shot);
     QApplication::clipboard()->setMimeData(data);key(Qt::Key_V);
     auto images=imagesIn(page->document());req(images.size()==1,"URL image pasted");
     auto ref=images.first().cf.toImageFormat().name();
     if(file==path)req(ref=="assets/原图 中文.png","reuse existing asset");
     else if(copy)req(storedImage()==shot,"copied external asset");
     else req(QUrl(ref).toLocalFile()==file,"external path preserved");
    }
   }
  }
  for(bool rich:{false,true}){
   preferences().setValue("pasteRichByDefault",rich);
   preferences().setValue("copyRichByDefault",rich);
   ed->load("","");QApplication::clipboard()->setImage(shot);
   key(Qt::Key_V);req(storedImage()==shot,"default paste image pixels");
   page->selectAll();key(Qt::Key_C);
   req(QImage::fromData(QApplication::clipboard()->mimeData()->data("image/png")).convertToFormat(shot.format())==shot,"key copy PNG pixels");
   expectImageFile();
   page->moveCursor(QTextCursor::End);key(Qt::Key_V);
   req(page->toPlainText().count(QChar::ObjectReplacementCharacter)==2,"internal roundtrip");
   key(Qt::Key_Z);req(storedImage()==shot,"undo paste");
   key(Qt::Key_Y);req(page->toPlainText().count(QChar::ObjectReplacementCharacter)==2,"redo paste");
  }
 }
 // 5) pure Markdown mode still pastes screenshots
 {
  ed->setPureMarkdownMode(true);
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  auto*m=new QMimeData;m->setData("image/png",png);QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  req(storedImage()==shot,"pure markdown screenshot paste");
  ed->load("","");
  auto *web=new QMimeData;
   web->setHtml(QString("<div style='color:red;font-size:47pt;background:blue;'>网页文字<img style='width:1px' src='data:image/png;base64,%1'></div><ol><li>列表甲</li><li>列表乙</li></ol>").arg(QString::fromLatin1(png.toBase64())));
  web->setText("网页文字");
  QApplication::clipboard()->setMimeData(web);key(Qt::Key_V);
   req(storedImage()==shot,"pure Markdown mixed image");
   req(page->document()->find("列表乙").currentList(),"pure Markdown preserves mixed HTML list");
  auto text=page->document()->find("网页文字");
  req(!text.isNull()&&text.charFormat().fontPointSize()!=47&&text.charFormat().foreground().color()!=Qt::red&&text.charFormat().background().color()!=Qt::blue,"Markdown paste strips CSS");
  req(!ed->currentMarkdown().contains("style="),"pure Markdown saved without CSS");
  ed->setPureMarkdownMode(false);
 }
 // 6) webpage HTML copy with Markdown-looking plain text keeps HTML/list/image and inserts promptly
 {
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  QString b64=QString::fromLatin1(png.toBase64());
  QString html=QString("<meta charset='utf-8'><div><h2>%1</h2><p>%2 <strong>%3</strong> <a href='https://example.com'>%4</a></p><ul><li>%5</li><li>%6</li></ul><img src='data:image/png;base64,%7'></div>")
    .arg(QString::fromUtf8("网页标题"),QString::fromUtf8("网页正文"),QString::fromUtf8("加粗内容"),QString::fromUtf8("链接文字"),QString::fromUtf8("列表甲"),QString::fromUtf8("列表乙"),b64);
  QString plain=QString::fromUtf8("- 列表甲\n- 列表乙\n网页正文 加粗内容 链接文字");
  auto*m=new QMimeData;m->setHtml(html);m->setText(plain);QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  QString text=page->toPlainText();
  req(text.contains(QString::fromUtf8("网页标题"))&&text.contains(QString::fromUtf8("加粗内容"))&&text.contains(QString::fromUtf8("链接文字")),"web html text pasted");
  req(imagesIn(page->document()).size()==1,"web html embedded image pasted");
  req(text.contains(QString::fromUtf8("列表甲"))&&text.contains(QString::fromUtf8("列表乙")),"web list text pasted");
  bool bold=false,link=false,list=false;for(auto b=page->document()->begin();b.isValid();b=b.next()){if(b.textList())list=true;for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(it.fragment().text().contains(QString::fromUtf8("加粗内容"))&&cf.fontWeight()>=QFont::Bold)bold=true;if(cf.isAnchor())link=true;}}
  req(bold,"web bold preserved");req(link,"web link preserved");req(list,"web list preserved");
  auto imgs=imagesIn(page->document());req(imgs.size()==1,"web html image one");QImage webimg(dir+"/main/今天/"+imgs.first().cf.toImageFormat().name());req(!webimg.isNull()&&webimg.size()==shot.size(),"web html image stored");
 }
 // 7) HTML-only image (no image/png MIME) works too
 {
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  QString html=QString("<img src='data:image/png;base64,%1'>").arg(QString::fromLatin1(png.toBase64()));
  auto*m=new QMimeData;m->setHtml(html);QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  req(storedImage()==shot,"html-only data image inserted");
 }
 // 8) Copy pasted image out: clipboard has PNG bytes + image data; HTML embeds data URI
 {
  ed->load("前 ","");{QTextCursor c(page->document());c.movePosition(QTextCursor::End);page->setTextCursor(c);}app.processEvents();
  auto*m=new QMimeData;m->setData("image/png",png);QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  auto imgs=imagesIn(page->document());req(imgs.size()==1,"copy-out setup image");
  QTextCursor sel(page->document());sel.setPosition(imgs.first().pos);sel.setPosition(imgs.first().pos+1,QTextCursor::KeepAnchor);page->setTextCursor(sel);app.processEvents();
  page->copyRich();app.processEvents();auto*out=QApplication::clipboard()->mimeData();req(out,"copy-out mime");
  req(out->hasFormat("image/png"),"copy-out has image/png format");
  QByteArray outBytes=out->data("image/png");QImage outImg=QImage::fromData(outBytes);req(outImg.convertToFormat(shot.format())==shot,"copy-out png exact pixels");
  req(out->hasImage(),"copy-out hasImage");
  QImage outImageData=qvariant_cast<QImage>(out->imageData());req(!outImageData.isNull()&&outImageData.width()>40,"copy-out imageData");
  QString outHtml=out->html();req(outHtml.contains("data:image/png;base64,"),"copy-out html embeds png data uri");req(!outHtml.contains("assets/"),"copy-out html has no local asset path");
  req(!out->text().contains(QChar::ObjectReplacementCharacter),"copy-out plain no object char");
  // pureMarkdown mode copy-out should still provide image bytes
  ed->setPureMarkdownMode(true);page->setTextCursor(sel);page->copyRich();app.processEvents();out=QApplication::clipboard()->mimeData();
  req(out&&out->hasFormat("image/png"),"pure-markdown copy-out has image/png");
  ed->setPureMarkdownMode(false);
 }
 // 9) Mixed selection with image embeds data URI and plain has no object replacement char
 {
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  auto*m=new QMimeData;m->setData("image/png",png);QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  QTextCursor endc(page->document());endc.movePosition(QTextCursor::End);endc.insertText(QString::fromUtf8("说明文字"));page->setTextCursor(endc);app.processEvents();
  QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);page->copyRich();app.processEvents();
  auto*out=QApplication::clipboard()->mimeData();req(out,"mixed image copy mime");
  req(out->html().contains("data:image/png;base64,"),"mixed image html embedded");
  req(QImage::fromData(out->data("image/png")).convertToFormat(shot.format())==shot &&
      out->hasImage() && out->hasFormat("text/markdown"),"mixed selection exposes an image file and rich text");
  req(!out->text().contains(QChar::ObjectReplacementCharacter),"mixed image plain no object char");
   req(out->text().contains(QString::fromUtf8("说明文字")),"mixed image plain text preserved");
   QTemporaryDir other;
   ed->setAssetDirectory(other.path());ed->load("","");key(Qt::Key_V);
   auto images=imagesIn(page->document());
   req(images.size()==1&&page->toPlainText().contains("说明文字"),"mixed cross-directory paste");
   req(QImage(other.filePath(images.first().cf.toImageFormat().name())).convertToFormat(shot.format())==shot,
       "cross-directory asset persisted");
   QTemporaryDir sourceFolder;
   ed->setAssetDirectory(sourceFolder.path());
   ed->load("","");
   ed->showSource(true);
   auto *source=ed->findChild<QMarkdownTextEdit *>();
   QTest::keyClick(source,Qt::Key_V,Qt::ControlModifier);
   const auto copied=QRegularExpression("assets/[a-z0-9]+\\.png").match(source->toPlainText()).captured();
   req(!copied.isEmpty()&&QImage(sourceFolder.filePath(copied)).convertToFormat(shot.format())==shot,
       "source paste copies assets across directories");
   ed->showSource(false);
   ed->setAssetDirectory(dir+"/main");
  }
  {
    ed->load("","");QApplication::clipboard()->setImage(shot);key(Qt::Key_V);
    auto box=[&]{
      const auto image=imagesIn(page->document()).first();
      QTextCursor c(page->document());c.setPosition(image.pos);
      auto upperLeft=page->cursorRect(c).topLeft();
      c.setPosition(image.pos+1);
      return QRect(upperLeft,page->cursorRect(c).bottomLeft());
    };
    auto rect=box();
    QApplication::clipboard()->clear();
    QTimer::singleShot(0,[&]{
      auto *menu=qobject_cast<QMenu*>(QApplication::activePopupWidget());
      req(menu,"right click image menu");
      for(auto *a:menu->actions())if(a->text()=="复制图片"){a->trigger();break;}
      menu->close();
    });
    QContextMenuEvent event(QContextMenuEvent::Mouse,rect.center(),
                            page->viewport()->mapToGlobal(rect.center()));
    QApplication::sendEvent(page->viewport(),&event);
    req(QApplication::clipboard()->image().convertToFormat(shot.format())==shot,"context copy original pixels");
    expectImageFile();
    const QPoint edge=rect.bottomRight()-QPoint(1,0);
    auto *view=page->viewport();
    const auto before=imagesIn(page->document()).first().cf;
    auto selectAcross=[&] {
      const auto end=QPoint(rect.left()+1,rect.center().y());
      QTest::mousePress(view,Qt::LeftButton,Qt::NoModifier,edge);
      QTest::mouseMove(view,rect.center());
      QTest::mouseMove(view,end);
      QTest::mouseRelease(view,Qt::LeftButton,Qt::NoModifier,end);
      req(imagesIn(page->document()).first().cf==before,"drag selection must preserve image format");
      return page->textCursor().selectedText();
    };
    auto hoverEdge=[&] {
      QMouseEvent move(QEvent::MouseMove,edge,view->mapToGlobal(edge),
                       Qt::NoButton,Qt::NoButton,Qt::NoModifier);
      QApplication::sendEvent(view,&move);
      return view->cursor().shape();
    };
    req(hoverEdge()==Qt::IBeamCursor,"context copy does not enable resize handles");
    const auto selection=selectAcross();
    req(selection==QString(QChar::ObjectReplacementCharacter),"first corner drag selects image");
    req(selectAcross()==selection,"drag-selected image is not armed for resizing");
    QTest::mouseClick(view,Qt::LeftButton,Qt::NoModifier,rect.center());
    req(hoverEdge()==Qt::SizeFDiagCursor,"hover before keyboard deselection");
    QTest::keyClick(page,Qt::Key_Right);
    req(view->cursor().shape()==Qt::IBeamCursor,"deselection left the resize cursor over text");
    req(selectAcross()==selection,"keyboard deselection clears handles");
    ed->setReadOnly(true);
    req(selectAcross()==selection,"first drag matches read-only selection");
    ed->setReadOnly(false);
    QTest::mouseClick(view,Qt::LeftButton,Qt::NoModifier,rect.center());
    req(hoverEdge()==Qt::SizeFDiagCursor,"clicked image exposes corner grip");
    QTest::mousePress(view,Qt::LeftButton,{},edge);
    QEvent lostGrab(QEvent::UngrabMouse);
    QApplication::sendEvent(view,&lostGrab);
    req(view->cursor().shape()==Qt::IBeamCursor,"lost grab kept the image resize cursor");
    QTest::mouseMove(view,edge+QPoint(25,0));
    QTest::mouseRelease(view,Qt::LeftButton,{},edge+QPoint(25,0));
    req(box()==rect,"lost grab continued resizing the image");
    QTest::mouseClick(view,Qt::LeftButton,{},rect.center());
    req(hoverEdge()==Qt::SizeFDiagCursor,"can resize again after an interrupted drag");
    {
      LayoutTrace::Sample trace;
      QScopedValueRollback<LayoutTrace::Sample *> guard(LayoutTrace::current, &trace);
      QTest::mousePress(page->viewport(),Qt::LeftButton,Qt::NoModifier,edge);
      for(int dx:{15,30,45})QTest::mouseMove(page->viewport(),edge+QPoint(dx,0));
      QTest::mouseRelease(page->viewport(),Qt::LeftButton,Qt::NoModifier,edge+QPoint(45,0));
      if (page->viewpoint().windowed())
        req(!trace.clones && !trace.partitions,"image resize stays local");
    }
    const auto enlarged=box();
    req(enlarged.width()>rect.width()+35,"interactive image resize");
    key(Qt::Key_Z);req(box().size()==rect.size(),"entire drag is one undo");
    key(Qt::Key_Y);req(box().size()==enlarged.size(),"redo entire drag");
    ed->load("","");action("放大")->trigger();app.processEvents();
    auto *m=new QMimeData;m->setHtml("<img src='data:image/png;base64,"+QString::fromLatin1(png.toBase64())+"'>");
    QApplication::clipboard()->setMimeData(m);key(Qt::Key_V);
    for(int i=0;i<6;++i)page->reflowLayout();
    const auto img=imagesIn(page->document()).first().cf;
    req(qAbs(img.toImageFormat().width()-160*ZoomMeta::factor(page->document()))<1,
        "reflow at non-default zoom does not compound image size");
  }
 std::cerr<<"ok\n";return 0;
}
} // namespace clipboard_image_probe
