#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <QTcpServer>
#include <QTcpSocket>
#include <iostream>
static void req(bool c,const QString&m){if(!c){std::cerr<<"FAIL "<<m.toStdString()<<"\n";exit(1);}}
struct ImgInfo{int pos;QTextCharFormat cf;};
static QList<ImgInfo> imagesIn(QTextDocument*doc){QList<ImgInfo> out;for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(cf.isImageFormat()&&!FormulaMeta::isFormula(cf))out.append({it.fragment().position(),cf});}return out;}
static QByteArray pngBytes(const QImage&img){QByteArray bytes;QBuffer b(&bytes);b.open(QIODevice::WriteOnly);req(img.save(&b,"PNG"),"encode png");return bytes;}
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);preferences().setValue("zoom",0);preferences().setValue("fitLargeImages",true);preferences().setValue("copyPastedImages",true);preferences().setValue("pureMarkdown",false);preferences().setValue("autoSave",false);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 Diary d(dir);req(d.start(),"start");d.resize(1150,720);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 auto key=[&](Qt::Key key){page->setFocus();QTest::keyClick(page,key,Qt::ControlModifier);app.processEvents();};
 auto action=[&](const QString &name){
   for(auto*a:d.findChildren<QAction*>())if(a->text()==name&&!a->menu())return a;
   req(false,"missing "+name);return static_cast<QAction*>(nullptr);
 };
 auto storedImage=[&]{
   auto imgs=imagesIn(page->document());req(imgs.size()==1,"one image required");
   auto name=imgs.first().cf.toImageFormat().name();
   req(name.startsWith("assets/")&&name.endsWith(".png"),"local PNG reference: "+name.left(100));
   return QImage(dir+"/"+name).convertToFormat(QImage::Format_ARGB32);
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
    QTcpServer server;
    req(server.listen(QHostAddress::LocalHost),"local image server");
    int requests=0;
    QObject::connect(&server,&QTcpServer::newConnection,&server,[&]{
      auto *socket=server.nextPendingConnection();
      QObject::connect(socket,&QTcpSocket::readyRead,socket,[&,socket]{
        if(!socket->canReadLine())return;
        socket->readAll();++requests;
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
    action("粘贴图片复制到素材目录")->setChecked(false);
    ed->load("","");
    auto *linked=new QMimeData;linked->setHtml("<img src='"+url+"'>");linked->setImageData(shot);
    QApplication::clipboard()->setMimeData(linked);key(Qt::Key_V);
    const auto md=ed->currentMarkdown();
    req(requests==1&&md.contains(url),"use clipboard pixels for linked URL");
    ed->load(md,"");
    auto refs=imagesIn(page->document());
    req(refs.size()==1,"reopen linked URL");
    QElapsedTimer timer;timer.start();
    while(page->imageForFormat(refs.first().cf).isNull()&&timer.elapsed()<3000)
      QTest::qWait(10);
    req(requests==2&&page->imageForFormat(refs.first().cf).convertToFormat(shot.format())==shot,
        "linked URL reloaded once without asset copy");
    req(!page->history.canUndo(),"download is not an edit");
    action("粘贴图片复制到素材目录")->setChecked(true);
  }
  // 1) Spectacle-like raw image/png only clipboard (no text, no HTML)
 {
  auto*m=new QMimeData;m->setData("image/png",png);QApplication::clipboard()->setMimeData(m);app.processEvents();
  ed->load("前文 ","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  key(Qt::Key_V);req(storedImage()==shot,"screenshot exact pixels");
  auto imgs=imagesIn(page->document());req(imgs.size()==1,"raw png screenshot inserted");
  auto im=imgs.first().cf.toImageFormat();req(im.width()>0&&im.height()>0,"pasted image has dimensions");
  req(!im.name().isEmpty()&&QFile::exists(dir+"/"+im.name()),"pasted image saved to asset");
  QImage stored(dir+"/"+im.name());req(stored.size()==shot.size(),"pasted image size preserved");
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
 // 4) local file URL image paste
 {
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  QString pngPath=dir+"/local-shot.png";req(shot.save(pngPath),"save local png");
  auto*m=new QMimeData;m->setUrls({QUrl::fromLocalFile(pngPath)});QApplication::clipboard()->setMimeData(m);app.processEvents();
  page->pasteRich();app.processEvents();page->reflowLayout();app.processEvents();
  req(storedImage()==shot,"local image URL imported");
  const auto path=dir+"/assets/原图 中文.png";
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
  auto imgs=imagesIn(page->document());req(imgs.size()==1,"web html image one");QImage webimg(dir+"/"+imgs.first().cf.toImageFormat().name());req(!webimg.isNull()&&webimg.size()==shot.size(),"web html image stored");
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
  req(!out->text().contains(QChar::ObjectReplacementCharacter),"mixed image plain no object char");
   req(out->text().contains(QString::fromUtf8("说明文字")),"mixed image plain text preserved");
   QTemporaryDir other;
   ed->setAssetDirectory(other.path());ed->load("","");key(Qt::Key_V);
   auto images=imagesIn(page->document());
   req(images.size()==1&&page->toPlainText().contains("说明文字"),"mixed cross-directory paste");
   req(QImage(other.filePath(images.first().cf.toImageFormat().name())).convertToFormat(shot.format())==shot,
       "cross-directory asset persisted");
   ed->setAssetDirectory(dir);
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
    const QPoint edge=rect.bottomRight()-QPoint(1,0);
    QTest::mousePress(page->viewport(),Qt::LeftButton,Qt::NoModifier,edge);
    for(int dx:{15,30,45})QTest::mouseMove(page->viewport(),edge+QPoint(dx,0));
    QTest::mouseRelease(page->viewport(),Qt::LeftButton,Qt::NoModifier,edge+QPoint(45,0));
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
