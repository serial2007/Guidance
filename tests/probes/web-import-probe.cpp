#include "tests/probe.h"
#include "tests/viewportpixels.h"
#include <QtTest/QTest>
#include <QTcpServer>
#include <QTcpSocket>

namespace web_import_probe {
static void check(bool ok, const QString &why) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", qPrintable(why));
    std::exit(1);
  }
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  Editor edit;
  edit.resize(1050, 710);
  edit.setAssetDirectory(dir.path());
  edit.show();
  auto *page = dynamic_cast<WritingPage *>(edit.findChild<QTextEdit *>());
  check(page, "page");
  QImage photo(250, 266, QImage::Format_RGB32);
  photo.fill(Qt::magenta);
  QByteArray png;
  QBuffer out(&png);
  out.open(QIODevice::WriteOnly);
  check(photo.save(&out, "PNG"), "photo");
  const QByteArray html =
      "<html><head><meta charset='utf-8'><base href='../media/'></head><body>"
      "<p id='intro'><strong>前文</strong> <a id='next' href='next.html'>相关</a></p>"
      "<h2 id='cause'>成因</h2><span>[</span><a href='edit.html'>编辑</a><span>]</span>"
      "<figure><a href='file.html'>"
      "<img width='201' height='214' style='float:right' src='empty.gif' data-src='photo.png'></a>"
      "<figcaption>示例图注</figcaption></figure></body></html>";
  QTcpServer server;
  check(server.listen(QHostAddress::LocalHost), "local server");
  int photos = 0;
  std::function<void()> whileFetching;
  QObject::connect(&server, &QTcpServer::newConnection, &server, [&] {
    auto *socket = server.nextPendingConnection();
    QObject::connect(socket, &QTcpSocket::readyRead, socket, [&, socket] {
      if (!socket->canReadLine())
        return;
      const auto path = socket->readLine().split(' ').value(1);
      socket->readAll();
      if (whileFetching) std::exchange(whileFetching,{})();
      if (path == "/index") {
        socket->write(
            "HTTP/1.1 302 Found\r\nLocation: /book/page.htm\r\nContent-Length: 0\r\n\r\n");
      } else if (path == "/media/photo.png" || path == "/book/page.htm") {
        const bool image = path.endsWith(".png");
        photos += int(image);
        const auto bytes = image ? png : html;
        socket->write(QByteArray("HTTP/1.1 200 OK\r\nContent-Type: ") +
                      (image ? "image/png" : "text/html; charset=UTF-8") +
                      "\r\nConnection: close\r\nContent-Length: " +
                      QByteArray::number(bytes.size()) + "\r\n\r\n" + bytes);
      } else
        socket->write("HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n");
      socket->disconnectFromHost();
    });
  });
  const QString host = "http://127.0.0.1:" + QString::number(server.serverPort());
  QString error;
  app.clipboard()->setText("剪贴板原文");
  auto verify = [&](bool copy) {
    app.processEvents();
    auto *doc = page->document();
    const auto cursor = doc->find(QString(QChar::ObjectReplacementCharacter));
    check(!cursor.isNull() && doc->toPlainText().count(QChar::ObjectReplacementCharacter) == 1,
          "pasted one photo");
    const auto img = cursor.charFormat().toImageFormat();
    check(page->imageForFormat(img).convertToFormat(photo.format()) == photo, "image decoded");
    if (copy)
      check(img.name().startsWith("assets/") &&
                QImage(dir.filePath(img.name())).convertToFormat(photo.format()) == photo,
            "stored pixels and relative reference: " + img.name());
    else
      check(img.name() == host + "/media/photo.png", "disabled copy retains URL");
    auto start = cursor;
    start.setPosition(cursor.selectionStart());
    auto point = page->cursorRect(start).topLeft() + QPoint(100, 107);
    // A cold local thumbnail is decoded asynchronously. Check the actual
    // backing store so a forced grab cannot hide a missed repaint.
    check(QTest::qWaitFor([&] {
            return viewportPixels(page->viewport(), QRectF(point, QSizeF(1,1))).pixelColor(0,0)==Qt::magenta;
          }, 3000) &&
              page->cursorRect(doc->find("编辑")).bottom() < page->cursorRect(start).top() &&
              page->cursorRect(doc->find("示例图注")).top() > point.y(),
          "visible photo between editing controls and caption");
    check(doc->find("前文").charFormat().fontWeight() >= QFont::Bold &&
              doc->toPlainText().contains("示例图注"),
          "page content");
    const auto md = Markdown::write(doc);
    check(!doc->find("成").charFormat().isAnchor(), "heading id became link: " + md);
    check(doc->toPlainText().contains("[编辑]"), "bracketed link: " + doc->toPlainText() + "\n" + md);
    for (const auto *letter : {"相", "关"}) {
      const auto link = doc->find(letter).charFormat();
      check(link.isAnchor() && link.anchorHref().endsWith("/next.html"),
            "missing destination on " + QString(letter) + ": " + md);
    }
  };
  for (bool copy : {true, false}) {
    preferences().setValue("copyPastedImages", copy);
    edit.load("保留", {});
    page->moveCursor(QTextCursor::End);
    check(edit.importWebPage(QUrl(host + "/index"), error), error);
    check(page->document()->find("相关").charFormat().anchorHref() == host + "/media/next.html",
          "base after redirect");
    verify(copy);
    const auto md = Markdown::write(page->document()), rich = RichDocument::write(page->document());
    page->undoWithCursor();
    check(page->toPlainText() == "保留", "one undo");
    if (copy) {
      edit.load(md, rich);
      verify(true);
      edit.load(md, {});
      verify(true);
    }
  }
  check(photos == 2 && app.clipboard()->text() == "剪贴板原文",
        "downloads once and keeps clipboard");
  check(!edit.importWebPage(QUrl(host + "/missing"), error) && page->toPlainText() == "保留",
        "HTTP failure keeps text");
  page->selectAll();
  check(!edit.importWebPage(QUrl(host + "/media/photo.png"), error) &&
            page->textCursor().selectedText() == "保留",
        "binary response leaves selection intact");
  const auto empty = dir.filePath("empty.html");
  check(MdStore::writeBytes(empty,
                            "<html><body><script>document.write('test')</script></body></html>") &&
            !edit.importWebPage(QUrl::fromLocalFile(empty), error) &&
            page->textCursor().selectedText() == "保留",
        "script-only page leaves selection intact");
  preferences().setValue("copyPastedImages", true);
  {
    const auto raw = page->document()->toRawText();
    bool intervened = false;
    auto move = [&] {
      intervened = true;
      page->setTextCursor(QTextCursor(page->document()));
    };
    whileFetching = move;
    check(!edit.importWebPage(QUrl(host + "/index"), error) && intervened &&
          page->document()->toRawText()==raw && !page->history.canUndo(),
          "late page download used a different selection");
    for (bool reading : {false,true}) {
      page->selectAll();
      QMimeData remote;
      remote.setHtml("<p>新内容<img src='" + host + "/pending.png'></p>");
      intervened = false;
      whileFetching = move;
      QScopedValueRollback<bool> autoMode(page->automaticReading,reading);
      page->pasteMime(&remote, WritingPage::Paste::Rich);
      check(intervened && page->document()->toRawText()==raw &&
            page->textCursor().position()==0 && !page->history.canUndo(),
            "image completion published into a different selection or left a history step");
    }
  }
  auto *clip = new QMimeData;
  clip->setHtml(QString::fromUtf8(html).replace("../media/", host + "/media/"));
  clip->setText("前文 相关\n成因\n示例图注");
  QImage placeholder(1, 1, QImage::Format_ARGB32);
  placeholder.fill(Qt::transparent);
  clip->setImageData(placeholder);
  app.clipboard()->setMimeData(clip);
  page->selectAll();
  page->pasteRich();
  verify(true);
  check(!page->toPlainText().contains("保留"), "replace only selected text");
  edit.load("", {});
  edit.showSource(true);
  edit.findChild<QMarkdownTextEdit *>()->paste();
  edit.showSource(false);
  verify(true);
  check(QDir(dir.path()).mkpath("media") && QDir(dir.path()).mkpath("book") &&
            photo.save(dir.filePath("media/photo.png")),
        "local image");
  const auto path = dir.filePath("book/本地.htm");
  check(MdStore::writeBytes(path, html), "local file");
  edit.load("", {});
  edit.setPureMarkdownMode(true);
  check(edit.importWebPage(QUrl::fromLocalFile(path), error), error);
  verify(true);
  edit.load("", {});
  edit.showSource(true);
  check(edit.importWebPage(QUrl::fromLocalFile(path), error), error);
  check(edit.findChild<QMarkdownTextEdit *>()->toPlainText().contains("](assets/"),
        "source import");
  return 0;
}
} // namespace web_import_probe
