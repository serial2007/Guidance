#include "tests/probe.h"
#include <archive.h>
#include <archive_entry.h>

namespace epub_probe {
static void check(bool ok, const QString &why) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", qPrintable(why));
    std::exit(1);
  }
}

static void fixture(const QString &path, bool toc) {
  QFile file(path);
  auto *zip = archive_write_new();
  check(file.open(QIODevice::WriteOnly) && archive_write_set_format_zip(zip) == ARCHIVE_OK &&
            archive_write_open_fd(zip, file.handle()) == ARCHIVE_OK,
        "open fixture");
  auto add = [&](const char *name, const QByteArray &bytes) {
    auto *entry = archive_entry_new();
    archive_entry_set_pathname(entry, name);
    archive_entry_set_size(entry, bytes.size());
    archive_entry_set_filetype(entry, AE_IFREG);
    check(archive_write_header(zip, entry) == ARCHIVE_OK &&
              archive_write_data(zip, bytes.constData(), bytes.size()) == bytes.size(),
          "write fixture");
    archive_entry_free(entry);
  };
  add("META-INF/container.xml",
      "<container><rootfiles><rootfile full-path=\"OPS/content.opf\"/></rootfiles></container>");
  add("OPS/content.opf",
      "<package version=\"2.0\"><metadata xmlns:dc=\"http://purl.org/dc/elements/1.1/\">"
      "<dc:title>旧版书</dc:title></metadata><manifest>"
      "<item id='last' href='last.htm' media-type='text/html'/>"
      "<item id='ncx' href='Contents/book.ncx' media-type='application/x-dtbncx+xml'/>"
      "<item id='first' href='A%20B.xhtml' media-type='application/xhtml+xml'/></manifest>"
      "<spine toc='ncx'><itemref idref='first'/><itemref idref='last'/></spine></package>");
  if (toc)
    add("OPS/Contents/book.ncx",
        "<ncx><navMap><navPoint><navLabel><text>开篇</text></navLabel>"
        "<content src='../A%20B.xhtml#first'/><navPoint><navLabel><text>小节</text></navLabel>"
        "<content src='../A%20B.xhtml#section'/></navPoint></navPoint></navMap></ncx>");
  add("OPS/A B.xhtml",
      "<html><head><title>章节</title></head><body><h1 id='first'>甲</h1><p>第一段</p>"
      "<p>前<ruby>競合<rp>（</rp><rt>きょうごう</rt><rp>）</rp></ruby>後</p>"
      "<p><ruby>\n<rb>東</rb>\n<rb>京</rb><rt>とう</rt>\n<rt><span>きょう</span></rt></ruby></p>"
      "<h2 id='section'>乙</h2><p>第二段</p></body></html>");
  add("OPS/last.htm", "<p>续页</p><table><tr><td>外层<table><tr><td>内层甲</td>"
                       "<td>内层乙</td></tr></table>末尾</td></tr></table>");
  check(archive_write_close(zip) == ARCHIVE_OK, "close fixture");
  archive_write_free(zip);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  const auto from = temp.filePath("from"), to = temp.filePath("to");
  QDir().mkpath(from);
  QDir().mkpath(to);
  const auto file = temp.filePath("测试.epub");
  QString error;
  {
    Epub::Book single, imported;
    single.front = {"独立文件", "# 开篇 & **导读**\n\n甲\n\n### 小节\n\n乙\n\n"
                                "## 小节\n\n丙\n\n# 结尾\n\n```\n# 代码\n```", {}};
    check(Epub::write(file, QDir(from), single, error), error);
    if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
      QFile::copy(file, qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/headings.epub");
    check(Epub::read(file, QDir(to), imported, error), error);
    const auto &parts = imported.chapters;
    check(parts.size() == 4 && parts[0].title == "开篇 & 导读" &&
          parts[1].parent == 0 && parts[2].parent == 0 && parts[3].parent == -1 &&
          parts[1].body.contains("乙") && !parts[1].body.contains("丙") &&
          parts[2].body.contains("丙"), "heading links distinguish duplicate titles and skipped levels");
  }
  auto trees = [](NotebookWindow &d, Tree *&tree, Branch *&branch) {
    for (auto *w : d.findChildren<QTreeWidget *>()) {
      if (auto *t = dynamic_cast<Tree *>(w))
        tree = t;
      if (auto *t = dynamic_cast<Branch *>(w))
        branch = t;
    }
    check(tree && branch, "columns");
  };
  Tree *tree = nullptr;
  Branch *branch = nullptr;
  QImage picture(40, 24, QImage::Format_RGB32);
  picture.fill(Qt::green);
  {
    dataDirectory() = from;
    NotebookWindow d(from);
    check(d.start(), "start");
    trees(d, tree, branch);
    auto *root = tree->currentItem();
    root->setText(0, "书名 & 手记");
    auto *page = d.findChild<QTextEdit *>();
    page->insertPlainText("前言");
    auto *a = new Entry(nullptr, "第一章");
    auto *b = new Entry(nullptr, "第二章");
    auto *child = new Entry(nullptr, "内页");
    const auto ref = Formatting::saveAsset(picture, page->document()->baseUrl());
    a->setData(0, Body,
               "# 章节标题\n\n**粗体** [链接](https://example.org)\n\n![插图](" + ref + ")");
    b->setData(0, Body, "末章 $x+1$");
    child->setData(0, Body, "章节正文");
    branch->appendEntry(root, a);
    branch->appendEntry(root, child, a);
    auto *hidden = new Entry(nullptr, "私密章节");
    hidden->setData(0, Private, true);
    hidden->setData(0, Body, "![不导出](assets/missing.png)");
    branch->appendEntry(root, hidden);
    branch->appendEntry(root, b);
    check(d.exportEpub(file, root, error), error);
    QFile input(file);
    check(input.open(QIODevice::ReadOnly), "EPUB output");
    const auto header = input.read(58);
    check(header.startsWith("PK\003\004") && header.mid(8, 2) == QByteArray(2, 0) &&
              header.mid(28, 2) == QByteArray(2, 0) &&
              header.mid(30) == "mimetypeapplication/epub+zip",
          "first ZIP member is uncompressed mimetype without metadata");
    input.close();
    if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
      QFile::copy(file, qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/roundtrip.epub");
    const auto existing = temp.filePath("existing.epub");
    a->setData(0, Body, "![lost](assets/missing.png)");
    QFile old(existing);
    check(MdStore::writeBytes(existing, "keep") && !d.exportEpub(existing, root, error) &&
              old.open(QIODevice::ReadOnly) && old.readAll() == "keep",
          "failed export preserves destination");
    check(d.close(), "save original");
  }
  check(QDir(from).removeRecursively(), "remove original");
  dataDirectory() = to;
  auto verify = [&] {
    auto *book = tree->findItems("书名 & 手记", Qt::MatchExactly).value(0);
    check(book && book->data(0, Body).toString().contains("前言"), "book and preface");
    const auto pages = branch->entries(book);
    check(pages.size() == 2 && pages.first()->text(0) == "第一章" &&
              pages.last()->text(0) == "第二章" && pages.first()->childCount() == 1 &&
              pages.first()->child(0)->text(0) == "内页" &&
              pages.first()->child(0)->data(0, Body).toString().contains("章节正文"),
          "nested contents");
    const auto body = pages.first()->data(0, Body).toString();
    const auto image = QRegularExpression("assets/[a-f0-9]+\\.png").match(body).captured();
    check(body.contains("**粗体**") && body.contains("https://example.org") && !image.isEmpty() &&
              QImage(to + "/main/" + image).convertToFormat(picture.format()) == picture,
          "chapter emphasis, links and local picture: " + body);
  };
  {
    NotebookWindow d(to);
    check(d.start(), "destination");
    trees(d, tree, branch);
    const auto count = tree->topLevelItemCount();
    check(d.importEpub(file, error), error);
    verify();
    check(MdStore::writeBytes(file, "invalid") && !d.importEpub(file, error) &&
              tree->topLevelItemCount() == count + 1,
          "bad EPUB doesn't change the tree");
    check(d.close(), "save import");
  }
  {
    NotebookWindow d(to);
    check(d.start(), "restart");
    trees(d, tree, branch);
    verify();
  }
  for (bool toc : {true, false}) {
    fixture(file, toc);
    Epub::Book book;
    check(Epub::read(file, QDir(to), book, error), error);
    check(book.front.title == "旧版书" && book.chapters.size() == 2 &&
              book.chapters.first().body.contains("第一段") &&
              book.chapters.last().body.contains("续页") && book.chapters.last().body.contains("内层甲") &&
              book.chapters.last().body.contains("内层乙") && book.chapters.last().body.contains("末尾"),
          "EPUB 2 reading order");
    check(book.chapters.first().body.contains("前<ruby>競合<rt>きょうごう</rt></ruby>後") &&
          book.chapters.first().body.contains("<ruby>東<rt>とう</rt></ruby><ruby>京<rt>きょう</rt></ruby>"),
          "preserve EPUB readings without fallback parentheses");
    if (toc)
      check(book.chapters.last().parent == 0 && book.chapters.last().title == "小节" &&
                book.chapters.last().body.contains("第二段") &&
                !book.chapters.first().body.contains("第二段"),
            "NCX splits bookmarks inside one file");
    else
      check(book.chapters.first().body.contains("第二段") && book.chapters.last().parent == -1,
            "no bookmarks: one entry per spine page");
  }
  return 0;
}
} // namespace epub_probe
