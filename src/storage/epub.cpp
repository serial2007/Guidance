#include "storage/epub.h"
#include "document/document.h"
#include "editor/formatting.h"
#include "document/formula.h"
#include "storage/mdstore.h"
#include "app/tree.h"
#include <QDomDocument>
#include <QStringDecoder>
#include <archive.h>
#include <archive_entry.h>
#include <zlib.h>

namespace Epub {
namespace {
constexpr qint64 MaxMember = 64LL << 20;
constexpr qint64 MaxBook = 512LL << 20;
using Files = QHash<QString, QByteArray>;

// Keep archive names virtual. No ZIP member or HTML resource is extracted
// to a path supplied by the book.
bool unpack(const QString &path, Files &files) {
  QFile input(path);
  std::unique_ptr<archive, decltype(&archive_read_free)> zip(archive_read_new(), archive_read_free);
  if (!input.open(QIODevice::ReadOnly) ||
      archive_read_support_format_zip_seekable(zip.get()) != ARCHIVE_OK ||
      archive_read_open_fd(zip.get(), input.handle(), 65536) != ARCHIVE_OK)
    return false;
  qint64 remaining = MaxBook;
  archive_entry *entry = nullptr;
  int status;
  while ((status = archive_read_next_header(zip.get(), &entry)) == ARCHIVE_OK) {
    if (archive_entry_filetype(entry) == AE_IFDIR)
      continue;
    auto name = QString::fromUtf8(archive_entry_pathname_utf8(entry));
    if (name.isEmpty())
      name = QString::fromUtf8(archive_entry_pathname(entry));
    const auto size = archive_entry_size(entry);
    if (archive_entry_filetype(entry) != AE_IFREG || archive_entry_is_encrypted(entry) ||
        archive_entry_hardlink(entry) || name.isEmpty() || name.startsWith('/') ||
        name.contains('\\') || name.contains(':') || name.split('/').contains("..") || size < 0 ||
        size > MaxMember || size > remaining || files.size() >= 65535)
      return false;
    name = QDir::cleanPath(name);
    if (files.contains(name))
      return false;
    remaining -= size;
    QByteArray bytes(size, Qt::Uninitialized);
    char extra;
    if (archive_read_data(zip.get(), bytes.data(), size) != size ||
        archive_read_data(zip.get(), &extra, 1) != 0)
      return false;
    files.insert(name, std::move(bytes));
  }
  return status == ARCHIVE_EOF && archive_read_close(zip.get()) == ARCHIVE_OK;
}

QString resolve(const QString &from, const QString &href) {
  const QUrl ref(href);
  if (!ref.isRelative() || !ref.host().isEmpty())
    return {};
  const auto path = ref.path();
  if (path.isEmpty())
    return from;
  const auto base = from.left(from.lastIndexOf('/') + 1);
  return QDir::cleanPath(path.startsWith('/') ? path.mid(1) : base + path);
}

QDomElement xml(const QByteArray &bytes) {
  QDomDocument doc;
  if (!doc.setContent(
          QByteArray(bytes).replace("&nbsp;", "&#160;"),
          QDomDocument::ParseOptions(QDomDocument::ParseOption::UseNamespaceProcessing) |
              QDomDocument::ParseOption::PreserveSpacingOnlyNodes))
    return {};
  return doc.documentElement();
}

struct Bookmark {
  QString title, path, fragment;
  int parent;
};
QList<Bookmark> bookmarks(const Files &files, const QString &path, bool ncx) {
  const auto root = xml(files.value(path));
  QDomElement container;
  if (ncx) {
    container = root.firstChildElement("navMap");
  } else {
    const auto navs = root.elementsByTagName("nav");
    for (int i = 0; i < navs.size(); ++i) {
      const auto nav = navs.at(i).toElement();
      const auto type = nav.attributeNS("http://www.idpf.org/2007/ops", "type");
      if (type.split(' ').contains("toc") || nav.attribute("role") == "doc-toc" ||
          navs.size() == 1) {
        container = nav.elementsByTagName("ol").at(0).toElement();
        break;
      }
    }
  }
  QList<Bookmark> items;
  const QString tag = ncx ? "navPoint" : "li";
  std::function<void(QDomElement, int, int)> visit = [&](QDomElement list, int parent, int depth) {
    if (depth > MaxTreeDepth)
      return;
    for (auto li = list.firstChildElement(tag); !li.isNull() && items.size() < MaxNodes;
         li = li.nextSiblingElement(tag)) {
      // In a Guidance atlas, section headings belong to the entry body.
      // Reimporting the reader's shortcuts must not split that entry.
      if (!ncx && li.attribute("data-guidance-heading") == "true")
        continue;
      auto label = li.firstChildElement(ncx ? "navLabel" : "a");
      if (label.isNull() && !ncx)
        label = li.firstChildElement("span");
      const auto href =
          ncx ? li.firstChildElement("content").attribute("src") : label.attribute("href");
      const int index = items.size();
      items.append({label.text().simplified(), href.isEmpty() ? QString() : resolve(path, href),
                    QUrl(href).fragment(QUrl::FullyDecoded), parent});
      visit(ncx ? li : li.firstChildElement("ol"), index, depth + 1);
    }
  };
  visit(container, -1, 1);
  return items;
}

// Resolve only resources in the package, never through QTextDocument's file loader.
class ChapterDocument : public QTextDocument {
  QVariant loadResource(int, const QUrl &) override { return {}; }
};

// Qt's HTML reader flattens ruby into the surrounding text. Extract the
// associations first, including XHTML with separate rb and rt sequences.
void readChapter(ChapterDocument &doc, QString html) {
  if (!html.contains("<ruby", Qt::CaseInsensitive)) {
    Markdown::readHtml(doc,html);
    return;
  }
  QString marker = QChar(0xe003);
  while (html.contains(marker))
    marker += QChar(0xe004);
  marker += "ruby";
  QList<Ruby::Annotation> notes;
  static const QRegularExpression tags(
      R"rx(<ruby\b[^>]*>(?:(?!<ruby\b).)*?</ruby\s*>)rx",
      QRegularExpression::CaseInsensitiveOption | QRegularExpression::DotMatchesEverythingOption);
  QString masked;
  qsizetype copied = 0;
  for (const auto &match : tags.globalMatch(html)) {
    const auto ruby = xml(match.captured().toUtf8());
    if (ruby.isNull())
      continue;
    QStringList bases;
    QList<Ruby::Annotation> readings;
    QString pending;
    auto flush = [&] {
      if (!pending.trimmed().isEmpty())
        bases.append(pending.trimmed());
      pending.clear();
    };
    for (auto node = ruby.firstChild(); !node.isNull(); node = node.nextSibling()) {
      const auto elem = node.toElement();
      const auto tag = elem.tagName().toLower();
      if (tag == "rt") {
        flush();
        readings.append({elem.text().trimmed(), elem.attribute("style")});
      } else if (tag == "rb") {
        flush();
        bases.append(elem.text().trimmed());
      } else if (tag != "rp" && tag != "rtc") {
        pending += node.isText() ? node.nodeValue() : elem.text();
      }
    }
    flush();
    if (readings.size() == 1 && bases.size() > 1)
      bases = {bases.join(QString())};
    if (bases.isEmpty() || bases.size() != readings.size())
      continue;
    masked += QStringView(html).mid(copied, match.capturedStart() - copied);
    for (int i = 0; i < bases.size(); ++i) {
      QString key;
      if (!readings[i].text.isEmpty() && !bases[i].isEmpty()) {
        key = marker + QString::number(notes.size()) + marker;
        notes.append(readings[i]);
      }
      masked += key + bases[i].toHtmlEscaped() + key;
    }
    copied = match.capturedEnd();
  }
  Markdown::readHtml(doc,masked + html.mid(copied));
  Ruby::restore(&doc, marker, notes);
}

void appendText(QString &body, const QString &part) {
  if (!part.isEmpty()) {
    if (!body.isEmpty())
      body += "\n\n";
    body += part;
  }
}
} // namespace

bool read(const QString &file, const QDir &data, Book &book, QString &error) {
  error = "无法读取 EPUB，文件损坏、加密或过大。";
  Files files;
  if (!unpack(file, files))
    return false;
  const auto container = xml(files.value("META-INF/container.xml"));
  auto package = container.elementsByTagName("rootfile").at(0).toElement().attribute("full-path");
  if (!files.contains(package))
    for (auto it = files.cbegin(); it != files.cend(); ++it)
      if (it.key().endsWith(".opf", Qt::CaseInsensitive)) {
        package = it.key();
        break;
      }
  const auto opf = xml(files.value(package));
  if (opf.tagName() != "package")
    return false;
  book = {};
  book.front.title =
      opf.firstChildElement("metadata").firstChildElement("title").text().simplified();
  if (book.front.title.isEmpty())
    book.front.title = QFileInfo(file).completeBaseName();
  QHash<QString, QString> manifest;
  QString nav, ncx;
  QStringList documents;
  const auto items = opf.firstChildElement("manifest");
  for (auto item = items.firstChildElement("item"); !item.isNull();
       item = item.nextSiblingElement("item")) {
    const auto name = resolve(package, item.attribute("href"));
    if (!files.contains(name))
      continue;
    manifest.insert(item.attribute("id"), name);
    const auto type = item.attribute("media-type");
    if (item.attribute("properties").simplified().split(' ').contains("nav"))
      nav = name;
    else if (type == "application/x-dtbncx+xml" || name.endsWith(".ncx"))
      ncx = name;
    else if (type == "application/xhtml+xml" || type == "text/html" || name.endsWith("html"))
      documents << name;
  }
  const auto spine = opf.firstChildElement("spine");
  const QSet<QString> valid(documents.begin(), documents.end());
  QStringList order;
  for (auto ref = spine.firstChildElement("itemref"); !ref.isNull();
       ref = ref.nextSiblingElement("itemref")) {
    const auto path = manifest.value(ref.attribute("idref"));
    if (valid.contains(path))
      order << path;
  }
  if (order.isEmpty())
    order = documents;
  order.removeDuplicates();
  if (order.isEmpty())
    return false;
  auto toc = bookmarks(files, nav, false);
  if (toc.isEmpty())
    toc = bookmarks(files, manifest.value(spine.attribute("toc"), ncx), true);
  const QSet<QString> chapters(order.begin(), order.end());
  QHash<QString, QList<int>> byFile;
  for (int i = 0; i < toc.size(); ++i) {
    const auto &mark = toc.at(i);
    if (chapters.contains(mark.path))
      byFile[mark.path].append(i);
    book.chapters.append(
        {mark.title.isEmpty() ? QStringLiteral("未命名") : mark.title, {}, {}, mark.parent});
  }
  if (byFile.isEmpty())
    book.chapters.clear();
  const auto base = QUrl::fromLocalFile(data.absolutePath() + '/');
  QHash<QString, QString> images;
  int current = -1;
  bool readable = false;
  for (const auto &path : order) {
    ChapterDocument doc;
    doc.setBaseUrl(QUrl("epub:/" + path));
    auto bytes = files.value(path);
    // Fixed-layout covers commonly use a single SVG image wrapper.
    static const QRegularExpression svgImage(
        R"rx(<image\b[^>]*\b(?:xlink:)?href\s*=\s*["']([^"']+)["'][^>]*>)rx",
        QRegularExpression::CaseInsensitiveOption);
    auto decoder = QStringDecoder::decoderForHtml(bytes);
    QString html = decoder.isValid() ? QString(decoder(bytes)) : QString::fromUtf8(bytes);
    html.replace(svgImage, "<img src=\"\\1\"/>");
    readChapter(doc, html);
    Markdown::flattenNestedTables(&doc);
    QHash<QString, int> anchors;
    struct Run {
      int from, length;
      QTextCharFormat format;
    };
    QList<Run> edits;
    QString heading;
    for (auto b = doc.begin(); b.isValid(); b = b.next()) {
      if (heading.isEmpty() && b.blockFormat().headingLevel())
        heading = b.text().simplified();
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        auto f = frag.charFormat();
        for (const auto &id : f.anchorNames())
          anchors.insert(id, frag.position());
        if (f.isAnchor() && QUrl(f.anchorHref()).isRelative()) {
          f.clearProperty(QTextFormat::IsAnchor);
          f.clearProperty(QTextFormat::AnchorName);
          f.clearProperty(QTextFormat::AnchorHref);
        }
        if (f.isImageFormat()) {
          const auto src = f.toImageFormat().name();
          const bool embedded = src.startsWith("data:image/", Qt::CaseInsensitive);
          const auto name = embedded ? src : resolve(path, src);
          if (!images.contains(name) && (embedded || files.contains(name))) {
            QByteArray bytes;
            if (embedded) {
              const auto comma = src.indexOf(',');
              const auto payload = src.mid(comma + 1).toLatin1();
              bytes = src.left(comma).endsWith(";base64", Qt::CaseInsensitive)
                          ? QByteArray::fromBase64(payload)
                          : QByteArray::fromPercentEncoding(payload);
            } else {
              bytes = files.value(name);
            }
            const auto image = QImage::fromData(bytes);
            const auto ref = Formatting::saveAsset(image, base);
            if (!image.isNull() && ref.isEmpty()) {
              error = "无法写入图片素材：" + name.left(160);
              return false;
            }
            images.insert(name, ref);
          }
          const auto local = images.value(name);
          if (!local.isEmpty())
            f.setProperty(QTextFormat::ImageName, local);
          else if (QUrl(src).scheme() != "https" && QUrl(src).scheme() != "http")
            f = {};
        }
        if (f != frag.charFormat())
          edits.append({frag.position(), frag.length(), f});
      }
    }
    QTextCursor c(&doc);
    for (const auto &edit : edits) {
      c.setPosition(edit.from);
      c.setPosition(edit.from + edit.length, QTextCursor::KeepAnchor);
      c.setCharFormat(edit.format);
    }
    QMap<int, int> cuts;
    if (byFile.isEmpty()) {
      if (heading.isEmpty())
        heading = doc.metaInformation(QTextDocument::DocumentTitle).simplified();
      cuts.insert(0, book.chapters.size());
      book.chapters.append(
          Section{heading.isEmpty() ? QFileInfo(path).completeBaseName() : heading, {}, {}});
    } else {
      for (int i : byFile.value(path)) {
        const auto &mark = toc.at(i);
        int start = anchors.value(mark.fragment, 0);
        if (!mark.fragment.isEmpty() && !anchors.contains(mark.fragment)) {
          const auto hit = doc.find(mark.title);
          if (!hit.isNull())
            start = hit.block().position();
        }
        cuts.insert(start, i);
      }
    }
    int start = 0;
    auto append = [&](int end) {
      if (end <= start)
        return;
      c.setPosition(start);
      c.setPosition(end, QTextCursor::KeepAnchor);
      ChapterDocument part;
      QTextCursor insert(&part);
      insert.setBlockFormat(doc.findBlock(start).blockFormat());
      insert.insertFragment(QTextDocumentFragment(c));
      auto md = Markdown::write(&part, true).trimmed();
      md.remove(QChar::ObjectReplacementCharacter);
      readable |= !md.isEmpty();
      appendText(current < 0 ? book.front.body : book.chapters[current].body, md);
    };
    for (auto cut = cuts.cbegin(); cut != cuts.cend(); ++cut) {
      append(cut.key());
      start = cut.key();
      current = cut.value();
    }
    append(doc.characterCount() - 1);
  }
  if (!readable) {
    error = "EPUB 中没有可读取的正文。";
    return false;
  }
  auto tooLarge = [](const Section &s) { return s.body.toUtf8().size() > MdStore::MaxBytes; };
  if (tooLarge(book.front) || std::any_of(book.chapters.cbegin(), book.chapters.cend(), tooLarge)) {
    error = "章节正文超过词条大小限制。";
    return false;
  }
  error.clear();
  return true;
}

namespace {
// OCF requires the first ZIP member ("mimetype") to be stored with *no*
// extra fields. libarchive's ZIP writer adds timestamps and Unix ownership.
class Container {
  QSaveFile file;
  QDataStream out{&file};
  struct Record {
    QByteArray name;
    quint32 offset, crc, packed, size;
    quint16 method;
  };
  QList<Record> records;
  qint64 remaining = MaxBook;
  void header(const Record &r) {
    out << quint16(20) << quint16(0) << r.method << quint16(0) << quint16(33) << r.crc << r.packed
        << r.size << quint16(r.name.size()) << quint16(0);
  }

public:
  explicit Container(const QString &name) : file(name) {
    out.setByteOrder(QDataStream::LittleEndian);
  }
  bool open() {
    return file.open(QIODevice::WriteOnly) && add("mimetype", "application/epub+zip", false);
  }
  bool add(const QString &name, const QByteArray &bytes, bool compress = true) {
    if (records.size() >= 65534 || bytes.isEmpty() || bytes.size() > MaxMember ||
        bytes.size() > remaining)
      return false;
    remaining -= bytes.size();
    // ZIP uses raw deflate, without qCompress's length, zlib header or Adler-32.
    auto content = compress ? qCompress(bytes) : bytes;
    if (compress) {
      if (content.size() <= 10)
        return false;
      content = content.sliced(6, content.size() - 10);
    }
    const auto crc = crc32(0, reinterpret_cast<const Bytef *>(bytes.constData()), bytes.size());
    Record r{name.toLatin1(),         quint32(file.pos()),   quint32(crc),
             quint32(content.size()), quint32(bytes.size()), quint16(compress ? 8 : 0)};
    out << quint32(0x04034b50);
    header(r);
    records.append(r);
    return out.status() == QDataStream::Ok && file.write(r.name) == r.name.size() &&
           file.write(content) == content.size();
  }
  bool commit() {
    const auto start = quint32(file.pos());
    for (const auto &r : records) {
      out << quint32(0x02014b50) << quint16(20);
      header(r);
      out << quint16(0) << quint16(0) << quint16(0) << quint32(0) << r.offset;
      if (file.write(r.name) != r.name.size())
        return false;
    }
    const auto length = quint32(file.pos() - start);
    out << quint32(0x06054b50) << quint16(0) << quint16(0) << quint16(records.size())
        << quint16(records.size()) << length << start << quint16(0);
    return out.status() == QDataStream::Ok && file.commit();
  }
};

QByteArray xhtml(const QString &title, const QString &body) {
  return ("<?xml version=\"1.0\" encoding=\"utf-8\"?>"
          "<html xmlns=\"http://www.w3.org/1999/xhtml\" xmlns:epub=\"http://www.idpf.org/2007/ops\""
          " xml:lang=\"zh\"><head><title>" +
          title.toHtmlEscaped() +
          "</title><style>" + ImageMeta::exportCss + "</style></head>" +
          body + "</html>")
      .toUtf8();
}

void cleanXhtml(QDomElement element, QList<QDomElement> &headings, QSet<QString> &ids) {
  // QTextDocument exports HTML 4 presentation attributes, not XHTML 5.
  for (const auto *key : {"cellspacing", "cellpadding", "border", "bgcolor", "valign"})
    element.removeAttribute(key);
  if (element.tagName() != "img") {
    element.removeAttribute("width");
    element.removeAttribute("height");
  }
  if (element.hasAttribute("align")) {
    element.setAttribute("style", "text-align:" + element.attribute("align") + ";" +
                                      element.attribute("style"));
    element.removeAttribute("align");
  }
  if (element.tagName() == "a" && element.hasAttribute("name")) {
    element.setAttribute("id", element.attribute("name"));
    element.removeAttribute("name");
  }
  if (element.hasAttribute("id"))
    ids.insert(element.attribute("id"));
  const auto tag = element.tagName();
  if (tag.size() == 2 && tag[0] == 'h' && tag[1] >= '1' && tag[1] <= '6')
    headings.append(element);
  for (auto child = element.firstChildElement(); !child.isNull();
       child = child.nextSiblingElement())
    cleanXhtml(child, headings, ids);
}
} // namespace

bool write(const QString &file, const QDir &data, const Book &book, QString &error,
           const std::function<void(int)> &progress) {
  error = "无法写入 EPUB：" + file;
  Container zip(file);
  if (!zip.open() ||
      !zip.add(
          "META-INF/container.xml",
          "<container version=\"1.0\" xmlns=\"urn:oasis:names:tc:opendocument:xmlns:container\">"
          "<rootfiles><rootfile full-path=\"EPUB/book.opf\" "
          "media-type=\"application/oebps-package+xml\"/>"
          "</rootfiles></container>"))
    return false;
  const QString title = book.front.title.isEmpty() ? QStringLiteral("未命名") : book.front.title;
  const auto uid = "urn:uuid:" + QUuid::createUuid().toString(QUuid::WithoutBraces);
  QString manifest = "<item id=\"nav\" properties=\"nav\" href=\"nav.xhtml\" "
                     "media-type=\"application/xhtml+xml\"/>"
                     "<item id=\"ncx\" href=\"toc.ncx\" media-type=\"application/x-dtbncx+xml\"/>";
  QString spine;
  QHash<QString, QString> images;
  struct Link { QString label, href; bool heading; };
  QList<Link> links;
  QHash<int, QList<int>> children;
  auto addLink = [&](int parent, const QString &label, const QString &href, bool heading) {
    const int index = links.size();
    links.append({label.isEmpty() ? QStringLiteral("未命名") : label, href, heading});
    children[parent].append(index);
    return index;
  };
  auto chapter = [&](const Section &section, const QString &id, int parent) {
    ChapterDocument doc;
    const auto base = section.directory.isEmpty() ? data : QDir(section.directory);
    doc.setBaseUrl(QUrl::fromLocalFile(base.absolutePath() + "/"));
    if (!RichDocument::read(&doc, section.rich))
      Formula::readMarkdown(&doc, section.body, [](const QString &source, bool display, double size) {
        return Formula::makeFormat(source, display, size, 1);
      });
    Formula::embedForExport(&doc, true);
    auto html = Ruby::toHtml(&doc);
    auto body =
        xml(html.mid(html.indexOf("<body")).section("</body>", 0, 0).append("</body>").toUtf8());
    if (body.isNull())
      return false;
    body.removeAttribute("style");
    const auto root = body.firstChildElement("table");
    if (root.attribute("style").contains("-qt-table-type: root") &&
        !root.firstChildElement("tr").firstChildElement("td").isNull()) {
      auto cell = root.firstChildElement("tr").firstChildElement("td");
      while (!cell.firstChild().isNull())
        body.insertBefore(cell.firstChild(), root);
      body.removeChild(root);
    }
    QList<QDomElement> tagsByHeading;
    QSet<QString> ids;
    cleanXhtml(body, tagsByHeading, ids);
    const auto href = id + ".xhtml";
    const auto headings = Markdown::headings(&doc);
    const int first = links.size();
    int serial = 0;
    for (int i = 0; i < tagsByHeading.size() && i < headings.size(); ++i) {
      auto tag = tagsByHeading.at(i);
      QString anchor = tag.attribute("id");
      if (anchor.isEmpty()) {
        do {
          anchor = "heading-" + QString::number(++serial);
        } while (ids.contains(anchor));
        tag.setAttribute("id", anchor);
      }
      const auto &h = headings.at(i);
      addLink(h.parent < 0 ? parent : first + h.parent, h.title, href + "#" + anchor, true);
    }
    if (book.chapters.isEmpty() && links.isEmpty())
      addLink(-1, title, href, false);
    const auto tags = body.elementsByTagName("img");
    bool remote = false;
    for (int j = 0; j < tags.size(); ++j) {
      auto tag = tags.at(j).toElement();
      const QString src = tag.attribute("src");
      if (!tag.hasAttribute("alt"))
        tag.setAttribute("alt", "");
      const QUrl url(src);
      if (url.scheme() == "https" || url.scheme() == "http") {
        remote = true;
        continue;
      }
      const auto imageKey = url.isRelative() ? base.absoluteFilePath(src) : src;
      if (!images.contains(imageKey)) {
        const auto name = url.path();
        QImage pixels;
        if (src.startsWith("data:image/"))
          pixels.loadFromData(QByteArray::fromBase64(src.section(',', 1).toLatin1()));
        else if (url.isLocalFile())
          pixels.load(url.toLocalFile());
        else if (url.isRelative() && url.host().isEmpty() && !QDir::isAbsolutePath(name) &&
                 !QDir::cleanPath(name).startsWith("../"))
          pixels.load(base.filePath(name));
        QByteArray bytes;
        QBuffer buffer(&bytes);
        buffer.open(QIODevice::WriteOnly);
        const auto key = "img" + QString::number(images.size());
        const auto ref = "images/" + key + ".png";
        if (pixels.isNull() || !pixels.save(&buffer, "PNG") ||
            !zip.add("EPUB/" + ref, bytes, false)) {
          error = "无法打包图片：" + src.left(200);
          return false;
        }
        images.insert(imageKey, ref);
        manifest += "<item id=\"" + key + "\" href=\"" + ref + "\" media-type=\"image/png\"/>";
      }
      tag.setAttribute("src", images.value(imageKey));
    }
    manifest += "<item id=\"" + id + "\" href=\"" + href +
                "\" media-type=\"application/xhtml+xml\"" +
                (remote ? " properties=\"remote-resources\"" : "") + "/>";
    spine += "<itemref idref=\"" + id + "\"/>";
    QString content;
    QTextStream stream(&content);
    body.save(stream, -1);
    stream.flush();
    return zip.add("EPUB/" + href, xhtml(section.title, content));
  };
  if ((!book.front.body.isEmpty() || !book.front.rich.isEmpty() || book.chapters.isEmpty()) &&
      !chapter(book.front, "front", -1))
    return false;
  if (progress) progress(1);
  QList<int> sections;
  for (int i = 0; i < book.chapters.size(); ++i) {
    const auto &section = book.chapters.at(i);
    if (section.parent < -1 || section.parent >= i)
      return false;
    const auto id = "c" + QString::number(i);
    const int parent = section.parent < 0 ? -1 : sections.at(section.parent);
    sections.append(addLink(parent, section.title, id + ".xhtml", false));
    if (!chapter(section, id, sections.last()))
      return false;
    if (progress) progress(i+2);
  }
  QString nav, ncx;
  std::function<void(int)> entry = [&](int i) {
    const auto &link = links.at(i);
    const auto label = link.label.toHtmlEscaped(), href = link.href.toHtmlEscaped();
    nav += link.heading && !book.chapters.isEmpty() ? "<li data-guidance-heading=\"true\">" : "<li>";
    nav += "<a href=\"" + href + "\">" + label + "</a>";
    ncx += "<navPoint id=\"n" + QString::number(i) + "\"><navLabel><text>" + label +
           "</text></navLabel><content src=\"" + href + "\"/>";
    if (children.contains(i)) {
      nav += "<ol>";
      for (int n : children.value(i))
        entry(n);
      nav += "</ol>";
    }
    nav += "</li>";
    ncx += "</navPoint>";
  };
  for (int n : children.value(-1))
    entry(n);
  const auto navigation =
      xhtml(title, "<body><nav epub:type=\"toc\"><h1>目录</h1><ol>" + nav + "</ol></nav></body>");
  const auto legacy = ("<ncx xmlns=\"http://www.daisy.org/z3986/2005/ncx/\" version=\"2005-1\">"
                       "<head><meta name=\"dtb:uid\" content=\"" +
                       uid + "\"/></head><docTitle><text>" + title.toHtmlEscaped() +
                       "</text></docTitle><navMap>" + ncx + "</navMap></ncx>")
                          .toUtf8();
  const auto opf =
      ("<package xmlns=\"http://www.idpf.org/2007/opf\" version=\"3.0\" unique-identifier=\"uid\">"
       "<metadata xmlns:dc=\"http://purl.org/dc/elements/1.1/\"><dc:identifier id=\"uid\">" +
       uid + "</dc:identifier><dc:title>" + title.toHtmlEscaped() +
       "</dc:title><dc:language>zh</dc:language><meta property=\"dcterms:modified\">" +
       QDateTime::currentDateTimeUtc().toString(Qt::ISODate) + "</meta></metadata><manifest>" +
       manifest + "</manifest><spine toc=\"ncx\">" + spine + "</spine></package>")
          .toUtf8();
  if (!zip.add("EPUB/nav.xhtml", navigation) || !zip.add("EPUB/toc.ncx", legacy) ||
      !zip.add("EPUB/book.opf", opf) || !zip.commit())
    return false;
  error.clear();
  return true;
}
} // namespace Epub
