#include "storage/pdfoutline.h"
#include <QSaveFile>

namespace PdfOutline {
namespace {
QByteArray number(qint64 n) { return QByteArray::number(n); }
QByteArray ref(int id) { return number(id) + " 0 R"; }

QByteArray title(const QString &text) {
  QByteArray bytes;
  for (auto ch : text) {
    bytes += char(ch.unicode() >> 8);
    bytes += char(ch.unicode());
  }
  return "<FEFF" + bytes.toHex() + ">";
}

struct Node {
  int first = 0, last = 0, prev = 0, next = 0, count = 0;
};
} // namespace

// QPdfWriter has no outline API. Only read its own classic cross-reference
// table and flat page tree, never search compressed streams for PDF tokens.
bool save(QTemporaryFile &pdf, const QString &path, const QList<Mark> &marks) {
  if (marks.isEmpty() || !pdf.flush() || !pdf.seek(qMax<qint64>(0, pdf.size() - 1024)))
    return false;
  const auto tail = pdf.readAll();
  const auto start = tail.lastIndexOf("startxref");
  const auto trailerPos = tail.lastIndexOf("trailer");
  if (trailerPos < 0 || start <= trailerPos || !tail.trimmed().endsWith("%%EOF"))
    return false;
  const auto xref = tail.mid(start + 9).simplified().split(' ').first().toLongLong();
  auto trailer = tail.mid(trailerPos, start - trailerPos).simplified();
  const auto fields = trailer.split(' ');
  const int root = fields.value(fields.indexOf("/Root") + 1).toInt();
  const int base = fields.value(fields.indexOf("/Size") + 1).toInt();
  if (root <= 0 || root >= base || !pdf.seek(xref) || pdf.readLine().trimmed() != "xref" ||
      pdf.readLine().simplified() != "0 " + number(base))
    return false;
  const auto offsets = pdf.pos();
  auto object = [&](int id) -> QByteArray {
    if (id <= 0 || id >= base || !pdf.seek(offsets + 20LL * id))
      return {};
    const auto pos = pdf.read(10).toLongLong();
    if (!pdf.seek(pos) || pdf.readLine().simplified() != number(id) + " 0 obj")
      return {};
    QByteArray data;
    while (pdf.pos() < xref) {
      const auto line = pdf.readLine();
      if (line.trimmed() == "endobj")
        return data.simplified();
      if (line.isEmpty())
        break;
      data += line;
    }
    return {};
  };
  auto catalog = object(root);
  const auto keys = catalog.split(' ');
  const auto pages = object(keys.value(keys.indexOf("/Pages") + 1).toInt());
  const auto kids = pages.indexOf("/Kids [");
  const auto end = pages.indexOf(']', kids);
  if (!catalog.endsWith(">>") || kids < 0 || end <= kids + 7)
    return false;
  const auto refs = pages.mid(kids + 7, end - kids - 7).trimmed().split(' ');
  if (refs.size() % 3 != 0)
    return false;
  for (int i = 0; i < refs.size(); i += 3)
    if (refs.at(i).toInt() <= 0 || refs.at(i + 1) != "0" || refs.at(i + 2) != "R")
      return false;
  QList<Node> nodes(marks.size() + 1);
  for (int i = 1; i < nodes.size(); ++i) {
    const auto &mark = marks.at(i - 1);
    const int parent = mark.parent + 1;
    if (parent < 0 || parent >= i || mark.page < 0 || mark.page >= refs.size() / 3)
      return false;
    auto &p = nodes[parent];
    if (p.last) {
      nodes[p.last].next = i;
      nodes[i].prev = p.last;
    } else {
      p.first = i;
    }
    p.last = i;
  }
  for (int i = marks.size(); i > 0; --i)
    nodes[marks.at(i - 1).parent + 1].count += 1 + nodes.at(i).count;

  QSaveFile out(path);
  if (!pdf.seek(0) || !out.open(QIODevice::WriteOnly))
    return false;
  while (pdf.pos() < pdf.size()) {
    const auto chunk = pdf.read(256 * 1024);
    if (chunk.isEmpty() || out.write(chunk) != chunk.size())
      return false;
  }
  // Append a standard incremental update, retaining Qt's links, document
  // metadata, page contents and original object offsets.
  QByteArray table = "xref\n0 1\n0000000000 65535 f \n" + number(root) + " 1\n";
  auto writeObject = [&](int id, const QByteArray &data) {
    table += number(out.pos()).rightJustified(10, '0') + " 00000 n \n";
    const auto bytes = number(id) + " 0 obj\n" + data + "\nendobj\n";
    return out.write(bytes) == bytes.size();
  };
  catalog.chop(2);
  if (!writeObject(root, catalog + " /PageMode /UseOutlines /Outlines " + ref(base) + " >>"))
    return false;
  table += number(base) + " " + number(nodes.size()) + "\n";
  for (int i = 0; i < nodes.size(); ++i) {
    const auto &n = nodes.at(i);
    QByteArray data = "<<";
    if (!i) {
      data += " /Type /Outlines";
    } else {
      const auto &m = marks.at(i - 1);
      // Some viewers ignore both coordinates if the left one is null.
      data += " /Title " + title(m.title) + " /Parent " + ref(base + 1 + m.parent) +
              " /Dest [" + refs.at(3 * m.page) + " 0 R /XYZ 0 " +
              QByteArray::number(m.top, 'f', 2) + " null]";
    }
    if (n.prev)
      data += " /Prev " + ref(base + n.prev);
    if (n.next)
      data += " /Next " + ref(base + n.next);
    if (n.first)
      data += " /First " + ref(base + n.first) + " /Last " + ref(base + n.last) + " /Count " + number(n.count);
    if (!writeObject(base + i, data + " >>"))
      return false;
  }
  trailer.replace("/Size " + number(base), "/Size " + number(base + nodes.size()));
  trailer.replace("trailer <<", "trailer\n<<");
  trailer.chop(2);
  table += trailer + " /Prev " + number(xref) + " >>\nstartxref\n" + number(out.pos()) + "\n%%EOF\n";
  return out.write(table) == table.size() && out.commit();
}
} // namespace PdfOutline
