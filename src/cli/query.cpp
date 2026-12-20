#include "cli/query.h"
#include "storage/durability.h"
#include "cli/cli.h"
#include "document/rawcode.h"
#include "storage/filelink.h"
#include "storage/mdstore.h"

namespace Cli {
namespace {
const QRegularExpression task(R"(^\s*(?:>\s*)*(?:[-+*]|\d+[.)])\s+\[([ xX])\](?:\s+|$)(.*)$)");
const QRegularExpression heading(R"(^(?:>\s*)*(#{1,6})(?:[ \t]+|$)(.*)$)");
const QRegularExpression underline(R"(^(?:=+|-+)$)");
const QRegularExpression token(
    R"rx((`+).*?\1|\\.|(!?)\[([^\]\n]*)\]\(<?((?:[^<>()\r\n]|\([^()\n]*\))+?)(?:>?(?:[ \t]+["'][^"'\r\n]*["'])?\))|(?<![\p{L}\p{N}_])#([\p{L}\p{N}_/-]+))rx");
}

QJsonObject taskEdit(const QJsonObject &request, QString &body) {
  const auto line = request["line"].toString().toInt();
  QString fence;
  int number = 0;
  qsizetype start = 0;
  for (auto text : QStringView(body).tokenize(u'\n')) {
    const bool code = RawCode::fencedLine(text.trimmed(), fence);
    if (++number == line) {
      const auto match = task.matchView(text);
      if (code || !match.hasMatch())
        break;
      const bool done = match.capturedView(1) != u" ";
      const bool next = request["toggle"].toBool() ? !done : request["done"].toBool();
      if (next != done)
        body[start + match.capturedStart(1)] = next ? 'x' : ' ';
      return success({{"line",line},{"done",next},{"changed",next != done}});
    }
    start += text.size() + 1;
  }
  return fail("该行没有 Markdown 任务。", 3);
}

QJsonObject readLines(const QJsonObject &r, const QString &body) {
  const int first = r["start"].toString("1").toInt();
  const int last = r["end"].toString("2147483647").toInt();
  qsizetype begin = 0, end = 0;
  int n = 0;
  for (auto text : QStringView(body).tokenize(u'\n')) {
    ++n;
    if (n < first)
      begin += text.size() + 1;
    if (n <= last)
      end += text.size() + 1;
  }
  if (first > n)
    return fail("起始行超出正文。", 3);
  return success({{"markdown",body.mid(begin, end - begin)},{"start",first},
                  {"end",qMin(last,n)},{"lines",n}});
}

Query::Query(const QDir &directory, const QJsonObject &r, const QString &file)
    : dir(directory), request(r), command(r["command"].toString()), target(file),
      offset(r["offset"].toString("0").toInt()), limit(r["limit"].toString("100").toInt()) {
  if (command == "search:context") {
    const auto needle = r["arg"].toString();
    const bool words = r["words"].toBool();
    pattern.set(needle, !r["exact"].toBool(), r["case-sensitive"].toBool(), words);
    reader = std::make_unique<FullText::Reader>(dir, needle, words, r["private"].toBool());
  }
}

bool Query::add(QJsonObject row) {
  if (seen++ < offset)
    return true;
  if (items.size() >= limit)
    return false;
  items.append(row);
  return true;
}

bool Query::scan(const QJsonObject &entry) {
  if (reader && !reader->mayContain(entry))
    return true;
  const auto id = entry["id"].toString(), file = entry["file"].toString();
  const auto path = dir.absoluteFilePath(file);
  QString body, rich;
  QByteArray rev;
  bool bom;
  QJsonObject source{{"id",id},{"file",file},{"absolutePath",path}};
  if (!MdStore::readContent(dir, entry, body, rich, bom, rev)) {
    if (command == "check") {
      source["issue"] = "unreadable";
      return add(source);
    }
    error = fail("无法读取词条：" + id);
    return false;
  }
  if (command == "check" && !rev.isEmpty()) {
    QString warning;
    if (!MdStore::verifyFile(dir, path, warning, rev)) {
      auto issue = source;
      issue["issue"] = "integrity";
      issue["warning"] = warning;
      if (!add(issue))
        return false;
    }
  }
  if (command == "check" && QFileInfo::exists(MdStore::richFile(path)) && rich.isEmpty()) {
    auto issue = source;
    issue["issue"] = "invalidStyle";
    issue["warning"] = MdStore::readFileStyle(path, rev).problem;
    issue["htmlStatus"] = "disabled";
    issue["autoSave"] = false;
    if (!add(issue))
      return false;
  }
  if (command == "tasks")
    source["revision"] = QString::fromLatin1(rev);
  QString fence, previous;
  int number = 0;
  body = RawCode::normalized(body);
  for (auto line : QStringView(body).tokenize(u'\n')) {
    source["line"] = ++number;
    if (command == "search:context") {
      const auto pos = pattern.indexIn(line.toString());
      if (pos >= 0) {
        auto hit = source;
        hit["column"] = pos + 1;
        hit["text"] = line.toString();
        if (!add(hit))
          return false;
      }
      continue;
    }
    auto text = line.trimmed();
    if (RawCode::fencedLine(text, fence) || text.isEmpty()) {
      previous.clear();
      continue;
    }
    if (command == "tasks") {
      const auto m = task.matchView(line);
      if (!m.hasMatch())
        continue;
      const bool done = m.capturedView(1) != u" ";
      if (request[done ? "todo" : "done"].toBool())
        continue;
      auto row = source;
      row["text"] = m.captured(2);
      row["done"] = done;
      if (!add(row))
        return false;
      continue;
    }
    if (command == "outline") {
      const auto m = heading.matchView(text);
      auto row = source;
      if (m.hasMatch()) {
        row["level"] = m.capturedLength(1);
        row["text"] = m.captured(2);
      } else if (!previous.isEmpty() && underline.matchView(text).hasMatch()) {
        row["line"] = number - 1;
        row["level"] = text.front() == '=' ? 1 : 2;
        row["text"] = previous;
      } else {
        previous = text.toString();
        continue;
      }
      previous.clear();
      if (!add(row))
        return false;
      continue;
    }
    auto matches = token.globalMatchView(line);
    while (matches.hasNext()) {
      const auto m = matches.next();
      if (command == "tags") {
        if (m.hasCaptured(5))
          ++tags[m.captured(5)];
        continue;
      }
      if (!m.hasCaptured(4))
        continue;
      const bool image = !m.capturedView(2).isEmpty();
      if ((command == "assets" || command == "check") && !image)
        continue;
      const auto href = m.captured(4);
      auto row = source;
      row["href"] = href;
      row["text"] = m.captured(3);
      row["image"] = image;
      const auto url = documentLink(href, QFileInfo(path).isDir() ? path : QFileInfo(path).absolutePath());
      if (url.isLocalFile()) {
        const auto to = href.startsWith('#') ? path : QDir::cleanPath(url.toLocalFile());
        const bool exists = QFileInfo::exists(to);
        if ((command == "backlinks" && (to != target || image || to == path)) ||
            ((command == "unresolved" || command == "check") && exists))
          continue;
        row["target"] = to;
        row["exists"] = exists;
        if (command == "check")
          row["issue"] = "missingImage";
        if (url.hasFragment())
          row["anchor"] = url.fragment();
      } else if (command != "links" && command != "assets") {
        continue;
      }
      if (!add(row))
        return false;
    }
  }
  return true;
}

QJsonObject Query::result() {
  if (!error.isEmpty())
    return error;
  for (auto it = tags.cbegin(); it != tags.cend(); ++it)
    if (!add({{"tag",it.key()},{"count",it.value()}}))
      break;
  return success({{"items",items},{"next",seen - offset > limit ? QJsonValue(offset + limit) : QJsonValue::Null}});
}
} // namespace Cli
