#include "cli/documentcli.h"
#include "cli/query.h"
#include "document/rawcode.h"
#include "document/sourceedit.h"
#include "storage/appcache.h"
#include <limits>

namespace Cli {
QJsonObject editBody(const QJsonObject &r, QString &body, QString &rich, const Cache &cache) {
  auto input = RawCode::normalized(r["text"].toString());
  const auto old = RawCode::normalized(body);
  // Source coordinates fit in a Qt document including its terminator.
  // Check before constructing any int-based origin or concatenating a
  // replacement. In particular the untouched final tail also needs room.
  constexpr qsizetype limit = (std::numeric_limits<int>::max)()-1;
  const auto tooLarge = [] { return fail("编辑结果超过大小限制。"); };
  if (old.size() > limit) return tooLarge();
  SourceFormat::Origins origins;
  origins.text = old;
  origins.rich = rich;
  origins.runs = {{0, 0, int(old.size())}};
  QString next;
  int count = 0;
  QJsonObject result = success();
  if (r["command"] == "task") {
    input = old;
    result = taskEdit(r, input);
    if (!result["ok"].toBool())
      return result;
  }
  if (input.size() > limit) return tooLarge();
  if (r["command"] == "replace") {
    const auto needle = RawCode::normalized(r["second"].toString());
    if (needle.isEmpty())
      return fail("替换原文不能为空。");
    int from = 0;
    const bool all = r["all"].toBool();
    // Build surviving ranges in one pass, including for many replacements.
    QList<SourceFormat::Origins::Run> surviving;
    auto keep = [&](int end) {
      if (end - from > limit-next.size()) return false;
      if (!origins.text.isEmpty() && end > from)
        surviving.append({int(next.size()), from, end - from});
      next += QStringView(old).mid(from, end - from);
      return true;
    };
    for (;;) {
      const int pos = old.indexOf(needle, from);
      if (pos < 0)
        break;
      if (++count > 1 && !all)
        return fail("原文不唯一，请提供更多上下文或使用 --all。", 4);
      if (!keep(pos) || input.size() > limit-next.size()) return tooLarge();
      next += input;
      from = pos + needle.size();
    }
    if (!count)
      return fail("未找到原文。", 3);
    if (!keep(old.size())) return tooLarge();
    origins.runs = surviving;
  } else if (r["command"] == "append" || r["command"] == "prepend") {
    if (input.size() > limit-old.size()) return tooLarge();
    const bool append = r["command"] == "append";
    next = append ? old + input : input + old;
    origins.replace(append ? old.size() : 0, 0, input.size());
  } else {
    next = input;
    // A whole-document command supplies a new string rather than cursor
    // coordinates. Narrow on complete scalars, then preserve untouched
    // runs between its edits. Targeted commands above already know them.
    const auto part = SourceEdit::RangeBuilder<>::middle(old,next);
    const auto before = QStringView(old).sliced(part.before,part.removed);
    const auto after = QStringView(next).sliced(part.after,part.added);
    for (const auto &change : TextDiff::changes(before,after))
      origins.replace(part.after+change.after,change.removed,change.added);
  }
  result["changed"] = next != old;
  result["replacements"] = count;
  if (next != old) {
    SourceEdit::Document document;
    SourceEdit::Edit::load(document, old, rich);
    auto edit = SourceEdit::Edit::begin(document, origins, next.size(), nullptr);
    QString nextRich;
    if (!rich.isEmpty() && cache)
      nextRich = cache(next, origins);
    if (!edit.stage(next) || !std::move(edit).commit(std::move(nextRich)))
      return fail("修改超出授权范围。");
    rich = document.rich();
    body = SourceEdit::preserveEndings(body, document.pieces(), body.contains("\r\n"));
  }
  return result;
}

void describeStyle(QJsonObject &result, const QString &file, const MdStore::FileStyle &style) {
  const bool present = !style.revision.isEmpty() || !style.problem.isEmpty();
  result["absolutePath"] = file;
  if (present)
    result["htmlPath"] = MdStore::richFile(file);
  result["hasHtml"] = present;
  result["htmlStatus"] = !present ? "none" : style.problem.isEmpty() ? "valid" : "disabled";
  if (!present)
    return;
  result["htmlVersion"] = style.version;
  result["htmlRevision"] = QString::fromLatin1(style.revision);
  if (style.problem.isEmpty())
    result["warning"] = "存在旧版配套 HTML。新排版保存在 Markdown 正文中。";
  else {
    result["warning"] = style.problem + "，已停用 HTML 和自动保存。请保留原文件，检查正文与排版。";
    result["autoSave"] = false;
  }
}

QJsonObject document(const QString &file, const QJsonObject &r, const Cache &cache, bool implicit) {
  const auto cmd = r["command"].toString();
  const bool edit = cmd == "write", html = r["html"].toBool();
  auto lock = edit ? MdStore::tryWriteLock(file) : nullptr;
  if (edit && !lock)
    return fail("文件已被占用或只读。", 4);
  QByteArray bytes;
  const bool inferred = implicit && !QFileInfo::exists(file);
  if (!inferred && (!MdStore::readBytes(file, bytes) || !bytes.isValidUtf8() || bytes.contains('\0')))
    return fail("无法读取 UTF-8 正文。");
  const auto rev = inferred ? QByteArray() : MdStore::hash(bytes);
  auto style = MdStore::readFileStyle(file, rev);
  const auto selected = html ? style.revision : rev;
  const auto body = QString::fromUtf8(bytes);
  QJsonObject result = success();
  auto warning = [&](const QString &message) {
    auto error = fail(message, 4);
    describeStyle(error, file, style);
    return error;
  };
  if (cmd == "locate") {
    const QFileInfo info(file);
    result["bytes"] = bytes.size();
    result["modified"] = info.lastModified().toUTC().toString(Qt::ISODateWithMs);
    result["assets"] = info.absoluteDir().filePath("assets");
    result["locked"] = QFileInfo::exists(AppCache::lockPath(file));
  } else if (cmd == "wordcount") {
    int count = 0;
    static const QRegularExpression words(R"(\p{Han}|(?:(?!\p{Han})[\p{L}\p{N}])+)");
    auto matches = words.globalMatch(body);
    while (matches.hasNext()) {
      matches.next();
      ++count;
    }
    result["words"] = count;
    result["characters"] = body.toUcs4().size();
    result["lines"] = body.isEmpty() ? 0 : body.count('\n') + !body.endsWith('\n');
    result["bytes"] = bytes.size();
  } else if (!edit) {
    if (html) {
      if (!style.problem.isEmpty())
        return warning(style.problem);
      if (style.html.isEmpty())
        return fail("没有配套 HTML。", 3);
      QByteArray data;
      if (!MdStore::readBytes(MdStore::richFile(file), data) || MdStore::hash(data) != style.revision)
        return fail("排版文件已发生改变。", 4);
      result["html"] = QString::fromUtf8(data);
    } else {
      result = readLines(r, body);
    }
  } else {
    if ((r.contains("if-match") && r["if-match"] != QString::fromLatin1(selected)) ||
        (r.contains("if-html-match") && r["if-html-match"] != QString::fromLatin1(style.revision)))
      return warning("文件版本已改变。");
    const bool pair = r.contains("html-input");
    if (!style.problem.isEmpty() && (html || pair || !r["raw"].toBool()))
      return warning(style.problem + "。请先检查文件，或用 --raw 仅保存正文。");
    auto next = bytes;
    if (!html) {
      QString markdown = body;
      if (r["raw"].toBool() || pair || r.contains("standalone")) {
        markdown = r["text"].toString();
        if (r.contains("standalone") && !pair && !r["raw"].toBool() && !style.html.isEmpty())
          return warning("独立文件有配套 HTML，请用 --html-input 同步提交或 --raw 只写正文。");
      } else {
        result = editBody(r, markdown, style.html, cache);
        if (!result["ok"].toBool())
          return result;
      }
      next = SourceEdit::utf8Document(markdown.toUtf8(),bytes.startsWith("\xef\xbb\xbf"));
    }
    auto nextRev = MdStore::hash(next);
    if (html || pair) {
      QByteArray data = r["text"].toString().toUtf8();
      if (pair && !MdStore::readBytes(r["html-input"].toString(), data))
        return warning("无法读取配套 HTML 输入文件。");
      if (data.startsWith("<!-- Guidance file ")) {
        const auto header = data.first(data.indexOf('\n') + 1);
        if (header.isEmpty() || (!header.contains("sha256=\"" + rev + "\"") &&
                                 !header.contains("sha256=\"" + nextRev + "\"")))
          return warning("输入的 HTML 签名与正文不匹配。");
        data.remove(0, header.size());
      }
      if (!data.isValidUtf8() || !MdStore::validStyle(QString::fromUtf8(data)))
        return warning("请输入含完整 Guidance 元数据尾注的 HTML。");
      style.html = QString::fromUtf8(data);
    }
    MdStore::SaveBatch batch;
    if (r.contains("notebook") && !r.contains("standalone"))
      batch.setNotebook(QDir(r["notebook"].toString()));
    QString reason;
    const auto previous = style.revision;
    if (!r["raw"].toBool() && !style.html.isEmpty()) {
      auto merged = QString::fromUtf8(next);
      if (!MdStore::mergeLegacy(merged, style.html, reason))
        return warning(reason);
      next = SourceEdit::utf8Document(merged.toUtf8(),next.startsWith("\xef\xbb\xbf"));
      nextRev = MdStore::hash(next);
    }
    const auto payload = SourceEdit::Edit::imported(QString::fromUtf8(next))
                             .encode(QStringConverter::Utf8, next.startsWith("\xef\xbb\xbf"));
    if (!payload || payload->bytes() != next)
      return warning("正文编码与已提交内容不符。");
    if (!batch.stage(file, *payload, reason, &rev) ||
        (!r["raw"].toBool() && !batch.retireStyle(file, style, reason)) ||
        !batch.commit(reason))
      return warning(reason);
    style = MdStore::readFileStyle(file, nextRev);
    result["changed"] = inferred || next != bytes || previous != style.revision;
    result["markdownRevision"] = QString::fromLatin1(nextRev);
  }
  if (!edit)
    result["markdownRevision"] = QString::fromLatin1(rev);
  result["revision"] = html && !edit ? QString::fromLatin1(style.revision) : result.value("markdownRevision");
  describeStyle(result, file, style);
  return result;
}

} // namespace Cli
