#pragma once
#include "document/linktext.h"
#include "document/sourceformat.h"
#include <QCryptographicHash>
#include <QDir>
#include <QFile>
#include <QFileInfo>
#include <QStorageInfo>
#include <QRegularExpression>
#include <QUrl>

inline QUrl documentLink(QString href, const QString &directory) {
  href = QDir::fromNativeSeparators(href.trimmed());
  if (href.startsWith('<') && href.endsWith('>'))
    href = href.mid(1, href.size() - 2);
#ifdef Q_OS_WIN
  if (href.size() >= 3 && href.at(1) == ':' && href.at(2) == '/')
    href.prepend("file:///");
#endif
  const QUrl url(href);
  if (!url.isRelative() && !url.isLocalFile())
    return url;
  if (url.isLocalFile() && QDir::isRelativePath(url.toLocalFile())) {
    auto local = QUrl::fromLocalFile(QDir(directory).absoluteFilePath(url.toLocalFile()));
    local.setFragment(url.fragment());
    return local.adjusted(QUrl::NormalizePathSegments);
  }
  return QUrl::fromLocalFile(QDir(directory).absolutePath() + '/').resolved(url);
}

inline QString encodeFileLink(const QString &directory, const QString &file, bool relative) {
  const auto target = QFileInfo(file).absoluteFilePath();
  const auto path = QDir(directory).relativeFilePath(target);
  bool sameRoot = !QDir::isAbsolutePath(path);
#ifndef Q_OS_WIN
  if (relative && sameRoot) {
    // Newly allocated names need a link before the transaction creates them.
    auto volume = [](QString name) {
      while (!QFileInfo::exists(name)) {
        const auto parent = QFileInfo(name).absolutePath();
        if (parent == name)
          break;
        name = parent;
      }
      return QStorageInfo(name);
    };
    const auto base = volume(directory), destination = volume(target);
    sameRoot = base.isValid() && destination.isValid() && base.rootPath() == destination.rootPath();
  }
#endif
  QUrl url;
  if (relative && sameRoot)
    url.setPath(path.section('/', 0, 0).contains(':') ? "./" + path : path);
  else
    url = QUrl::fromLocalFile(target);
  // Keep Unicode readable. Escape URL delimiters and Markdown link boundaries.
  return url.toString(QUrl::EncodeSpaces | QUrl::EncodeDelimiters | QUrl::EncodeReserved)
      .replace('(', "%28").replace(')', "%29");
}

// Only replace destinations. Leave titles, code examples and other source bytes alone.
template<typename Map>
inline void rewriteFileLinks(QString &text, Map map) {
  static const QRegularExpression links(
      R"rx((?im)^[ \t]*(\x60{3,}|~{3,})[^\n]*\n[\s\S]*?(?:^[ \t]*\1[ \t]*\r?$|\z)|(\x60+)[^\n]*?\2|)rx"
      R"rx(\[[^\]\n]*\]\([ \t]*(?:<([^>\r\n]+)>|((?:[^<>()\r\n]|\([^()\n]*\))+?))(?:[ \t]+["'][^"'\r\n]*["'])?[ \t]*\)|)rx"
      R"rx(^[ \t]*\[[^\]\n]+\]:[ \t]*<?([^\s>]+)|<(?:a|img)\b[^>]*?\b(?:href|src)\s*=\s*["']([^"']+)["'])rx");
  auto matches = links.globalMatch(text);
  QString result;
  qsizetype offset = 0;
  while (matches.hasNext()) {
    const auto match = matches.next();
    const int group = match.lastCapturedIndex();
    if (group < 3)
      continue;
    const auto raw = match.capturedView(group);
    const auto href = group == 6 ? SourceFormat::decodeEntities(raw) : SourceFormat::decodeDestination(raw);
    auto next = map(href, group == 6);
    if (next == href)
      continue;
    next = group == 6 ? next.toHtmlEscaped() : Markdown::LinkText::attribute(next,false,false);
    result += text.mid(offset, match.capturedStart(group) - offset) + next;
    offset = match.capturedEnd(group);
  }
  if (offset)
    text = result + text.mid(offset);
}

namespace MdStore {
// Assets can be much larger than Markdown documents. Verify streamed copies
// without caching their contents in memory or opening devices and pipes.
inline QByteArray fileDigest(const QString &path) {
  QFile input(path);
  const QFileInfo info(input);
  QCryptographicHash sha(QCryptographicHash::Sha256);
  if (!info.isFile() || info.isSymLink() || info.isJunction() ||
      !input.open(QIODevice::ReadOnly) || !sha.addData(&input) ||
      input.error() != QFile::NoError || input.pos() != info.size())
    return {};
  return sha.result().toHex();
}
} // namespace MdStore
