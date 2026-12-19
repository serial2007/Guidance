#pragma once
#include <QDir>
#include <QFileInfo>
#include <QStorageInfo>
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
    const QStorageInfo base(directory), destination(target);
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
