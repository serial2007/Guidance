#pragma once
#include <QDir>
#include <QFileInfo>
#include <QStorageInfo>
#include <QUrl>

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
