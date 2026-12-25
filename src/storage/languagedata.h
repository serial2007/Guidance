#pragma once
#include <QCoreApplication>
#include <QDir>
#include <QFileInfo>
#include <QStringList>

#ifndef GUIDANCE_LANGUAGE_DATA_DIR
#define GUIDANCE_LANGUAGE_DATA_DIR ""
#endif

// Natural-language tables and syntax grammars are external bulk data. Look
// beside the executable, in the source tree during development, and in the
// installed share directory. GUIDANCE_LANGUAGE_DATA overrides the base folder.
namespace LanguageData {
inline QString path(const QString &category, const QString &name) {
  QStringList roots;
  const QByteArray override = qgetenv("GUIDANCE_LANGUAGE_DATA");
  if (!override.isEmpty())
    roots.append(QString::fromLocal8Bit(override));
  if (QCoreApplication::instance()) {
    const QString app = QCoreApplication::applicationDirPath();
    roots << app + QStringLiteral("/data")
          << app + QStringLiteral("/../data")
          << app + QStringLiteral("/../share/guidance");
  }
  const QString compiled = QString::fromUtf8(GUIDANCE_LANGUAGE_DATA_DIR);
  if (!compiled.isEmpty())
    roots << compiled;
  for (const QString &root : std::as_const(roots)) {
    const QString path = QDir(root).filePath(category + '/' + name);
    if (QFileInfo(path).isFile())
      return path;
  }
  return {};
}
} // namespace LanguageData
