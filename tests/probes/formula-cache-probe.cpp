#include "tests/probe.h"

namespace formula_cache_probe {
int run(int argc, char **argv) {
  QTemporaryDir sandbox;
  qputenv("XDG_CACHE_HOME", sandbox.filePath("cache").toUtf8());
  QApplication app(argc, argv);
  app.setApplicationName("GuidanceCacheTest-" + QUuid::createUuid().toString(QUuid::Id128));
  const auto pathRoot = AppCache::directory("formulas");
  if (pathRoot.isEmpty())
    qFatal("cache directory unavailable");
  QDir root(pathRoot);
  auto put = [&](int n, int age, int size) {
    const auto path = root.filePath(Formula::cacheName(QString::number(n), false));
    QFile file(path);
    if (!file.open(QIODevice::WriteOnly) || file.write(QByteArray(size, 'x')) != size || !file.flush() ||
        !file.setFileTime(QDateTime::currentDateTimeUtc().addDays(-age), QFileDevice::FileModificationTime))
      qFatal("cache fixture");
    return path;
  };
  const auto expired = put(1, 31, 1), oldest = put(2, 3, 4);
  const auto large = put(3, 2, 12), recent = put(4, 1, 4);
  const auto other = root.filePath("formula-user.svg");
  if (!MdStore::writeBytes(other, "keep"))
    qFatal("unrelated file");
  AppCache::trimFormulas(root, 8, 3);
  if (root.exists(expired) || root.exists(large) || !root.exists(recent) || !root.exists(oldest))
    qFatal("cache expiry or byte budget");
  AppCache::trimFormulas(root, 8, 1);
  if (root.exists(oldest) || !root.exists(recent) || !root.exists(other))
    qFatal("cache count or unrelated file");
  const auto format = Formula::makeFormat("x+1", false, 12, 1);
  Formula::flushAssets();
  const auto path = Formula::cachePath(Formula::cacheName("x+1", false));
  if (!QFile::remove(path))
    qFatal("no generated cache file");
  Formula::formulaSvgCache().clear();
  QTextDocument doc;
  if (Formula::displayImage(&doc, format, QSize(96, 36)).isNull())
    qFatal("cold-cache render");
  Formula::flushAssets();
  if (!QFile::exists(path))
    qFatal("render did not regenerate the SVG");
  root.removeRecursively();
  return 0;
}
} // namespace formula_cache_probe
