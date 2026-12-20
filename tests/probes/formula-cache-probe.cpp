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
  for (int i = 5; i <= 8; ++i)
    put(i, i, 4);
  const auto usage = AppCache::trimFormulas(root, 16, 12);
  if (usage.bytes != 12 || usage.files != 3 || !root.exists(recent) || !root.exists(other))
    qFatal("trim to low watermark and keep recent renders");
  QCache<QString, QString> ram(16);
  for (const auto &key : QStringList{"A", "B", "C", "D"})
    AppCache::retain(ram, key, new QString(key), 4);
  if (!ram.object("A"))
    qFatal("premature eviction");
  AppCache::retain(ram, "E", new QString("E"), 4);
  AppCache::retain(ram, "oversize", new QString("large"), 17);
  if (ram.totalCost() != 12 || !ram.contains("A") || !ram.contains("D") ||
      !ram.contains("E") || ram.contains("oversize") || ram.maxCost() != 16)
    qFatal("memory pressure should evict the coldest values only");
  {
    QLockFile cleanup(root.filePath(".trim.lock"));
    if (!cleanup.tryLock())
      qFatal("concurrent cleanup fixture");
    AppCache::trimFormulas(root, 1, 1);
    if (!root.exists(recent))
      qFatal("another process owns the sweep");
  }
  {
    Formula::AssetWriter writer1, writer2;
    const auto shared = root.filePath(Formula::cacheName("concurrent", false));
    const QByteArray a(32768, 'a'), b(16384, 'b');
    writer1.submit(shared, a);
    writer2.submit(shared, b);
    writer1.flush();
    writer2.flush();
    QByteArray bytes;
    if (!MdStore::readBytes(shared, bytes) || (bytes != a && bytes != b))
      qFatal("concurrent renders must leave one complete file");
  }
  // Background results must never be mistaken for the foreground request.
  QList<Formula::RenderTask> warm;
  for (int i = 0; i < 24; ++i)
    warm.append({QString("a_{%1}+b").arg(i), false});
  auto &pool = Formula::mathjaxPool();
  pool.anticipate(warm);
  const auto foreground = pool.renderOne("z+17", false);
  if (foreground.isEmpty() || foreground != pool.renderOne("z+17", false))
    qFatal("foreground formula mixed with speculative work");
  QString preview;
  QElapsedTimer wait;
  wait.start();
  while (preview.isEmpty() && wait.elapsed() < 10000) {
    preview = pool.take("I\na_{0}+b");
    if (preview.isEmpty())
      QThread::msleep(5);
  }
  pool.anticipate({});
  if (preview.isEmpty() || preview != pool.renderOne("a_{0}+b", false) ||
      root.exists(Formula::cacheName("a_{0}+b", false)))
    qFatal("speculative result must match and stay in memory");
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
