#pragma once
#include "storage/appcache.h"
#include "editor/formatting.h"
#include "storage/mdstore.h"
#include <QRegularExpression>
#include <condition_variable>
#include <mutex>
#include <thread>
#include <atomic>
#include <memory>
#include <vector>
#include <QJSEngine>
#include <QJSValue>
#include <QCoreApplication>
#include <QSaveFile>
#include <QtWidgets>
#include <QDebug>
#include <QSvgRenderer>
#include <QXmlStreamReader>

inline void initMathJaxCache() {
#ifdef GUIDANCE_MATHJAX_CACHE
  // Keep the static module's bytecode loader linked even without a QML plugin.
  Q_INIT_RESOURCE(qmlcache_GuidanceMathJax);
#endif
}

namespace Formula {
struct RenderResult {
  QString asset;
  double widthAt10 = 0.0;
  double heightAt10 = 0.0;
  double descentFraction = 0.0;
};

// Only a logical image ID goes into rich text. The same TeX can be rebuilt
// from its metadata on a different machine with an empty cache.
inline QString formulaId(const QString &source, bool display) {
  const auto hash = QCryptographicHash::hash(
      QByteArray("v3\n") + (display ? "D" : "I") + '\n' + source.trimmed().toUtf8(),
      QCryptographicHash::Sha1);
  return QString::fromLatin1(hash.toHex());
}
inline QString cacheName(const QString &source, bool display) {
  return "formula-svg-" + formulaId(source, display) + ".svg";
}

inline QString cachePath(const QString &fileName) {
  const auto root = AppCache::directory("formulas");
  if (root.isEmpty())
    return {};
  const QFileInfo file(QDir(root), fileName);
  return file.isSymLink() || file.isJunction() ? QString() : file.filePath();
}

// MathJax puts the straight middle of a stretchy delimiter in a nested
// viewport, scaled to 150% and cropped symmetrically. Qt SVG can skip the
// nested viewport. Fit the extender to that same span in parent coordinates.
inline QString flattenExtenders(const QString &svg) {
  if (!svg.contains("<svg width="))
    return svg;
  static const QRegularExpression extender(
      R"rx(<svg width="[^"]+" height="[^"]+" [^>]*viewBox="[^"]+">(<path [^>]*transform="scale\(([^,]+),([^)]+)\)"[^>]*></path>)</svg>)rx");
  QString flat;
  qsizetype offset = 0;
  auto matches = extender.globalMatch(svg);
  while (matches.hasNext()) {
    const auto match = matches.next();
    QXmlStreamReader viewport(match.captured());
    if (!viewport.readNextStartElement())
      continue;
    const auto attributes = viewport.attributes();
    const auto box = attributes.value("viewBox").split(' ', Qt::SkipEmptyParts);
    if (box.size() != 4)
      continue;
    const bool horizontal = match.capturedView(3) == u"1" &&
                            (match.capturedView(2) != u"1" || box[0].toDouble() != 0);
    const double sx = horizontal ? 2.0 / 3 : 1;
    const double sy = horizontal ? 1 : 2.0 / 3;
    const double x = attributes.value("x").toDouble() + (1 - sx) * box[2].toDouble() / 2
                     - sx * box[0].toDouble();
    const double y = attributes.value("y").toDouble() + (1 - sy) * box[3].toDouble() / 2
                     - sy * box[1].toDouble();
    flat += QStringView(svg).mid(offset, match.capturedStart() - offset);
    flat += QStringLiteral("<g transform=\"translate(%1,%2) scale(%3,%4)\">")
                .arg(x).arg(y).arg(sx).arg(sy);
    flat += match.capturedView(1);
    flat += "</g>";
    offset = match.capturedEnd();
  }
  return offset ? flat + svg.mid(offset) : svg;
}

using RenderTask = QPair<QString, bool>;

inline QString renderKey(const QString &source, bool display) {
  return (display ? QStringLiteral("D\n") : QStringLiteral("I\n")) + source;
}

// Workers only see TeX and finished SVGs. The document owns the queue and
// dropping it cancels any work which has not started yet.
struct RenderQueue {
  std::mutex mutex;
  QList<RenderTask> waiting;
  QList<QPair<RenderTask, QString>> ready;
};

class MathJaxWorker {
public:
  MathJaxWorker() : thread_([this] { run(); }) {}
  void enqueue(const std::shared_ptr<RenderQueue> &queue) {
    std::lock_guard<std::mutex> lock(mutex_);
    queues_.append(queue);
    cv_.notify_all();
  }
  void anticipate(QList<RenderTask> tasks) {
    std::lock_guard<std::mutex> lock(mutex_);
    upcoming_ = std::move(tasks);
    cv_.notify_all();
  }
  QString take(const QString &key) {
    std::lock_guard<std::mutex> lock(mutex_);
    std::unique_ptr<QString> value(upcomingSvg_.take(key));
    return value ? *value : QString();
  }
  ~MathJaxWorker() {
    {
      std::lock_guard<std::mutex> lock(mutex_);
      stop_ = true;
    }
    cv_.notify_all();
    if (thread_.joinable())
      thread_.join();
  }
  void submit(const QString &source, bool display) {
    std::lock_guard<std::mutex> lock(mutex_);
    requestSource_ = source;
    requestDisplay_ = display;
    hasRequest_ = true;
    hasResponse_ = false;
    cv_.notify_all();
  }
  bool ready() {
    std::lock_guard<std::mutex> lock(mutex_);
    return ready_;
  }
  QString result() {
    std::unique_lock<std::mutex> lock(mutex_);
    cv_.wait(lock, [this] { return hasResponse_; });
    return response_;
  }

private:
  static QJSValue loadModule(QJSEngine &engine) {
    // Qt's generated validator shares mutable state across engines during import.
    static std::mutex importMutex;
    std::lock_guard<std::mutex> lock(importMutex);
    return engine.importModule(QStringLiteral(":/MathJax/mathjax_bundle.mjs"));
  }
  void run() {
    QJSEngine engine;
    const auto module = loadModule(engine);
    if (module.isError())
      qWarning() << "Cannot load MathJax:" << module.toString();
    auto fn = module.property(QStringLiteral("render"));
    std::unique_lock<std::mutex> lock(mutex_);
    ready_ = fn.isCallable();
    cv_.notify_all();
    for (;;) {
      cv_.wait(lock, [this] { return hasRequest_ || stop_ || !queues_.isEmpty() || !upcoming_.isEmpty(); });
      if (stop_ && !hasRequest_)
        return;
      // Synchronous editing and exports take priority over visible documents,
      // which in turn take priority over speculative shelf rendering.
      const bool foreground = hasRequest_;
      const bool document = !foreground && !queues_.isEmpty();
      std::weak_ptr<RenderQueue> job;
      RenderTask task;
      if (hasRequest_) {
        task = {requestSource_, requestDisplay_};
        hasRequest_ = false;
      } else if (document) {
        job = queues_.takeFirst();
        // Do not keep a page alive across the JS call. Two busy workers
        // could otherwise keep each other's abandoned queue alive.
        auto queue = job.lock();
        if (!queue)
          continue;
        std::lock_guard<std::mutex> guard(queue->mutex);
        if (queue->waiting.isEmpty())
          continue;
        task = queue->waiting.takeFirst();
        if (!queue->waiting.isEmpty())
          queues_.append(queue);
      } else {
        task = upcoming_.takeFirst();
      }
      const auto &[source, display] = task;
      lock.unlock();
      // Never queue a foreground request behind a whole shelf. At most
      // the one expression already in progress can precede it.
      QString svg;
      if (!foreground && !document && QFileInfo::exists(cachePath(cacheName(source, display)))) {
        lock.lock();
        continue;
      }
      if (ready_ && fn.isCallable()) {
        const QJSValue out =
            fn.call(QJSValueList{QJSValue(source), QJSValue(display)});
        const QString html = out.toString();
        if (!html.startsWith(QLatin1String("ERROR:"))) {
          const int start = html.indexOf(QLatin1String("<svg"));
          const int end = html.lastIndexOf(QLatin1String("</svg>"));
          if (start >= 0 && end >= start) {
            svg = html.mid(start, end - start + 6);
            static const QRegularExpression exSize(
                QStringLiteral("\\s(?:width|height)=\"[^\"]*ex\""));
            svg.remove(exSize);
            svg = flattenExtenders(svg);
          }
        }
      }
      if (auto queue = job.lock()) {
        std::lock_guard<std::mutex> guard(queue->mutex);
        queue->ready.append({task, std::move(svg)});
      }
      lock.lock();
      if (document)
        continue;
      if (!foreground) {
        if (!svg.isEmpty()) {
          const auto key = renderKey(source, display);
          upcomingSvg_.insert(key, new QString(svg), 128 + 2 * (key.size() + svg.size()));
        }
        continue;
      }
      response_ = svg;
      hasResponse_ = true;
      cv_.notify_all();
    }
  }
  std::mutex mutex_;
  std::condition_variable cv_;
  bool stop_ = false;
  bool ready_ = false;
  bool hasRequest_ = false;
  bool hasResponse_ = false;
  QString requestSource_;
  bool requestDisplay_ = false;
  QString response_;
  QList<std::weak_ptr<RenderQueue>> queues_;
  QList<RenderTask> upcoming_;
  QCache<QString, QString> upcomingSvg_{4 << 20};
  std::thread thread_;
};

inline QCache<QString, QString> &formulaSvgCache() {
  static QCache<QString, QString> cache(16 << 20);
  return cache;
}

inline void rememberSvg(const QString &key, const QString &svg) {
  AppCache::retain(formulaSvgCache(), key, new QString(svg), 128 + 2 * (key.size() + svg.size()));
}

class MathJaxPool {
public:
  MathJaxPool() {
    initMathJaxCache();
    workers_.push_back(std::make_unique<MathJaxWorker>());
  }
  static constexpr int ParallelThreshold = 16;
  void enqueue(const std::shared_ptr<RenderQueue> &queue) {
    ensureWorkers(queue->waiting.size());
    for (auto &worker : workers_)
      worker->enqueue(queue);
  }
  void anticipate(const QList<RenderTask> &tasks) {
    ensureWorkers(tasks.size());
    QList<RenderTask> queues[2];
    int n = 0;
    for (const auto &task : tasks)
      queues[n++ % workers_.size()].append(task);
    for (size_t i = 0; i < workers_.size(); ++i)
      workers_[i]->anticipate(std::move(queues[i]));
  }
  QString take(const QString &key) {
    for (auto &worker : workers_) {
      auto svg = worker->take(key);
      if (!svg.isEmpty())
        return svg;
    }
    return {};
  }
  QString renderOne(const QString &source, bool display) {
    workers_.front()->submit(source, display);
    return workers_.front()->result();
  }
  QVector<QString> renderBatch(const QList<QPair<QString, bool>> &tasks) {
    // The persistent engines already have their own sleeping worker threads.
    // Only start a second engine for a substantial batch of uncached formulas.
    QVector<QString> results(tasks.size());
    ensureWorkers(tasks.size());
    const bool parallel = workers_.size() > 1;
    for (qsizetype i = 0; i < tasks.size();) {
      // Imports serialize. Let the first engine keep rendering instead of
      // blocking the whole batch on startup of the second engine.
      const int count = parallel && i + 1 < tasks.size() && workers_[1]->ready() ? 2 : 1;
      for (int j = 0; j < count; ++j)
        workers_[j]->submit(tasks.at(i + j).first, tasks.at(i + j).second);
      for (int j = 0; j < count; ++j)
        results[i + j] = workers_[j]->result();
      i += count;
    }
    return results;
  }
private:
  void ensureWorkers(qsizetype count) {
    if (count >= ParallelThreshold && QThread::idealThreadCount() > 1 && workers_.size() < 2)
      workers_.push_back(std::make_unique<MathJaxWorker>());
  }
  std::vector<std::unique_ptr<MathJaxWorker>> workers_;
};

inline MathJaxPool *&mathjaxPoolPtr() {
  static MathJaxPool *pool = nullptr;
  return pool;
}
inline void registerFormulaCleanup();
inline MathJaxPool &mathjaxPool() {
  registerFormulaCleanup();
  if (!mathjaxPoolPtr())
    mathjaxPoolPtr() = new MathJaxPool;
  return *mathjaxPoolPtr();
}
inline void shutdownFormula();
inline void registerFormulaCleanup() {
  static bool done = [] {
    if (qApp)
      qAddPostRoutine([] { shutdownFormula(); });
    return true;
  }();
  Q_UNUSED(done);
}
inline void prewarm() {
  (void)mathjaxPool();
}

inline QString mathjaxSvg(const QString &source, bool display) {
  auto &cache = formulaSvgCache();
  const QString key = renderKey(source, display);
  if (const auto *svg = cache.object(key))
    return *svg;
  const QString svg = mathjaxPool().renderOne(source, display);
  rememberSvg(key, svg);
  return svg;
}

inline QImage renderSvgImage(const QString &svg, const QSize &target,
                             const QColor &color = QColor(Qt::black),
                             const QRectF &contentFrac = QRectF()) {
  if (svg.isEmpty() || target.isEmpty())
    return {};
  // Existing asset files may predate the viewport conversion.
  QString colored = flattenExtenders(svg);
  colored.replace(QLatin1String("currentColor"), color.name());
  QSvgRenderer renderer(colored.toUtf8());
  if (!renderer.isValid())
    return {};
  QImage image(target, QImage::Format_ARGB32_Premultiplied);
  image.fill(Qt::transparent);
  QPainter painter(&image);
  painter.setRenderHint(QPainter::Antialiasing, true);
  painter.setRenderHint(QPainter::SmoothPixmapTransform, true);
  QRectF dest(QPointF(0, 0), QSizeF(target));
  if (!contentFrac.isEmpty()) {
    dest = QRectF(contentFrac.x() * target.width(),
                  contentFrac.y() * target.height(),
                  contentFrac.width() * target.width(),
                  contentFrac.height() * target.height());
  }
  renderer.render(&painter, dest);
  painter.end();
  return image;
}

inline QImage smoothScale(const QImage &source, const QSize &target) {
  if (source.isNull() || target.isEmpty())
    return {};
  QImage img = source.convertToFormat(QImage::Format_ARGB32_Premultiplied);
  if (img.size() == target)
    return img;
  while (img.width() > target.width() * 2 ||
         img.height() > target.height() * 2) {
    const QSize next(qMax(target.width(), (img.width() + 1) / 2),
                     qMax(target.height(), (img.height() + 1) / 2));
    if (next == img.size())
      break;
    img = img.scaled(next, Qt::IgnoreAspectRatio, Qt::SmoothTransformation);
  }
  return img.scaled(target, Qt::IgnoreAspectRatio, Qt::SmoothTransformation);
}

struct AssetTask {
  QString path;
  QByteArray bytes;
};

class AssetWriter {
public:
  AssetWriter() : thread_([this] { run(); }) {}
  ~AssetWriter() {
    {
      std::lock_guard<std::mutex> lock(mutex_);
      stop_ = true;
    }
    cv_.notify_all();
    if (thread_.joinable())
      thread_.join();
  }
  void submit(const QString &path, const QByteArray &bytes) {
    {
      std::lock_guard<std::mutex> lock(mutex_);
      if (pendingBytes_ + bytes.size() > (8 << 20) || pending_.size() >= 512)
        return;
      pendingBytes_ += bytes.size();
      pending_.append({path, bytes});
    }
    cv_.notify_all();
  }
  void flush() {
    std::unique_lock<std::mutex> lock(mutex_);
    done_.wait(lock, [this] { return pending_.isEmpty() && !busy_; });
  }

private:
  void run() {
    for (;;) {
      AssetTask task;
      {
        std::unique_lock<std::mutex> lock(mutex_);
        cv_.wait(lock, [this] { return !pending_.isEmpty() || stop_; });
        if (stop_ && pending_.isEmpty())
          return;
        task = pending_.takeFirst();
        pendingBytes_ -= task.bytes.size();
        busy_ = true;
      }
      QDir().mkpath(QFileInfo(task.path).absolutePath());
      QSaveFile file(task.path);
      if (file.open(QIODevice::WriteOnly) &&
          file.setPermissions(QFileDevice::ReadOwner |
                              QFileDevice::WriteOwner) &&
          file.write(task.bytes) == task.bytes.size() && file.commit()) {
        AppCache::accountFormula(QFileInfo(task.path).absoluteDir(), task.bytes.size());
      }
      {
        std::lock_guard<std::mutex> lock(mutex_);
        busy_ = false;
      }
      done_.notify_all();
    }
  }
  std::mutex mutex_;
  std::condition_variable cv_, done_;
  QList<AssetTask> pending_;
  qint64 pendingBytes_ = 0;
  bool stop_ = false;
  bool busy_ = false;
  std::thread thread_;
};

inline AssetWriter *&assetWriterPtr() {
  static AssetWriter *writer = nullptr;
  return writer;
}
inline AssetWriter &assetWriter() {
  registerFormulaCleanup();
  if (!assetWriterPtr())
    assetWriterPtr() = new AssetWriter;
  return *assetWriterPtr();
}
inline void flushAssets() {
  if (assetWriterPtr())
    assetWriterPtr()->flush();
}
inline void shutdownFormula() {
  if (assetWriterPtr()) {
    assetWriterPtr()->flush();
    delete assetWriterPtr();
    assetWriterPtr() = nullptr;
  }
  if (mathjaxPoolPtr()) {
    delete mathjaxPoolPtr();
    mathjaxPoolPtr() = nullptr;
  }
  formulaSvgCache().clear();
}
inline void shutdown() { shutdownFormula(); }

inline bool svgViewBoxInfo(const QString &svgText, double *w10, double *h10,
                           double *descentFraction = nullptr) {
  static const QRegularExpression viewBoxRe(
      QStringLiteral("viewBox=\"([^\"]+)\""));
  const auto match = viewBoxRe.match(svgText);
  if (!match.hasMatch())
    return false;
  static const QRegularExpression whitespace(QStringLiteral("\\s+"));
  const QStringList parts = match.captured(1).trimmed().split(whitespace);
  if (parts.size() != 4)
    return false;
  const double boxW = parts.at(2).toDouble();
  const double boxH = parts.at(3).toDouble();
  const double minY = parts.at(1).toDouble();
  if (boxW <= 0 || boxH <= 0)
    return false;
  if (w10)
    *w10 = boxW / 75.0;
  if (h10)
    *h10 = boxH / 75.0;
  if (descentFraction) {
    const double descentUnits = boxH + minY;
    *descentFraction = qBound(0.0, descentUnits / boxH, 1.0);
  }
  return true;
}

inline QString cachedSvg(const QString &name) {
  QFile file(cachePath(name));
  if (file.fileName().isEmpty() || !file.open(QIODevice::ReadOnly) || file.size() > (8 << 20))
    return {};
  const auto svg = QString::fromUtf8(file.readAll());
  if (!svg.startsWith("<svg") || !svg.endsWith("</svg>") ||
      !svgViewBoxInfo(svg, nullptr, nullptr))
    return {};
  return svg;
}

inline void storeSvg(const QString &name, const QString &svg) {
  if (svg.isEmpty())
    return;
  const auto path = cachePath(name);
  if (!path.isEmpty())
    assetWriter().submit(path, svg.toUtf8());
}

inline QString documentSvg(const QString &source, bool display) {
  const QString key = renderKey(source, display);
  if (const auto *svg = formulaSvgCache().object(key))
    return *svg;
  const auto name = cacheName(source, display);
  const auto cached = cachedSvg(name);
  if (!cached.isEmpty()) {
    rememberSvg(key, cached);
    return cached;
  }
  const auto svg = mathjaxSvg(source, display);
  storeSvg(name, svg);
  return svg;
}

inline QString assetPath(const QTextDocument *doc, const QString &asset) {
  if (asset.startsWith("guidance-formula:") || AppCache::legacyFormula(asset)) {
    const auto name = QUrl(asset).fileName();
    if (AppCache::legacyFormula("assets/" + name))
      return cachePath(name);
    return {};
  }
  if (doc) {
    const auto resolved = doc->baseUrl().resolved(QUrl(asset));
    if (resolved.isLocalFile() && !resolved.toLocalFile().isEmpty())
      return resolved.toLocalFile();
  }
  return QDir(dataDirectory()).filePath(asset);
}

inline QString loadSvg(const QTextDocument *doc, const QString &asset,
                       const QString &source, bool display) {
  if (!asset.startsWith("guidance-formula:") && !AppCache::legacyFormula(asset) &&
      asset.endsWith(QLatin1String(".svg"), Qt::CaseInsensitive)) {
    QFile file(assetPath(doc, asset));
    if (file.open(QIODevice::ReadOnly)) {
      const auto svg = QString::fromUtf8(file.readAll());
      if (!svg.isEmpty())
        return svg;
    }
  }
  return documentSvg(source, display);
}

inline double formulaDescentFraction(QTextDocument *doc,
                                     const QTextCharFormat &cf) {
  if (cf.hasProperty(FormulaMeta::DescentFraction))
    return cf.property(FormulaMeta::DescentFraction).toDouble();
  const QString source =
      cf.property(FormulaMeta::Source).toString().trimmed();
  const bool display = cf.property(FormulaMeta::Display).toBool();
  const QString asset = cf.toImageFormat().name();
  const QString key = asset.isEmpty()
                          ? renderKey(source, display)
                          : asset;
  static QCache<QString, double> cache(128 << 10);
  if (const auto *cached = cache.object(key))
    return *cached;
  const auto svg = loadSvg(doc, asset, source, display);
  double descent = 0.0;
  if (!svg.isEmpty())
    svgViewBoxInfo(svg, nullptr, nullptr, &descent);
  AppCache::retain(cache, key, new double(descent), 128 + 2 * key.size());
  return descent;
}

inline QColor inkColor(const QTextCharFormat &cf, const QPalette &palette) {
  return cf.foreground().style() == Qt::NoBrush ? palette.color(QPalette::Text)
                                                : cf.foreground().color();
}

inline QImage displayImage(QTextDocument *doc, const QTextCharFormat &cf,
                           const QSize &target) {
  if (!FormulaMeta::isFormula(cf) || target.isEmpty())
    return {};
  const QString source =
      cf.property(FormulaMeta::Source).toString().trimmed();
  const bool display = cf.property(FormulaMeta::Display).toBool();
  const QColor color = inkColor(cf, Markdown::paperPalette());
  const double h10 = cf.property(FormulaMeta::HeightAt10).toDouble();
  const double padTop = qMax(0.0, cf.property(FormulaMeta::InlinePadTop).toDouble());
  const double padBottom =
      qMax(0.0, cf.property(FormulaMeta::InlinePadBottom).toDouble());
  const double totalH = h10 + padTop + padBottom;
  const double padTopFrac = totalH > 0.01 ? padTop / totalH : 0.0;
  const double contentHFrac = totalH > 0.01 ? h10 / totalH : 1.0;
  static QCache<QString, QImage> displayCache(16 << 20);
  const QString displayKey =
      QStringLiteral("%1|%2|%3x%4|%5|%6|%7")
          .arg(display ? QStringLiteral("D") : QStringLiteral("I"), source)
          .arg(target.width())
          .arg(target.height())
          .arg(color.name())
          .arg(padTopFrac, 0, 'f', 4)
          .arg(contentHFrac, 0, 'f', 4);
  if (const auto *cached = displayCache.object(displayKey))
    return *cached;
  const QString asset = cf.toImageFormat().name();
  const auto svg = loadSvg(doc, asset, source, display);
  if (!svg.isEmpty()) {
    QRectF contentFrac;
    if (totalH > 0.01 && (padTop > 0.001 || padBottom > 0.001))
      contentFrac = QRectF(0, padTopFrac, 1.0, contentHFrac);
    const QImage image = renderSvgImage(svg, target, color, contentFrac);
    if (!image.isNull()) {
      AppCache::retain(displayCache, displayKey, new QImage(image), image.sizeInBytes() + 2 * displayKey.size() + 128);
      return image;
    }
  }
  if (asset.isEmpty())
    return {};
  const QImage master(assetPath(doc, asset));
  if (master.isNull())
    return {};
  return smoothScale(master, target);
}

// HTML and EPUB must carry the rendered pixels even if the local cache is empty.
// For print, only colored instances need distinct URLs.
inline void embedForExport(QTextDocument *doc, bool all) {
  struct Run { int pos, length; QTextImageFormat format; };
  QList<Run> runs;
  for (auto b = doc->begin(); b.isValid(); b = b.next())
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto cf = frag.charFormat();
      if (FormulaMeta::isFormula(cf) && (all || cf.foreground().style() != Qt::NoBrush))
        runs.append({frag.position(), frag.length(), cf.toImageFormat()});
    }
  QTextCursor edit(doc);
  for (auto &run : runs) {
    auto &format = run.format;
    const QSize target(qMax(1, qRound(format.width() * 4)), qMax(1, qRound(format.height() * 4)));
    const auto image = displayImage(doc, format, target);
    QBuffer data;
    if (!data.open(QIODevice::WriteOnly) || !image.save(&data, "PNG"))
      continue;
    format.setName("data:image/png;base64," + QString::fromLatin1(data.data().toBase64()));
    doc->addResource(QTextDocument::ImageResource, QUrl(format.name()), image);
    edit.setPosition(run.pos);
    edit.setPosition(run.pos + run.length, QTextCursor::KeepAnchor);
    edit.setCharFormat(format);
  }
}

inline QString formulaSvgForVector(QTextDocument *doc,
                                   const QTextCharFormat &cf) {
  const QString source =
      cf.property(FormulaMeta::Source).toString().trimmed();
  const bool display = cf.property(FormulaMeta::Display).toBool();
  const QString asset = cf.toImageFormat().name();
  const QString key = asset.isEmpty()
                          ? renderKey(source, display)
                          : asset;
  static QCache<QString, QString> cache(8 << 20);
  if (const auto *cached = cache.object(key))
    return *cached;
  const auto svg = flattenExtenders(loadSvg(doc, asset, source, display));
  if (!svg.isEmpty())
    AppCache::retain(cache, key, new QString(svg), 128 + 2 * (key.size() + svg.size()));
  return svg;
}

inline QRectF inkRect(const QTextCharFormat &cf, const QRectF &frame) {
  const auto h = cf.doubleProperty(FormulaMeta::HeightAt10);
  const auto total = FormulaMeta::totalHeightAt10(cf, h);
  if (h <= 0 || total <= h)
    return frame;
  const auto top = qMax(0., cf.doubleProperty(FormulaMeta::InlinePadTop));
  return {frame.left(), frame.top() + frame.height() * top / total, frame.width(), frame.height() * h / total};
}

inline bool paintFormulaVector(QTextDocument *doc, const QTextCharFormat &cf,
                               QPainter *painter, const QRectF &frame,
                               const QColor &color) {
  if (!painter || !FormulaMeta::isFormula(cf) || frame.isEmpty())
    return false;
  const QString asset = cf.toImageFormat().name();
  const QString source = cf.property(FormulaMeta::Source).toString().trimmed();
  const QString key = (asset.isEmpty() ? (cf.boolProperty(FormulaMeta::Display) ?
                       QStringLiteral("D:") : QStringLiteral("I:")) + source : asset) +
                      QLatin1Char('|') + color.name();
  // Qt does not expose parsed SVG memory. Charge an estimate for the
  // parsed paths and a minimum of 64 KiB (at most 256 live cache entries).
  static QCache<QString, QSvgRenderer> renderers(16 << 20);
  auto *renderer = renderers.object(key);
  std::unique_ptr<QSvgRenderer> transient;
  if (!renderer) {
    QString colored = formulaSvgForVector(doc, cf);
    if (colored.isEmpty())
      return false;
    colored.replace(QLatin1String("currentColor"), color.name());
    transient = std::make_unique<QSvgRenderer>(colored.toUtf8());
    renderer = transient.get();
    if (!renderer->isValid())
      return false;
    const auto cost = qMax<qsizetype>(64 << 10, 8 * colored.size() + 2 * key.size());
    if (cost <= renderers.maxCost())
      AppCache::retain(renderers, key, transient.release(), cost);
  }
  painter->save();
  painter->setRenderHint(QPainter::Antialiasing, true);
  painter->setRenderHint(QPainter::SmoothPixmapTransform, true);
  renderer->render(painter, inkRect(cf, frame));
  painter->restore();
  return true;
}

inline RenderResult sourceMetrics(const QString &source, bool display, QFont font = {}) {
  font.setPointSizeF(10);
  const QFontMetricsF metrics(font);
  RenderResult result;
  result.asset = "guidance-formula:" + formulaId(source, display);
  result.widthAt10 = qBound(1., metrics.horizontalAdvance(source), 24 * metrics.height());
  result.heightAt10 = qMax(1., metrics.height());
  result.descentFraction = metrics.descent() / result.heightAt10;
  return result;
}

inline RenderResult renderAsset(const QString &source, bool display) {
  RenderResult result;
  const QString texSource = source.trimmed();
  if (texSource.isEmpty())
    return result;
  static QCache<QString, RenderResult> cache(2048);
  const auto key = formulaId(texSource, display);
  if (const auto *cached = cache.object(key))
    return *cached;
  const auto svg = documentSvg(texSource, display);
  if (svgViewBoxInfo(svg, &result.widthAt10, &result.heightAt10, &result.descentFraction)) {
    result.asset = "guidance-formula:" + key;
    cache.insert(key, new RenderResult(result));
    return result;
  }
  // A cache outage or renderer failure cannot make TeX uneditable.
  // Its logical image ID and source survive without a raster asset.
  return sourceMetrics(texSource, display);
}

inline bool pending(const QTextDocument *doc, const QString &source, bool display) {
  if (!doc)
    return false;
  const auto keys = doc->property("guidancePendingFormulas");
  return keys.isValid() && keys.value<QSet<QString>>().contains(renderKey(source, display));
}

inline QTextCharFormat normalizedFormat(QTextDocument *doc,
                                        const QTextCharFormat &cf,
                                        double zoomFactor,
                                        double fallbackBaseFont) {
  if (!FormulaMeta::isFormula(cf))
    return cf;
  QTextCharFormat nf = cf;
  double w10 = cf.property(FormulaMeta::WidthAt10).toDouble();
  double h10 = cf.property(FormulaMeta::HeightAt10).toDouble();
  double descent = cf.hasProperty(FormulaMeta::DescentFraction)
                       ? cf.property(FormulaMeta::DescentFraction).toDouble()
                       : 0.0;
  const QString source =
      cf.property(FormulaMeta::Source).toString().trimmed();
  const bool display = cf.property(FormulaMeta::Display).toBool();
  bool intrinsic = false;
  if (!source.isEmpty() && !pending(doc, source, display)) {
    const RenderResult rendered = renderAsset(source, display);
    if (rendered.widthAt10 > 0 && rendered.heightAt10 > 0) {
      w10 = rendered.widthAt10;
      h10 = rendered.heightAt10;
      descent = rendered.descentFraction;
      intrinsic = true;
    }
  }
  if (!intrinsic && (w10 <= 0 || h10 <= 0 || descent <= 0.0) &&
      !source.isEmpty())
    descent = formulaDescentFraction(doc, cf);
  double baseFont = cf.property(FormulaMeta::FontSize).toDouble();
  if (baseFont <= 0.1)
    baseFont = fallbackBaseFont > 0.1 ? fallbackBaseFont : 11.0;
  nf.clearProperty(ImageMeta::WantedWidth);
  nf.clearProperty(ImageMeta::WantedHeight);
  nf.clearProperty(ZoomMeta::ImageWidth);
  nf.clearProperty(ZoomMeta::ImageHeight);
  nf.clearProperty(FormulaMeta::InlinePadTop);
  nf.clearProperty(FormulaMeta::InlinePadBottom);
  nf.setVerticalAlignment(QTextCharFormat::AlignNormal);
  nf.setProperty(FormulaMeta::FontSize, baseFont);
  if (w10 > 0 && h10 > 0) {
    nf.setProperty(FormulaMeta::WidthAt10, w10);
    nf.setProperty(FormulaMeta::HeightAt10, h10);
    nf.setProperty(FormulaMeta::DescentFraction, descent);
  }
  return nf;
}

enum class ReadMode { Render, Metadata, Preview };
inline QTextImageFormat makeFormat(const QString &source, bool display,
                                   double baseFontSize, double zoomFactor,
                                   const QTextDocument *doc = nullptr,
                                   ReadMode mode = ReadMode::Render) {
  const QString trimmedSource = source.trimmed();
  RenderResult rendered;
  if (mode == ReadMode::Metadata || pending(doc, trimmedSource, display)) {
    // Reserve space for readable TeX until the exact vector metrics arrive.
    // Never cache these estimates or substitute text for the formula object.
    rendered = sourceMetrics(trimmedSource, display, doc ? doc->defaultFont() : QFont());
  } else {
    rendered = renderAsset(trimmedSource, display);
  }
  if (rendered.asset.isEmpty())
    return {};
  QTextImageFormat format;
  format.setName(rendered.asset);
  const double baseFont = baseFontSize > 0.1 ? baseFontSize : 11.0;
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  format.setProperty(FormulaMeta::Source, trimmedSource);
  format.setProperty(FormulaMeta::Display, display);
  format.setProperty(FormulaMeta::FontSize, baseFont);
  format.setProperty(FormulaMeta::WidthAt10, rendered.widthAt10);
  format.setProperty(FormulaMeta::HeightAt10, rendered.heightAt10);
  format.setProperty(FormulaMeta::DescentFraction, rendered.descentFraction);
  FormulaMeta::applyGeometry(format, zoom);
  return format;
}

struct MarkdownSource {
  QString source;
  bool display = false;
  int start = 0, end = 0;
};

enum class RenderRequest { Import, Edit };
inline void prefetchMarkdownFormulas(const QList<MarkdownSource> &items, QTextDocument *doc = nullptr,
                                     const std::function<void()> &reflow = {},
                                     RenderRequest request = RenderRequest::Import) {
  auto &cache = formulaSvgCache();
  QList<QPair<QString, bool>> tasks;
  QSet<QString> pendingKeys;
  const auto queued = doc ? doc->property("guidancePendingFormulas").value<QSet<QString>>() : QSet<QString>();
  // Release each batch of generated SVGs before rendering the next one.
  const auto flush = [&] {
    if (tasks.isEmpty())
      return;
    const auto results = mathjaxPool().renderBatch(tasks);
    for (int i = 0; i < tasks.size(); ++i) {
      const auto &[source, display] = tasks.at(i);
      rememberSvg(renderKey(source, display), results.at(i));
      storeSvg(cacheName(source, display), results.at(i));
    }
    tasks.clear();
    pendingKeys.clear();
  };
  for (const auto &item : items) {
    const QString key = renderKey(item.source, item.display);
    if (cache.contains(key) || pendingKeys.contains(key) || queued.contains(key))
      continue;
    if (auto *pool = mathjaxPoolPtr()) {
      auto ready = pool->take(key);
      if (!ready.isEmpty()) {
        rememberSvg(key, ready);
        storeSvg(cacheName(item.source, item.display), ready);
        continue;
      }
    }
    const auto svg = cachedSvg(cacheName(item.source, item.display));
    if (!svg.isEmpty()) {
      rememberSvg(key, svg);
      continue;
    }
    pendingKeys.insert(key);
    tasks.append({item.source, item.display});
    if (!reflow && tasks.size() == 32)
      flush();
  }
  if (!doc || !reflow || tasks.isEmpty() ||
      (request == RenderRequest::Import && tasks.size() < MathJaxPool::ParallelThreshold)) {
    flush();
    return;
  }
  auto queue = std::make_shared<RenderQueue>();
  queue->waiting = std::move(tasks);
  const auto count = pendingKeys.size();
  doc->setProperty("guidancePendingFormulas", QVariant::fromValue(pendingKeys.unite(queued)));
  mathjaxPool().enqueue(queue);
  // Coalesce completions. The timer belongs to this document, not the
  // window, so late results can never replace a different page's content.
  auto *timer = new QTimer(doc);
  QObject::connect(timer, &QTimer::timeout, doc, [doc, timer, queue, reflow, left = count]() mutable {
    QList<QPair<RenderTask, QString>> ready;
    {
      std::lock_guard<std::mutex> guard(queue->mutex);
      ready.swap(queue->ready);
      // Hold only the object currently being edited. The rest of a cold
      // page can finish while the user keeps that draft open.
      const auto draft = doc->property("guidanceFormulaDraft").toString();
      if (!draft.isEmpty()) {
        for (qsizetype i = 0; i < ready.size(); ++i) {
          const auto &task = ready.at(i).first;
          if (renderKey(task.first, task.second) == draft) {
            queue->ready.append(ready.takeAt(i));
            break;
          }
        }
      }
    }
    if (ready.isEmpty())
      return;
    auto pending = doc->property("guidancePendingFormulas").value<QSet<QString>>();
    for (const auto &[task, svg] : ready) {
      const auto &[source, display] = task;
      const auto key = renderKey(source, display);
      pending.remove(key);
      rememberSvg(key, svg);
      storeSvg(cacheName(source, display), svg);
    }
    // A second edit or a cold import may still own other keys on this page.
    left -= ready.size();
    if (!left) {
      timer->stop();
      timer->deleteLater();
    }
    if (pending.isEmpty()) {
      doc->setProperty("guidancePendingFormulas", {});
    } else {
      doc->setProperty("guidancePendingFormulas", QVariant::fromValue(pending));
    }
    reflow();
  });
  timer->start(request == RenderRequest::Edit ? 16 : 100);
}

inline int findUnescapedDollar(const QString &text, int from, bool doubleDollar) {
  for (int i = from; i < text.size(); ++i) {
    if (text.at(i) == '\\') {
      ++i;
      continue;
    }
    if (text.at(i) == '$') {
      if (!doubleDollar)
        return i;
      if (i + 1 < text.size() && text.at(i + 1) == '$')
        return i;
    }
    if (!doubleDollar && text.at(i) == '\n')
      return -1;
  }
  return -1;
}

inline int findBackslashDelimiterClose(const QString &text, int from,
                                        QChar closeChar, bool allowNewline) {
  for (int i = from; i + 1 < text.size(); ++i) {
    const QChar ch = text.at(i);
    if (!allowNewline && (ch == '\n' || ch == '\r'))
      return -1;
    if (allowNewline && ch == '\n') {
      int j = i + 1;
      while (j < text.size() && text.at(j) != '\n') {
        if (text.at(j) != ' ' && text.at(j) != '\t' && text.at(j) != '\r')
          break;
        ++j;
      }
      if (j < text.size() && text.at(j) == '\n')
        return -1;
    }
    if (ch != '\\')
      continue;
    if (text.at(i + 1) == closeChar)
      return i;
    ++i;
  }
  return -1;
}

inline QString formulaPlaceholder(int index,
                                  const QString &prefix =
                                      QStringLiteral("GuidanceFormulaToken")) {
  return prefix + QString::number(index) + QStringLiteral("End");
}

inline bool maskMarkdown(const QString &source, QList<MarkdownSource> &items,
                         QString &masked, QString *tokenPrefixOut = nullptr) {
  items.clear();
  QString tokenPrefix = QStringLiteral("GuidanceFormulaToken");
  while (source.contains(tokenPrefix))
    tokenPrefix += QLatin1Char('X');
  if (tokenPrefixOut)
    *tokenPrefixOut = tokenPrefix;
  QString out;
  out.reserve(source.size());
  int i = 0;
  bool inFence = false;
  QString fenceMarker;
  while (i < source.size()) {
    if (i == 0 || source.at(i - 1) == '\n') {
      int lineEnd = source.indexOf('\n', i);
      if (lineEnd < 0)
        lineEnd = source.size();
      QString line = source.mid(i, lineEnd - i);
      int spaces = 0;
      while (spaces < line.size() && spaces < 3 && line.at(spaces) == ' ')
        ++spaces;
      const QString lead = line.mid(spaces);
      const bool tickFence = lead.startsWith("```");
      const bool tildeFence = lead.startsWith("~~~");
      if (tickFence || tildeFence) {
        const QString marker = tickFence ? QStringLiteral("```")
                                         : QStringLiteral("~~~");
        if (!inFence) {
          inFence = true;
          fenceMarker = marker;
        } else if (lead.startsWith(fenceMarker)) {
          inFence = false;
          fenceMarker.clear();
        }
        out += source.mid(i, lineEnd - i);
        if (lineEnd < source.size()) {
          out += QLatin1Char('\n');
          i = lineEnd + 1;
        } else {
          i = lineEnd;
        }
        continue;
      }
      if (inFence) {
        out += source.mid(i, lineEnd - i);
        if (lineEnd < source.size()) {
          out += QLatin1Char('\n');
          i = lineEnd + 1;
        } else {
          i = lineEnd;
        }
        continue;
      }
    }
    const QChar ch = source.at(i);
    if (ch == '\\' && i + 1 < source.size()) {
      const QChar next = source.at(i + 1);
      if (next == '(' || next == '[') {
        const bool display = next == '[';
        const QChar closeChar = display ? QChar(']') : QChar(')');
        const int close =
            findBackslashDelimiterClose(source, i + 2, closeChar, display);
        if (close > i + 1) {
          const QString src = source.mid(i + 2, close - (i + 2)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, display, i, close + 2});
            if (display) {
              const int afterClose = close + 2;
              int lineStart = source.lastIndexOf('\n', i);
              lineStart = lineStart < 0 ? 0 : lineStart + 1;
              int lineEnd = source.indexOf('\n', afterClose);
              if (lineEnd < 0)
                lineEnd = source.size();
              const QString before = source.mid(lineStart, i - lineStart);
              const QString after =
                  source.mid(afterClose, lineEnd - afterClose);
              if (before.trimmed().isEmpty() && after.trimmed().isEmpty()) {
                while (!out.isEmpty() &&
                       (out.endsWith(' ') || out.endsWith('\t')))
                  out.chop(1);
                out += formulaPlaceholder(index, tokenPrefix);
                i = lineEnd;
                if (i < source.size() && source.at(i) == '\n') {
                  out += QLatin1Char('\n');
                  ++i;
                }
                continue;
              }
            }
            out += formulaPlaceholder(index, tokenPrefix);
            i = close + 2;
            continue;
          }
        }
      }
      out += source.mid(i, 2);
      i += 2;
      continue;
    }
    if (ch == '`') {
      const int runStart = i;
      int n = 0;
      while (i < source.size() && source.at(i) == '`') {
        ++n;
        ++i;
      }
      const QString ticks(n, '`');
      const int close = source.indexOf(ticks, i);
      if (close >= 0) {
        out += source.mid(runStart, close + n - runStart);
        i = close + n;
      } else {
        out += source.mid(runStart, i - runStart);
      }
      continue;
    }
    if (ch == '$') {
      if (i + 1 < source.size() && source.at(i + 1) == '$') {
        const int close = findUnescapedDollar(source, i + 2, true);
        if (close >= 0) {
          const QString src = source.mid(i + 2, close - (i + 2)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, true, i, close + 2});
            int lineStart = source.lastIndexOf('\n', i);
            lineStart = lineStart < 0 ? 0 : lineStart + 1;
            const int afterClose = close + 2;
            int lineEnd = source.indexOf('\n', afterClose);
            if (lineEnd < 0)
              lineEnd = source.size();
            const QString before = source.mid(lineStart, i - lineStart);
            const QString after = source.mid(afterClose, lineEnd - afterClose);
            if (before.trimmed().isEmpty() && after.trimmed().isEmpty()) {
              while (!out.isEmpty() &&
                     (out.endsWith(' ') || out.endsWith('\t')))
                out.chop(1);
              out += formulaPlaceholder(index, tokenPrefix);
              i = lineEnd;
              if (i < source.size() && source.at(i) == '\n') {
                out += QLatin1Char('\n');
                ++i;
              }
              continue;
            }
            out += formulaPlaceholder(index, tokenPrefix);
            i = afterClose;
            continue;
          }
        }
      } else {
        const int close = findUnescapedDollar(source, i + 1, false);
        if (close > i + 1) {
          const QString src = source.mid(i + 1, close - (i + 1)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, false, i, close + 1});
            out += formulaPlaceholder(index, tokenPrefix);
            i = close + 1;
            continue;
          }
        }
      }
    }
    out += ch;
    ++i;
  }
  masked = out;
  return !items.isEmpty();
}

inline bool mayHaveFormula(const QString &source) {
  return source.contains('$') || source.contains("\\(") || source.contains("\\[");
}
inline bool containsFormula(const QString &source) {
  if (!mayHaveFormula(source))
    return false;
  QList<MarkdownSource> items;
  QString masked;
  return maskMarkdown(source, items, masked);
}

// Read old documents once at the boundary. Preserve each original
// delimiter, TeX spelling and all non-formula text. A zero adds no markup.
inline QString inlineStyles(QString text) {
  if (!text.contains("<!--guidance-formulas:"))
    return text;
  static const QRegularExpression footer(
      R"(\r?\n<!--guidance-formulas:(\[[^\r\n]*\])-->[ \t]*(?:\r?\n)?\z)");
  const auto match = footer.match(text);
  if (!match.hasMatch())
    return text;
  const auto data = QJsonDocument::fromJson(match.captured(1).toUtf8());
  if (!data.isArray())
    return text;
  QList<MarkdownSource> items;
  QString masked;
  const auto body = text.left(match.capturedStart());
  if (!maskMarkdown(body, items, masked))
    return text;
  const auto styles = data.array();
  QString result;
  int copied = 0;
  for (int i = 0; i < items.size() && i < styles.size(); ++i) {
    const auto &item = items.at(i);
    const auto style = styles.at(i).toArray();
    const double points = style.isEmpty() ? styles.at(i).toDouble() : style.first().toDouble();
    QTextCharFormat format;
    if (points > 0)
      format.setFontPointSize(points);
    FormulaMeta::readColors(format, style, 1);
    result += QStringView(body).mid(copied, item.start - copied);
    result += Markdown::styleSpan(Markdown::formulaCss(format), body.mid(item.start, item.end - item.start));
    copied = item.end;
  }
  return result + body.mid(copied);
}

inline bool readMarkdown(
    QTextDocument *doc, const QString &source,
    const std::function<QTextCharFormat(const QString &, bool, double)> &factory,
    const std::function<void()> &reflow = {}, ReadMode mode = ReadMode::Render) {
  const auto text = inlineStyles(source);
  QList<MarkdownSource> items;
  QString masked;
  QString tokenPrefix;
  if (!maskMarkdown(text, items, masked, &tokenPrefix)) {
    Markdown::read(doc, text);
    return false;
  }
  const QRegularExpression placeholderRe(
      QRegularExpression::escape(tokenPrefix) + QStringLiteral("(\\d+)End"));
  if (!factory) {
    // Searching unopened entries only needs the inline object boundary.
    // Avoid rendering formulas or writing assets during a read-only scan.
    Markdown::read(doc, masked.replace(placeholderRe, QString(QChar::ObjectReplacementCharacter)));
    return true;
  }
  if (mode == ReadMode::Render)
    prefetchMarkdownFormulas(items, doc, reflow);
  Markdown::read(doc, masked);
  struct Change {
    int from, to;
    QTextCharFormat format;
  };
  QList<Change> changes;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (Markdown::code(b))
      continue;
    const QString blockText = b.text();
    auto it = placeholderRe.globalMatch(blockText);
    while (it.hasNext()) {
      const auto match = it.next();
      const int index = match.captured(1).toInt();
      if (index < 0 || index >= items.size())
        continue;
      // The marker was parsed as ordinary inline text. Read only its
      // authored CSS, never a measured glyph height or a zoomed default.
      QTextCursor run(b);
      run.setPosition(b.position() + match.capturedStart() + 1);
      const auto inherited = run.charFormat();
      const double size = Markdown::authoredPointSize(inherited);
      QTextCharFormat next = factory(items.at(index).source, items.at(index).display, size);
      if (size <= 0)
        next.setProperty(FontMeta::AutoSize, true);
      if (inherited.hasProperty(QTextFormat::ForegroundBrush))
        next.setForeground(inherited.foreground());
      if (inherited.hasProperty(QTextFormat::BackgroundBrush))
        next.setBackground(inherited.background());
      if (!next.isImageFormat() || next.toImageFormat().name().isEmpty())
        continue;
      changes.append({b.position() + int(match.capturedStart()),
                      b.position() + int(match.capturedEnd()), next});
    }
  }
  if (!changes.isEmpty()) {
    const bool undoWas = doc->isUndoRedoEnabled();
    doc->setUndoRedoEnabled(false);
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (int i = changes.size() - 1; i >= 0; --i) {
      edit.setPosition(changes.at(i).from);
      edit.setPosition(changes.at(i).to, QTextCursor::KeepAnchor);
      edit.removeSelectedText();
      edit.insertText(QString(QChar::ObjectReplacementCharacter),
                      changes.at(i).format);
    }
    edit.endEditBlock();
    doc->setUndoRedoEnabled(undoWas);
  }
  // Standalone display formulas default to centered alignment when the
  // source did not specify a block alignment (e.g. Markdown paste).
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (Markdown::code(b))
      continue;
    bool hasDisplayFormula = false;
    bool hasOtherContent = false;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      const auto cf = fragment.charFormat();
      if (FormulaMeta::isFormula(cf)) {
        if (cf.property(FormulaMeta::Display).toBool())
          hasDisplayFormula = true;
        else
          hasOtherContent = true;
        continue;
      }
      if (cf.isImageFormat()) {
        hasOtherContent = true;
        break;
      }
      if (!fragment.text().trimmed().isEmpty()) {
        hasOtherContent = true;
        break;
      }
    }
    if (!hasDisplayFormula || hasOtherContent || QTextCursor(b).currentTable())
      continue;
    auto bf = LayoutMeta::logicalAlignment(b.blockFormat());
    const auto alignment = Markdown::displayAlignment(bf);
    if (bf.alignment() == alignment)
      continue;
    bf.setAlignment(alignment);
    QTextCursor center(doc);
    center.setPosition(b.position());
    center.setBlockFormat(bf);
  }
  return true;
}

class Highlighter : public QSyntaxHighlighter {
public:
  explicit Highlighter(QTextDocument *doc) : QSyntaxHighlighter(doc) {}

protected:
  void highlightBlock(const QString &text) override {
    const QColor commandColor("#cf222e");
    const QColor numberColor("#0550ae");
    const QColor braceColor("#8250df");
    const QColor commentColor("#6e7781");
    int commentPos = -1;
    for (int i = 0; i < text.size(); ++i) {
      if (text.at(i) == '%' && (i == 0 || text.at(i - 1) != '\\')) {
        commentPos = i;
        break;
      }
    }
    const int limit = commentPos < 0 ? text.size() : commentPos;
    auto apply = [&](const QRegularExpression &re, const QColor &color) {
      auto it = re.globalMatch(text);
      while (it.hasNext()) {
        const auto m = it.next();
        if (m.capturedStart() >= limit)
          continue;
        const int len = qMin(m.capturedLength(), limit - m.capturedStart());
        QTextCharFormat fmt;
        fmt.setForeground(color);
        setFormat(m.capturedStart(), len, fmt);
      }
    };
    apply(QRegularExpression(QStringLiteral("\\\\[A-Za-z]+")), commandColor);
    apply(QRegularExpression(QStringLiteral("\\b\\d+(?:\\.\\d+)?\\b")),
          numberColor);
    apply(QRegularExpression(QStringLiteral("[{}]")), braceColor);
    if (commentPos >= 0) {
      QTextCharFormat fmt;
      fmt.setForeground(commentColor);
      setFormat(commentPos, text.size() - commentPos, fmt);
    }
    if (QTextDocument *doc = document()) {
      const QFont base = doc->defaultFont();
      double size = base.pointSizeF();
      if (size <= 0.1)
        size = 11.0;
      QString family = base.family();
      const QStringList families = base.families();
      if (!families.isEmpty() && !families.first().isEmpty())
        family = families.first();
      const MonoMetrics::Metrics metrics = MonoMetrics::get(family, size);
      MonoMetrics::formatRuns(text, metrics, [this](int i) { return format(i); },
          [this](int i, int n, const QTextCharFormat &f) { setFormat(i, n, f); });
    }
  }
};
} // namespace Formula
