#pragma once
#include "formatting.h"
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

namespace Formula {
struct RenderResult {
  QString asset;
  double widthAt10 = 0.0;
  double heightAt10 = 0.0;
  double descentFraction = 0.0;
  bool tex = false;
};

inline QString storePng(const QByteArray &bytes, const QByteArray &hash,
                        const char *kind, const QDir &dir) {
  if (!dir.mkpath("assets"))
    return {};
  const QString rel = QStringLiteral("assets/formula-%1-%2.png")
                          .arg(QString::fromLatin1(kind),
                               QString::fromLatin1(hash.toHex()));
  if (!dir.exists(rel)) {
    QSaveFile file(dir.filePath(rel));
    if (!file.open(QIODevice::WriteOnly) ||
        !file.setPermissions(QFileDevice::ReadOwner |
                             QFileDevice::WriteOwner) ||
        file.write(bytes) != bytes.size() || !file.commit())
      return {};
  }
  return rel;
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

class MathJaxWorker {
public:
  MathJaxWorker() : thread_([this] { run(); }) {}
  ~MathJaxWorker() {
    {
      std::lock_guard<std::mutex> lock(mutex_);
      stop_ = true;
    }
    cv_.notify_all();
    if (thread_.joinable())
      thread_.join();
  }
  QString render(const QString &source, bool display) {
    std::unique_lock<std::mutex> lock(mutex_);
    requestSource_ = source;
    requestDisplay_ = display;
    hasRequest_ = true;
    hasResponse_ = false;
    cv_.notify_all();
    cv_.wait(lock, [this] { return hasResponse_; });
    return response_;
  }

private:
  void run() {
    QJSEngine engine;
    QJSValue fn;
    QFile bundle(QStringLiteral(":/icons/mathjax/mathjax_bundle.js"));
    if (bundle.open(QIODevice::ReadOnly)) {
      const QJSValue result = engine.evaluate(
          QString::fromUtf8(bundle.readAll()), QStringLiteral("mathjax_bundle.js"));
      if (!result.isError())
        fn = engine.globalObject().property(
            QStringLiteral("__guidanceRenderFormula"));
    }
    std::unique_lock<std::mutex> lock(mutex_);
    ready_ = fn.isCallable();
    cv_.notify_all();
    for (;;) {
      cv_.wait(lock, [this] { return hasRequest_ || stop_; });
      if (stop_ && !hasRequest_)
        return;
      const QString source = requestSource_;
      const bool display = requestDisplay_;
      hasRequest_ = false;
      lock.unlock();
      QString svg;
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
      lock.lock();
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
  std::thread thread_;
};

inline QHash<QString, QString> &formulaSvgCache() {
  static QHash<QString, QString> cache;
  return cache;
}

class MathJaxPool {
public:
  MathJaxPool() {
    const int count = qBound(2, QThread::idealThreadCount(), 4);
    workers_.reserve(count);
    for (int i = 0; i < count; ++i)
      workers_.push_back(std::make_unique<MathJaxWorker>());
  }
  QString renderOne(const QString &source, bool display) {
    const size_t index = next_.fetch_add(1) % workers_.size();
    return workers_[index]->render(source, display);
  }
  QVector<QString> renderBatch(
      const QList<QPair<QString, bool>> &tasks) {
    QVector<QString> results(tasks.size());
    const int n = int(workers_.size());
    std::vector<std::thread> threads;
    threads.reserve(n);
    for (int workerIndex = 0; workerIndex < n; ++workerIndex) {
      threads.emplace_back([this, workerIndex, n, &tasks, &results] {
        for (int k = workerIndex; k < tasks.size(); k += n)
          results[k] =
              workers_[workerIndex]->render(tasks.at(k).first, tasks.at(k).second);
      });
    }
    for (auto &thread : threads)
      thread.join();
    return results;
  }

private:
  std::vector<std::unique_ptr<MathJaxWorker>> workers_;
  std::atomic<size_t> next_{0};
};

inline MathJaxPool *&mathjaxPoolPtr() {
  static MathJaxPool *pool = nullptr;
  return pool;
}
inline MathJaxPool &mathjaxPool() {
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
  registerFormulaCleanup();
  (void)mathjaxPool();
}

inline QString mathjaxSvg(const QString &source, bool display) {
  auto &cache = formulaSvgCache();
  const QString key = QString(display ? "D\n" : "I\n") + source;
  auto it = cache.constFind(key);
  if (it != cache.constEnd())
    return it.value();
  const QString svg = mathjaxPool().renderOne(source, display);
  cache.insert(key, svg);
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
        busy_ = true;
      }
      QDir().mkpath(QFileInfo(task.path).absolutePath());
      QSaveFile file(task.path);
      if (file.open(QIODevice::WriteOnly) &&
          file.setPermissions(QFileDevice::ReadOwner |
                              QFileDevice::WriteOwner) &&
          file.write(task.bytes) == task.bytes.size())
        file.commit();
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
  const QStringList parts = match.captured(1).trimmed().split(
      QRegularExpression(QStringLiteral("\\s+")));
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

inline double formulaDescentFraction(QTextDocument *doc,
                                     const QTextCharFormat &cf) {
  if (cf.hasProperty(FormulaMeta::DescentFraction))
    return cf.property(FormulaMeta::DescentFraction).toDouble();
  const QString source =
      cf.property(FormulaMeta::Source).toString().trimmed();
  const bool display = cf.property(FormulaMeta::Display).toBool();
  const QString asset = cf.toImageFormat().name();
  const QString key = asset.isEmpty()
                          ? QString(display ? "D\n" : "I\n") + source
                          : asset;
  static QHash<QString, double> cache;
  const auto cached = cache.constFind(key);
  if (cached != cache.constEnd())
    return cached.value();
  QString svg;
  if (asset.endsWith(QLatin1String(".svg"), Qt::CaseInsensitive)) {
    QString path;
    if (doc) {
      const QUrl resolved = doc->baseUrl().resolved(QUrl(asset));
      if (resolved.isLocalFile())
        path = resolved.toLocalFile();
    }
    if (path.isEmpty())
      path = QDir(dataDirectory()).filePath(asset);
    QFile file(path);
    if (file.open(QIODevice::ReadOnly))
      svg = QString::fromUtf8(file.readAll());
  }
  if (svg.isEmpty())
    svg = mathjaxSvg(source, display);
  double descent = 0.0;
  if (!svg.isEmpty())
    svgViewBoxInfo(svg, nullptr, nullptr, &descent);
  if (cache.size() > 512)
    cache.clear();
  cache.insert(key, descent);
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
  const QColor color = inkColor(cf, QApplication::palette());
  const double h10 = cf.property(FormulaMeta::HeightAt10).toDouble();
  const double padTop = qMax(0.0, cf.property(FormulaMeta::InlinePadTop).toDouble());
  const double padBottom =
      qMax(0.0, cf.property(FormulaMeta::InlinePadBottom).toDouble());
  const double totalH = h10 + padTop + padBottom;
  const double padTopFrac = totalH > 0.01 ? padTop / totalH : 0.0;
  const double contentHFrac = totalH > 0.01 ? h10 / totalH : 1.0;
  static QHash<QString, QImage> displayCache;
  const QString displayKey =
      QStringLiteral("%1|%2|%3x%4|%5|%6|%7")
          .arg(display ? QStringLiteral("D") : QStringLiteral("I"), source)
          .arg(target.width())
          .arg(target.height())
          .arg(color.name())
          .arg(padTopFrac, 0, 'f', 4)
          .arg(contentHFrac, 0, 'f', 4);
  auto cachedDisplay = displayCache.constFind(displayKey);
  if (cachedDisplay != displayCache.constEnd() &&
      !cachedDisplay.value().isNull())
    return cachedDisplay.value();
  QString svg;
  const QString asset = cf.toImageFormat().name();
  if (asset.endsWith(QLatin1String(".svg"), Qt::CaseInsensitive)) {
    QString path;
    if (doc) {
      const QUrl resolved = doc->baseUrl().resolved(QUrl(asset));
      if (resolved.isLocalFile())
        path = resolved.toLocalFile();
    }
    if (path.isEmpty())
      path = QDir(dataDirectory()).filePath(asset);
    QFile file(path);
    if (file.open(QIODevice::ReadOnly))
      svg = QString::fromUtf8(file.readAll());
  }
  if (svg.isEmpty())
    svg = mathjaxSvg(source, display);
  if (!svg.isEmpty()) {
    QRectF contentFrac;
    if (totalH > 0.01 && (padTop > 0.001 || padBottom > 0.001))
      contentFrac = QRectF(0, padTopFrac, 1.0, contentHFrac);
    const QImage image = renderSvgImage(svg, target, color, contentFrac);
    if (!image.isNull()) {
      if (displayCache.size() > 512)
        displayCache.clear();
      displayCache.insert(displayKey, image);
      return image;
    }
  }
  if (asset.isEmpty())
    return {};
  QString path;
  if (doc) {
    const QUrl resolved = doc->baseUrl().resolved(QUrl(asset));
    if (resolved.isLocalFile())
      path = resolved.toLocalFile();
  }
  if (path.isEmpty())
    path = QDir(dataDirectory()).filePath(asset);
  const QImage master(path);
  if (master.isNull())
    return {};
  return smoothScale(master, target);
}

inline QString formulaSvgForVector(QTextDocument *doc,
                                   const QTextCharFormat &cf) {
  const QString source =
      cf.property(FormulaMeta::Source).toString().trimmed();
  const bool display = cf.property(FormulaMeta::Display).toBool();
  const QString asset = cf.toImageFormat().name();
  const QString key = asset.isEmpty()
                          ? QString(display ? "D\n" : "I\n") + source
                          : asset;
  static QHash<QString, QString> cache;
  const auto cached = cache.constFind(key);
  if (cached != cache.constEnd())
    return cached.value();
  QString svg;
  if (asset.endsWith(QLatin1String(".svg"), Qt::CaseInsensitive)) {
    QString path;
    if (doc) {
      const QUrl resolved = doc->baseUrl().resolved(QUrl(asset));
      if (resolved.isLocalFile())
        path = resolved.toLocalFile();
    }
    if (path.isEmpty())
      path = QDir(dataDirectory()).filePath(asset);
    QFile file(path);
    if (file.open(QIODevice::ReadOnly))
      svg = QString::fromUtf8(file.readAll());
  }
  if (svg.isEmpty())
    svg = mathjaxSvg(source, display);
  if (cache.size() > 512)
    cache.clear();
  svg = flattenExtenders(svg);
  cache.insert(key, svg);
  return svg;
}

inline bool paintFormulaVector(QTextDocument *doc, const QTextCharFormat &cf,
                               QPainter *painter, const QRectF &frame,
                               const QColor &color) {
  if (!painter || !FormulaMeta::isFormula(cf) || frame.isEmpty())
    return false;
  const QString svg = formulaSvgForVector(doc, cf);
  if (svg.isEmpty())
    return false;
  const QString asset = cf.toImageFormat().name();
  const QString source = cf.property(FormulaMeta::Source).toString().trimmed();
  const QString key = (asset.isEmpty() ? QStringLiteral("S:") + source : asset) +
                      QLatin1Char('|') + color.name();
  static QHash<QString, std::shared_ptr<QSvgRenderer>> renderers;
  auto it = renderers.find(key);
  if (it == renderers.end()) {
    QString colored = svg;
    colored.replace(QLatin1String("currentColor"), color.name());
    auto renderer = std::make_shared<QSvgRenderer>(colored.toUtf8());
    if (!renderer->isValid())
      return false;
    if (renderers.size() > 512)
      renderers.clear();
    it = renderers.insert(key, std::move(renderer));
  }
  const double h10 = cf.property(FormulaMeta::HeightAt10).toDouble();
  const double padTop =
      qMax(0.0, cf.property(FormulaMeta::InlinePadTop).toDouble());
  const double padBottom =
      qMax(0.0, cf.property(FormulaMeta::InlinePadBottom).toDouble());
  const double totalH = h10 + padTop + padBottom;
  QRectF dest = frame;
  if (totalH > 0.01 && (padTop > 0.001 || padBottom > 0.001)) {
    dest = QRectF(frame.left(), frame.top() + frame.height() * padTop / totalH,
                  frame.width(), frame.height() * h10 / totalH);
  }
  painter->save();
  painter->setRenderHint(QPainter::Antialiasing, true);
  painter->setRenderHint(QPainter::SmoothPixmapTransform, true);
  it.value()->render(painter, dest);
  painter->restore();
  return true;
}

inline RenderResult renderAsset(const QString &source, bool display, const QUrl &base = {}) {
  const QDir dir(base.isLocalFile() ? base.toLocalFile() : dataDirectory());
  const QFileInfo assets(dir.filePath("assets"));
  const bool writableLocation = !assets.isSymLink() && !assets.isJunction();
  RenderResult result;
  const QString texSource = source.trimmed();
  if (texSource.isEmpty())
    return result;
  const QByteArray hash = QCryptographicHash::hash(
      QByteArray("v3\n") + (display ? "D" : "I") + '\n' + texSource.toUtf8(),
      QCryptographicHash::Sha1);
  static QHash<QByteArray, RenderResult> cache;
  const QByteArray key = dir.absolutePath().toUtf8() + '\0' + hash;
  auto cached = cache.constFind(key);
  if (cached != cache.constEnd() && !cached.value().asset.isEmpty())
    return cached.value();
  const QString assetRel =
      QStringLiteral("assets/formula-svg-%1.svg")
          .arg(QString::fromLatin1(hash.toHex()));
  const QString cachedPath = dir.filePath(assetRel);
  if (QFile::exists(cachedPath)) {
    QFile cachedFile(cachedPath);
    if (cachedFile.open(QIODevice::ReadOnly)) {
      const QString cachedSvg = QString::fromUtf8(cachedFile.readAll());
      double w10 = 0, h10 = 0, descent = 0;
      if (svgViewBoxInfo(cachedSvg, &w10, &h10, &descent)) {
        result.asset = assetRel;
        result.widthAt10 = w10;
        result.heightAt10 = h10;
        result.descentFraction = descent;
        result.tex = true;
        cache.insert(key, result);
        return result;
      }
    }
  }
  // Legacy PNG formula assets remain readable.
  const QString legacyRel =
      QStringLiteral("assets/formula-m-%1.png")
          .arg(QString::fromLatin1(hash.toHex()));
  const QString legacyPath = dir.filePath(legacyRel);
  if (QFile::exists(legacyPath)) {
    const QImage cachedImage(legacyPath);
    if (!cachedImage.isNull()) {
      result.asset = legacyRel;
      result.widthAt10 = cachedImage.width() / 12.5;
      result.heightAt10 = cachedImage.height() / 12.5;
      result.tex = true;
      cache.insert(key, result);
      return result;
    }
  }
  QImage master;
  const QString svg = mathjaxSvg(texSource, display);
  if (!svg.isEmpty()) {
    double w10 = 0, h10 = 0, descent = 0;
    if (svgViewBoxInfo(svg, &w10, &h10, &descent)) {
      result.widthAt10 = w10;
      result.heightAt10 = h10;
      result.descentFraction = descent;
      result.asset = assetRel;
      result.tex = true;
      if (writableLocation && !QFileInfo(cachedPath).isSymLink() && !QFileInfo::exists(cachedPath))
        assetWriter().submit(cachedPath, svg.toUtf8());
      cache.insert(key, result);
      return result;
    }
  }
  if (master.isNull() || result.widthAt10 <= 0 || result.heightAt10 <= 0) {
    QFont font(QStringLiteral("DejaVu Serif"));
    font.setItalic(true);
    font.setPixelSize(88);
    const QFontMetrics fm(font);
    const int pad = 12;
    const int w = qMax(1, fm.horizontalAdvance(texSource) + 2 * pad);
    const int h = qMax(1, fm.height() + 2 * pad);
    master = QImage(w, h, QImage::Format_ARGB32_Premultiplied);
    master.fill(Qt::transparent);
    QPainter painter(&master);
    painter.setRenderHint(QPainter::TextAntialiasing, true);
    painter.setFont(font);
    painter.setPen(QApplication::palette().color(QPalette::Text));
    painter.drawText(QRect(pad, pad, w - 2 * pad, h - 2 * pad),
                     Qt::AlignCenter, texSource);
    painter.end();
    result.widthAt10 = w / 6.0;
    result.heightAt10 = h / 6.0;
    result.tex = false;
  }
  QByteArray bytes;
  QBuffer buffer(&bytes);
  buffer.open(QIODevice::WriteOnly);
  master.save(&buffer, "PNG");
  const QString stored = writableLocation ? storePng(bytes, hash, "m", dir) : QString();
  if (stored.isEmpty())
    return {};
  result.asset = stored;
  cache.insert(key, result);
  return result;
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
  if (!source.isEmpty()) {
    const RenderResult rendered = renderAsset(source, display, doc ? doc->baseUrl() : QUrl());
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

inline QTextImageFormat makeFormat(const QString &source, bool display,
                                   double baseFontSize, double zoomFactor,
                                   const QUrl &base = {}) {
  const QString trimmedSource = source.trimmed();
  const RenderResult rendered = renderAsset(trimmedSource, display, base);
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
  int start = 0;
};

inline void prefetchMarkdownFormulas(const QList<MarkdownSource> &items) {
  auto &cache = formulaSvgCache();
  QList<QPair<QString, bool>> tasks;
  QSet<QString> pendingKeys;
  for (const auto &item : items) {
    const QString key = QString(item.display ? "D\n" : "I\n") + item.source;
    if (cache.contains(key) || pendingKeys.contains(key))
      continue;
    pendingKeys.insert(key);
    tasks.append({item.source, item.display});
  }
  if (tasks.isEmpty())
    return;
  const auto results = mathjaxPool().renderBatch(tasks);
  for (int i = 0; i < tasks.size(); ++i)
    cache.insert(QString(tasks.at(i).second ? "D\n" : "I\n") +
                     tasks.at(i).first,
                 results.at(i));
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
            items.append({src, display, i});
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
            items.append({src, true, i});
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
            items.append({src, false, i});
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

inline bool containsFormula(const QString &source) {
  QList<MarkdownSource> items;
  QString masked;
  return maskMarkdown(source, items, masked);
}

inline bool readMarkdown(
    QTextDocument *doc, const QString &source,
    const std::function<QTextCharFormat(const QString &, bool, double)> &factory) {
  QString text = source;
  QJsonArray formulaSizes;
  static const QRegularExpression metaRe(
      QStringLiteral("\\n*<!--guidance-formulas:(\\[[^\\n]*\\])-->\\s*$"));
  const auto metaMatch = metaRe.match(text);
  if (metaMatch.hasMatch()) {
    formulaSizes =
        QJsonDocument::fromJson(metaMatch.captured(1).toUtf8()).array();
    text.truncate(metaMatch.capturedStart());
  }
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
  prefetchMarkdownFormulas(items);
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
      const auto entry = formulaSizes.at(index);
      const auto style = entry.toArray();
      const double size = style.isEmpty() ? entry.toDouble() : style.first().toDouble();
      QTextCharFormat next = factory(items.at(index).source, items.at(index).display, size);
      if (!entry.isUndefined() && size == 0)
        next.setProperty(FontMeta::AutoSize, true);
      FormulaMeta::readColors(next, style, 1);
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
    if (!hasDisplayFormula || hasOtherContent)
      continue;
    auto bf = b.blockFormat();
    if (bf.hasProperty(QTextFormat::BlockAlignment))
      continue;
    bf.setAlignment(Qt::AlignHCenter);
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
      MonoMetrics::formatWideRuns(text, metrics, [this](int i) { return format(i); },
          [this](int i, int n, const QTextCharFormat &f) { setFormat(i, n, f); });
    }
  }
};
} // namespace Formula
