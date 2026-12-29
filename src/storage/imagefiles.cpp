#include "storage/imagefiles.h"
#include "app/desktoplaunch.h"
#include "document/markdown.h"
#include "document/render.h"
#include <QPainter>
#include <QImageReader>
#include <QFutureWatcher>
#include <QtConcurrent/QtConcurrentRun>
#include <QFileInfo>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#include <shlobj.h>
#elif defined(Q_OS_LINUX)
#include <QtDBus>
#include <sys/mman.h>
#ifdef __GLIBC__
#include <malloc.h>
#endif
#endif

DocumentImages::DocumentImages(QAbstractTextDocumentLayout *layout)
    : QObject(layout), native(layout->handlerForObject(QTextFormat::ImageObject)) {
  if (native)
    layout->registerHandler(QTextFormat::ImageObject, this);
}

QString Rendering::Render::Images::localFile(const QUrl &base, const QUrl &name) {
  const auto url = base.resolved(name);
  if (!url.isLocalFile() || name.isEmpty()) return {};
  const auto file = url.toLocalFile();
  return QFileInfo(file).isFile() ? file : QString();
}

Rendering::Render::Images::FileStamp::FileStamp(const QFileInfo &info)
    : bytes(info.size()), modified(info.lastModified().toMSecsSinceEpoch()),
      changed(info.metadataChangeTime().toMSecsSinceEpoch()) {}

QSizeF Rendering::Render::Images::dimensions(const QString &file) {
  // Only headers participate in the index. Keep no file handle or pixel
  // data and invalidate geometry when an external application edits a file.
  struct Header { FileStamp stamp; QSize size; };
  static thread_local QCache<QString, Header> headers(1024);
  const FileStamp stamp{QFileInfo(file)};
  if (const auto *known = headers.object(file); known && known->stamp == stamp)
    return known->size;
  const auto size = QImageReader(file).size();
  if (!size.isEmpty()) headers.insert(file, new Header{stamp, size});
  return size;
}

namespace {
// Large decodes mix short-lived pixel buffers with small, long-lived
// allocations. On glibc free() may keep those pages even after eviction.
// Request their return once a full cache budget has passed through, only
// after decoding stops. No font, document or active pixel data is purged.
void accountDecodedPixels(qsizetype bytes, qsizetype budget) {
#if defined(Q_OS_LINUX) && defined(__GLIBC__)
  if (!qApp || QThread::currentThread() != qApp->thread() || QCoreApplication::closingDown())
    return;
  static QPointer<QTimer> idle;
  static qsizetype volume = 0;
  volume += bytes;
  if (volume < budget) return;
  if (!idle) {
    idle = new QTimer(qApp);
    idle->setSingleShot(true);
    QObject::connect(idle, &QTimer::timeout, [] {
      volume = 0;
      malloc_trim(0);
    });
  }
  idle->start(2000);
#else
  Q_UNUSED(bytes);
  Q_UNUSED(budget);
#endif
}
// Large pixels are allocated on the decoder thread but usually freed by
// the UI. Keep them out of the worker's long-lived malloc arena. An image
// decoder that cannot reuse the buffer is free to replace it normally.
QImage decodeImage(QImageReader &reader) {
#ifdef Q_OS_LINUX
  const auto size = reader.size();
  const auto format = reader.imageFormat();
  const auto pixels = qint64(size.width()) * size.height();
  const auto limit = QImageReader::allocationLimit();
  if (!size.isEmpty() && pixels >= 256*1024 && pixels <= 8*1024*1024 &&
      (limit <= 0 || pixels * 4 <= (qint64(limit) << 20)) &&
      (format == QImage::Format_RGB32 || format == QImage::Format_ARGB32 ||
       format == QImage::Format_ARGB32_Premultiplied || format == QImage::Format_RGBA8888)) {
    struct Pages {
      void *address;
      size_t bytes;
      ~Pages() { if (address != MAP_FAILED) munmap(address, bytes); }
    };
    const size_t bytes = size_t(pixels) * 4;
    auto pages = std::make_unique<Pages>();
    pages->bytes = bytes;
    pages->address = mmap(nullptr, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pages->address != MAP_FAILED) {
      auto *data = static_cast<uchar *>(pages->address);
      QImage image(data, size.width(), size.height(), format,
                   [](void *p) { delete static_cast<Pages *>(p); }, pages.release());
      if (!reader.read(&image)) return {};
      return image;
    }
  }
#endif
  return reader.read();
}
} // namespace

void Rendering::Render::Images::discard(const QString &file) {
  decoded.remove(file);
  encoded.remove(file);
  sources.remove(file);
}

void Rendering::Render::Images::forget(Slot key) {
  const auto old = placements.take(key);
  if (!old) return;
  scaled.remove(key);
  const auto &owner = old->source;
  if (owner && --owner->references == 0 && sources.value(owner->path) == owner)
    discard(owner->path);
}

Rendering::Render::Images::Placement Rendering::Render::Images::bind(
    Slot key, const std::shared_ptr<Source> &source, qint64 embeddedKey, QSize target) {
  const auto old = placements.value(key);
  if (old && old->source == source && old->embeddedKey == embeddedKey) {
    if (old->target == target) return old;
    // The last reduction of this resource may still be a useful preview.
    // Its job cannot complete against the new target, even after an ABA.
  } else {
    forget(key);
    if (source) ++source->references;
  }
  auto next = std::make_shared<const Binding>(Binding{source,embeddedKey,target});
  placements.insert(key,next);
  return next;
}

void Rendering::Render::Images::revalidate(const QTextDocument &doc) {
  // Edits can remove or replace an object without removing its paragraph.
  // Check only previously drawn image rows. A native zoom can also advance
  // the document revision, so keep the originals still in use.
  inspection.reset();
  remaining = frameBudget;
  scaled.clear();
  const auto previous = std::exchange(placements,{});
  if (sources.isEmpty()) return;
  QSet<int> rows;
  for (auto it = previous.cbegin(); it != previous.cend(); ++it)
    if (it.value()->source) rows.insert(it.key().first);
  for (const auto &source : std::as_const(sources)) source->references = 0;
  for (int number : std::as_const(rows)) {
    const auto block = doc.findBlockByNumber(number);
    if (!block.isValid()) continue;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto format = it.fragment().charFormat();
      if (!format.isImageFormat() || FormulaMeta::isFormula(format)) continue;
      const auto path = doc.baseUrl().resolved(QUrl(format.toImageFormat().name())).toLocalFile();
      auto found = sources.find(path);
      if (found == sources.end()) continue;
      const auto fragment = it.fragment();
      const int offset = fragment.position() - block.position();
      for (int i = 0; i < fragment.length(); ++i)
        bind({number,offset+i},found.value(),0,{});
    }
  }
  for (const auto &file : sources.keys())
    if (!sources.value(file)->references) discard(file);
}

Rendering::Render::Images::Result Rendering::Render::Images::render(
    const QString &file, QSize target, QImage original, QByteArray bytes) {
  Result result;
  if (original.isNull() && !file.isEmpty()) {
    if (bytes.isEmpty()) {
      QFile input(file);
      if (!input.open(QIODevice::ReadOnly)) return {};
      if (input.size() > 8 * 1024 * 1024) {
        QImageReader reader(&input);
        original = decodeImage(reader);
      } else {
        bytes = input.readAll();
        result.encoded = bytes;
      }
    }
    if (!bytes.isEmpty()) {
      QBuffer input(&bytes);
      input.open(QIODevice::ReadOnly);
      QImageReader reader(&input);
      original = decodeImage(reader);
    }
    result.original = original;
  }
  if (Render::downsample(target.width(), target.height(), original.width(), original.height()))
    result.display = original.scaled(target, Qt::IgnoreAspectRatio, Qt::SmoothTransformation);
  if (result.display.isNull()) result.display = original;
  return result;
}

void Rendering::Render::Images::storeOriginal(const QString &file, const Result &result) {
  if (!result.original.isNull() && !decoded.contains(file)) {
    const auto cost = kib(result.original.sizeInBytes());
    accountDecodedPixels(result.original.sizeInBytes(), scaled.maxCost() * 1024);
    // Do not rotate an over-budget working set through the full-resolution
    // cache on every paint. The encoded source is sufficient for cold slots.
    if (cost <= decoded.maxCost() - decoded.totalCost()) {
      encoded.remove(file);
      decoded.insert(file, new QImage(result.original), cost);
    } else if (!result.encoded.isEmpty() && kib(result.encoded.size()) <= encoded.maxCost()) {
      encoded.insert(file, new QByteArray(result.encoded), kib(result.encoded.size()));
    }
  }
}

void Rendering::Render::Images::storeDisplay(Slot key, const Placement &placement, const QImage &image) {
  if (image.isNull() || placements.value(key) != placement) return;
  const auto cost = kib(image.sizeInBytes());
  scaled.remove(key);
  const auto *native = placement->source ? decoded.object(placement->source->path) : nullptr;
  if (cost <= scaled.maxCost() - scaled.totalCost() - reserved && image.cacheKey() != placement->embeddedKey &&
      (!native || native->cacheKey() != image.cacheKey()))
    scaled.insert(key, new QImage(image), cost);
}

void Rendering::Render::Images::request(Slot key, const Placement &placement, const QImage &original,
                                        const QByteArray &bytes, qsizetype cost) {
  const auto &source = placement->source;
  if (source->busy || running >= jobs) return;
  const auto file = source->path;
  const auto target = placement->target;
  source->busy = true;
  ++running;
  reserved += cost;
  if (!receiver) receiver = std::make_unique<QObject>();
  auto *watch = new QFutureWatcher<Result>(receiver.get());
  std::weak_ptr<Source> ticket = source;
  std::weak_ptr<const Binding> issued = placement;
  QObject::connect(watch, &QFutureWatcher<Result>::finished, receiver.get(),
      [this, watch, file, key, target, ticket, issued, cost] {
    inspection.reset();
    --running;
    reserved -= cost;
    watch->deleteLater();
    const auto owner = ticket.lock();
    if (owner && owner == sources.value(file)) {
      owner->busy = false;
      if (owner->matches(QFileInfo(file))) {
        const auto result = watch->result();
        // A file can outlive any single occurrence. Its original has no
        // authority to replace pixels at a former position.
        storeOriginal(file,result);
        const auto active = issued.lock();
        if (active && RenderKernel::deliver(active->source == owner, active == placements.value(key),
                                             owner == sources.value(file), active->target == target)) {
          storeDisplay(key,active,result.display);
          // A decoder may have exceeded its reservation (e.g. 64-bit pixels).
          owner->failed = result.display.isNull() || !scaled.contains(key);
        }
      }
    }
    // A completed or cancelled job opens a slot for the current frame.
    // It never draws or restores the frame that issued the request.
    if (repaint) repaint(std::exchange(damage, QRegion{}));
  }, Qt::SingleShotConnection);
  // A small, dedicated pool keeps decoder allocations on the same
  // workers, rather than spreading large arenas across the global pool.
  static struct Decoder : QThreadPool {
    Decoder() { setMaxThreadCount(1); }
  } pool;
  watch->setFuture(QtConcurrent::run(static_cast<QThreadPool *>(&pool), [file, target, original, bytes, ticket] {
    if (ticket.expired()) return Result{};
    return render(file, target, original, bytes);
  }));
}

QImage Rendering::Render::Images::forDisplay(int block, int offset, const QString &file,
                                            const QImage &embedded, QSize target, bool *pending) {
  const Slot key(block, offset);
  inspection.reset();
  if (pending) *pending = false;
  std::shared_ptr<Source> source;
  if (!file.isEmpty()) {
    const QFileInfo info(file);
    source = sources.value(file);
    if (!source || !source->matches(info)) {
      if (source) discard(file);
      source = std::make_shared<Source>(Source{file,FileStamp(info)});
      sources.insert(file, source);
    }
  } else if (embedded.isNull()) {
    forget(key);
    return {};
  }
  const auto placement = bind(key,source,embedded.cacheKey(),target);
  QImage preview;
  if (const auto *cached = scaled.object(key)) {
    if (cached->size() == target) return *cached;
    preview = *cached;
  }
  const auto *native = decoded.object(file);
  const auto original = native ? *native : embedded;
  if (!original.isNull() && !Render::downsample(target.width(), target.height(),
                                                original.width(), original.height())) {
    scaled.remove(key);
    return original;
  }
  const auto *data = encoded.object(file);
  const QByteArray bytes = data ? *data : QByteArray();
  // If the original is hot, draw its final reduction once. Otherwise
  // scaling the old thumbnail in the painter and replacing it a frame
  // later makes text inside pictures visibly pulse. Keep cold decodes
  // and excess resampling work off the interactive path.
  const bool immediate = source && native && !source->busy && original.sizeInBytes() <= remaining;
  if (immediate && pending) remaining -= original.sizeInBytes();
  // Reserve the replacement before queueing it. If the visible working
  // set exceeds the budget, a transient draw cannot evict another visible
  // thumbnail and trigger a self-sustaining decode/repaint loop.
  if (source && !immediate && pending && repaint && !source->failed && !target.isEmpty()) {
    const auto size = original.isNull() ? dimensions(file) : original.size();
    const bool reduce = Render::downsample(target.width(), target.height(), size.width(), size.height());
    // At native size (or enlarged), the original is itself the final
    // drawable. It must be available on the first paint, even during a pan.
    const qint64 count = qint64(target.width()) * target.height();
    const auto available = scaled.maxCost() - scaled.totalCost() - reserved + kib(preview.sizeInBytes());
    if (reduce && qint64(size.width()) * size.height() > 64 * 1024 &&
        count > 0 && count <= available * 256) {
      *pending = true;
      request(key, placement, original, bytes,
              qMax<qsizetype>(0, kib(count * 4) - kib(preview.sizeInBytes())));
      return preview.isNull() ? original : preview;
    }
  }
  auto result = render(file, target, original, bytes);
  if (source && sources.value(file) == source) storeOriginal(file,result);
  storeDisplay(key,placement,result.display);
  return result.display;
}

QSizeF DocumentImages::size(const QTextDocument *doc, const QTextImageFormat &image, QSizeF authored) {
  if (!authored.isEmpty()) return authored;
  const QUrl name(image.name());
  const auto file = Images::localFile(doc->baseUrl(), name);
  if (!file.isEmpty()) {
    auto natural = Images::dimensions(file);
    if (natural.isEmpty()) natural = QImageReader(file).read().deviceIndependentSize();
    return Images::resolve(authored, natural);
  }
  return Images::resolve(authored, doc->resource(QTextDocument::ImageResource, name)
                                      .value<QImage>().deviceIndependentSize());
}

QSizeF DocumentImages::intrinsicSize(QTextDocument *doc, int pos, const QTextFormat &format) {
  const auto image = format.toImageFormat();
  if (!FormulaMeta::isFormula(image)) {
    const QSizeF declared(image.width(), image.height());
    if (!declared.isEmpty()) return declared;
    const auto file = Images::localFile(doc->baseUrl(), QUrl(image.name()));
    if (!file.isEmpty()) {
      const auto extent = size(doc, image, {image.width(), image.height()});
      if (!extent.isEmpty()) return extent;
    }
  }
  return native->intrinsicSize(doc, pos, format);
}

void DocumentImages::drawObject(QPainter *p, const QRectF &rect, QTextDocument *doc,
                                int pos, const QTextFormat &format) {
  const auto f = format.toImageFormat();
  if (FormulaMeta::isFormula(f) || !Rendering::Render::ready(rect.width(), rect.height())) {
    native->drawObject(p, rect, doc, pos, format);
    return;
  }
  if (p->hasClipping() && !p->clipBoundingRect().intersects(rect)) return;
  const auto target = p->deviceTransform().mapRect(rect).size().toSize();
  const QUrl name(f.name());
  const auto file = Images::localFile(doc->baseUrl(), name);
  const auto embedded = file.isEmpty() ? doc->resource(QTextDocument::ImageResource, name).value<QImage>()
                                       : QImage();
  Images transient;
  const auto block = doc->findBlock(pos);
  // Explicit image, print and export painters require complete pixels
  // on return, even if invoked through the same layout as the viewport.
  const bool interactive = screen && dynamic_cast<QWidget *>(p->device());
  bool pending = false;
  const auto image = (screen ? *screen : transient).forDisplay(
      firstBlock + block.blockNumber(), pos - block.position(), file, embedded, target,
      interactive ? &pending : nullptr);
  if (pending) {
    // QWidget::update consumes logical coordinates. Keep the document
    // translation and canvas alignment, but exclude backing-store DPR.
    // Include the whole destination even when painting a narrow strip.
    screen->awaiting(p->worldTransform().mapRect(rect).toAlignedRect());
    if (image.isNull()) return;
  }
  p->save();
  p->setRenderHint(QPainter::SmoothPixmapTransform, target != image.size());
  if (image.isNull()) native->drawObject(p, rect, doc, pos, format);
  else p->drawImage(rect, image);
  p->restore();
}

QString ImageFiles::original(const QTextImageFormat &format) {
  const auto name = format.stringProperty(ImageMeta::Original);
  return name.isEmpty() ? format.name() : name;
}

QString ImageFiles::localPath(const QUrl &base, const QString &name) {
  if (name.isEmpty())
    return {};
  const auto url = base.resolved(QUrl(name));
  return url.isLocalFile() ? QDir::cleanPath(url.toLocalFile()) : QString();
}

QImage ImageFiles::read(const QString &path) {
  if (path.isEmpty())
    return {};
  QByteArray bytes;
#ifdef Q_OS_WIN
  // A concurrent save may replace the file even during our short read.
  HANDLE file = CreateFileW(reinterpret_cast<LPCWSTR>(path.utf16()), GENERIC_READ,
                            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                            nullptr, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
  if (file == INVALID_HANDLE_VALUE)
    return {};
  char block[65536];
  DWORD count;
  while (ReadFile(file, block, sizeof block, &count, nullptr) && count)
    bytes.append(block, count);
  CloseHandle(file);
#else
  QFile file(path);
  if (!file.open(QIODevice::ReadOnly))
    return {};
  bytes = file.readAll();
  file.close();
#endif
  return QImage::fromData(bytes);
}

void ImageFiles::openDefault(const QString &path) {
  watch(path);
#ifdef Q_OS_LINUX
  // Qt can route local files through a portal that prompts even when a
  // MIME default exists. Let the desktop resolve its own current default.
  if (DesktopLaunch::start(QStringLiteral("xdg-open"), {QFileInfo(path).absoluteFilePath()}))
    return;
#endif
  QDesktopServices::openUrl(QUrl::fromLocalFile(path));
}

void ImageFiles::chooseProgram(QWidget *parent, const QString &path) {
#ifdef Q_OS_WIN
  const QString filter = "程序 (*.exe)";
#else
  const QString filter = "程序 (*)";
#endif
  const auto program = QFileDialog::getOpenFileName(parent, "选择程序", {}, filter);
  if (!program.isEmpty() &&
      !DesktopLaunch::start(program, {QDir::toNativeSeparators(path)}))
    QMessageBox::warning(parent, "打开方式", "无法启动所选程序。");
}

void ImageFiles::openWith(QWidget *parent, const QString &path) {
#ifdef Q_OS_WIN
  const auto native = QDir::toNativeSeparators(path);
  const OPENASINFO info{reinterpret_cast<LPCWSTR>(native.utf16()), nullptr, OAIF_EXEC};
  const HRESULT result = SHOpenWithDialog(reinterpret_cast<HWND>(parent->winId()), &info);
  if (SUCCEEDED(result) || result == HRESULT_FROM_WIN32(ERROR_CANCELLED))
    return;
#elif defined(Q_OS_LINUX)
  // OpenFile with ask=true always offers an application chooser, even when
  // a default viewer exists. Grant sandboxed editors write access as well.
  QFile file(path);
  if (file.open(QIODevice::ReadWrite | QIODevice::ExistingOnly) ||
      file.open(QIODevice::ReadOnly)) {
    auto message = QDBusMessage::createMethodCall(
        "org.freedesktop.portal.Desktop", "/org/freedesktop/portal/desktop",
        "org.freedesktop.portal.OpenURI", "OpenFile");
    message << QString() << QVariant::fromValue(QDBusUnixFileDescriptor(file.handle()))
            << QVariantMap{{"ask", true}, {"writable", file.isWritable()}};
    const auto reply = QDBusConnection::sessionBus().call(message, QDBus::Block, 3000);
    if (reply.type() == QDBusMessage::ReplyMessage)
      return;
  }
  file.close();
#endif
  chooseProgram(parent, path);
}

ImageFiles::ImageFiles() {
  // On Windows poll metadata only; keep no watch handle on the file or its
  // directory. On Linux a rename drops the inotify watch; reattach below.
  timer.setInterval(400);
  connect(&timer, &QTimer::timeout, this, &ImageFiles::checkFiles);
#ifndef Q_OS_WIN
  connect(&watcher, &QFileSystemWatcher::fileChanged, this, [this](const QString &path) {
    auto it = files.find(path);
    if (it != files.end())
      it->pending = true;
  });
#endif
}

void ImageFiles::watch(const QString &path) {
  if (path.isEmpty() || files.contains(path))
    return;
  opened.insert(path);
  const QFileInfo info(path);
  files.insert(path, {info.lastModified().toMSecsSinceEpoch(), info.size()});
#ifndef Q_OS_WIN
  watcher.addPath(path);
#endif
  timer.start();
}

void ImageFiles::relocate(const QUrl &from, const QUrl &to) {
  const auto paths = files.keys();
  reset();
  for (const auto &path : paths) {
    const auto relative = QDir(from.toLocalFile()).relativeFilePath(path);
    if (relative.startsWith("assets/")) {
      opened.remove(path);
      watch(QDir(to.toLocalFile()).filePath(relative));
    } else {
      watch(path);
    }
  }
}

void ImageFiles::reset() {
  timer.stop();
  files.clear();
#ifndef Q_OS_WIN
  if (!watcher.files().isEmpty())
    watcher.removePaths(watcher.files());
#endif
}

void ImageFiles::checkFiles() {
  for (const auto &path : files.keys()) {
    auto it = files.find(path);
    if (it == files.end())
      continue;
    const QFileInfo info(path);
    if (!info.isFile()) {
      it->pending = true;
      continue;
    }
#ifndef Q_OS_WIN
    if (!watcher.files().contains(path))
      watcher.addPath(path);
#endif
    const auto modified = info.lastModified().toMSecsSinceEpoch();
    if (!it->pending && it->modified == modified && it->size == info.size())
      continue;
    // Keep the last good pixels through truncation, partial writes and locks.
    const auto image = read(path);
    if (image.isNull())
      continue;
    *it = {modified, info.size()};
    emit reloaded(path, image);
  }
}
