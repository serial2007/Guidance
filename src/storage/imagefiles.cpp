#include "storage/imagefiles.h"
#include "document/markdown.h"
#include "document/render.h"
#include <QPainter>
#include <QImageReader>
#include <QFileInfo>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#include <shlobj.h>
#elif defined(Q_OS_LINUX)
#include <QtDBus>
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

QSizeF Rendering::Render::Images::dimensions(const QString &file) {
  // Only headers participate in the index. Keep no file handle or pixel
  // data and invalidate geometry when an external application edits a file.
  struct Header { qint64 bytes, modified; QSize size; };
  static thread_local QCache<QString, Header> headers(1024);
  const QFileInfo info(file);
  const auto modified = info.lastModified().toMSecsSinceEpoch();
  if (const auto *known = headers.object(file);
      known && known->bytes == info.size() && known->modified == modified)
    return known->size;
  const auto size = QImageReader(file).size();
  if (!size.isEmpty()) headers.insert(file, new Header{info.size(), modified, size});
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
} // namespace

QImage Rendering::Render::Images::original(int block, const QString &file) {
  const QFileInfo info(file);
  const auto bytes = info.size();
  const auto modified = info.lastModified().toMSecsSinceEpoch();
  const auto changed = info.metadataChangeTime().toMSecsSinceEpoch();
  auto found = originals.find(file);
  if (found != originals.end()) {
    if (found->bytes == bytes && found->modified == modified && found->changed == changed) {
      found->blocks.insert(block);
      return found->image;
    }
    originals.erase(found);
  }
  auto image = QImageReader(file).read();
  if (!image.isNull()) {
    accountDecodedPixels(image.sizeInBytes(), scaled.maxCost() * 1024);
    originals.insert(file, Original{bytes, modified, changed, image, {block}});
  }
  return image;
}

void Rendering::Render::Images::revalidate(const QTextDocument &doc) {
  // Edits can remove or replace an object without removing its paragraph.
  // Check only previously drawn image rows. A native zoom can also advance
  // the document revision, so keep the originals still in use.
  scaled.clear();
  if (originals.isEmpty()) return;
  QSet<int> rows;
  for (auto &source : originals) {
    rows.unite(source.blocks);
    source.blocks.clear();
  }
  for (int number : std::as_const(rows)) {
    const auto block = doc.findBlockByNumber(number);
    if (!block.isValid()) continue;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto format = it.fragment().charFormat();
      if (!format.isImageFormat() || FormulaMeta::isFormula(format)) continue;
      const auto path = doc.baseUrl().resolved(QUrl(format.toImageFormat().name())).toLocalFile();
      auto found = originals.find(path);
      if (found != originals.end()) found->blocks.insert(number);
    }
  }
  originals.removeIf([](auto it) { return it.value().blocks.isEmpty(); });
}

QImage Rendering::Render::Images::forDisplay(int block, int offset, const QString &file,
                                            const QImage &embedded, QSize target) {
  const auto key = qMakePair(block, offset);
  const auto source = file.isEmpty() ? embedded : original(block, file);
  if (const auto *cached = scaled.object(key)) {
    if (cached->originalKey == source.cacheKey() && cached->image.size() == target)
      return cached->image;
    scaled.remove(key);
  }
  // Never resample a previous reduction. Native and enlarged draws use
  // the original directly so they need no second allocation.
  if (!Render::downsample(target.width(), target.height(), source.width(), source.height()))
    return source;
  auto image = source.scaled(target, Qt::IgnoreAspectRatio, Qt::SmoothTransformation);
  if (image.isNull()) return source;
  const auto cost = (image.sizeInBytes() + 1023) / 1024;
  if (cost <= scaled.maxCost())
    scaled.insert(key, new Display{source.cacheKey(), image}, cost);
  return image;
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
  const auto image = (screen ? *screen : transient).forDisplay(
      firstBlock + block.blockNumber(), pos - block.position(), file, embedded, target);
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
  const auto opener = QStandardPaths::findExecutable("xdg-open");
  if (!opener.isEmpty() && QProcess::startDetached(opener, {QFileInfo(path).absoluteFilePath()}))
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
      !QProcess::startDetached(program, {QDir::toNativeSeparators(path)}))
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
