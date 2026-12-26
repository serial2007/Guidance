#include "storage/imagefiles.h"
#include "document/markdown.h"
#include "document/render.h"
#include <QPainter>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#include <shlobj.h>
#elif defined(Q_OS_LINUX)
#include <QtDBus>
#endif

DocumentImages::DocumentImages(QAbstractTextDocumentLayout *layout)
    : QObject(layout), native(layout->handlerForObject(QTextFormat::ImageObject)) {
  if (native)
    layout->registerHandler(QTextFormat::ImageObject, this);
}

QSizeF DocumentImages::intrinsicSize(QTextDocument *doc, int pos, const QTextFormat &format) {
  return native->intrinsicSize(doc, pos, format);
}

void DocumentImages::drawObject(QPainter *p, const QRectF &rect, QTextDocument *doc,
                                int pos, const QTextFormat &format) {
  const auto f = format.toImageFormat();
  if (FormulaMeta::isFormula(f) || !Rendering::Render::ready(rect.width(), rect.height())) {
    native->drawObject(p, rect, doc, pos, format);
    return;
  }
  const auto pixels = p->deviceTransform().mapRect(rect).size().toSize();
  const auto image = doc->resource(QTextDocument::ImageResource, QUrl(f.name())).value<QImage>();
  p->save();
  if (image.isNull()) {
    p->setRenderHint(QPainter::SmoothPixmapTransform);
    native->drawObject(p, rect, doc, pos, format);
  } else if (Rendering::Render::downsample(pixels.width(), pixels.height(), image.width(), image.height())) {
    // Bilinear sampling alone misses thin strokes on large reductions.
    auto &scaled = screen ? *screen : output;
    const auto key = qMakePair(screen ? doc->findBlock(pos).blockNumber() : -1,
        QStringLiteral("%1:%2:%3").arg(image.cacheKey()).arg(pixels.width()).arg(pixels.height()));
    if (auto *cached = scaled.object(key)) {
      p->drawImage(rect, *cached);
    } else {
      auto reduced = image.scaled(pixels, Qt::IgnoreAspectRatio, Qt::SmoothTransformation);
      if (reduced.isNull()) {
        native->drawObject(p, rect, doc, pos, format);
      } else {
        p->drawImage(rect, reduced);
        scaled.insert(key, new QImage(reduced), 1 + reduced.sizeInBytes() / 1024);
      }
    }
  } else {
    p->setRenderHint(QPainter::SmoothPixmapTransform, pixels != image.size());
    p->drawImage(rect, image);
  }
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
