#pragma once
#include <QAbstractTextDocumentLayout>
#include <QCache>
#include <QFileSystemWatcher>
#include <QImage>
#include <QSet>
#include <QTextImageFormat>
#include <QTimer>

// Keep Qt's image sizing, missing-image handling and document resources.
// Resample only for painting, at the actual output device's resolution.
class DocumentImages : public QObject, public QTextObjectInterface {
  Q_OBJECT
  Q_INTERFACES(QTextObjectInterface)
  QCache<QString, QImage> scaled{16 * 1024}; // KiB per document

protected:
  QTextObjectInterface *native;

public:
  explicit DocumentImages(QAbstractTextDocumentLayout *layout);
  QSizeF intrinsicSize(QTextDocument *, int, const QTextFormat &) override;
  void drawObject(QPainter *, const QRectF &, QTextDocument *, int, const QTextFormat &) override;
};

class ImageFiles : public QObject {
  Q_OBJECT
public:
  ImageFiles();
  static QString original(const QTextImageFormat &format);
  static QString localPath(const QUrl &base, const QString &name);
  static QImage read(const QString &path);
  void openDefault(const QString &path);
  static void openWith(QWidget *parent, const QString &path);
  static void chooseProgram(QWidget *parent, const QString &path);
  void watch(const QString &path);
  void relocate(const QUrl &from, const QUrl &to);
  bool wasOpened(const QString &path) const { return opened.contains(path); }
  void reset();

signals:
  void reloaded(const QString &path, const QImage &image);

private:
  struct State {
    qint64 modified, size;
    bool pending = false;
  };
  QHash<QString, State> files;
  QSet<QString> opened;
  QTimer timer;
#ifndef Q_OS_WIN
  QFileSystemWatcher watcher;
#endif
  void checkFiles();
};
