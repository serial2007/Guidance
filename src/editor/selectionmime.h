#pragma once
#include "document/clipboardkernel.h"
#include "editor/publictext.h"
#include "document/markdown.h"
#include <QBuffer>
#include <QImageReader>
#include <QMimeData>
#include <QPainter>
#include <QTemporaryDir>
#include <cmath>

namespace ClipboardOutput {
struct Image {
  int position;
  QByteArray png;
  QSize size;
};

// The image MIME types carry exactly one bitmap. Keep the individual
// original PNGs in file order and HTML, and derive a bounded preview
// only when a consumer actually requests a single raster.
class Selection final : public QMimeData {
  std::unique_ptr<QTemporaryDir> directory;
  QList<Image> pictures;
  mutable QByteArray preview;

  QImage sheet() const {
    if (!preview.isEmpty()) return QImage::fromData(preview,"PNG");
    const int count=int(pictures.size());
    QSize cell;
    for (const auto &image:pictures) cell=cell.expandedTo(image.size);
    if (cell.isEmpty()) return {};
    constexpr int limit=4096;
    if (count>limit*limit) return {};
    const auto ideal=std::sqrt(double(count)*cell.height()/cell.width());
    const int cols=qBound((count+limit-1)/limit,qRound(ideal),qMin(count,limit));
    const int rows=(count+cols-1)/cols;
    const double scale=qMin(1.,qMin(double(limit/cols)/cell.width(),double(limit/rows)/cell.height()));
    cell=QSize(qMax(1,qFloor(cell.width()*scale)),qMax(1,qFloor(cell.height()*scale)));
    QImage bitmap(cols*cell.width(),rows*cell.height(),QImage::Format_ARGB32_Premultiplied);
    if (bitmap.isNull()) return {};
    bitmap.fill(Qt::transparent);
    QPainter painter(&bitmap);
    painter.setRenderHint(QPainter::SmoothPixmapTransform);
    for (int i=0;i<count;++i) {
      const auto &part=pictures.at(i);
      const auto size=part.size.boundedTo(cell)==part.size ? part.size
          : part.size.scaled(cell,Qt::KeepAspectRatio).expandedTo(QSize(1,1));
      QBuffer input;
      input.setData(part.png);
      input.open(QIODevice::ReadOnly);
      QImageReader decoder(&input,"PNG");
      decoder.setScaledSize(size);
      const auto pixels=decoder.read();
      if (pixels.isNull()) return {};
      const int x=(i%cols)*cell.width()+(cell.width()-size.width())/2;
      const int y=(i/cols)*cell.height()+(cell.height()-size.height())/2;
      painter.drawImage(QPoint(x,y),pixels);
    }
    painter.end();
    QBuffer output(&preview);
    if (!output.open(QIODevice::WriteOnly) || !bitmap.save(&output,"PNG")) preview.clear();
    return bitmap;
  }
  void offerFiles(const QList<Image> &images, QTextDocument &fragment, bool withText) {
    auto temp=std::make_unique<QTemporaryDir>();
    if (!temp->isValid()) return;
    QList<QUrl> urls;
    auto append=[&](const QString &name,const QByteArray &bytes) {
      QFile file(temp->filePath(name));
      if (!file.open(QIODevice::NewOnly|QIODevice::WriteOnly) ||
          file.write(bytes)!=bytes.size() || !file.flush()) return false;
      urls.append(QUrl::fromLocalFile(file.fileName()));
      return true;
    };
    QTextCursor cursor(&fragment);
    for (const auto &image:images) {
      const auto name=QString("image-%1.png").arg(urls.size()+1);
      if (!append(name,image.png)) return;
      cursor.setPosition(image.position);
      cursor.setPosition(image.position+1,QTextCursor::KeepAnchor);
      auto format=cursor.charFormat().toImageFormat();
      format.setName(name);
      format.clearProperty(ImageMeta::Original);
      cursor.setCharFormat(format);
    }
    if (withText && !append("正文.md",PublicText::write(fragment).toUtf8())) return;
    directory=std::move(temp);
    setUrls(urls);
  }
protected:
  QVariant retrieveData(const QString &type,QMetaType preferred) const override {
    if (!pictures.isEmpty()) {
      if (type=="image/png") {
        if (preview.isEmpty()) sheet();
        return preview;
      }
      if (type=="application/x-qt-image") return sheet();
    }
    return QMimeData::retrieveData(type,preferred);
  }
public:
  QStringList formats() const override {
    auto offered=QMimeData::formats();
    if (!pictures.isEmpty()) offered<<"image/png"<<"application/x-qt-image";
    return offered;
  }
  bool hasFormat(const QString &format) const override {
    return (!pictures.isEmpty() && (format=="image/png" || format=="application/x-qt-image")) ||
           QMimeData::hasFormat(format);
  }
  void publish(const QList<Image> &images,const QImage &first,QTextDocument &fragment,bool mixed) {
    if (images.isEmpty()) return;
    if (ClipboardKernel::multiImagePreview(images.size())) pictures=images;
    else {
      setData("image/png",images.first().png);
      setImageData(first);
    }
    if (ClipboardKernel::offerFiles(images.size(),mixed)) offerFiles(images,fragment,mixed);
  }
};
} // namespace ClipboardOutput
