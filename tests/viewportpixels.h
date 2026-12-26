#pragma once
#include <QBackingStore>
#include <QImage>
#include <QWidget>

// grab() repaints at (0,0), hiding phase changes when a toolbar or a
// floating widget moves. Sample the raster actually shown by the window.
inline QImage viewportPixels(QWidget *viewport, QRectF local) {
  auto *window = viewport->window();
  auto *store = window->backingStore();
  auto *device = store ? store->paintDevice() : nullptr;
  if (!device || device->devType() != QInternal::Image)
    qFatal("The offscreen test requires a raster backing store");
  const auto scale = window->devicePixelRatioF();
  const auto origin = viewport->mapTo(window, QPoint()) * scale;
  const auto rect = QRectF(local.topLeft()*scale, local.size()*scale).toAlignedRect();
  return static_cast<QImage *>(device)->copy(rect.translated(origin));
}
