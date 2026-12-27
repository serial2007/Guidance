#pragma once
#include <QApplication>
#include <QWidget>
#include <QWindow>
#include <optional>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#endif

namespace EditorInput {
// A delivered hover has its own position even if Qt missed an Enter.
// An ancestor also receives Enter when the pointer is over a child overlay.
inline void syncTextPointer(QWidget *view, std::optional<QPoint> hover = {}) {
  if (view->cursor().shape() != Qt::IBeamCursor || !view->isEnabled() ||
      QGuiApplication::overrideCursor() || QApplication::activePopupWidget() || QWidget::mouseGrabber())
    return;
  auto *top = view->window();
  auto *window = top->windowHandle();
  if (!window || !window->isVisible())
    return;
  if (hover) {
    if (top->childAt(view->mapTo(top, *hover)) != view)
      return;
  } else if (!view->underMouse() || view->childAt(view->mapFromGlobal(QCursor::pos()))) {
    return;
  }
  // Reapplying the widget cursor can still target Qt's previous hover
  // widget. Repair the shared window only after checking the actual hit.
  if (window->cursor().shape() != Qt::IBeamCursor)
    window->setCursor(view->cursor());
#ifdef Q_OS_WIN
  // Windows can change the thread cursor independently of both Qt caches.
  if (!top->testAttribute(Qt::WA_DontShowOnScreen) && QGuiApplication::platformName() == "windows") {
    const auto beam = LoadCursorW(nullptr, IDC_IBEAM);
    if (beam && GetCursor() != beam)
      SetCursor(beam);
  }
#endif
}

// Keyboard input, scrolling and the end of a gesture invalidate hover hits
// even when there is no new pointer event.
inline void textPointer(QWidget *view) {
  if (view->cursor().shape() != Qt::IBeamCursor)
    view->setCursor(Qt::IBeamCursor);
  syncTextPointer(view);
}
} // namespace EditorInput
