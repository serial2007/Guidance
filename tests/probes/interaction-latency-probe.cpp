#include "tests/probe.h"
#include <QtTest/QTest>

namespace interaction_latency_probe {
int run(int argc, char **argv) {
  QTemporaryDir profile;
  QSettings::setPath(QSettings::IniFormat, QSettings::UserScope, profile.path());
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  NotebookWindow window(root.path());
  if (!window.start())
    return 1;
  window.resize(1200, 800);
  if (qEnvironmentVariableIsSet("GUIDANCE_LATENCY_HIDDEN"))
    window.setAttribute(Qt::WA_DontShowOnScreen);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  if (!page || !editor || !source)
    return 2;
  QList<QAction *> zoom;
  for (const auto *name : {"放大", "缩小"})
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == name) {
        zoom.append(action);
        break;
      }
  if (zoom.size() != 2) return 3;
  const int rounds = qBound(8, qEnvironmentVariableIntValue("GUIDANCE_LATENCY_ROUNDS"), 200);
  fprintf(stderr, "PLATFORM name=%s dpr=%.3f samples=%d warmup=2\n",
          qPrintable(app.platformName()), window.devicePixelRatioF(), rounds);
  for (int length : {1000, 2000, rounds > 8 ? 500000 : 20000}) {
    QString example = QStringLiteral("调整窗口大小时，应当保留**原有格式**、空格与位置。在 CPU 和 I/O 之间传递数据，验证每一帧的换行与字形。\n\n");
    const QString body = example.repeated((length+example.size()-1)/example.size());
    editor->loadFile(body, {});
    app.processEvents();
    page->setFocus();
    page->setTextCursor(page->cursorForPosition({145, 135}));
    app.processEvents();
    auto *doc = page->document();
    const bool windowed = page->viewpoint().windowed();
    if (!windowed && qgetenv("GUIDANCE_WINDOWED_EDIT") != "0")
      qFatal("missing viewport");
    auto measure = [&](const char *name, auto perform) {
      QVector<double> samples, handlers, elapsed;
      int leaves = 0, grids = 0;
      for (int i = 0; i < rounds + 2; ++i) {
        LayoutTrace::Sample data;
        QScopedValueRollback<LayoutTrace::Sample *> scope(LayoutTrace::current, &data);
        data.event.start();
        perform(i);
        const auto handler = data.event.nsecsElapsed();
        app.processEvents();
        app.processEvents();
        if (!data.firstPaint || doc != page->document() || windowed != page->viewpoint().windowed() ||
            (windowed && (data.clones || data.partitions || data.outlineBuilds || data.outlineIndexed || data.navigationBuilds ||
                          data.leaves > 180 || data.grids > 240)))
          qFatal("invalid %s frame %d: paint=%lld clones=%d partitions=%d leaves=%d grids=%d",
                 name, i, data.firstPaint, data.clones, data.partitions, data.leaves, data.grids);
        if (i >= 2) {
          samples.append(data.firstPaint / 1.e6);
          handlers.append(handler / 1.e6);
          elapsed.append(data.event.nsecsElapsed() / 1.e6);
        }
        leaves = qMax(leaves, data.leaves);
        grids = qMax(grids, data.grids);
      }
      std::sort(samples.begin(), samples.end());
      std::sort(handlers.begin(), handlers.end());
      std::sort(elapsed.begin(), elapsed.end());
      fprintf(stderr, "LATENCY mode=%s size=%d %s median=%.2f p95=%.2f max=%.2f ms eventMedian=%.2f eventP95=%.2f leaves=%d grids=%d handlerMedian=%.2f handlerP95=%.2f\n",
              windowed ? "windowed" : "native", length, name, samples[(rounds-1)/2],
              samples[qCeil(rounds*.95)-1], samples.last(), elapsed[(rounds-1)/2],
              elapsed[qCeil(rounds*.95)-1], leaves, grids,
              handlers[(rounds-1)/2], handlers[qCeil(rounds*.95)-1]);
    };
    if (qEnvironmentVariableIsSet("GUIDANCE_LATENCY_GESTURES")) {
      QTest::keyClick(page, Qt::Key_A);
      app.processEvents();
      if (length > 2000)
        page->verticalScrollBar()->setValue(page->verticalScrollBar()->maximum()/2);
      app.processEvents();
      auto *vp = page->viewport();
      QPointingDevice pad("test touchpad", 99, QInputDevice::DeviceType::TouchPad,
                          QPointingDevice::PointerType::Finger, QInputDevice::Capability::Position, 5, 0);
      const QPoint pos(vp->width()*3/4, vp->height()*2/3);
      auto gesture = [&](Qt::NativeGestureType type, double change = 0.) {
        QNativeGestureEvent event(type, &pad, 2, pos, vp->mapTo(&window, pos),
                                  vp->mapToGlobal(pos), change, {});
        QApplication::sendEvent(vp, &event);
        if (type == Qt::ZoomNativeGesture && !event.isAccepted())
          qFatal("unhandled zoom");
      };
      for (bool pinch : {true, false}) {
        if (pinch) gesture(Qt::BeginNativeGesture);
        measure(pinch ? "pinch" : "wheel", [&](int i) {
          // Warm up with a reciprocal pair. Reverse every four steps without
          // ending the gesture. Verify the new factor before processing events.
          const bool up = i < 2 ? !i : (i-2)%8 < 4;
          const auto previous = page->viewpoint().displayZoom();
          if (pinch) {
            gesture(Qt::ZoomNativeGesture, up ? .081 : -.081);
          } else {
            QWheelEvent wheel(pos, vp->mapToGlobal(pos), {}, QPoint(0, up ? 120 : -120),
                              Qt::NoButton, Qt::ControlModifier, Qt::NoScrollPhase, false);
            QApplication::sendEvent(vp, &wheel);
          }
          const auto factor = page->viewpoint().displayZoom();
          if ((up ? factor <= previous : factor >= previous) ||
              !qFuzzyCompare(factor, preferences().value("bodyZoomFactor").toDouble()))
            qFatal("zoom step %d not published synchronously", i);
        });
        if (pinch) gesture(Qt::EndNativeGesture);
      }
      continue;
    }
    const auto before = doc->characterCount();
    measure("input", [&](int i) { QTest::keyClick(page, i%2 ? Qt::Key_Backspace : Qt::Key_A); });
    if (doc->characterCount() != before + rounds%2) qFatal("input dropped");
    measure("resize", [&](int i) { window.resize(1110 + (i*31)%136, 740+i%5); });
    measure("zoom", [&](int i) {
      const double previous = page->viewpoint().displayZoom();
      zoom[i%2]->trigger();
      const double factor = page->viewpoint().displayZoom();
      if ((i%2 ? factor >= previous : factor <= previous) ||
          !qFuzzyCompare(factor, preferences().value("bodyZoomFactor").toDouble()))
        qFatal("zoom not published synchronously");
    });
  }
  return 0;
}
} // namespace interaction_latency_probe
