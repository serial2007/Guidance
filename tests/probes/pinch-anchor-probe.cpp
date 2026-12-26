#include "tests/probe.h"
#include <QtTest/QTest>

namespace pinch_anchor_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("editorMarginPreset", 2);
  preferences().setValue("fontSize", 12);
  preferences().setValue("bodyZoomFactor", 1.);
  preferences().setValue("sourceZoomFactor", 1.);
  preferences().setValue("sourceWrap", true);
  QString text;
  for (int i = 0; i < 20; ++i)
    text += QString("第 %1 段 ").arg(i) + QString("左上角应该保持同一段文字。练习题 ABC 123 操作系统，设备控制器。").repeated(17) + "\n\n";
  const auto file = root.filePath("zoom.md");
  if (!MdStore::writeBytes(file, text.toUtf8()))
    return 1;
  NotebookWindow window(root.path(), file);
  if (!window.start())
    return 2;
  window.resize(1520, 760);
  window.show();
  window.activateWindow();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = dynamic_cast<MarkdownSourceEdit *>(window.findChild<QMarkdownTextEdit *>());
  if (!page || !source || !editor)
    return 3;
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  page->setFocus();
  flush();
  QPointingDevice pad("test touchpad", 99, QInputDevice::DeviceType::TouchPad,
                      QPointingDevice::PointerType::Finger, QInputDevice::Capability::Position, 5, 0);
  auto gesture = [&](QWidget *viewport, Qt::NativeGestureType type, qreal delta = 0.) {
    const QPoint p(viewport->width() * 3 / 4, viewport->height() * 2 / 3);
    QNativeGestureEvent event(type, &pad, 2, p, viewport->mapTo(&window, p), viewport->mapToGlobal(p), delta, {});
    QApplication::sendEvent(viewport, &event);
    if (type == Qt::ZoomNativeGesture && !event.isAccepted())
      qFatal("touchpad zoom not accepted");
  };
  int bad = 0;
  auto exercise = [&](auto *view, int start, bool raw) {
    if (raw) {
      auto b = view->document()->findBlockByNumber(start);
      QTextCursor target(b);
      target.setPosition(b.position() + b.length() / 2);
      source->alignToViewportTop(target);
      flush();
      if (source->lineWrapMode() == QPlainTextEdit::NoWrap)
        source->horizontalScrollBar()->setValue(550);
    } else {
      view->verticalScrollBar()->setValue(start);
    }
    flush();
    auto *viewport = view->viewport();
    const auto anchor = view->cursorForPosition(view->contentOrigin());
    const auto original = view->cursorRect(anchor);
    const auto cursor = view->textCursor();
    const auto base = view->viewpoint().displayFont().pointSizeF();
    if (view->verticalScrollBar()->value() == 0)
      qFatal("test needs a scrolled view");
    auto check = [&](int step) {
      flush();
      const auto rect = view->cursorRect(anchor);
      const int y = qRound(double(original.top()) * rect.height() / qMax(1, original.height()));
      if (qAbs(rect.top() - y) > 2 || view->textCursor() != cursor ||
          (raw && source->lineWrapMode() == QPlainTextEdit::NoWrap && qAbs(rect.left() - original.left()) > 2)) {
        ++bad;
        qWarning() << "zoom anchor drift" << raw << step << start << rect << y;
      }
    };
    // A residual +.004 used to swallow the first -.081 after reversal,
    // followed by a double step. Check before any event loop or gesture end.
    const auto pointsNow = [&] { return view->viewpoint().displayFont().pointSizeF(); };
    const auto initial = pointsNow();
    gesture(viewport, Qt::BeginNativeGesture);
    gesture(viewport, Qt::ZoomNativeGesture, .04);
    if (!qFuzzyCompare(initial, pointsNow()))
      qFatal("fractional pinch moved too early");
    gesture(viewport, Qt::ZoomNativeGesture, .04);
    const auto single = pointsNow() - initial;
    if (single <= 0) qFatal("fractional pinch not accumulated");
    gesture(viewport, Qt::ZoomNativeGesture, -.08);
    for (int i = 0; i < 8; ++i) {
      gesture(viewport, Qt::ZoomNativeGesture, i < 4 ? .081 : -.081);
      const auto expected = initial + single * (i < 4 ? i+1 : 7-i);
      if (!qFuzzyCompare(expected, pointsNow()))
        qFatal("pinch reversal step %d: expected %f, got %f", i, expected, pointsNow());
      check(60 + i);
    }
    gesture(viewport, Qt::EndNativeGesture);
    gesture(viewport, Qt::BeginNativeGesture);
    for (int i = 0; i < 16; ++i) {
      const qreal delta = i < 8 ? .081 : -.081;
      gesture(viewport, Qt::ZoomNativeGesture, delta);
      check(i);
      if (i == 3 || i == 7) {
        gesture(viewport, Qt::EndNativeGesture);
        gesture(viewport, Qt::BeginNativeGesture);
      }
      if (i == 7 && view->viewpoint().displayFont().pointSizeF() <= base)
        qFatal("zoom did not enlarge the font");
    }
    gesture(viewport, Qt::EndNativeGesture);
    const auto center = viewport->rect().center();
    for (int i = 0; i < 4; ++i) {
      QWheelEvent wheel(center, viewport->mapToGlobal(center), {}, QPoint(0, 120), Qt::NoButton,
                        Qt::ControlModifier, Qt::NoScrollPhase, false);
      QApplication::sendEvent(viewport, &wheel);
      check(20 + i);
    }
    auto action = [&](const QString &name) {
      for (auto *a : window.findChildren<QAction *>())
        if (a->text() == name) {
          a->trigger();
          return;
        }
      qFatal("missing zoom action");
    };
    action("缩小");
    check(30);
    action("放大");
    check(31);
    view->setFocus();
    const auto points = view->viewpoint().displayFont().pointSizeF();
    QTest::keyClick(view, Qt::Key_Equal, Qt::ControlModifier);
    check(32);
    if (view->viewpoint().displayFont().pointSizeF() <= points)
      qFatal("zoom shortcut");
    QTest::keyClick(view, Qt::Key_Minus, Qt::ControlModifier);
    check(33);
    QTest::mousePress(viewport, Qt::MiddleButton, Qt::NoModifier, center);
    for (int i = 1; i <= 3; ++i) {
      const auto pos = center - QPoint(0, i * 35);
      QMouseEvent move(QEvent::MouseMove, pos, viewport->mapToGlobal(pos),
                       Qt::NoButton, Qt::MiddleButton, Qt::NoModifier);
      QApplication::sendEvent(viewport, &move);
      check(40 + i);
    }
    QTest::mouseRelease(viewport, Qt::MiddleButton, Qt::NoModifier, center);
    auto *percent = window.findChild<QLineEdit *>("zoomPercent");
    QTest::mouseDClick(percent, Qt::LeftButton);
    QTest::keyClicks(percent, "135");
    QTest::keyClick(percent, Qt::Key_Return);
    check(50);
    if (percent->text() != "135%")
      qFatal("percent input");
    window.findChild<QToolButton *>("zoomReset")->click();
    check(51);
    if (percent->text() != "100%")
      qFatal("zoom reset");
    if (qAbs(view->cursorRect(anchor).left() - original.left()) > 2 ||
        qAbs(view->cursorRect(anchor).top() - original.top()) > 2)
      ++bad;
  };
  const auto mirror = page->history.beforeEdit();
  exercise(page, 1759, false);
  exercise(page, 3411, false);
  if (!mirror || page->history.beforeEdit() != mirror || page->history.canUndo())
    qFatal("zoom replaced the undo mirror or created an edit");
  editor->showSource(true);
  flush();
  exercise(source, 8, true);
  exercise(source, 18, true);
  source->setLineWrapMode(QPlainTextEdit::NoWrap);
  flush();
  exercise(source, 12, true);
  if (editor->currentMarkdown() != text)
    qFatal("zoom changed the document");
  return bad ? 4 : 0;
}
} // namespace pinch_anchor_probe
