#include "tests/probe.h"
#include "tests/viewportpixels.h"
#include <QtTest/QTest>

namespace viewport_damage_probe {
struct Recorder final : QObject {
  QRegion painted;
  bool eventFilter(QObject *, QEvent *event) override {
    if (event->type() == QEvent::Paint)
      painted += static_cast<QPaintEvent *>(event)->region();
    return false;
  }
};

int run(int argc, char **argv) {
  QTemporaryDir profile;
  QSettings::setPath(QSettings::IniFormat, QSettings::UserScope, profile.path());
  QApplication app(argc, argv);
  dataDirectory() = profile.path();
  initializePreferences(preferences());
  preferences().setValue("cursorBlink", false);
  applyCursorBlink(false);
  NotebookWindow window(profile.path());
  if (!window.start()) return 1;
  window.resize(1200, 800);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!editor || !page) return 2;
  const auto paragraph = QStringLiteral("调整窗口大小时，应当保留**原有格式**、空格与位置。在 CPU 和 I/O 之间传递数据，验证每一帧的换行与字形。\n\n");
  editor->loadFile(paragraph.repeated(24), {});
  app.processEvents();
  if (!page->viewpoint().windowed()) return 3;
  page->setFocus();
  page->setTextCursor(page->cursorForPosition({145, 135}));
  auto *vp = page->viewport();
  Recorder recorder;
  vp->installEventFilter(&recorder);
  auto flush = [&] { app.processEvents(); app.processEvents(); };
  auto check = [&](const char *what, auto edit, bool local = false) {
    flush();
    const auto before = viewportPixels(vp,vp->rect());
    recorder.painted = {};
    edit();
    flush();
    // Capture what actually reached the backing store before requesting a
    // full paint at the same physical origin. grab() would mask stale ink.
    const auto region = recorder.painted;
    const auto published = viewportPixels(vp,vp->rect());
    vp->repaint();
    const auto after = viewportPixels(vp,vp->rect());
    if (published != after)
      qFatal("%s: the published frame differs from a full paint",what);
    if (before.size() != after.size() || region.isEmpty() ||
        (local && region.boundingRect().height() >= vp->height()))
      qFatal("%s: unexpected damage height %d/%d", what, region.boundingRect().height(), vp->height());
    const auto dpr = vp->window()->devicePixelRatioF();
    QRegion covered;
    for (auto rect : region)
      covered += QRectF(QPointF(rect.topLeft())*dpr, QSizeF(rect.size())*dpr).toAlignedRect();
    int changed = 0;
    for (int y = 0; y < after.height(); ++y)
      for (int x = 0; x < after.width(); ++x)
        if (before.pixel(x, y) != after.pixel(x, y)) {
          ++changed;
          if (!covered.contains(QPoint(x,y)))
            qFatal("%s: missed pixel %d,%d at %.3fx", what, x, y, dpr);
        }
    if (!changed) qFatal("%s: no changed pixels", what);
  };
  check("type", [&] { QTest::keyClick(page, Qt::Key_A); }, true);
  check("erase", [&] { QTest::keyClick(page, Qt::Key_Backspace); }, true);
  check("select", [&] { QTest::keyClick(page, Qt::Key_Left, Qt::ShiftModifier); });
  check("replace", [&] { QTest::keyClick(page, Qt::Key_E); });
  check("split", [&] { QTest::keyClick(page, Qt::Key_Return); });
  check("join", [&] { QTest::keyClick(page, Qt::Key_Backspace); });
  check("wrap", [&] {
    QInputMethodEvent commit;
    commit.setCommitString(paragraph.repeated(2).remove('\n'));
    QApplication::sendEvent(page, &commit);
  });
  check("undo", [&] { QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier); });
  return 0;
}
} // namespace viewport_damage_probe
