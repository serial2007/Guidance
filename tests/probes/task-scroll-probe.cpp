#include "tests/probe.h"
#include <QtTest/QTest>

namespace task_scroll_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("task scroll: %s", message);
}

struct PaintObserver final : QObject {
  std::function<void()> inspect;
  bool eventFilter(QObject *, QEvent *event) override {
    if (event->type() == QEvent::Paint && inspect) inspect();
    return false;
  }
};

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  applyInterfaceStyle("Fusion");
  applyCursorBlink(false);
  const auto prose = QStringLiteral("缓冲区从队列摘下后，按当前用途传送数据，完成时通知 CPU。").repeated(5);
  const auto section = QStringLiteral("## 800.3 输入输出与进程调度\n\n"
                                     "- [x] 复核事件\n"
                                     "    - [ ] 保留原始时间顺序\n"
                                     "    - [x] 校验记录\n\n") +
                       (prose + "\n\n").repeated(5);
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  for (int zoom : {161, 100}) {
    preferences().setValue("bodyZoomFactor", zoom / 100.);
    const auto file = root.filePath(QString::number(zoom) + ".md");
    check(MdStore::writeBytes(file, section.repeated(96).toUtf8()), "fixture");
    NotebookWindow window(root.path(), file);
    check(window.start(), "open Markdown file");
    window.setAttribute(Qt::WA_DontShowOnScreen);
    window.resize(1290, 850);
    window.show();
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    check(page, "missing body");
    page->setFocus();
    flush();
    check(page->viewpoint().windowed() && qRound(page->viewpoint().displayZoom()*100) == zoom,
          "expected projected long document at test zoom");
    auto *doc = page->document();
    auto *view = page->viewport();
    auto *bar = page->verticalScrollBar();
    PaintObserver paint;
    view->installEventFilter(&paint);
    using Mark = QTextBlockFormat::MarkerType;
    // The first click in a distant, newly measured band exercises a different
    // prefix estimate than subsequent clicks on the same group of tasks.
    for (int index : {doc->blockCount()*9/10, doc->blockCount()/2, 0}) {
      auto first = doc->findBlockByNumber(index);
      while (first.isValid() && first.text() != "复核事件") first = first.next();
      check(first.isValid() && first.next().text() == "保留原始时间顺序" &&
            first.next().next().text() == "校验记录", "missing task group");
      for (bool nearby : {false, true}) {
        for (auto block : {first, first.next(), first.next().next()}) {
          const QTextCursor anchor(block);
          const auto distant = index ? doc->begin() : doc->lastBlock();
          page->setTextCursor(QTextCursor(nearby ? first.previous() : distant));
          flush();
          page->alignToViewportTop(anchor, view->height()/2);
          flush();
          const auto row = page->cursorRect(anchor);
          const int track = bar->value();
          const int position = page->textCursor().position();
          const QPoint point = row.center() - QPoint(12, 0);
          const auto old = block.blockFormat().marker();
          check(old != Mark::NoMarker && view->rect().contains(point) &&
                page->cursorForPosition(point).block() == block, "task checkbox outside the viewport");
          check(nearby == view->rect().intersects(page->cursorRect()), "wrong initial caret visibility");
          auto verify = [&](const char *stage) {
            const int y = page->cursorRect(anchor).top();
            if (bar->value() != track || qAbs(y - row.top()) > 1 || page->textCursor().position() != position)
              qFatal("task scroll: %s at %d%% block %d, nearby=%d, track %d -> %d, y %d -> %d",
                     stage, zoom, block.blockNumber(), nearby, track, bar->value(), row.top(), y);
          };
          int paints = 0;
          paint.inspect = [&] { ++paints; verify("paint"); };
          QTest::mousePress(view, Qt::LeftButton, {}, point);
          verify("press");
          QTest::mouseRelease(view, Qt::LeftButton, {}, point);
          verify("release");
          flush();
          verify("after paint");
          paint.inspect = {};
          check(paints && block.blockFormat().marker() == (old == Mark::Checked ? Mark::Unchecked : Mark::Checked),
                "checkbox click did not toggle and repaint");
        }
      }
    }
  }
  return 0;
}
} // namespace task_scroll_probe
