#include "tests/probe.h"
#include <QtTest/QTest>

namespace resize_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  const auto path = dir.filePath("resize.md");
  const auto text = QString("端口是设备同主机的连接点，几个设备使用共同的线路和协议通信就构成总线。"
                            "设备的机械部分完成具体动作，电子部分称为**设备控制器或适配器**。"
                            "CPU 通过控制器访问设备。控制器负责地址译码，接收命令、控制设备、"
                            "格式和信号转换、数据缓冲、错误检测与纠正、数据传输和完成通知。");
  if (!MdStore::writeBytes(path, (text + "\n\n").repeated(180).toUtf8()))
    return 1;
  NotebookWindow window(dir.path(), path);
  if (!window.start())
    return 2;
  window.resize(1250, 760);
  window.show();
  QTest::qWait(180);
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!page)
    return 3;
  const auto initial = page->document()->toPlainText();
  const auto initialRevision = page->document()->revision();
  const auto original = page->enforceListMarkerFonts;
  int passes = 0;
  page->enforceListMarkerFonts = [&] {
    ++passes;
    if (original)
      original();
  };
  auto drag = [&](bool horizontal) {
    passes = 0;
    QElapsedTimer time;
    time.start();
    for (int n = 1; n <= 18; ++n) {
      window.resize(window.width() - (horizontal ? 1 : 0), window.height() + (horizontal ? 0 : 1));
      if (qAbs(page->document()->textWidth() - page->viewport()->width()) > 1)
        qFatal("stale document width during drag");
      app.processEvents();
    }
    auto elapsed = time.elapsed();
    qInfo() << (horizontal ? "width" : "height") << elapsed << "ms, full passes" << passes;
    return passes;
  };
  const int horizontal = drag(true);
  const int vertical = drag(false);
  page->enforceListMarkerFonts = original;
  if (horizontal || vertical || page->document()->revision() != initialRevision ||
      page->document()->toPlainText() != initial || page->history.canUndo())
    return 4;
  const auto b = page->document()->begin();
  const int pos = b.text().indexOf("CPU ") + 3;
  int checked = 0;
  for (int width = 880; width <= 1330; width += 19) {
    window.resize(width, window.height());
    app.processEvents();
    const auto line = b.layout()->lineForTextPosition(pos);
    const int end = line.textStart() + line.textLength();
    if (end <= pos + 2 || end == b.text().size())
      continue;
    const auto gap = line.cursorToX(pos + 1) - line.cursorToX(pos);
    const auto han = line.cursorToX(pos + 2) - line.cursorToX(pos + 1);
    if (gap <= 0 || gap >= han || qAbs(line.cursorToX(end) - line.x() - line.width()) > 1)
      qFatal("width %d: space %g Han %g right edge %g expected %g", width, gap, han,
             line.cursorToX(end), line.x() + line.width());
    ++checked;
    const auto last = b.layout()->lineAt(b.layout()->lineCount() - 1);
    for (const auto &range : b.layout()->formats())
      if (range.format.boolProperty(Justify::Spacing) && range.start + range.length > last.textStart())
        qFatal("expanded final line");
  }
  if (!checked)
    return 5;
  return 0;
}
} // namespace resize_probe
