#include "tests/probe.h"
#include <QtTest/QTest>

namespace link_underline_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  NotebookWindow window(root.path());
  if (!window.start()) return 1;
  window.resize(1260, 760);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!editor || !page) qFatal("editor controls");
  const QString text = QStringLiteral(
      "| 章节 | 课件 | 作业与解答 |\n|---|---|---|\n"
      "| [01　概述](one.md) | [PPT](a.pdf) · [PDF](b.pdf) | [习题](c.md) · [扫描](d.md) |\n"
      "| [07　网络层控制平面测试长链接](two.md) | [PPT](a.pdf) · [PDF](b.pdf) | [习题](c.md) |\n");
  editor->load(text, {});
  // Exercise explicitly underlined hyperlinks from rich Markdown. Some
  // platform importers supply only a foreground color for a bare URL.
  {
    QScopedValueRollback<bool> guard(page->history.automatic, true);
    QTextCharFormat underline;
    underline.setFontUnderline(true);
    for (const auto &text : {"01　概述", "07　网络层控制平面测试长链接", "PPT", "PDF", "习题", "扫描"}) {
      auto c = page->document()->find(QString::fromUtf8(text));
      if (!c.hasSelection()) qFatal("missing link text");
      c.mergeCharFormat(underline);
    }
  }
  editor->setReadOnly(true);
  app.processEvents();
  auto check = [&] {
    const auto shot = page->viewport()->grab().toImage();
    const auto dpr = shot.devicePixelRatioF();
    const auto c = page->document()->find("PPT");
    const auto block = c.block();
    const auto line = block.layout()->lineForTextPosition(c.selectionStart()-block.position());
    if (!line.isValid()) qFatal("no table link geometry");
    const auto origin = page->document()->documentLayout()->blockBoundingRect(block).topLeft()
                      - page->documentOffset();
    const auto left = origin.x() + line.cursorToX(c.selectionStart()-block.position());
    const auto right = origin.x() + line.cursorToX(c.selectionEnd()-block.position());
    const auto base = origin.y()+line.y()+line.ascent();
    const int x0 = qCeil(left*dpr)+1, x1 = qFloor(right*dpr)-1;
    if (x0 < 0 || x1 >= shot.width() || x1 <= x0) qFatal("link outside table");
    int partial = 0, solid = 0;
    for (int y = qFloor(base*dpr); y < qCeil((base+line.descent()+1)*dpr); ++y) {
      int colored = 0;
      for (int x = x0; x < x1; ++x) {
        const auto color = shot.pixelColor(x,y);
        if (color.blue()-color.red() > 5) ++colored;
      }
      if (colored < (x1-x0)*.85) continue;
      const auto ink = shot.pixelColor((x0+x1)/2,y);
      if (ink.red() > 3 && ink.red() < 252) ++partial;
      else ++solid;
    }
    qInfo()<<"link coverage"<<dpr<<x0<<x1<<base<<partial<<solid<<page->readWindowStatus();
    if (!qEnvironmentVariableIsEmpty("GUIDANCE_LINK_SHOT"))
      shot.save(qEnvironmentVariable("GUIDANCE_LINK_SHOT"));
    if (!partial || solid > qCeil(dpr)) qFatal("aliased or duplicated native underline");
    if (page->anchorAt(QPoint(qRound((left+right)/2),qRound(base-line.ascent()/2))) != "a.pdf")
      qFatal("underline changed the link target");
    if (editor->currentMarkdown()!=text || page->history.canUndo())
      qFatal("drawing changed link source or history");
  };
  check();
  window.resize(934, 690);
  app.processEvents();
  check();
  return 0;
}
} // namespace link_underline_probe
