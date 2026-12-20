#include "tests/probe.h"
#include <QtTest/QTest>

namespace resize_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  {
    // A drag can outlive the pane when the window collapses a sidebar.
    Tree tree;
    auto *a = new Entry(tree.invisibleRootItem(), "Alpha");
    auto *other = new Entry(tree.invisibleRootItem(), "123");
    Alphabet index(&tree);
    for (int h = 0; h <= 800; ++h) {
      index.resize(index.width(), h);
      if (index.height() != h)
        qFatal("alphabet refused height %d", h);
      for (int y : {-1, h / 2, h + 1}) {
        QMouseEvent drag(QEvent::MouseMove, QPointF(1, y), QPointF(1, y),
                         Qt::NoButton, Qt::LeftButton, Qt::NoModifier);
        QApplication::sendEvent(&index, &drag);
        if ((!h && tree.currentItem()) || (h && y < 0 && tree.currentItem() != a) ||
            (h && y > h && tree.currentItem() != other))
          qFatal("alphabet hit test at height %d, y %d", h, y);
      }
      if (h)
        index.grab();
    }
  }
  {
    WritingPage view;
    Markdown::read(view.document(), "甲\t乙\n\n| A | B |\n|---|---|\n| a | b |\n\n```cpp\nx\ty\n```");
    const auto contents = view.toPlainText();
    view.document()->setProperty("guidanceZoomFactor", 0.0);
    for (int width : {0, 1, 2, 8, 64, 600, 0}) {
      view.viewport()->resize(width, width);
      view.reflowLayout();
      const auto size = view.document()->size();
      if (!std::isfinite(size.width()) || !std::isfinite(size.height()) || view.toPlainText() != contents)
        qFatal("invalid layout at viewport width %d", width);
    }
    // Qt keeps the negative HTML width. After the first column was fitted,
    // the two remaining weights used to add up to zero.
    view.setFixedSize(64, 90);
    view.show();
    app.processEvents();
    view.setHtml("<table><tr><td width=\"2000\">A</td><td width=\"-50\">B</td>"
                 "<td width=\"50\">C</td></tr></table>");
    view.reflowLayout();
    const auto widths = Markdown::widths(Markdown::tables(view.document()).first());
    if (view.viewport()->width() > 64 || widths.size() != 3 ||
        *std::min_element(widths.cbegin(), widths.cend()) <= 0 ||
        std::accumulate(widths.cbegin(), widths.cend(), 0) > view.viewport()->width())
      qFatal() << "invalid HTML column fit" << widths << "viewport" << view.viewport()->size();
  }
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
  for (const QString &prefix : QStringList{"甲乙丙丁 ", "ABCDEFG", "甲乙丙丁\ufffc"}) {
    for (const auto mark : QString("，。！？”,.!?)]")) {
      QTextDocument doc;
      doc.setDocumentMargin(0);
      QTextCursor cursor(&doc);
      if (prefix.endsWith(QChar::ObjectReplacementCharacter)) {
        cursor.insertText(prefix.chopped(1));
        QTextImageFormat object;
        object.setWidth(18);
        object.setHeight(18);
        object.setName("formula");
        cursor.insertImage(object);
      } else {
        cursor.insertText(prefix);
      }
      cursor.insertText(mark + QString("后面的文字"), QTextCharFormat());
      const auto block = doc.begin();
      const auto revision = doc.revision();
      for (int w = 48; w <= 135; ++w) {
        Justify::clear(block);
        doc.setTextWidth(w);
        doc.size();
        Justify::keepPunctuation(&doc, block);
        const auto line = block.layout()->lineForTextPosition(prefix.size());
        if (line.textStart() == prefix.size() || doc.revision() != revision)
          qFatal("punctuation U+%04x wrapped at width %d", mark.unicode(), w);
      }
    }
  }
  QTextDocument manual;
  manual.setPlainText("手动换行\u2028，保留");
  manual.setTextWidth(200);
  manual.size();
  Justify::keepPunctuation(&manual, manual.begin());
  if (!manual.begin().layout()->formats().isEmpty())
    return 6;
  return 0;
}
} // namespace resize_probe
