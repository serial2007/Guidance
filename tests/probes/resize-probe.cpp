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
  page->enforceListMarkerFonts = [&](QTextBlock block) {
    ++passes;
    if (original)
      original(block);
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
  // The first visible row can be partway through a paragraph, far from
  // the selection. Continuous resizing must not walk back one wrap at a time.
  auto checkAnchor = [&](int top) {
    page->viewpoint().scrollTo(top);
    app.processEvents();
    auto edge = page->cursorForPosition(page->contentOrigin());
    const auto y = page->cursorRect(edge).top();
    const auto caret = page->textCursor();
    if (edge.blockNumber() < 10 || qAbs(y) > 40)
      qFatal("expected a scrolled paragraph");
    for (int width : {1030, 860, 910, 960, 1010, 1220, 1510, 1080}) {
      window.resize(width, window.height());
      app.processEvents();
      const int now = page->cursorRect(edge).top();
      if (qAbs(now - y) > 1 || page->textCursor() != caret)
        qFatal("width %d moved text at %d from y=%d to %d", width, edge.position(), y, now);
    }
  };
  checkAnchor(3729);
  page->setSideLayout(680, 40);
  checkAnchor(2354);
  page->viewpoint().scrollTo(0);
  window.resize(980, window.height());
  app.processEvents();
  if (page->verticalScrollBar()->value() || page->history.canUndo())
    qFatal("resize moved the document start or made an edit");
  {
    MarkdownSourceEdit source;
    source.setLineWrapMode(QPlainTextEdit::WidgetWidth);
    source.setPlainText((text.repeated(4) + "\n").repeated(50));
    source.resize(950, 400);
    source.show();
    app.processEvents();
    source.viewpoint().scrollTo(34);
    app.processEvents();
    const auto edge = source.cursorForPosition(source.contentOrigin());
    const int y = source.cursorRect(edge).top();
    for (int width : {640, 700, 810, 1120, 950}) {
      source.resize(width, 400);
      app.processEvents();
      if (qAbs(source.cursorRect(edge).top() - y) > 1)
        qFatal("width %d moved wrapped source from y=%d to %d", width, y, source.cursorRect(edge).top());
    }
  }
  // Even less than 1/64 px per gap adds up across a long line. Compare
  // actual cursor and glyph positions, including the residual at the edge.
  for (int pixels : {16, 23, 36}) {
    QTextDocument doc;
    QFont font = page->document()->defaultFont();
    font.setPixelSize(pixels);
    doc.setDefaultFont(font);
    doc.setDocumentMargin(0);
    doc.setPlainText(QString(120, QChar(0x4e2d)));
    const auto block = doc.begin();
    QTextBlockFormat format;
    format.setAlignment(Qt::AlignJustify);
    QTextCursor(block).setBlockFormat(format);
    doc.size();
    const auto natural = block.layout()->lineAt(0);
    const auto advance = natural.cursorToX(1) - natural.cursorToX(0);
    constexpr int count = 73;
    const auto width = natural.cursorToX(count) - natural.cursorToX(0);
    const auto revision = doc.revision();
    for (qreal spare : {0.625, 3.25, 7.75}) {
      Justify::clear(block);
      doc.setTextWidth(width + spare);
      doc.size();
      if (Justify::distribute(block))
        doc.markContentsDirty(0, doc.characterCount());
      doc.size();
      Justify::finish(block);
      const auto line = block.layout()->lineAt(0);
      if (line.textLength() != count || doc.revision() != revision ||
          qAbs(line.horizontalAdvance() - line.width()) > 1. / 64)
        qFatal("fractional justification changed wrap or left slack: %g / %g", line.horizontalAdvance(), line.width());
      for (int i = 0; i < count; ++i) {
        const auto expected = i * (advance + spare / (count - 1));
        if (qAbs(line.cursorToX(i) - line.x() - expected) > 1. / 64)
          qFatal("uneven fractional spacing at glyph %d", i);
      }
      int glyphs = 0;
      for (const auto &run : line.glyphRuns())
        for (const auto &point : run.positions()) {
          const auto index = qRound((point.x() - line.x()) / (advance + spare / (count - 1)));
          if (qAbs(point.x() - line.cursorToX(index)) > 1. / 64)
            qFatal("glyph and caret diverged at %d", index);
          ++glyphs;
        }
      if (glyphs != count)
        qFatal("expected one glyph per Han character");
    }
  }
  for (const auto &token : QStringList{".0、.32、.64、.96", "202.116.11.0/24", "IPv6", "1–30",
                                        "l’été", "E-Mail", "Grüße", "Δοκιμή", "Привет", "wait()",
                                        "Árvíz", "ქართული", "שלום", "العربية", "हिन्दी", "ภาษาไทย",
                                        "한글", "カタカナ", "スーパー", "クリップ", "ｶﾞｰﾄﾞ",
                                        "https://example.org/a-b?q=1.2"}) {
    const QString sample = "网络号" + token + "，可用范围依次为以下各段。请写出每个子网的地址范围。";
    QTextDocument doc;
    doc.setDocumentMargin(0);
    doc.setPlainText(sample);
    auto block = doc.begin();
    QTextBlockFormat format;
    format.setAlignment(Qt::AlignJustify);
    QTextCursor(block).setBlockFormat(format);
    QTextDocument reference;
    reference.setPlainText(sample);
    reference.size();
    const auto natural = reference.begin().layout()->lineAt(0);
    const int start = sample.indexOf(token);
    for (int room : {3, 7, 11}) {
      Justify::clear(block);
      doc.setTextWidth(natural.cursorToX(start + token.size() + 4) + room);
      doc.size();
      Justify::keepPunctuation(&doc, block);
      if (Justify::distribute(block))
        doc.markContentsDirty(0, doc.characterCount());
      doc.size();
      Justify::finish(block);
      const auto line = block.layout()->lineAt(0);
      if (line.textLength() < start + token.size() || doc.toPlainText() != sample)
        qFatal("unexpected split: %s", qPrintable(token));
      for (int pos = start + 1; pos < start + token.size(); ++pos) {
        const auto distance = line.cursorToX(pos) - line.cursorToX(start);
        const auto expected = natural.cursorToX(pos) - natural.cursorToX(start);
        if (qAbs(distance - expected) > .25)
          qFatal("stretched %s at %d by %g", qPrintable(token), pos, distance - expected);
      }
    }
  }
  {
    QTextDocument doc;
    doc.setDocumentMargin(0);
    QTextCursor c(&doc);
    QTextBlockFormat format;
    format.setAlignment(Qt::AlignJustify);
    c.setBlockFormat(format);
    c.insertText("为使 n 个进程有限等待，进程 i 先置 ");
    QTextCharFormat code;
    code.setFontFixedPitch(true);
    code.setFontFamilies({codeFontFamily()});
    c.insertText("waiting[i]", code);
    c.insertText(" 和 ", QTextCharFormat());
    c.insertText("key", code);
    c.insertText(" 为真，在两者都为真时执行 ", QTextCharFormat());
    const int end = c.position();
    c.insertText("TestAndSet()", code);
    doc.size();
    const auto block = doc.begin();
    const auto text = block.text();
    const auto natural = block.layout()->lineAt(0);
    auto advance = [](QTextLine line, int i) { return line.cursorToX(i + 1) - line.cursorToX(i); };
    const int pos = text.indexOf("waiting");
    const auto han = advance(natural, 0), space = advance(natural, 4), letter = advance(natural, pos);
    doc.setTextWidth(natural.cursorToX(end) + han * 2);
    doc.size();
    if (Justify::distribute(block))
      doc.markContentsDirty(0, doc.characterCount());
    doc.size();
    Justify::finish(block);
    const auto line = block.layout()->lineAt(0);
    if (line.textLength() != end || advance(line, 0) <= han ||
        qAbs(advance(line, 4) - space - (advance(line, 0) - han)) > .1 ||
        qAbs(advance(line, pos) - letter) > .1)
      qFatal("inline code: extra width must be shared with Han gaps, not letters");
  }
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
