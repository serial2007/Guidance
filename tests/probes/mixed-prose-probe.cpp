#include "tests/probe.h"
#include <QtTest/QTest>

namespace mixed_prose_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("mixed prose: %s", what);
}

static void japaneseRows(const QString &family) {
  // A long next word leaves several full cells to distribute. Most Han
  // bases are reserved by ruby, so punctuation must share the slack with kana.
  QFont font(family);
  font.setPixelSize(42);
  for (const auto &separator : QStringList{"", " ", "　", "\t", QString(QChar::LineSeparator)}) {
    QTextDocument doc;
    doc.setDefaultFont(font);
    doc.setDocumentMargin(0);
    const QString phrase = "カラフルなクリップをつけて、" + separator + "文章をまとめる";
    const QString source = phrase + "internationalization";
    doc.setPlainText(source);
    const auto block = doc.begin();
    QTextBlockFormat format;
    format.setAlignment(Qt::AlignJustify);
    QTextCursor(block).setBlockFormat(format);
    for (const auto &pair : QStringList{"文ぶん", "章しょう"}) {
      auto range = doc.find(pair.first(1));
      Ruby::apply(range, {pair.sliced(1), {}});
    }
    Ruby::space(block);
    doc.setTextWidth(2000);
    doc.size();
    const auto before = block.layout()->lineAt(0);
    const auto end = separator == QString(QChar::LineSeparator) ? phrase.indexOf(separator) : phrase.size();
    const auto natural = before.cursorToX(end);
    const auto tab = separator == "\t" ? before.cursorToX(phrase.indexOf(separator) + 1) : 0;
    doc.setTextWidth(natural + 3 * QFontMetricsF(font).horizontalAdvance(u'あ'));
    doc.size();
    Justify::keepPunctuation(&doc, block);
    if (Justify::distribute(block))
      doc.markContentsDirty(0, doc.characterCount());
    doc.size();
    Justify::finish(block);
    const auto *layout = block.layout();
    const auto first = layout->lineAt(0);
    check(layout->lineCount() >= 2 && first.textLength() == end + (end < phrase.size()),
          "Japanese tracking moved a wrap");
    if (end < phrase.size()) {
      check(qAbs(first.cursorToX(end) - natural) < 0.1, "soft line break received tracking");
    } else {
      // Allow one pixel of glyph overhang and less than a 1/64 px
      // rounding unit for each cell kept in the same shaping run.
      check(qAbs(first.horizontalAdvance() - first.width()) < 1 + end / 64., "Japanese line end");
      if (tab)
        check(qAbs(first.cursorToX(phrase.indexOf(separator) + 1) - tab) < 0.1, "tab stop moved");
      else {
        int kana = 0;
        for (const auto &r : layout->formats()) {
          if (!r.format.boolProperty(Justify::Spacing))
            continue;
          check(r.format.fontLetterSpacing() < (first.width() - natural) / 8,
                "Japanese tracking concentrated at punctuation or a space");
          for (int j = r.start; j < r.start + r.length; ++j) {
            const auto script = source.at(j).script();
            check(script != QChar::Script_Han, "tracking overwrote ruby");
            kana += script == QChar::Script_Hiragana || script == QChar::Script_Katakana;
          }
        }
        check(kana >= 10, "kana did not share line spacing");
      }
    }
    QTextCursor all(&doc);
    all.select(QTextCursor::Document);
    check(block.text() == source && Ruby::ranges(all).size() == 2 &&
              doc.find("章").charFormat().stringProperty(Ruby::Reading) == "しょう",
          "Japanese reflow changed the text or readings");
  }
}

int run(int argc, char **argv) {
  if (argc > 1 && argv[1][0] != '-')
    qputenv("QT_SCALE_FACTOR", argv[1]);
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  applyInterfaceStyle("Fusion");
  applyCursorBlink(false);
  const auto families = QFontDatabase::families();
  auto han = QFontDatabase::families(QFontDatabase::SimplifiedChinese).value(0, app.font().family());
  for (const auto &family : QStringList{"Noto Sans CJK SC", "SimSun", "宋体"})
    if (families.contains(family))
      han = family;
  preferences().setValue("fontQueue", QStringList{han});
  preferences().setValue("englishFontOverride", families.contains("Times New Roman") ?
                         "Times New Roman" : "Liberation Serif");
  preferences().setValue("fontSize", 12);
  preferences().setValue("bodyZoomFactor", 1.324447626049199);
  preferences().setValue("blockCursor", true);
  preferences().setValue("paragraph/justify", true);
  japaneseRows(han);
  Editor ed;
  ed.setAttribute(Qt::WA_DontShowOnScreen);
  ed.resize(970, 530);
  ed.show();
  QApplication::setActiveWindow(&ed);
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  flush();
  auto *page = dynamic_cast<WritingPage *>(ed.findChild<QTextEdit *>());
  check(page, "writing page");
  auto *vp = page->viewport();
  page->setFocus();
  const QString dma = "以设备输入为例，驱动程序设置内存缓冲区首地址、传送字节数和方向，启动设备。"
                      "设备准备好后提出 DMA 请求，DMA 控制器得总线，将数据送入主存。每传送一个单位，"
                      "地址相应递增、计数相应递减。整块传送结束时通知 CPU，由中断处理程序检查状态并完成请求。";
  const QString tape = "多个进程先把作业写入磁盘队列，后台程序按作业串行使用磁带机，"
                       "避免不同进程的顺序数据交错。一个缓冲区传输时填充另一个，维持磁带连续运行。";
  // At 860 px the pair "行。" used to miss the second row by just
  // one pixel. Both edges aligned but the second row was visibly loose.
  const auto original = "（b）用假脱机、双缓冲和中断。" + tape +
                        "块传输可用 DMA，完成时中断通知。顺序访问的重复读取少，普通块缓存收益有限。";
  if (han == "宋体" || han == "SimSun" || han == "Noto Sans CJK SC") {
    QTextDocument doc;
    doc.setDocumentMargin(0);
    QFont font(han);
    font.setPixelSize(21);
    doc.setDefaultFont(font);
    doc.setPlainText(original);
    const auto block = doc.begin();
    QTextBlockFormat format;
    format.setAlignment(Qt::AlignJustify);
    QTextCursor(block).setBlockFormat(format);
    for (int w : {860, 855, 859, 860}) {
      Justify::clear(block);
      doc.setTextWidth(w);
      doc.size();
      Justify::keepPunctuation(&doc, block);
      if (Justify::distribute(block))
        doc.markContentsDirty(0, doc.characterCount());
      doc.size();
      Justify::finish(block);
      const auto *layout = block.layout();
      check(layout->lineCount() >= 3 && layout->lineAt(2).textStart() == original.indexOf("块传输"),
            "a full Han and stop should fit without clipping");
      auto pitch = [&](int row, const QString &phrase) {
        const auto line = layout->lineAt(row);
        check(qAbs(line.width() - line.horizontalAdvance()) <= 1. / 64, "loose line end");
        const int start = original.indexOf(phrase);
        return (line.cursorToX(start + phrase.size()) - line.cursorToX(start)) / phrase.size();
      };
      const auto first = pitch(0, "多个进程先把作业写入磁盘队列");
      const auto second = pitch(1, "一个缓冲区传输时填充另一个");
      if (qAbs(first - second) > 0.15)
        qFatal("width %d: adjacent CJK rows have different pitches %g and %g", w, first, second);
      check(doc.toPlainText() == original, "line-end adjustment changed source");
    }
  }
  QSet<qreal> widths;
  auto verify = [&](bool uniform) {
    flush();
    const auto block = page->document()->begin();
    const auto text = block.text();
    auto *layout = block.layout();
    check(layout->lineCount() >= 3, "fixture must wrap");
    check(!layout->textOption().alignment().testFlag(Qt::AlignJustify), "Qt fallback spacing");
    for (int i = 0; i + 1 < layout->lineCount(); ++i) {
      const auto line = layout->lineAt(i);
      const int start = line.textStart();
      int end = start + line.textLength();
      while (end > start && text.at(end - 1).isSpace())
        --end;
      widths.insert(line.width());
      const auto slack = line.x() + line.width() - line.cursorToX(end);
      if (qAbs(slack) > 1.1 || qAbs(line.width() - line.horizontalAdvance()) > 1.1)
        qFatal("width %d row %d slack %g advance %g target %g: %s", ed.width(), i, slack,
               line.horizontalAdvance(), line.width(), qPrintable(text.mid(start, end - start)));
      if (!uniform)
        continue;
      // All the characters here, including the comma and stop, occupy one full cell.
      const auto pitch = (line.cursorToX(end - 1) - line.cursorToX(start)) / (end - start - 1);
      for (int j = start + 1; j < end; ++j) {
        const auto delta = line.cursorToX(j) - line.cursorToX(j - 1);
        if (qAbs(delta - pitch) > 1. / 64 + 0.001)
          qFatal("width %d row %d uneven spacing at %d (%s): %g vs %g", ed.width(), i, j,
                 qPrintable(text.mid(j - 1, 2)), delta, pitch);
      }
    }
    const int finalStart = layout->lineAt(layout->lineCount() - 1).textStart();
    for (const auto &r : layout->formats())
      check(!r.format.boolProperty(Justify::Spacing) || r.start + r.length <= finalStart,
            "last line should retain natural spacing");
  };
  for (const auto &sample : {tape.repeated(3), dma}) {
    ed.load(sample, {});
    page->setSideLayout(0, 36);
    for (int w = 860; w <= 1040; ++w) {
      ed.resize(w, 530);
      verify(sample != dma);
    }
    check(page->document()->toPlainText() == sample, "reflow mutated text");
  }
  check(widths.size() >= 150, "width sweep was clamped");
  ed.resize(970, 530);
  auto caret = page->document()->find("求。");
  caret.setPosition(caret.selectionStart());
  page->setTextCursor(caret);
  QTest::keyClick(page, Qt::Key_A);
  verify(false);
  QTest::keyClick(page, Qt::Key_Backspace);
  verify(false);
  QInputMethodEvent ime("pin", {});
  QApplication::sendEvent(page, &ime);
  flush();
  check(!page->document()->begin().layout()->preeditAreaText().isEmpty(), "preedit active");
  verify(false);
  QInputMethodEvent cancel;
  QApplication::sendEvent(page, &cancel);
  verify(false);

  // QWidget::grab repaints and masks stale pixels. Read the actual backing
  // store before requesting a complete redraw of the same state.
  auto frame = [&] {
    flush();
    auto *store = ed.backingStore();
    auto *dev = store ? store->paintDevice() : nullptr;
    check(dev && dev->devType() == QInternal::Image, "raster backing store");
    const auto dpr = ed.devicePixelRatioF();
    const auto origin = vp->mapTo(&ed, QPoint());
    const auto rect = QRectF(QPointF(origin) * dpr, QSizeF(vp->size()) * dpr).toAlignedRect();
    return static_cast<QImage *>(dev)->copy(rect);
  };
  auto compare = [&](const char *action) {
    const auto incremental = frame();
    vp->update();
    check(!incremental.isNull() && incremental == frame(), action);
  };
  auto point = [&](int offset) {
    QTextCursor cursor(page->document());
    cursor.setPosition(offset);
    return page->cursorRect(cursor).center();
  };
  for (bool block : {true, false}) {
    preferences().setValue("blockCursor", block);
    ed.load(dma, {});
    flush();
    const auto before = frame();
    QTest::mousePress(vp, Qt::LeftButton, {}, point(3));
    QTest::mouseMove(vp, point(53));
    check(page->textCursor().hasSelection() && before != frame(), "drag should paint selection");
    compare("extend selection");
    QTest::mouseMove(vp, point(8));
    compare("shrink selection");
    QTest::mouseRelease(vp, Qt::LeftButton, {}, point(8));
    for (int i = 0; i < 48; ++i) {
      QTest::keyClick(page, Qt::Key_Right);
      compare("move caret");
    }
    check(page->document()->toPlainText() == dma, "caret changed content");
  }
  // A leading Tab is an indent, not a reason to leave every line ragged.
  // Kerning applies both before and after a space in Times New Roman.
  ed.setPureMarkdownMode(true);
  ed.resize(1600, 760);
  page->setSideLayout(1040, 23);
  for (const auto &prefix : QStringList{"", "\t", "\t\t", "12\tABC\t"}) {
    for (const auto &body : {QString("汉字换行后保持两端对齐").repeated(32),
                            QString("1234 ABC test. ").repeated(60).trimmed()}) {
      ed.loadFile(prefix + body, {});
      for (auto w : {1610, 940, 1580}) {
        ed.resize(w, 760);
        verify(false);
        const auto b = page->document()->begin();
        const auto row = b.layout()->lineAt(0);
        const auto grid = b.blockFormat().doubleProperty(LayoutMeta::TabGrid);
        for (int j = 0; j < prefix.size(); ++j) {
          if (prefix[j] != '\t')
            continue;
          const auto offset = row.cursorToX(j + 1) - row.x();
          check(grid > 0 && qAbs(offset - qRound(offset / grid) * grid) < 0.1,
                "justification shifted a tab stop");
        }
        check(b.text() == prefix + body, "justification modified the Markdown text");
      }
    }
  }
  // Chinese code cells and their spaces already have explicit advances.
  // Justify the surrounding prose, including in lists and after tab stops.
  for (const auto &prefix : QStringList{"", "\t", "- ", "> "}) {
    ed.loadFile(prefix + "操作：`Ctrl+滚轮 A B` " + dma.repeated(3), {});
    for (int w : {1560, 900, 1130}) {
      ed.resize(w, 720);
      flush();
      const auto code = page->document()->find("Ctrl+滚轮 A B");
      check(!code.isNull() && code.charFormat().fontFixedPitch(), "inline shortcut lost code format");
      const auto *layout = code.block().layout();
      const int start = code.selectionStart() - code.block().position();
      const int end = code.selectionEnd() - code.block().position();
      const auto first = layout->lineForTextPosition(start);
      const auto cell = first.cursorToX(start + 1) - first.cursorToX(start);
      const auto wheels = first.cursorToX(start + 7) - first.cursorToX(start + 5);
      check(qAbs(wheels - 4 * cell) < 0.15, "inline Han cells changed width");
      bool spaced = false;
      for (const auto &r : layout->formats()) {
        if (!r.format.boolProperty(Justify::Spacing) && !r.format.boolProperty(Justify::BreakSpacing))
          continue;
        check(r.start + r.length <= start || r.start >= end, "justification touched inline code");
        spaced = true;
      }
      check(spaced, "inline code disabled spacing for the whole paragraph");
    }
  }
  return 0;
}
} // namespace mixed_prose_probe
