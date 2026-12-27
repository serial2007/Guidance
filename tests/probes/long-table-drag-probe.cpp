#include "tests/probe.h"
#include <QtTest/QTest>

namespace long_table_drag_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("Long table drag: %s", message);
}

// Measure the painted rules independently. An automatic column has no
// authored width until the first drag, and a caret is shorter than the band.
static QList<int> borders(QWidget *view, int y) {
  const auto image = view->grab().toImage();
  const auto dpr = image.devicePixelRatio();
  const int top = qRound((y-32)*dpr), end = qRound((y+32)*dpr);
  check(top >= 0 && end <= image.height(), "target row left the viewport");
  QList<int> result;
  for (int x = 0; x < image.width(); ++x) {
    int ink = 0;
    for (int row = top; row < end; ++row)
      ink += qGray(image.pixel(x, row)) < 95;
    if (ink >= end-top-2 && (result.isEmpty() || x/dpr > result.last()+2))
      result.append(qRound(x/dpr));
  }
  check(result.size() == 5, "expected five painted rules for four columns");
  return result;
}

static int rowBottom(QWidget *view, const QList<int> &edges, int y) {
  const auto image = view->grab().toImage();
  const auto dpr = image.devicePixelRatio();
  const int left = qRound((edges.first()+4)*dpr), right = qRound((edges.last()-4)*dpr);
  for (int row = qRound((y+4)*dpr); row < image.height(); ++row) {
    int ink = 0;
    for (int x = left; x < right; ++x)
      ink += qGray(image.pixel(x, row)) < 100;
    if (ink >= right-left-8*dpr) return qRound(row/dpr);
  }
  qFatal("No horizontal rule below the target cell");
  return -1;
}

static void exercise(QApplication &app, double zoom) {
  QTemporaryDir root;
  dataDirectory() = root.path();
  preferences().setValue("bodyZoomFactor", zoom);
  const auto prose = QStringLiteral("保留中英文之间的空格和标点，滚动后继续调整中间表格的列宽。").repeated(5) + "\n\n";
  const auto heading = QStringLiteral("### <span data-guidance-block style=\"text-align:justify\"></span>缓存替换\n\n");
  const auto neighbour = QStringLiteral("| 编号 | 数据 |\n|---|---|\n| 001 | 保留 &amp; **原样** |\n\n");
  const auto before = (prose.repeated(24) + neighbour).repeated(12) + heading;
  const auto after = "\n\n" + (prose.repeated(24) + neighbour).repeated(12);
  const auto source = before + QStringLiteral(
      "| 编号 | 信号 | 结果 | 备注 |\n|---|:---:|---:|---|\n"
      "| 0464-A | $V_{OH}$ | 3.30 V | [图像](media/signal.png) |\n"
      "| 0464-B | $V_{IL}$ | 0.80 V | 低电平 \\| 输入 |\n"
      "| 0464-C | **完成** | 1~2，3~4 | &#32;保留两端空格&#32; |") + after;
  const auto path = root.filePath("columns.md");
  check(root.isValid() && MdStore::writeBytes(path, source.toUtf8()), "write isolated file");
  QList<int> expected;
  QString originalBody;
  for (int pass = 0; pass < 2; ++pass) {
    NotebookWindow window(root.path(), path);
    check(window.start({}), "open test file");
    window.resize(1320, 860);
    window.show();
    auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
    flush();
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    check(page && editor && !page->pureMarkdown && !page->isReadOnly(), "editable rich body");
    auto *view = page->viewport();
    const double requestedDpr = qEnvironmentVariable("GUIDANCE_TEST_DPR").toDouble();
    check(!requestedDpr || qFuzzyCompare(requestedDpr, view->devicePixelRatioF()), "unexpected screen scale");
    auto hover = [&](QPoint at) {
      // Offscreen cursor warps can include the window decoration offset
      // at fractional DPI. Send exactly the painted viewport coordinate.
      QMouseEvent move(QEvent::MouseMove, QPointF(at), QPointF(view->mapToGlobal(at)),
                       Qt::NoButton, Qt::NoButton, Qt::NoModifier);
      QApplication::sendEvent(view, &move);
      flush();
    };
    auto &projection = page->viewpoint();
    auto target = page->document()->find("0464-A");
    check(!target.isNull() && target.currentTable(), "target cell");
    target.clearSelection();
    editor->setEditingCursor(target);
    page->setFocus();
    page->alignToViewportTop(target, view->height()/3);
    flush();
    check(projection.windowed() && qAbs(projection.displayZoom()-zoom) < .001, "zoomed long document");
    auto rowY = [&] { return page->cursorRect(target).center().y(); };
    const auto initial = borders(view, rowY());
    qInfo() << "column drag" << zoom << pass << initial << "row" << rowY();
    if (pass) {
      check(initial == expected, "saved column widths did not survive reopening");
      check(Markdown::rowExtra(target.currentTable(), 1) == 17, "saved row height did not survive reopening");
      check(page->document()->toRawText() == originalBody, "resizing changed the document body");
    } else {
      originalBody = page->document()->toRawText();
      const QPoint start(initial[1], rowY());
      hover(start);
      check(view->cursor().shape() == Qt::SplitHCursor, "painted divider has no resize cursor");
      QTest::keyClick(page, Qt::Key_Left);
      check(view->cursor().shape() == Qt::IBeamCursor, "keyboard editing kept the divider cursor");
      editor->setEditingCursor(target);
      hover(start);
      QInputMethodEvent compose("zhong", {});
      QApplication::sendEvent(page, &compose);
      check(view->cursor().shape() == Qt::IBeamCursor, "IME kept the divider cursor");
      QInputMethodEvent cancel;
      QApplication::sendEvent(page, &cancel);
      flush();
      hover(start);
      expected = initial;
      auto step = [&](const char *label, int dx, auto operation) {
        LayoutTrace::Sample work;
        {
          QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
          operation();
          flush();
        }
        expected[1] = initial[1]+dx;
        const auto actual = borders(view, rowY());
        qInfo() << label << actual << "row" << rowY() << "clones" << work.clones << "partitions" << work.partitions;
        check(actual == expected, label);
        check(rowY() == start.y(), "the table moved vertically during a horizontal drag");
        check(!work.clones && !work.partitions && !work.fullFragments, "drag rebuilt the document");
      };
      step("press", 0, [&] { QTest::mousePress(view, Qt::LeftButton, Qt::NoModifier, start); });
      for (const int dx : {12, 24, 12, 24})
        step("move", dx, [&] { QTest::mouseMove(view, start+QPoint(dx, 0)); });
      step("release", 24, [&] { QTest::mouseRelease(view, Qt::LeftButton, Qt::NoModifier, start+QPoint(24, 0)); });
      projection.scrollTo(projection.offset().y()+75);
      flush();
      check(qAbs(rowY()-start.y()+75) <= 1 && borders(view, rowY()) == expected, "scroll lost the new width");
      const auto prefix = before.toUtf8(), suffix = source.mid(before.size()).toUtf8();
      auto save = [&] {
        LayoutTrace::Sample work;
        {
          QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
          editor->fileActions().save->trigger();
        }
        check(!work.clones && !work.fullTexts && !work.parse, "saving geometry rebuilt the document");
        QByteArray bytes;
        check(!editor->hasPendingEdits() && MdStore::readBytes(path, bytes), "read saved file");
        check(bytes.startsWith(prefix) && bytes.endsWith(suffix), "resizing rewrote table text or unrelated rows");
        if (bytes == source.toUtf8()) return bytes;
        const auto css = bytes.mid(prefix.size(), bytes.size()-prefix.size()-suffix.size());
        check(css.startsWith("<style id=\"table-13\">") && css.endsWith("</style>\n\n") &&
              css.count("<style") == 1, "missing, duplicated or misplaced table style");
        return bytes;
      };
      auto drag = [&](QPoint from, QPoint by, Qt::CursorShape shape) {
        hover(from);
        check(view->cursor().shape() == shape, "no resize cursor on the new divider");
        QTest::mousePress(view, Qt::LeftButton, Qt::NoModifier, from);
        QTest::mouseMove(view, from+by/2);
        QTest::mouseMove(view, from+by);
        QTest::mouseRelease(view, Qt::LeftButton, Qt::NoModifier, from+by);
        flush();
      };
      auto replay = [&](bool redo, const QTextCursor &wanted, const QByteArray &bytes) {
        LayoutTrace::Sample work;
        {
          QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
          QTest::keyClick(page, redo ? Qt::Key_Y : Qt::Key_Z, Qt::ControlModifier);
          flush();
        }
        const auto cursor = page->textCursor();
        check(cursor.anchor() == wanted.anchor() && cursor.position() == wanted.position(),
              "undo/redo moved the caret or changed the selection");
        check(!work.clones && !work.fullTexts && !work.fullFragments && !work.partitions,
              "undo/redo rebuilt the document");
        check(save() == bytes, "undo/redo crossed a saved version boundary");
      };
      const auto first = save();
      check(first != source.toUtf8(), "first drag missing from file");
      replay(false, target, source.toUtf8());
      check(borders(view, rowY()) == initial, "first undo did not recover automatic widths");
      replay(true, target, first);
      check(borders(view, rowY()) == expected, "first redo did not recover manual widths");
      auto selection = target;
      selection.setPosition(target.position()-3, QTextCursor::KeepAnchor);
      editor->setEditingCursor(selection);
      flush();
      drag({expected[1],rowY()}, {-8,0}, Qt::SplitHCursor);
      expected[1] -= 8;
      check(borders(view, rowY()) == expected, "second width change");
      const auto second = save();
      check(first != second, "second drag was not saved");
      replay(false, selection, first);
      replay(true, selection, second);
      editor->setEditingCursor(target);
      flush();
      const int row = rowBottom(view, expected, rowY());
      drag({(expected[0]+expected[1])/2,row}, {0,17}, Qt::SplitVCursor);
      check(Markdown::rowExtra(target.currentTable(), 1) == 17, "row height change");
      const auto third = save();
      check(third != second, "row height was not saved");
      replay(false, target, second);
      replay(true, target, third);
    }
    check(window.close(), "close test file");
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  initializePreferences(preferences());
  preferences().setValue("autoSave", false);
  preferences().setValue("pureMarkdown", false);
  preferences().setValue("fitLargeTables", true);
  for (const double zoom : {1., 1.61}) exercise(app, zoom);
  return 0;
}
} // namespace long_table_drag_probe
