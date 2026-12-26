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
        source->viewpoint().scrollAcross(550);
    } else {
      view->viewpoint().scrollTo(start);
    }
    flush();
    auto *viewport = view->viewport();
    if (raw && source->lineWrapMode() == QPlainTextEdit::NoWrap && source->horizontalScrollBar()->value() < 100)
      qFatal("source zoom needs a manually panned line");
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

  // A wrapped line changes which character is first when text reflows. A
  // wide object below it may allow panning, but must not pan the whole page.
  editor->showSource(false);
  flush();
  auto *viewport = page->viewport();
  auto *bar = page->horizontalScrollBar();
  window.resize(window.width() + 729 - viewport->width(), window.height() + 600 - viewport->height());
  flush();
  page->setSideLayout(680, 40);
  preferences().setValue("fitLargeImages", false);
  const auto side = QStringLiteral("Alpha 中文 123 → 保留原文。\n\n").repeated(50);
  const auto topic = QStringLiteral("甲乙丙丁戊己庚辛壬癸快慢速度操作系统。").repeated(8);
  const auto equation = QStringLiteral("$V_{OVP} \\le V_{OVP,\\max}=\\frac{V_{DD}-V_b+V_{THN}}{2}"
                                       "-|V_{THP}| = 0.35\\,\\mathrm{V}$\n\n");
  QImage wide(2450, 120, QImage::Format_RGB32);
  wide.fill(Qt::red);
  {
    QPainter bands(&wide);
    bands.fillRect(0, 0, 20, wide.height(), Qt::green);
    bands.fillRect(wide.width()-20, 0, 20, wide.height(), Qt::blue);
  }
  if (!wide.save(root.filePath("wide.png")))
    qFatal("wide image fixture");
  struct PaintWatch final : QObject {
    WritingPage *page = nullptr;
    int left = 0, worst = 0, frames = 0;
    bool eventFilter(QObject *, QEvent *event) override {
      if (event->type() == QEvent::Paint) {
        ++frames;
        worst = qMax(worst, qAbs(page->textColumn().left() - left));
      }
      return false;
    }
  };
  auto sweep = [&](int steps, int expected, bool overflowAtRest) {
    const auto cursor = page->textCursor();
    PaintWatch watch;
    watch.page = page;
    watch.left = expected;
    viewport->installEventFilter(&watch);
    bool overflow = false;
    int immediate = 0, settled = 0;
    gesture(viewport, Qt::BeginNativeGesture);
    for (int i = 0; i < 2 * steps; ++i) {
      gesture(viewport, Qt::ZoomNativeGesture, i < steps ? .081 : -.081);
      immediate = qMax(immediate, qAbs(page->textColumn().left() - expected));
      flush();
      settled = qMax(settled, qAbs(page->textColumn().left() - expected));
      overflow |= bar->isVisible() && bar->maximum() > 0;
    }
    gesture(viewport, Qt::EndNativeGesture);
    flush();
    viewport->removeEventFilter(&watch);
    if (!overflow || bar->isVisible() != overflowAtRest || !watch.frames || page->textCursor() != cursor ||
        immediate > 2 || settled > 2 || watch.worst > 2 || qAbs(page->textColumn().left() - expected) > 2) {
      ++bad;
      qWarning() << "horizontal drift" << overflowAtRest << expected << immediate << settled << watch.worst
                 << watch.frames << overflow << bar->isVisible();
    }
  };
  for (const bool image : {false, true}) {
    const auto fixture = side + "TOKEN " + topic + "\n\n" +
                         (image ? QStringLiteral("![wide](wide.png)\n\n") : equation.repeated(5)) + side;
    editor->loadFile(fixture, {});
    flush();
    auto target = page->document()->find("TOKEN");
    target.setPosition(target.selectionStart() + 77);
    editor->setEditingCursor(target);
    flush();
    page->alignToViewportTop(target, 0);
    flush();
    auto object = target.block().next();
    while (object.isValid() && object.length() < 2)
      object = object.next();
    if (!object.isValid() || object.begin().atEnd() ||
        (image ? !object.begin().fragment().charFormat().isImageFormat()
               : !FormulaMeta::isFormula(object.begin().fragment().charFormat())))
      qFatal("missing overflow object");
    const int left = page->textColumn().left();
    if (page->cursorForPosition(page->contentOrigin()).positionInBlock() == 0 ||
        bar->isVisible() != image || (image && bar->maximum() < 150))
      qFatal("need a wrapped paragraph above an object with a known initial width");
    sweep(image ? 4 : 24, left, image);
    if (image) {
      // The delayed correction for a finished zoom step must yield to a pan
      // before the event loop runs, even in the same pinch gesture.
      gesture(viewport, Qt::BeginNativeGesture);
      gesture(viewport, Qt::ZoomNativeGesture, .081);
      // For a centered, oversized image, native layout adds a left inset.
      const int panned = bar->value() + 120;
      page->viewpoint().scrollAcross(panned);
      flush();
      if (bar->value() != panned || qAbs(page->textColumn().left() - left + 120) > 2)
        qFatal("manual pan did not take effect");
      gesture(viewport, Qt::ZoomNativeGesture, -.081);
      gesture(viewport, Qt::EndNativeGesture);
      flush();
      sweep(4, left - 120, true);
      QTextCursor picture(object);
      auto reachImage = [&] {
        page->alignToViewportTop(picture, 120);
        flush();
        for (bool end : {false, true}) {
          page->viewpoint().scrollAcross(end ? bar->maximum() : 0);
          flush();
          auto edge = picture;
          if (end) edge.movePosition(QTextCursor::EndOfBlock);
          const auto rect = page->cursorRect(edge);
          const QPoint point = rect.center() + QPoint(end ? -9 : 9, 0);
          const auto pixels = viewport->grab().toImage();
          if (!viewport->rect().contains(point) ||
              pixels.pixelColor(point * pixels.devicePixelRatio()) != QColor(end ? Qt::blue : Qt::green))
            qFatal("wide image edge %d not painted at %d,%d", end, point.x(), point.y());
        }
        page->viewpoint().scrollAcross(bar->value() + page->textColumn().left() - left);
        flush();
      };
      reachImage();
      page->viewpoint().scrollTo(page->verticalScrollBar()->value() + 2 * viewport->height());
      flush();
      if (qAbs(page->textColumn().left() - left) > 2)
        qFatal("leaving a wide image moved the surrounding prose");
      reachImage();
    }
    if (editor->currentMarkdown() != fixture)
      qFatal("overflow zoom changed the document");
    if (image) {
      // Qt resets the bar on document replacement, even if the previous
      // canvas needed exactly the same left inset as the new one.
      editor->loadFile(fixture + "next document", {});
      flush();
      if (qAbs(page->textColumn().left() - left) > 2 || !viewport->rect().intersects(page->cursorRect()))
        qFatal("same-width overflow hid the start of the next document");
    }
  }

  // A tall grid is projected in row ranges. Both ends of each visible
  // row must still be reachable, including after the grid leaves the view.
  page->setFitLargeTables(false);
  const QString wideRow = "|" + QString("长列").repeated(25) + "|" + QString("text ").repeated(18) +
                          "|" + QString("测试").repeated(21) + "|\n";
  for (int count : {1, 120}) {
    const auto fixture = side + "TOKEN " + topic + "\n\n| 甲 | 乙 | 丙 |\n|---|---|---|\n" +
                         wideRow.repeated(count) + "\nAFTER\n\n" + side;
    editor->loadFile(fixture, {});
    flush();
    const auto tables = Markdown::tables(page->document());
    if (tables.size() != 1 || tables.first()->rows() != count + 1)
      qFatal("wrong wide grid fixture");
    auto *table = tables.first();
    auto target = page->document()->find("TOKEN");
    target.setPosition(target.selectionStart() + 77);
    editor->setEditingCursor(target);
    flush();
    page->alignToViewportTop(target, 0);
    flush();
    const int left = page->textColumn().left();
    if (!bar->isVisible() || bar->maximum() < 150)
      qFatal("natural columns of a %d-row grid were squeezed into the viewport", count);
    sweep(4, left, true);
    auto rowEdges = [&](int row) {
      const auto first = table->cellAt(row, 0).firstCursorPosition();
      const auto last = table->cellAt(row, table->columns()-1).lastCursorPosition();
      page->alignToViewportTop(first, 120);
      flush();
      const int neutral = bar->value();
      if (bar->maximum() < neutral + 120 || first.block().layout()->lineCount() != 1)
        qFatal("wide grid lost the natural width of row %d", row);
      for (bool end : {false, true}) {
        page->viewpoint().scrollAcross(end ? bar->maximum() : 0);
        flush();
        const auto cursor = end ? last : first;
        const auto rect = page->cursorRect(cursor);
        if (rect.isEmpty() || !viewport->rect().contains(rect.center()) ||
            page->cursorForPosition(rect.center()).position() != cursor.position())
          qFatal("unreachable wide grid edge, row %d end %d at %d,%d", row, end, rect.x(), rect.y());
      }
      page->viewpoint().scrollAcross(neutral + 120);
      flush();
      sweep(1, left - 120, true);
      page->viewpoint().scrollAcross(neutral);
      flush();
    };
    rowEdges(1);
    if (count > 1) {
      rowEdges(count / 2 + 1);
      rowEdges(count);
    }
    page->alignToViewportTop(page->document()->find("AFTER"), 0);
    page->viewpoint().scrollTo(page->verticalScrollBar()->value() + viewport->height() + 150);
    flush();
    if (qAbs(page->textColumn().left() - left) > 2)
      qFatal("leaving a wide table shifted the surrounding prose");
    rowEdges(1);
    if (editor->currentMarkdown() != fixture)
      qFatal("table zoom changed the source");
    editor->loadFile(fixture + "next document", {});
    flush();
    if (qAbs(page->textColumn().left() - left) > 2 || !viewport->rect().intersects(page->cursorRect()))
      qFatal("same-width table hid the start of the next document");
  }

  if (!qEnvironmentVariableIsSet("GUIDANCE_WINDOWED_EDIT") || qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT")) {
    // Each of three newly visible rows widens a different column. The first
    // screen of the table is narrow and must not measure the distant rows.
    const QString compactRow = "|a|b|c|\n";
    const auto mixed = QStringLiteral("| A | B | C |\n|---|---|---|\n") + compactRow.repeated(240) +
                       "|" + QString("长列").repeated(25) + "|b|c|\n" + compactRow.repeated(10) +
                       "|a|" + QString("text ").repeated(22) + "|c|\n" + compactRow.repeated(4) +
                       "|a|b|" + QString("测试").repeated(21) + "|\n" + compactRow.repeated(225);
    editor->loadFile(side + mixed + "\n" + side, {});
    flush();
    const auto tables = Markdown::tables(page->document());
    if (!page->viewpoint().windowed() || tables.size() != 1 || tables.first()->rows() != 483)
      qFatal("missing sliced table");
    auto *table = tables.first();
    int measured = 0;
    auto jump = [&](int row) {
      LayoutTrace::Sample sample;
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &sample);
      auto cell = [&](int r, int column) { return table->cellAt(r, column).firstCursorPosition(); };
      page->alignToViewportTop(cell(row, 0), 100);
      for (int pass : {0, 1}) {
        if (pass) flush();
        int visible = 0;
        for (int r = qMax(1, row - 6); r < qMin(table->rows(), row + 24); ++r) {
          const auto rect = page->cursorRect(cell(r, 0));
          if (rect.isEmpty() || !viewport->rect().intersects(rect)) continue;
          ++visible;
          for (int c : {0, 1, 2})
            if (qAbs(page->cursorRect(cell(r,c)).x() - page->cursorRect(cell(row,c)).x()) > 2)
              qFatal("grid lines diverged at row %d column %d pass %d", r, c, pass);
        }
        if (visible < 3 || qAbs(page->cursorRect(cell(row, 0)).top() - 100) > 3)
          qFatal("lost table anchor on row %d", row);
      }
      measured += sample.measuredTableRows;
      if (sample.measuredTableRows > 96)
        qFatal("recomputed %d natural table widths on one jump", sample.measuredTableRows);
      return bar->maximum();
    };
    if (jump(1) || jump(128))
      qFatal("first narrow rows already laid out the distant columns");
    jump(227);
    jump(241);
    const int maximum = jump(257);
    if (!measured || maximum < 150 || jump(318) != maximum || jump(1) != maximum)
      qFatal("lost discovered widths on a later slice");
    page->viewpoint().scrollAcross(maximum);
    flush();
    if (!viewport->rect().contains(page->cursorRect(table->cellAt(1,2).lastCursorPosition()).center()))
      qFatal("returning to the first slice hid the last column");
    page->viewpoint().scrollAcross(0);
    const auto firstBlock = page->document()->begin();
    const auto original = firstBlock.text();
    editor->setEditingCursor(QTextCursor(firstBlock));
    page->setFocus();
    QTest::keyClick(page, Qt::Key_X);
    flush();
    if (firstBlock.text() != "x" + original)
      qFatal("outside-table typing did not insert the requested letter");
    QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
    flush();
    if (!firstBlock.isValid() || firstBlock.text() != original || jump(1) != maximum)
      qFatal("unrelated prose edit or undo discarded measured column widths");
    page->setFitLargeTables(true);
    flush();
    if (jump(241) || jump(257))
      qFatal("fit-to-view kept the old overflow");
  }
  return bad ? 4 : 0;
}
} // namespace pinch_anchor_probe
