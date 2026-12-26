#include "tests/probe.h"
#include <QtTest/QTest>

namespace long_document_probe {
static QString sample(int size) {
  QString source;
  for (int i = 1; source.size() < size; ++i) {
    source += QStringLiteral("## %1.3 记录\n\n- [ ] 复核事件\n  - [ ] 保留原始时间顺序\n  - [x] 校验记录\n\n")
                  .arg(i, 3, 10, QLatin1Char('0'));
    for (int j = 0; j < 5; ++j)
      source += QStringLiteral("在 Windows 与 Linux 之间共享 Markdown 文档，保留 **完整格式**、标点与原始空格。").repeated(3) + "\n\n";
  }
  return source;
}

static bool compareWindow(WritingPage *page) {
  const auto &view = page->viewpoint();
  auto *doc = page->document();
  auto *layout = doc->documentLayout();
  const auto area = page->viewport()->rect();
  const auto offset = view.offset();
  auto anchor = view.hit({area.width()/2, 0});
  const auto first = anchor.block();
  const auto line = first.layout()->lineForTextPosition(anchor.positionInBlock());
  const auto y = layout->blockBoundingRect(first).top() + line.y() - offset.y();
  const auto *flow = view.project(anchor.position(), y, doc->textWidth(), {0., double(area.height())});
  if (!flow || flow->residentCount() >= doc->blockCount()) {
    qWarning() << "no isolated viewport" << first.blockNumber() << first.blockFormat().properties();
    return false;
  }
  const auto visible = view.visibleBlocks();
  for (auto b = doc->findBlockByNumber(visible.first);
       b.isValid() && b.blockNumber() < visible.end; b = b.next()) {
    auto box = layout->blockBoundingRect(b).translated(0, -offset.y());
    if (box.bottom() <= 0 || box.top() >= area.height())
      continue;
    const auto projected = flow->row(b.blockNumber());
    const auto *lines = b.layout();
    if (!projected.lines || projected.box != box || projected.lines->lineCount() != lines->lineCount()) {
      qWarning() << "isolated block" << b.blockNumber() << projected.box << box
                 << (projected.lines ? projected.lines->lineCount() : -1) << lines->lineCount();
      return false;
    }
    for (int i = 0; i < lines->lineCount(); ++i) {
      const auto a = lines->lineAt(i), c = projected.lines->lineAt(i);
      if (a.textStart() != c.textStart() || a.textLength() != c.textLength() ||
          a.position() != c.position() || a.ascent() != c.ascent() || a.width() != c.width()) {
        qWarning() << "isolated line" << b.blockNumber() << i << a.position() << c.position()
                   << a.width() << c.width() << a.textLength() << c.textLength();
        return false;
      }
      for (int k = a.textStart(); k < a.textStart()+a.textLength(); ++k)
        if (a.cursorToX(k) != c.cursorToX(k)) {
          qWarning() << "isolated caret" << b.blockNumber() << k << a.cursorToX(k) << c.cursorToX(k);
          return false;
        }
      const auto point = box.topLeft() + QPointF(a.cursorToX(a.textStart()+a.textLength()/2), a.y()+a.ascent()/2);
      if (area.contains(point.toPoint()) &&
          flow->hit(point) != layout->hitTest(point + QPointF(0,offset.y()), Qt::FuzzyHit)) {
        qWarning() << "isolated hit" << b.blockNumber() << i << point << flow->hit(point)
                   << layout->hitTest(point + QPointF(0,offset.y()), Qt::FuzzyHit);
        return false;
      }
    }
  }
  const int builds = flow->measuredCount();
  const int offscreen = visible.first ? 0 : doc->blockCount()-1;
  if (flow->row(offscreen).lines || flow->measuredCount() != builds) {
    qWarning() << "passive offscreen lookup materialized text";
    return false;
  }
  // Compare physical pixels as well as logical Qt positions. Rendering
  // both reference images at 1x hides fractional-DPR rounding mistakes.
  const auto dpr = page->viewport()->devicePixelRatioF();
  const auto expected = qEnvironmentVariable("GUIDANCE_TEST_DPR").toDouble();
  if (expected > 0 && !qFuzzyCompare(dpr, expected))
    qFatal("unexpected test DPR %.4f vs %.4f", double(dpr), expected);
  QImage native(QSize(qCeil(area.width()*dpr), qCeil(area.height()*dpr)),
                QImage::Format_ARGB32_Premultiplied);
  native.setDevicePixelRatio(dpr);
  native.fill(Qt::white);
  QImage isolated = native;
  {
    QPainter p(&native);
    p.translate(0, -offset.y());
    QAbstractTextDocumentLayout::PaintContext context;
    context.palette = page->palette();
    context.clip = area.translated(0, offset.y());
    layout->draw(&p, context);
  }
  {
    QPainter p(&isolated);
    flow->draw(&p, page->palette(), area);
  }
  if (native != isolated) {
    for (int y = 0; y < native.height(); ++y)
      for (int x = 0; x < native.width(); ++x)
        if (native.pixel(x,y) != isolated.pixel(x,y)) {
          qWarning() << "isolated paint mismatch" << x << y << visible.first << visible.end;
          return false;
        }
  }
  return true;
}

static bool compareIndex(WritingPage *page) {
  auto *doc = page->document();
  auto *layout = doc->documentLayout();
  const double zoom = ZoomMeta::factor(doc);
  Rendering::ViewportIndex index;
  index.reset(Rendering::partition(doc, zoom), page->viewport()->width(), zoom);
  if (index.size() < 3 || index.blocks(index.size()-1).end != doc->blockCount())
    return false;
  QVector<double> tops;
  for (int i = 0; i < index.size(); ++i) {
    const auto range = index.blocks(i);
    for (int n = range.first; n < range.end; ++n)
      if (index.forBlock(n) != i)
        return false;
    tops.append(layout->blockBoundingRect(doc->findBlockByNumber(range.first)).top());
  }
  tops.append(layout->documentSize().height());
  const auto previous = index.generation();
  index.invalidate(page->viewport()->width(), zoom);
  if (index.correct(0, 20, previous) || index.locate(index.total()) != -1)
    return false;
  int measured = 0;
  auto measure = [&](int i, Rendering::BlockRange) {
    ++measured;
    return tops[i+1] - tops[i];
  };
  const int middle = index.size()/2;
  const auto span = index.cover(middle, 0, {0, tops[middle+2]-tops[middle]}, measure);
  if (span.first != middle || span.end != middle+2 || measured != 2 ||
      index.measured(index.forBlock(0)))
    return false;
  const double y = 7, inLine = 13;
  const auto anchor = [&] { return Rendering::anchored(index.prefix(middle), inLine, y); };
  const auto before = anchor();
  if (!index.correct(0, index.prefix(1)+90, index.generation()) ||
      qAbs(anchor()-before-90) > 0.001 || qAbs(index.prefix(middle)+inLine-anchor()-y) > 0.001)
    return false;
  for (int i = index.size()-1; i >= 0; --i)
    if (!index.correct(i, measure(i, index.blocks(i)), index.generation()))
      return false;
  for (int i = 0; i < index.size(); ++i)
    if (index.locate(index.prefix(i)) != i || index.locate(index.prefix(i+1)-0.01) != i ||
        qAbs(index.prefix(i) - tops[i] + tops.first()) > 0.001)
      return false;
  return index.locate(index.total()) == -1;
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  NotebookWindow window(root.path());
  if (!window.start())
    return 1;
  window.resize(1200, 800);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  if (!page || !editor || !source)
    return 2;
  auto frame = [&](const char *name, auto action) {
    LayoutTrace::Sample data;
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &data);
    QElapsedTimer timer;
    timer.start();
    data.event.start();
    action();
    const double handler = timer.nsecsElapsed() / 1e6;
    app.processEvents();
    app.processEvents();
    (editor->inSource() ? source->viewport() : page->viewport())->grab();
    const double elapsed = timer.nsecsElapsed() / 1e6;
    fprintf(stderr, "FRAME %s blocks=%d handler=%.2f frame=%.2f parse=%.2f formula=%.2f prepare=%.2f layout=%.2f mirror=%.2f paint=%.2f clones=%d grids=%d fine=%d firstPaint=%.2f leaves=%d partitions=%d outlines=%d\n",
            name, page->document()->blockCount(), handler, elapsed, (data.parse - data.formula)/1e6,
            data.formula/1e6, data.prepare/1e6, data.layout/1e6, data.history/1e6, data.paint/1e6,
            data.clones, data.grids, data.fine, data.firstPaint/1e6, data.leaves, data.partitions, data.outlineBuilds);
    return data;
  };
  const auto size = qBound(10, qEnvironmentVariableIntValue("GUIDANCE_LONG_K"), 1000);
  const auto body = sample(size * 1000);
  frame("load", [&] { editor->loadFile(body, {}); });
  if (editor->inSource() || !page->document()->find("002.3").block().isValid())
    return 3;
  if (!compareIndex(page) || !compareWindow(page))
    return 8;
  frame("jump", [&] { page->verticalScrollBar()->setValue(page->verticalScrollBar()->maximum()/2); });
  if (!compareWindow(page))
    return 18;
  frame("scroll", [&] { page->verticalScrollBar()->setValue(page->verticalScrollBar()->value()+72); });
  if (!compareWindow(page))
    return 19;
  frame("resize", [&] { window.resize(1030, 800); });
  QList<QAction *> zoomActions;
  QList<QImage> zoomPixels;
  for (auto label : {"放大", "缩小"}) {
    QAction *target = nullptr;
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == label)
        target = action;
    if (!target)
      return 4;
    zoomActions.append(target);
    frame("zoom", [&] { target->trigger(); });
    zoomPixels.append(page->viewport()->grab().toImage());
    if (!compareWindow(page))
      return 20;
  }
  if (!compareIndex(page) || editor->currentMarkdown() != body)
    return 5;
  // Switch the real editor without replacing its text or history. Probe
  // both the native control and the overlays, including a full selection
  // whose endpoints are outside the resident range.
  auto *original = page->document();
  const auto allText = page->toPlainText();
  const auto priorCursor = page->textCursor();
  const auto revision = original->revision();
  bool hadUndo = page->history.canUndo();
  const auto nativePixels = page->viewport()->grab().toImage();
  const auto oldAnchor = page->cursorForPosition(page->contentOrigin());
  const auto boxBefore = page->cursorRect(oldAnchor);
  qputenv("GUIDANCE_WINDOWED_READ", "1");
  editor->setReadOnly(true);
  qunsetenv("GUIDANCE_WINDOWED_READ");
  app.processEvents();
  auto checkWindow = [&] {
    if (!page->viewpoint().windowed() || page->document() != original)
      qFatal("lost windowed layout");
    auto *layout = static_cast<Rendering::ViewportLayout *>(original->documentLayout());
    if (!layout->current() || layout->blocks().first == layout->blocks().end ||
        layout->blocks().end - layout->blocks().first >= original->blockCount() ||
        layout->scroll() != page->verticalScrollBar()->value())
      qFatal("invalid window geometry");
    const auto sample = page->viewport()->grab().toImage();
    int ink = 0;
    for (int y = 0; y < sample.height(); y += 2)
      for (int x = 0; x < sample.width(); x += 2)
        ink += sample.pixelColor(x, y) != page->palette().base().color();
    if (sample.isNull() || ink < 100)
      qFatal("blank window");
    return sample;
  };
  if (nativePixels != checkWindow() || page->cursorRect(oldAnchor) != boxBefore ||
      original->revision() != revision)
    qFatal("entering read window changed pixels, anchor or revision");
  for (int i = 0; i < 4; ++i) {
    const auto counts = frame("window-zoom", [&] { zoomActions[i%2]->trigger(); });
    const auto pixels = checkWindow();
    if (counts.grids || counts.clones || original->revision() != revision)
      qFatal("zoom traversed or edited the document");
    if (pixels != zoomPixels[i%2])
      qFatal("zoom differs from native pixels at step %d", i);
  }
  auto *scroll = page->verticalScrollBar();
  for (auto fraction : {0., .37, .78, .5, .2}) {
    frame("window-scroll", [&] { scroll->setValue(qRound(scroll->maximum()*fraction)); });
    checkWindow();
  }
  const auto pinned = page->cursorForPosition(page->contentOrigin());
  const auto y = page->cursorRect(pinned).top();
  for (int w : {1010, 1150, 1410, 1320, 960, 1010}) {
    const auto counts = frame("window-resize", [&] { window.resize(w, 800); });
    checkWindow();
    if (counts.grids || counts.clones || original->revision() != revision ||
        qAbs(page->cursorRect(pinned).top()-y) > 1)
      qFatal("rewrap traversed the document or lost the anchor");
  }
  page->setFocus();
  const auto travel = frame("window-edges", [&] {
    QTest::keyClick(page, Qt::Key_Home, Qt::ControlModifier);
    if (page->textCursor().position() || page->textCursor().hasSelection())
      qFatal("Ctrl+Home did not reach origin");
    QTest::keyClick(page, Qt::Key_End, Qt::ControlModifier | Qt::ShiftModifier);
    if (page->textCursor().anchor() || page->textCursor().position() != original->characterCount()-1)
      qFatal("extend selection to end");
    QTest::keyClick(page, Qt::Key_End, Qt::ControlModifier);
    QTest::keyClick(page, Qt::Key_Home, Qt::ControlModifier | Qt::ShiftModifier);
    if (page->textCursor().position() || page->textCursor().anchor() != original->characterCount()-1)
      qFatal("reverse selection to beginning");
  });
  if (travel.grids || travel.clones || travel.partitions || travel.leaves > 100)
    qFatal("navigation laid out the selection");
  checkWindow();
  const auto select = frame("window-all", [&] { QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier); });
  if (select.grids || select.clones || select.partitions || select.leaves > 64)
    qFatal("select all requested offscreen layout");
  auto selected = page->textCursor();
  checkWindow();
  if (selected.selectionStart() || selected.selectionEnd() != original->characterCount()-1)
    qFatal("read-only select all");
  // Shrinking only the height must preserve every remaining visible
  // leaf. Growing it again may measure the newly exposed bottom band.
  const auto heightAnchor = page->cursorForPosition(page->contentOrigin());
  const int heightY = page->cursorRect(heightAnchor).top();
  for (const int h : {709, 800}) {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    window.resize(window.width(), h);
    app.processEvents();
    checkWindow();
    if ((h == 709 && work.leaves) || work.leaves > 4 || work.partitions || work.clones ||
        qAbs(page->cursorRect(heightAnchor).top()-heightY) > 1 ||
        page->textCursor().anchor() != selected.anchor() || page->textCursor().position() != selected.position())
      qFatal("height resize changed selection, anchor or unaffected rows: h=%d leaves=%d", h, work.leaves);
  }
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
  {
    const auto before = checkWindow();
    QEvent display(QEvent::DevicePixelRatioChange);
    QCoreApplication::sendEvent(page, &display);
    app.processEvents();
    if (checkWindow() != before || page->cursorRect(heightAnchor).top() != heightY ||
        original->revision() != revision || page->textCursor().anchor() != selected.anchor() ||
        page->textCursor().position() != selected.position())
      qFatal("display refresh changed visible pixels, anchor, revision or selection");
  }
#endif
  auto bounded = [&](auto action) {
    const auto metrics = frame("window-selected", action);
    if (metrics.grids || metrics.clones || metrics.partitions || metrics.leaves > 64 ||
        page->textCursor().position() != selected.position() || page->textCursor().anchor() != selected.anchor())
      qFatal("selection affected residency or moved during view change");
    checkWindow();
  };
  bounded([&] { scroll->setValue(scroll->maximum()/2); });
  bounded([&] { zoomActions[0]->trigger(); });
  bounded([&] { window.resize(1050, 760); });
  bounded([&] { zoomActions[1]->trigger(); });
  bounded([&] { window.resize(1010, 800); });
  editor->setReadOnly(false);
  app.processEvents();
  if (page->viewpoint().windowed() || original != page->document() ||
      page->textCursor().selectionEnd() != selected.selectionEnd() ||
      page->textCursor().anchor() != selected.anchor() || editor->currentMarkdown() != body ||
      page->history.canUndo() != hadUndo || editor->hasPendingEdits() ||
      original->revision() != revision || page->toPlainText() != allText)
  {
    qWarning() << "return window" << page->viewpoint().windowed() << (original==page->document())
          << "cursor" << page->textCursor().selectionEnd() << selected.selectionEnd()
          << page->textCursor().anchor() << selected.anchor()
          << "markdown" << (editor->currentMarkdown()==body) << "undo" << hadUndo << page->history.canUndo()
          << "dirty" << editor->hasPendingEdits() << "revision" << revision << original->revision()
          << "text" << (page->toPlainText()==allText);
    qFatal("return to editing must preserve the same document");
  }
  page->setTextCursor(priorCursor);
  page->setFocus();
  auto cursor = page->document()->find("共享", page->document()->characterCount()/2);
  if (cursor.isNull())
    return 6;
  cursor.clearSelection();
  page->setTextCursor(cursor);
  app.processEvents();
  auto enterEditing = [&] {
    qputenv("GUIDANCE_WINDOWED_EDIT", "1");
    const bool active = page->enterReadWindow();
    qunsetenv("GUIDANCE_WINDOWED_EDIT");
    if (!active || page->isReadOnly())
      qFatal("windowed edit unavailable");
  };
  enterEditing();
  // A heading followed by a list can make Qt announce format damage in
  // both groups. No source or history text has changed during composition.
  const auto beforeIme = page->textCursor();
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  const auto entire = page->textCursor();
  for (bool cancel : {false, true}) {
    const auto transient = frame(cancel ? "all-cancel" : "all-preedit", [&] {
      QInputMethodEvent event(cancel ? QString() : QStringLiteral("pin"), {});
      QApplication::sendEvent(page, &event);
    });
    if (!page->viewpoint().windowed() || transient.clones || transient.partitions ||
        transient.grids || transient.leaves > 64 || editor->hasPendingEdits() ||
        page->history.canUndo() != hadUndo)
      qFatal("transient IME input on the selection rebuilt the document");
  }
  if (page->textCursor().anchor() != entire.anchor() || page->textCursor().position() != entire.position() ||
      page->toPlainText() != allText || editor->currentMarkdown() != body)
    qFatal("cancelling preedit did not preserve the full selection");
  page->setTextCursor(beforeIme);
  app.processEvents();
  const int originalPoint = page->textCursor().position();
  const auto extend = frame("window-arrows", [&] {
    QTest::keyClick(page, Qt::Key_Left, Qt::ShiftModifier);
    if (page->textCursor().anchor() != originalPoint || page->textCursor().position() != originalPoint-1)
      qFatal("local Shift+Left changed the wrong endpoint");
    QTest::keyClick(page, Qt::Key_Right, Qt::ShiftModifier);
  });
  if (!page->viewpoint().windowed() || extend.partitions || extend.clones || extend.grids ||
      page->textCursor().hasSelection() || page->textCursor().position() != originalPoint)
    qFatal("local keyboard selection left the window");
  for (auto key : {Qt::Key_X, Qt::Key_Y}) {
    const auto counts = frame(key == Qt::Key_X ? "first" : "next", [&] { QTest::keyClick(page, key); });
    if (counts.clones || counts.partitions || counts.grids > 3 || counts.leaves > 4 || !page->viewpoint().windowed())
      qFatal("typing left the window or rebuilt the whole document");
    const auto at = page->textCursor();
    if (!page->viewport()->rect().intersects(page->cursorRect(at)) ||
        page->cursorForPosition(page->cursorRect(at).center()).position() != at.position())
      qFatal("typing lost cursor");
  }
  auto expected = body;
  auto visible = page->toPlainText();
  const int ordinal = visible.left(page->textCursor().position()).count("共享");
  int pos = -1;
  for (int i = 0; i < ordinal; ++i)
    pos = body.indexOf("共享", pos+1);
  expected.insert(pos+2, "xy");
  QString saved;
  frame("save", [&] { saved = editor->currentMarkdown(); });
  if (saved != expected)
    return 7;
  const auto beforeSwitch = page->textCursor().position();
  for (int i = 0; i < 3; ++i) {
    const auto raw = frame("source", [&] { editor->showSource(true); });
    if (!editor->inSource() || raw.navigationBuilds || raw.outlineBuilds || !raw.firstPaint)
      qFatal("repeated source activation rebuilt its cursor index");
    const auto rich = frame("body", [&] { editor->showSource(false); });
    if (editor->inSource() || rich.navigationBuilds || rich.outlineBuilds || rich.partitions ||
        page->textCursor().position() != beforeSwitch || editor->currentMarkdown() != expected)
      qFatal("return from source lost position, spelling or view");
  }

  // Switch immediately, without first requesting currentMarkdown().
  // An explicit save before switching would hide the serialization cost.
  auto dirtySwitch = [&](bool raw) {
    auto *sameBody = page->document();
    const auto work = frame(raw ? "dirty-to-source" : "dirty-to-body", [&] { editor->showSource(raw); });
    if (editor->inSource() != raw || !editor->hasPendingEdits() || sameBody != page->document() ||
        !page->viewpoint().windowed() || work.clones || work.partitions || work.navigationBuilds ||
        work.parse || work.outlineBuilds || work.grids > 3 || !work.firstPaint)
      qFatal("local draft switch rebuilt the document");
  };
  QTest::keyClick(page, Qt::Key_Z);
  dirtySwitch(true);
  expected.insert(pos+4, "z");
  if (source->toPlainText() != expected || source->textCursor().position() != pos+5)
    qFatal("body edit mapped to the wrong repeated source line");
  QTest::keyClick(source, Qt::Key_K);
  dirtySwitch(false);
  expected.insert(pos+5, "k");
  if (page->textCursor().position() != beforeSwitch+2 || editor->currentMarkdown() != expected)
    qFatal("source edit was not preserved by draft export");
  editor->loadFile(body, {});
  auto *doc = page->document();
  const auto heading = doc->find("002.3");
  const auto item = QStringLiteral("保留原始时间顺序");
  auto task = doc->find(item, heading.selectionEnd());
  if (task.isNull() || !task.currentList())
    return 10;
  task.clearSelection();
  page->setTextCursor(task);
  app.processEvents();
  enterEditing();
  const auto split = frame("return", [&] { QTest::keyClick(page, Qt::Key_Return); });
  if (split.clones || split.partitions || !page->viewpoint().windowed() || split.grids >= doc->blockCount())
    return 16;
  QTest::keyClicks(page, "abc");
  QInputMethodEvent composing(QStringLiteral("zhong"), {});
  const auto beforeCompose = page->toPlainText();
  const auto beforePixels = page->viewport()->grab().toImage();
  auto compose = [&] { QApplication::sendEvent(page, &composing); };
  const auto composingFrame = frame("compose", compose);
  if (!page->viewpoint().windowed() || composingFrame.partitions || composingFrame.clones ||
      page->textCursor().block().layout()->preeditAreaText() != "zhong" ||
      page->viewport()->grab().toImage() == beforePixels || page->toPlainText() != beforeCompose)
    qFatal("composition is missing, stored or left viewport");
  QInputMethodEvent cancel;
  QApplication::sendEvent(page, &cancel);
  if (page->toPlainText() != beforeCompose || !page->textCursor().block().layout()->preeditAreaText().isEmpty())
    qFatal("cancelling preedit changed logical text");
  compose();
  if (page->toPlainText().contains("zhong"))
    return 11;
  QInputMethodEvent commit;
  commit.setCommitString(QStringLiteral("中文"));
  const auto typed = frame("commit", [&] { QApplication::sendEvent(page, &commit); });
  if (!page->viewpoint().windowed() || typed.partitions || typed.clones || typed.grids >= doc->blockCount())
    return 17;
  auto inserted = body;
  inserted.insert(body.indexOf(item, body.indexOf("002.3")) + item.size(), "\n  - [ ] abc中文");
  const auto edited = page->toPlainText();
  const auto undone = frame("window-undo", [&] { QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier); });
  if (page->toPlainText() == edited)
    return 12;
  const auto redone = frame("window-redo", [&] { QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier); });
  if (page->toPlainText() != edited)
    return 13;
  for (const auto &step : {undone, redone})
    if (!page->viewpoint().windowed() || step.clones || step.partitions || step.grids > 3)
      qFatal("undo/redo rebuilt unrelated paragraphs");
  frame("task-save", [&] { saved = editor->currentMarkdown(); });
  if (saved != inserted) {
    int diff = 0;
    while (diff < saved.size() && diff < inserted.size() && saved[diff] == inserted[diff])
      ++diff;
    qWarning() << "first diff" << diff << saved.mid(qMax(0,diff-20),85) << inserted.mid(qMax(0,diff-20),85);
    return 14;
  }
  editor->loadFile(saved, {});
  if (page->toPlainText() != edited || editor->currentMarkdown() != inserted)
    return 15;
  return 0;
}
} // namespace long_document_probe
