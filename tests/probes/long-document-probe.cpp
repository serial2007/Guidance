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
  // Reference-only comparison. Production Viewpoint never offers a second
  // projection at a caller-selected width, position or band.
  Rendering::ViewportFlow reference;
  reference.bind(doc, doc->textWidth());
  const auto *flow = &reference;
  if (!reference.cover(anchor.position(), y, {0., double(area.height())}) || flow->residentCount() >= doc->blockCount()) {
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
  // Capture the native reference first, including full geometry and ink.
  qputenv("GUIDANCE_WINDOWED_EDIT", "0");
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
  frame("jump", [&] { page->viewpoint().scrollTo(page->verticalScrollBar()->maximum()/2); });
  if (!compareWindow(page))
    return 18;
  frame("scroll", [&] { page->viewpoint().scrollTo(page->verticalScrollBar()->value()+72); });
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
    frame("window-scroll", [&] { page->viewpoint().scrollTo(qRound(scroll->maximum()*fraction)); });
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
  bounded([&] { page->viewpoint().scrollTo(scroll->maximum()/2); });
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
        transient.grids || transient.splicedRows || transient.leaves > 64 || editor->hasPendingEdits() ||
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
  auto draftSwitch = [&](bool raw, bool dirty = true) {
    auto *sameBody = page->document();
    const auto work = frame(raw ? "dirty-to-source" : "dirty-to-body", [&] { editor->showSource(raw); });
    if (editor->inSource() != raw || editor->hasPendingEdits() != dirty || sameBody != page->document() ||
        !page->viewpoint().windowed() || work.clones || work.partitions || work.navigationBuilds ||
        work.parse || work.outlineBuilds || work.grids > 3 || !work.firstPaint)
      qFatal("local draft switch rebuilt the document");
    return work;
  };
  QTest::keyClick(page, Qt::Key_Z);
  draftSwitch(true);
  expected.insert(pos+4, "z");
  if (source->toPlainText() != expected || source->textCursor().position() != pos+5)
    qFatal("body edit mapped to the wrong repeated source line");
  QTest::keyClick(source, Qt::Key_K);
  draftSwitch(false);
  expected.insert(pos+5, "k");
  if (page->textCursor().position() != beforeSwitch+2 || editor->currentMarkdown() != expected)
    qFatal("source edit was not preserved by draft export");

  // Edit two occurrences in a single paragraph on opposite sides of bold
  // text and one at the far end. No untouched gap is part of the edit.
  draftSwitch(true, false);
  auto plain = page->toPlainText();
  const auto originalPlain = plain;
  auto replaceAt = [&](int raw, int rendered, int removed, const QString &value) {
    QTextCursor edit(source->document());
    edit.setPosition(raw+removed);
    edit.setPosition(raw, QTextCursor::KeepAnchor);
    source->setTextCursor(edit);
    QTest::keyClicks(source, value);
    expected.replace(raw, removed, value);
    plain.replace(rendered, removed, value);
  };
  replaceAt(expected.lastIndexOf("Linux")+2, plain.lastIndexOf("Linux")+2, 1, "uv");
  replaceAt(expected.indexOf("Windows", expected.indexOf("Windows")+1)+3,
            plain.indexOf("Windows", plain.indexOf("Windows")+1)+3, 2, "v");
  const int firstRaw = expected.indexOf("Windows")+3, firstBody = plain.indexOf("Windows")+3;
  replaceAt(firstRaw, firstBody, 0, "w");
  if (draftSwitch(false).grids > 2)
    qFatal("more than one grid per changed paragraph");
  auto boldGap = [&] {
    auto b = page->document()->find("完整格式");
    return !b.isNull() && b.charFormat().fontWeight() >= QFont::Bold;
  };
  if (page->toPlainText() != plain || !boldGap() || page->textCursor().position() != firstBody+1)
    qFatal("disjoint source replacements changed a gap, a style or the caret");
  draftSwitch(true);
  if (source->toPlainText() != expected || source->textCursor().position() != firstRaw+1)
    qFatal("second source activation changed local replacements");
  const auto beforeSave = plain;
  replaceAt(firstRaw+1, firstBody+1, 0, "x");
  const auto sync = frame("source-save", [&] { saved = editor->currentMarkdown(); });
  if (saved != expected || sync.clones || sync.partitions || sync.parse || sync.navigationBuilds)
    qFatal("saving a source draft rebuilt the paired document");
  draftSwitch(false, false);
  draftSwitch(true, false);
  draftSwitch(false, false);
  if (page->toPlainText() != plain || !boldGap() || page->textCursor().position() != firstBody+2)
    qFatal("saved source edits lost their body or caret");
  auto checkDraftHistory = [&](Qt::Key key, const QString &target) {
    QTest::keyClick(page, key, Qt::ControlModifier);
    if (page->toPlainText() != target || !boldGap())
      qFatal("disjoint source edits did not round-trip as one command per switch");
  };
  checkDraftHistory(Qt::Key_Z, beforeSave);
  checkDraftHistory(Qt::Key_Z, originalPlain);
  checkDraftHistory(Qt::Key_Y, beforeSave);
  checkDraftHistory(Qt::Key_Y, plain);
  if (editor->currentMarkdown() != expected)
    qFatal("history rewrote an untouched source gap");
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
  // Splitting the heading directly before a task list makes Qt include
  // the separator before the first task in its format-damage notification.
  // The task is not part of the command. Its marker and list must survive.
  enterEditing();
  doc = page->document();
  const auto title = doc->find("002.3").block();
  const auto rank = title.blockNumber(), start = title.position();
  const auto label = title.text(), firstTask = title.next().text();
  const auto level = title.blockFormat().headingLevel();
  const auto titleFont = title.begin().fragment().charFormat();
  const auto marker = title.next().blockFormat().marker();
  const QPointer<QTextList> list = title.next().textList();
  const QPointer<QAbstractTextDocumentLayout> layout = doc->documentLayout();
  if (!level || !list || marker == QTextBlockFormat::MarkerType::NoMarker)
    qFatal("missing heading and task boundary");
  auto headingStep = [&](const char *name, Qt::Key key, int offset, bool split) {
    const auto work = frame(name, [&] {
      QTest::keyClick(page, key, key == Qt::Key_Return ? Qt::NoModifier : Qt::ControlModifier);
    });
    const auto row = doc->findBlockByNumber(rank);
    const auto following = split ? row.next().next() : row.next();
    if (!layout || doc->documentLayout() != layout || !page->viewpoint().windowed() ||
        work.clones || work.history || work.partitions || work.grids > 3)
      qFatal("%s rebuilt unrelated blocks", name);
    if (row.blockFormat().headingLevel() != level || row.text() != label.left(split ? offset : label.size()) ||
        (!split && row.begin().fragment().charFormat() != titleFont) ||
        (split && (row.next().blockFormat().headingLevel() || row.next().text() != label.mid(offset))) ||
        !list || following.textList() != list || following.text() != firstTask ||
        following.blockFormat().marker() != marker || page->textCursor().hasSelection() ||
        page->textCursor().position() != start+offset+int(split))
      qFatal("%s changed heading, caret or neighbouring task", name);
  };
  for (const int offset : {0, 1, int(label.size())}) {
    QTextCursor caret(doc);
    caret.setPosition(start+offset);
    page->alignToViewportTop(caret, 90);
    page->setTextCursor(caret);
    app.processEvents();
    headingStep("heading-return", Qt::Key_Return, offset, true);
    headingStep("heading-undo", Qt::Key_Z, offset, false);
    headingStep("heading-redo", Qt::Key_Y, offset, true);
    headingStep("heading-restore", Qt::Key_Z, offset, false);
  }
  if (page->toPlainText() != edited || editor->currentMarkdown() != saved)
    qFatal("heading round trip changed the document");

  // Use one real QTextList, not thousands of unrelated short lists. Qt can
  // invalidate all its siblings for a single edit (even past the sentinel
  // on a join). Count logical summary reads as well as layout and clones.
  {
    constexpr int rows = 2048, middle = rows/2;
    const auto taskText = QStringLiteral("item 123 中文 short task");
    const auto adjacent = QStringLiteral("next task");
    const auto line = "- [ ] "+taskText+"\n";
    const auto tasks = line.repeated(middle+1)+"- [x] "+adjacent+"\n"+line.repeated(rows-middle-2);
    editor->loadFile(tasks, {});
    enterEditing();
    auto *document = page->document();
    const QPointer<QTextList> group = document->begin().textList();
    const QPointer<QAbstractTextDocumentLayout> projection = document->documentLayout();
    using Marker = QTextBlockFormat::MarkerType;
    auto row = [&] { return document->findBlockByNumber(middle); };
    auto verify = [&](int change, const QString &text, bool checked = false) {
      const auto here = row();
      const auto neighbour = document->findBlockByNumber(middle+change+1);
      if (!group || group->count() != rows+change || document->blockCount() != rows+change ||
          here.textList() != group || group->item(middle) != here ||
          group->item(rows+change-1) != document->lastBlock() ||
          here.text() != text || here.blockFormat().marker() != (checked ? Marker::Checked : Marker::Unchecked) ||
          (change >= 0 && (neighbour.text() != adjacent || neighbour.blockFormat().marker() != Marker::Checked)))
        qFatal("single-list command changed unrelated text, list membership or markers");
    };
    verify(0, taskText);
    auto operation = [&](const char *name, int offset, Qt::Key key, int delta, const QString &expected) {
      QTextCursor caret(row());
      caret.setPosition(caret.position()+offset);
      page->setTextCursor(caret);
      page->alignToViewportTop(caret, page->viewport()->height()/2);
      app.processEvents();
      const bool checkbox = key == Qt::Key_unknown;
      for (int step = 0; step < 4; ++step) {
        const auto work = frame(name, [&] {
          if (step)
            QTest::keyClick(page, step == 2 ? Qt::Key_Y : Qt::Key_Z, Qt::ControlModifier);
          else if (checkbox) {
            const auto box = page->cursorRect(QTextCursor(row()));
            QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, {box.left()-9, box.top()+8});
          } else
            QTest::keyClick(page, key);
        });
        if (!projection || document->documentLayout() != projection || !page->viewpoint().windowed() ||
            work.clones || work.history || work.partitions || work.leaves > 32 || work.summaryRows > 8)
          qFatal("%s step %d processed unrelated rows (%d summaries)", name, step, work.summaryRows);
        if (step % 2)
          verify(0, taskText);
        else {
          verify(delta, expected, checkbox);
          if (delta == 1 && row().next().text() != taskText.mid(offset))
            qFatal("task split lost the suffix");
        }
      }
    };
    operation("list-type", 5, Qt::Key_X, 0, QString(taskText).insert(5, 'x'));
    operation("list-backspace", 5, Qt::Key_Backspace, 0, QString(taskText).remove(4, 1));
    operation("list-split", 5, Qt::Key_Return, 1, taskText.left(5));
    operation("list-check", 0, Qt::Key_unknown, 0, taskText);
    operation("list-join", taskText.size(), Qt::Key_Delete, -1, taskText+adjacent);
  }

  // Reuse the same document across several changes in row count. The
  // source and body have distinct distances to the untouched suffix.
  editor->loadFile(body, {});
  enterEditing();
  auto *paired = page->document();
  const auto initial = page->toPlainText();
  auto rawText = body, rendered = initial;
  const auto oldRows = paired->blockCount();
  const auto firstWindows = rawText.indexOf("Windows");
  const auto firstVisible = initial.indexOf("Windows");
  const auto firstRow = paired->findBlock(firstVisible).blockNumber();
  auto section = [&](const char *name, int position, int length, const QString &replacement,
                     int visibleLength, const QString &visible, int heading, bool enter = false) {
    const auto raw = frame("section-to-source", [&] { editor->showSource(true); });
    if (!editor->inSource() || source->toPlainText() != rawText || raw.clones || raw.partitions ||
        raw.navigationBuilds || raw.outlineBuilds || raw.outlineIndexed)
      qFatal("%s lost the source pairing", name);
    QTextCursor change(source->document());
    change.setPosition(position);
    change.setPosition(position+length, QTextCursor::KeepAnchor);
    source->setTextCursor(change);
    if (enter)
      QTest::keyClick(source, Qt::Key_Return);
    else
      source->insertPlainText(replacement);
    rawText.replace(position, length, replacement);
    rendered.replace(firstVisible, visibleLength, visible);
    const auto work = frame(name, [&] { editor->showSource(false); });
    if (!editor->hasPendingEdits() || editor->inSource() || page->document() != paired ||
        !page->viewpoint().windowed() ||
        work.clones || work.history || work.partitions || work.navigationBuilds || work.parse || work.grids > 3 || work.outlineIndexed > 8)
      qFatal("%s rebuilt the document or its mirror", name);
    if (work.outlineBuilds || work.outlineVisited || work.outlinePatched > 1)
      qFatal("%s rebuilt the outline: %d builds, %d visits, %d patches", name,
             work.outlineBuilds, work.outlineVisited, work.outlinePatched);
    if (page->toPlainText() != rendered || editor->currentMarkdown() != rawText ||
        paired->findBlockByNumber(firstRow).blockFormat().headingLevel() != heading ||
        !boldGap() || !paired->find("保留原始时间顺序").currentList())
      qFatal("%s changed neighbouring text or structure", name);
  };
  section("source-emphasis", firstWindows, 7, "**Windows**", 7, "Windows", 0);
  if (paired->find("Windows").charFormat().fontWeight() < QFont::Bold)
    qFatal("inline emphasis was not imported");
  section("source-plain", firstWindows, 11, "Windows", 7, "Windows", 0);
  section("source-return", firstWindows+3, 0, "\n", 7, "Win\ndows", 0, true);
  section("source-paragraph", firstWindows, 8, "Win\n\n新增章节\n\ndows", 8, "Win\n新增章节\ndows", 0);
  if (paired->blockCount() != oldRows+2)
    qFatal("paragraph insertion lost rows");
  section("source-join", firstWindows, 15, "Windows", 13, "Windows", 0);
  if (paired->blockCount() != oldRows || initial != page->toPlainText())
    qFatal("joining paragraphs left a phantom row");
  section("source-heading", firstWindows-2, 0, "## ", 7, "Windows", 2);
  section("source-heading-level", firstWindows-2, 2, "###", 7, "Windows", 3);
  const auto headingMarkdown = rawText;
  section("source-heading-remove", firstWindows-2, 6, "在 ", 7, "Windows", 0);
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  if (paired->findBlockByNumber(firstRow).blockFormat().headingLevel() != 3 ||
      editor->currentMarkdown() != headingMarkdown)
    qFatal("undo lost the original heading spelling or level");
  QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
  if (paired->findBlockByNumber(firstRow).blockFormat().headingLevel() != 0 ||
      editor->currentMarkdown() != body || page->toPlainText() != initial)
    qFatal("structural source redo changed untouched content");

  // In a mixed file, ordinary text still has a literal source range.
  // Start from a fresh load every time: no save or earlier source visit
  // may hide the cost of the first switch after a body edit.
  const auto mixed = body + QStringLiteral("\n<ruby>水<rt>みず</rt></ruby>"
                                           "<span style=\"color:#112233\">原文</span>\n");
  enum class Edit { None, Erase, Multiple, Emphasis };
  for (auto operation : {Edit::None, Edit::Erase, Edit::Multiple, Edit::Emphasis}) {
    editor->loadFile(mixed, {});
    enterEditing();
    app.processEvents();
    auto *same = page->document();
    if (editor->isPureMarkdown() || editor->inSource() || same->find("水原文").isNull())
      qFatal("missing mixed Markdown fixture");
    auto wanted = mixed;
    const auto windows = same->find("Windows");
    auto typeAt = [&](int at, Qt::Key key) {
      QTextCursor c(same);
      c.setPosition(at);
      page->setTextCursor(c);
      const auto keyWork = frame("first-body-key", [&] { QTest::keyClick(page, key); });
      if (keyWork.clones || keyWork.history || keyWork.partitions || keyWork.grids > 3)
        qFatal("key before first source activation rebuilt the document");
    };
    if (operation == Edit::Erase) {
      typeAt(windows.selectionStart()+3, Qt::Key_Backspace);
      wanted.remove(firstWindows+2, 1);
    } else if (operation == Edit::Multiple) {
      typeAt(page->toPlainText().lastIndexOf("Windows")+2, Qt::Key_X);
      wanted.insert(wanted.lastIndexOf("Windows")+2, "x");
      typeAt(same->find("完整格式").selectionStart()+2, Qt::Key_Z);
      wanted.insert(wanted.indexOf("完整格式")+2, "z");
      typeAt(windows.selectionStart()+3, Qt::Key_Delete);
      wanted.remove(firstWindows+3, 1);
      typeAt(same->find("复核事件").selectionStart()+1, Qt::Key_Y);
      wanted.insert(wanted.indexOf("复核事件")+1, "y");
    } else if (operation == Edit::Emphasis) {
      page->setTextCursor(windows);
      const auto styleWork = frame("first-body-bold", [&] {
        QTest::keyClick(page, Qt::Key_B, Qt::ControlModifier);
      });
      if (styleWork.clones || styleWork.history || styleWork.partitions || styleWork.grids > 3)
        qFatal("emphasis copied unrelated layout damage");
      wanted.replace(firstWindows, 7, "**Windows**");
    }
    const auto textBefore = page->toPlainText();
    const auto activation = frame("first-to-source", [&] { editor->showSource(true); });
    if (!editor->inSource() || editor->hasPendingEdits() != (operation != Edit::None) ||
        activation.clones || activation.history || activation.parse || activation.navigationBuilds ||
        activation.partitions || same != page->document() || source->toPlainText() != wanted)
      qFatal("first source activation serialized or changed a mixed document (%d)", int(operation));
    if (editor->currentMarkdown() != wanted)
      qFatal("saving a projected edit changed unrelated ruby, CSS or Markdown");
    const auto back = frame("first-to-body", [&] { editor->showSource(false); });
    if (back.clones || back.parse || back.partitions || back.navigationBuilds || page->document() != same ||
        page->toPlainText() != textBefore || !page->viewpoint().windowed())
      qFatal("mixed body rebuilt on return from source");
    if (operation == Edit::Erase || operation == Edit::Emphasis) {
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      if (editor->currentMarkdown() != mixed)
        qFatal("body undo after first source visit lost original markup");
      QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
      if (editor->currentMarkdown() != wanted || page->toPlainText() != textBefore)
        qFatal("body redo after first source visit lost projected changes");
    }
  }
  // The source has its own native layout. Zoom with an active reverse
  // selection and compare each newly exposed row to an independent, fully
  // highlighted document. Its old offscreen formats must not have changed
  // until the jump, even if both documents have identical repeated text.
  const QString zoomSection = "## 标题 Windows\n\n**加粗**、`inline 日本語` 和 [链接](a.md)\n\n"
                          "```cpp\nint x = 42; // 代码\n```\n\n";
  const auto raw = zoomSection.repeated(120);
  editor->loadFile(raw, {});
  enterEditing();
  editor->showSource(true);
  app.processEvents();
  auto *rawView = dynamic_cast<MarkdownSourceEdit *>(source);
  if (!rawView || !editor->inSource() || source->toPlainText() != raw)
    qFatal("missing source zoom fixture");
  auto *rawDoc = source->document();
  const int remoteRow = rawDoc->blockCount() / 2;
  const auto distant = rawDoc->findBlockByNumber(remoteRow);
  const auto skipped = rawDoc->findBlockByNumber(remoteRow / 2);
  if (!rawView->syntaxWindow() || !rawView->viewpoint().visibleBlocks().contains(0) ||
      distant.userState() != MarkdownHighlighter::NoState || !distant.layout()->formats().isEmpty())
    qFatal("source activation eagerly highlighted the distant heading");
  // Warm exactly the destination window before testing stale zoom formats.
  // A separate, never-visited heading guards against scanning through the gap.
  rawView->viewpoint().scrollTo(remoteRow);
  app.processEvents();
  source->viewport()->repaint();
  const auto oldFormats = distant.layout()->formats();
  if (!rawView->viewpoint().visibleBlocks().contains(remoteRow) || oldFormats.isEmpty() ||
      !MarkdownHighlighter::isHeading(distant.userState()) || !skipped.layout()->formats().isEmpty())
    qFatal("source jump did not highlight just the destination window");
  rawView->viewpoint().scrollTo(0);
  app.processEvents();
  source->viewport()->repaint();
  QTextCursor reverse(rawDoc);
  reverse.movePosition(QTextCursor::End);
  reverse.setPosition(0, QTextCursor::KeepAnchor);
  source->setTextCursor(reverse);
  app.processEvents();
  if (!rawView->viewpoint().visibleBlocks().contains(0) || distant.layout()->formats() != oldFormats ||
      !skipped.layout()->formats().isEmpty())
    qFatal("returning to the top or selecting all refreshed offscreen source rows");
  const auto sizeBefore = source->font().pointSizeF();
  const auto zoomWork = frame("source-zoom-in", [&] { zoomActions.first()->trigger(); });
  if (oldFormats != distant.layout()->formats() || !skipped.layout()->formats().isEmpty() ||
      source->font().pointSizeF() <= sizeBefore || zoomWork.highlightRows <= 0 ||
      zoomWork.highlightRows >= remoteRow || editor->hasPendingEdits())
    qFatal("source zoom rehighlighted the document or changed the source");
  QPlainTextEdit reference;
  reference.setFont(source->font());
  reference.setPlainText(raw);
  MarkdownHighlighter syntax(reference.document());
  syntax.setSourceContrast(true);
  syntax.refreshTextFormats(source->font().pointSizeF());
  syntax.rehighlight();
  auto verifySource = [&] {
    const auto range = rawView->viewpoint().visibleBlocks();
    if (range.first >= range.end || editor->hasPendingEdits() ||
        source->textCursor().anchor() != reverse.anchor() ||
        source->textCursor().position() != reverse.position() || source->toPlainText() != raw)
      qFatal("source view lost its selection or altered the document");
    for (int n = range.first; n < range.end; ++n) {
      const auto actual = rawDoc->findBlockByNumber(n);
      const auto expected = reference.document()->findBlockByNumber(n);
      if (actual.layout()->formats() != expected.layout()->formats())
        qFatal("stale source highlight after zoom at row %d", n);
    }
  };
  verifySource();
  const auto jumpWork = frame("source-jump", [&] { rawView->viewpoint().scrollTo(remoteRow); });
  if (distant.layout()->formats() == oldFormats || jumpWork.highlightRows >= remoteRow)
    qFatal("source jump failed to refresh only the newly visible rows");
  verifySource();
  source->setLineWrapMode(QPlainTextEdit::WidgetWidth);
  frame("source-resize", [&] { window.resize(825, 665); });
  verifySource();
  frame("source-end", [&] {
    rawView->viewpoint().scrollTo(source->verticalScrollBar()->maximum() - 8);
  });
  verifySource();
  const auto outWork = frame("source-zoom-out", [&] { zoomActions.last()->trigger(); });
  if (source->font().pointSizeF() != sizeBefore || outWork.highlightRows >= remoteRow)
    qFatal("source zoom reset lost the original font or scanned all lines");
  reference.setFont(source->font());
  syntax.refreshTextFormats(sizeBefore);
  syntax.rehighlight();
  verifySource();
  source->setTextCursor(QTextCursor(distant));
  frame("source-key", [&] { QTest::keyClick(source, Qt::Key_X); });
  if (source->toPlainText() != QString(raw).insert(distant.position(), 'x'))
    qFatal("source editing after zoom used stale positions");
  QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
  if (source->toPlainText() != raw || editor->currentMarkdown() != raw)
    qFatal("source zoom or scrolling polluted undo history");
  if (size == 10) {
    const QString oversized = "  ```cpp\n" + (QString(70, 'x') + '\n').repeated(1000) + "```";
    {
      QTextDocument sample;
      sample.setLayoutEnabled(false);
      sample.setPlainText("first\n\n````cpp\nint n;\n````\n\nend");
      Logical::SourceOutline index;
      index.visit(&sample, [](const QTextBlock &) {});
      if (!index.canRestart(&sample))
        qFatal("matched four-marker fence disabled local syntax");
    }
    for (const auto &hazard : QStringList{oversized, "````cpp\n```\nint n;\n````"}) {
      QTextDocument sample;
      sample.setLayoutEnabled(false);
      sample.setPlainText("first\n\n" + hazard + "\n\nend");
      Logical::SourceOutline index;
      index.visit(&sample, [](const QTextBlock &) {});
      if (index.canRestart(&sample))
        qFatal("unsafe checkpoint for source syntax: %.24s", qPrintable(hazard));
    }
    // Compare windows to a small, fully highlighted document. The first
    // visible row need not be the beginning of an inline span or list.
    const QString section = QStringLiteral("**跨行强调\n继续强调** 和 [链接](notes.md)\n\n"
                                           "- [x] 核对 `inline`\n- *下一项*\n\n");
    const int stride = section.count('\n');
    const QString text = section.repeated(1800);
    reference.setPlainText(section.repeated(3));
    syntax.rehighlight();
    auto referenceRow = [&](int n) {
      return reference.document()->findBlockByNumber(stride + n % stride);
    };
    if (referenceRow(1).layout()->formats().isEmpty())
      qFatal("empty reference link highlighting");
    LayoutTrace::Sample visit;
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &visit);
    editor->loadFile(text, {});
    if (!editor->inSource() || !rawView->syntaxWindow() || rawDoc->blockCount() <= 10000)
      qFatal("long source did not enable viewport highlighting");
    auto row = [&](int n) { return rawDoc->findBlockByNumber(n); };
    const int middle = stride * 900, untouched = stride * 450;
    QTextCursor selection(rawDoc);
    selection.movePosition(QTextCursor::End);
    selection.setPosition(0, QTextCursor::KeepAnchor);
    source->setTextCursor(selection);
    auto checkWindow = [&](int top) {
      rawView->viewpoint().scrollTo(top);
      app.processEvents();
      source->viewport()->repaint();
      app.processEvents();
      const auto range = rawView->viewpoint().visibleBlocks();
      if (!range.contains(top) || !rawView->syntaxWindow() || editor->hasPendingEdits() ||
          source->textCursor().anchor() != text.size() || source->textCursor().position() != 0)
        qFatal("source highlight jump changed selection or missed row %d", top);
      if (visit.highlightRows <= 0 || visit.highlightRows >= untouched)
        qFatal("unexpected source highlight work at %d: %d rows", top, visit.highlightRows);
      visit.highlightRows = 0;
      for (int n = range.first; n < range.end; ++n) {
        const auto expected = referenceRow(n == rawDoc->blockCount()-1 ? stride-1 : n);
        if (row(n).text() != expected.text() || row(n).layout()->formats() != expected.layout()->formats())
          qFatal("viewport syntax differs from full highlighting at row %d", n);
      }
      for (int n = untouched; n < untouched + stride; ++n)
        if (!row(n).layout()->formats().isEmpty())
          qFatal("source jump pre-highlighted an unvisited region at row %d", n);
    };
    checkWindow(0);
    if (!row(middle+1).layout()->formats().isEmpty())
      qFatal("middle of long source was highlighted before scrolling");
    checkWindow(middle+1);
    checkWindow(source->verticalScrollBar()->maximum()-2*stride);
    checkWindow(0);
    source->setTextCursor(QTextCursor(row(middle+1)));
    app.processEvents();
    const int at = source->textCursor().position();
    QTest::keyClick(source, Qt::Key_X);
    app.processEvents();
    if (source->toPlainText() != QString(text).insert(at, 'x') || !rawView->syntaxWindow())
      qFatal("ordinary source edit lost its position or disabled viewport highlighting");
    QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
    app.processEvents();
    if (source->toPlainText() != text || editor->currentMarkdown() != text ||
        !rawView->syntaxWindow() || !row(untouched+1).layout()->formats().isEmpty())
      qFatal("viewport source undo changed bytes or highlighted unseen text");

    // Deleting a closer must invalidate the preceding line, even with
    // no change in block count and no scroll or zoom to force an update.
    rawView->viewpoint().scrollTo(middle-3);
    app.processEvents();
    source->viewport()->repaint();
    const auto openerFormats = row(middle).layout()->formats();
    QTextCursor close(row(middle+1));
    close.setPosition(row(middle+1).position()+4);
    close.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor, 2);
    source->setTextCursor(close);
    QTest::keyClick(source, Qt::Key_Delete);
    app.processEvents();
    source->viewport()->repaint();
    if (row(middle).layout()->formats() == openerFormats)
      qFatal("deleting the closer did not clear the earlier emphasis");
    QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
    app.processEvents();
    source->viewport()->repaint();
    if (row(middle).layout()->formats() != openerFormats || source->toPlainText() != text)
      qFatal("undo did not restore the earlier emphasis");

    // A blank line can move a previously cold link into a clean slot
    // without changing the incoming or outgoing Markdown state. Query
    // its formatting in the same event turn, before another repaint.
    const int remote = stride*1300;
    rawView->prepareInput(row(remote+4));
    if (!row(remote+1).layout()->formats().isEmpty())
      qFatal("expected an unvisited row before the resident syntax window");
    bool observed = false, current = false;
    const auto duringChange = QObject::connect(rawDoc, &QTextDocument::contentsChange, rawView,
        [&](int, int, int added) {
          if (observed || !added) return;
          observed = true;
          rawView->prepareInput(row(remote+2));
          current = row(remote+2).text() == referenceRow(1).text() &&
                    row(remote+2).layout()->formats() == referenceRow(1).layout()->formats();
        });
    QTextCursor splitBlank(row(2));
    splitBlank.insertBlock();
    QObject::disconnect(duringChange);
    if (!observed || !current)
      qFatal("a shifted line inherited the previous occupant's clean syntax slot");
    QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
    if (source->toPlainText() != text)
      qFatal("undo of the offscreen line insertion changed the source");

    // Commit the opener in one IME event to avoid keyboard delimiter pairing.
    source->setTextCursor(QTextCursor(row(2)));
    const int opener = row(2).position();
    const auto fenced = QString(text).insert(opener, "~~~");
    auto verifyTail = [&](bool inFence) {
      QString control = section.repeated(3);
      if (inFence) control.insert(opener, "~~~");
      reference.setPlainText(control);
      syntax.rehighlight();
      const int tail = rawDoc->blockCount()-3;
      rawView->viewpoint().scrollTo(tail-stride);
      app.processEvents();
      source->viewport()->repaint();
      const auto range = rawView->viewpoint().visibleBlocks();
      if (!rawView->syntaxWindow() || !range.contains(tail) ||
          source->toPlainText() != (inFence ? fenced : text) ||
          MarkdownHighlighter::isCodeBlock(row(tail).userState()) != inFence ||
          visit.highlightRows >= untouched || !row(untouched+1).layout()->formats().isEmpty())
        qFatal("editing the fence replayed source or lost remote state (%d)", int(inFence));
      for (int n = range.first; n < range.end; ++n) {
        const auto expected = n == rawDoc->blockCount()-1 ? reference.document()->lastBlock()
                                                          : referenceRow(n);
        if (row(n).userState() != expected.userState() ||
            row(n).layout()->formats() != expected.layout()->formats())
          qFatal("fence edit left stale source syntax on row %d (%d)", n, int(inFence));
      }
      visit.highlightRows = 0;
    };
    visit.highlightRows = 0;
    QInputMethodEvent fence;
    fence.setCommitString("~~~");
    QApplication::sendEvent(source, &fence);
    verifyTail(true);
    QTextCursor removeOpener(row(2));
    removeOpener.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor, 3);
    source->setTextCursor(removeOpener);
    QTest::keyClick(source, Qt::Key_Delete);
    verifyTail(false);
    QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
    verifyTail(true);
    QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
    verifyTail(false);
    rawView->viewpoint().scrollTo(middle);
    app.processEvents();
    source->viewport()->repaint();
    if (row(middle+1).layout()->formats() != referenceRow(1).layout()->formats())
      qFatal("undo left stale code state on a remote source row");

    // Keep three copies of each repeated region in the complete reference:
    // its two boundaries and one interior copy. Jump directly into the
    // long regions before ever showing their openers.
    QString large, controlSource;
    QList<int> expectedRows, jumps, unseen;
    int smallRow = 0;
    auto appendPart = [&](const QString &part, int copies = 1) {
      const int lines = part.count('\n');
      const int first = expectedRows.size();
      const int kept = qMin(copies, 3);
      large += part.repeated(copies);
      controlSource += part.repeated(kept);
      for (int i = 0; i < copies; ++i) {
        const int copy = i == copies-1 ? kept-1 : qMin(i, 1);
        for (int j = 0; j < lines; ++j)
          expectedRows.append(smallRow + copy * lines + j);
      }
      smallRow += kept * lines;
      if (copies > 3) {
        jumps.append(first + lines * (copies/2));
        jumps.append(first - 2);
        jumps.append(first + copies * lines - 4);
        unseen.append(first + lines * (copies/4));
      }
    };
    appendPart("---\ntitle: Example\n");
    appendPart("author: example\n", 1100);
    appendPart("---\n\nOutside [link](a.md)\n\n<!-- start\n");
    appendPart("comment\n\n", 550);
    appendPart("-->\n\nHeading\n====\n\nSubheading\n---\n\n");
    appendPart("```\nfirst\n");
    appendPart("code [literal](b.md)\n", 1700);
    appendPart("```\n\nAfter backticks\n\n~~~\n");
    appendPart("code [literal](c.md)\n", 1700);
    appendPart("~~~\n----\n    not indented code\n\nAfter tildes\n\n```cpp\n/* begin\n");
    appendPart("int inside;\n\n", 850);
    appendPart("*/\nint outside = 1;\n```\n\n[after](cpp.md)\n\n");
    appendPart("\n    code\n");
    appendPart("\n", 550);
    appendPart("    - code after empty lines\n");
    appendPart("\tindented\n", 550);
    appendPart("\nordinary\n\n    - list item\n\n");
    appendPart("- list item\n", 3500);
    appendPart("\n**bold _italic ~~strike\n");
    appendPart("inside\n", 750);
    appendPart("end~~ end_ end**\n\n");
    appendPart("* list item with **bold**\n", 750);
    appendPart("\n**start `**`\n");
    appendPart("text `_x_`\n", 750);
    appendPart("end**\n\n");
    appendPart("\\**start\n");
    appendPart("escaped italic\n", 250);
    appendPart("end*\n\n\\***start\n");
    appendPart("escaped bold\n", 250);
    appendPart("end**\n\n");
    appendPart("\nEnd\n");
    expectedRows.append(smallRow);
    reference.setPlainText(controlSource);
    syntax.rehighlight();
    visit.highlightRows = 0;
    editor->loadFile(large, {});
    if (rawDoc->blockCount() != expectedRows.size() || rawDoc->blockCount() <= 10000 ||
        reference.document()->blockCount() != smallRow+1 || !rawView->syntaxWindow())
      qFatal("long source with cross-block syntax did not open in a window");
    jumps.append(0);
    for (const int top : jumps) {
      rawView->viewpoint().scrollTo(top);
      app.processEvents();
      source->viewport()->repaint();
      app.processEvents();
      const auto range = rawView->viewpoint().visibleBlocks();
      if (!range.contains(top) || visit.highlightRows >= 512 || !rawView->syntaxWindow() ||
          editor->hasPendingEdits())
        qFatal("source syntax jump missed row %d or replayed %d rows", top, visit.highlightRows);
      visit.highlightRows = 0;
      for (int n = range.first; n < range.end; ++n) {
        const auto actual = row(n);
        const auto expected = reference.document()->findBlockByNumber(expectedRows.at(n));
        // The bundled lexer assigns each run a fresh generation number.
        const bool sameState = actual.userState() == expected.userState() ||
                               (actual.userState() >= 600 && expected.userState() >= 600);
        if (!sameState || actual.text() != expected.text() ||
            actual.layout()->formats() != expected.layout()->formats())
          qFatal("cross-block syntax differs at row %d (reference %d, states %d/%d)",
                 n, expected.blockNumber(), actual.userState(), expected.userState());
      }
      for (const int n : unseen)
        if (!row(n).layout()->formats().isEmpty() || row(n).userState() != MarkdownHighlighter::NoState)
          qFatal("source syntax jump visited unrelated row %d", n);
    }
    if (source->toPlainText() != large)
      qFatal("jumping among source regions changed the document");

    // Native fallback can span many thousands of rows. A short oracle
    // uses one oversized line to force exactly the same native lexer.
    const QString sampleCode = "int value = 1; // local\n";
    for (const auto &marker : QStringList{"```", "~~~"}) {
      const auto opener = marker + "cpp\n";
      const auto tail = "*/\n" + sampleCode + marker + "\n\nEnd";
      const auto code = opener + sampleCode.repeated(5000) + "/* open\n" +
                        sampleCode.repeated(5200) + tail;
      editor->loadFile(code, {});
      if (!rawView->syntaxWindow()) qFatal("large language fence not indexed");
      reference.setPlainText(opener + QString(4050, ' ') + "\n" + sampleCode +
                             "/* open\n" + sampleCode + tail);
      syntax.rehighlight();
      const int remote = 8700;
      auto checkNative = [&](int n, int ref) {
        rawView->viewpoint().scrollTo(n-4);
        app.processEvents();
        source->viewport()->repaint();
        const auto expected = reference.document()->findBlockByNumber(ref);
        if (row(n).text() != expected.text() || row(n).userState() != expected.userState() ||
            row(n).layout()->formats() != expected.layout()->formats() ||
            !row(3100).layout()->formats().isEmpty() || !rawView->syntaxWindow())
          qFatal("large native fence checkpoint mismatch %d, %d vs %d",
                 n, row(n).userState(), expected.userState());
      };
      checkNative(remote, 4);
      checkNative(10203, 6);
      checkNative(10206, 9);
      QTextCursor remove(row(5001));
      remove.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor, 2);
      source->setTextCursor(remove);
      QTest::keyClick(source, Qt::Key_Delete);
      checkNative(remote, 2);
      QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
      checkNative(remote, 4);
      if (source->toPlainText() != code) qFatal("native source fence undo lost text");
    }

    // CodeSyntax adds a final newline after checking the payload limit.
    // A preceding insert must cross the boundary in both directions.
    const auto chunk = QString("int value = 1;").leftJustified(63, ' ') + '\n';
    const auto prefix = QString("line\n\n").repeated(5000);
    const auto boundary = prefix + "```cpp\n" + chunk.repeated(1024) + "\n```";
    editor->loadFile(boundary, {});
    auto checkLimit = [&](bool bundled) {
      rawView->viewpoint().scrollTo(10500);
      app.processEvents();
      source->viewport()->repaint();
      const auto b = row(10504);
      if (!rawView->syntaxWindow() || !rawView->viewpoint().visibleBlocks().contains(10504) ||
          (bundled ? b.userState() < 600 : b.userState() != MarkdownHighlighter::CodeCpp) ||
          b.layout()->formats().isEmpty() || !row(6000).layout()->formats().isEmpty())
        qFatal("wrong source lexer at payload boundary, bundled=%d state=%d", int(bundled), b.userState());
    };
    checkLimit(true);
    source->setTextCursor(QTextCursor(row(10001)));
    QTest::keyClick(source, Qt::Key_X);
    checkLimit(false);
    QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
    checkLimit(true);
    if (source->toPlainText() != boundary) qFatal("lexer boundary undo changed source");

    // A jump and an edit can arrive before the next paint. Keep each
    // target in a different cold region, even if undo paints the last one.
    const QString gap = QString("line\n\n").repeated(1200);
    const QString tag = QStringLiteral("<span style=\"color:red\">x</span>");
    const QString cold = gap + "~~~\n" + tag + "\n~~~\n\n" +
                         gap + "```cpp\n" + tag + "\n```\n\n" +
                         gap + "`" + tag + "`\n\n" + gap + tag + "\n\n" + gap;
    editor->loadFile(cold, {});
    if (!rawView->syntaxWindow())
      qFatal("cold source edit test did not enter windowed syntax");
    int from = 0;
    auto editCold = [&](const char *name, bool paste, bool removeTag) {
      const int start = cold.indexOf(tag, from);
      if (start < 0) qFatal("missing %s test span", name);
      from = start + tag.size();
      const int x = start + tag.indexOf('x');
      const auto target = rawDoc->findBlock(x);
      if (target.userState() != MarkdownHighlighter::NoState || !target.layout()->formats().isEmpty())
        qFatal("%s was already highlighted before the jump", name);
      if (paste) QApplication::clipboard()->setText("pasted");
      QTextCursor one(rawDoc);
      one.setPosition(x);
      one.setPosition(x+1, QTextCursor::KeepAnchor);
      source->setTextCursor(one);
      // Deliberately no event processing, painting or viewport grab here.
      if (paste) {
        QScopedValueRollback<decltype(rawView->clipboardMarkdown)> restore(rawView->clipboardMarkdown,
            [](const MarkdownSourceEdit::PasteTarget &,const QMimeData *) { return QStringLiteral("**pasted**"); });
        rawView->pasteSelection(true);
      } else {
        rawView->cutSource();
        if (QApplication::clipboard()->text() != "x")
          qFatal("%s copied more than the selected character", name);
      }
      QString expected = cold;
      if (removeTag) expected.remove(start, tag.size());
      else expected.replace(x, 1, paste ? QStringLiteral("pasted") : QString());
      if (source->toPlainText() != expected)
        qFatal("%s used stale syntax for an immediate source edit", name);
      QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
      if (source->toPlainText() != cold || editor->currentMarkdown() != cold)
        qFatal("%s undo failed to restore the original source", name);
    };
    editCold("fenced cut", false, false);
    editCold("named fence paste", true, false);
    editCold("inline code cut", false, false);
    editCold("ordinary styled text cut", false, true);
  }
  return 0;
}
} // namespace long_document_probe
