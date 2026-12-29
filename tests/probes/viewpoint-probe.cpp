#include "tests/probe.h"
#include <QtTest/QTest>

namespace viewpoint_probe {
static void check(bool condition, const char *message) {
  if (!condition)
    qFatal("viewpoint: %s", message);
}

static void navigationContexts() {
  const QString phrase = QStringLiteral("共享 Markdown 文档，保留原始空格。  abcdefghijklmnopqrstuvwxyz\n");
  for (int count : {0,1,2,15,100}) {
    const auto a = phrase.repeated(count);
    const auto b = QStringLiteral("额外\n") + a + QStringLiteral("尾");
    Logical::CursorContext from, to;
    from.build(a, b);
    to.build(b, a);
    for (int i = 0; i <= a.size(); ++i) {
      const int start = qMax(0, i-18);
      auto context = a.mid(start, i+18-start);
      const int guess = a.isEmpty() ? 0 : qRound(double(i)*b.size()/a.size());
      int best = 0, score = INT_MAX;
      for (int j = 0; !context.isEmpty() && (j=b.indexOf(context, j)) >= 0; ++j) {
        const int dist = qAbs(j+i-start-guess);
        if (dist < score) {
          best = j+i-start;
          score = dist;
        }
      }
      check(to.mapFrom(from, i) == best, "indexed cursor differs from full context search");
      check(Logical::CursorContext::nearby(b, a, i) == best,
            "bounded cursor differs from nearest repeated context");
    }
  }
  // Overlapping matches, equidistant candidates, truncated edge contexts
  // and a genuine miss beyond the 72-unit search radius in both directions.
  auto compare = [](const QString &a, const QString &b) {
    Logical::CursorContext from, to;
    from.build(a, b);
    to.build(b, a);
    for (int i = -1; i <= a.size()+1; ++i) {
      const int hit = Logical::CursorContext::nearby(b, a, i);
      if (hit >= 0)
        check(hit == to.mapFrom(from, i), "bounded lookup changed navigation");
    }
  };
  const auto text = QStringLiteral("🌱io中文  \n").repeated(40);
  for (const auto &other : {QString(), QString(300, 'a'), text.mid(37),
                            text + '\n', QString(130, 'x') + text.mid(10)}) {
    compare(other, text);
    compare(text, other);
  }
  compare(QString(490, 'a'), QString(123, 'a'));
  const QString token(36, 'a');
  const QString centered = QString(82, 'x') + token + QString(82, 'x');
  const QString tied = QString(10, 'x') + token + QString(108, 'x') + token + QString(10, 'x');
  check(Logical::CursorContext::nearby(tied, centered, 100) == 28, "leftmost tie at radius");
  const QString distant = QString(9, 'x') + token + QString(110, 'x') + token + QString(9, 'x');
  check(Logical::CursorContext::nearby(distant, centered, 100) < 0, "bounded lookup must defer a distant hit");
}

static void estimatedObjects() {
  using namespace Rendering;
  using Meter = Viewpoint::Estimator;
  static_assert(std::is_abstract_v<Meter>);
  const Meter *all[] = {&Estimates::paragraph, &Estimates::table, &Estimates::image,
                        &Estimates::formula, &Estimates::ruby, &Estimates::fence};
  Meter::Input facts{16, 22.375, 55, 1024, 688.25, 8, 3, 2.5};
  for (const auto *m : all) {
    const auto h = m->estimate(facts);
    check(h.height(800, 1.375) >= h.height(800, 1) && std::isfinite(h.height(0, 2.)),
          "positive finite estimate at fractional zoom");
  }
  const auto picture = Estimates::image.estimate(facts);
  check(picture.height(512, 1) < picture.height(1024, 1) && picture.height(1024, 1) == facts.height,
        "picture estimate responds to width and intrinsic height");
  facts.wraps = false;
  check(!Estimates::fence.estimate(facts).flow &&
        Estimates::ruby.estimate(facts).minimum > Estimates::paragraph.estimate(facts).minimum,
        "unwrapped fence and reading bands");
  struct Document : QTextDocument {
    int requests = 0;
    QVariant loadResource(int, const QUrl &) override { ++requests; return {}; }
  } doc;
  doc.setLayoutEnabled(false);
  QTextCursor c(&doc);
  c.insertText(QStringLiteral("正文   DMA\n").repeated(240));
  QTextImageFormat img;
  img.setName("test:never-load");
  img.setWidth(1024);
  img.setHeight(688.25);
  const int image = c.blockNumber();
  c.insertImage(img);
  c.insertBlock();
  img.setProperty(FormulaMeta::Source, "x+y");
  img.setHeight(55.75);
  const int formula = c.blockNumber();
  c.insertImage(img);
  c.insertBlock();
  QTextCharFormat reading;
  reading.setProperty(Ruby::Reading, QStringLiteral("みず"));
  const int ruby = c.blockNumber();
  c.insertText(QStringLiteral("水"), reading);
  c.insertBlock();
  auto *table = c.insertTable(12, 3);
  const int first = doc.findBlock(table->firstPosition()).blockNumber();
  const int last = doc.findBlock(table->lastPosition()).blockNumber();
  const auto requests = doc.requests;
  const auto revision = doc.revision();
  const auto leaves = partition(&doc, 1.);
  ViewportIndex index;
  index.reset(leaves, 840, 1.);
  check(index.blockCount() == doc.blockCount() && index.forBlock(first) == index.forBlock(last) &&
        leaves.at(index.forBlock(first)).minimum >= 12*12, "estimate table as a top-level unit");
  check(leaves.at(index.forBlock(image)).images.scaled(1024, 1.) > 600 &&
        leaves.at(index.forBlock(formula)).minimum >= 55.75 &&
        leaves.at(index.forBlock(ruby)).minimum > leaves.first().minimum, "typed block metadata");
  for (int i = 0; i < 90; ++i) {
    index.invalidate(221.5 + i*19, 1. + (i%9)*.125);
    const int n = index.forBlock(image);
    const double start = index.prefix(n), stop = index.prefix(n+1);
    check(index.locate((start+stop)/2)==n && !index.measured(n), "aggregate image band lookup");
    const double total = index.total();
    check(index.correct(n, 333.625, index.generation()) &&
          qAbs(index.total() - (total+333.625-(stop-start))) < 1.e-6, "local estimate correction");
  }
  check(doc.revision() == revision && doc.requests == requests && !doc.isLayoutEnabled(),
        "estimation must never render or load media");
}

static void structuralChanges() {
  Rendering::ViewportIndex tree;
  tree.reset({{{0,1}, 12., 0}, {{1,2}, 12., 0}}, 600, 1.);
  check(tree.correct(1, 37., tree.generation()) && tree.splice(0, 1, {}) &&
        tree.measured(0) && tree.total() == 37., "untouched height shifted with paragraph");
  tree.invalidate(400, 1.);
  check(!tree.measured(0) && tree.total() == 12., "width invalidates retained heights");
  tree.reset({{{0,1},12.,0},{{1,2},12.,0}}, 600, 1.);
  const auto epochBeforeResize = tree.generation();
  check(tree.correct(0, 32.375, epochBeforeResize) && tree.correct(1, 98.125, epochBeforeResize),
        "fractional heights");
  tree.forget(1);
  check(tree.measured(0) && !tree.measured(1) && tree.total() == 44.375 &&
        !tree.correct(1, 98.125, epochBeforeResize) && tree.locate(32.374)==0 && tree.locate(32.375)==1,
        "tail margin invalidation preserves fractional prefix and rejects stale corrections");
  tree.reset({}, 600, 1.);
  QRandomGenerator rng(81277);
  QVector<int> lengths;
  for (int trial = 0; trial < 600; ++trial) {
    const int at = rng.bounded(int(lengths.size())+1);
    const int remove = qMin(int(lengths.size())-at, rng.bounded(6));
    int start = 0;
    for (int i = 0; i < at; ++i) start += lengths[i];
    lengths.remove(at, remove);
    QVector<Rendering::ViewportIndex::Leaf> added;
    for (int i = 0, n = rng.bounded(7); i < n; ++i) {
      const int extent = 1+rng.bounded(8);
      lengths.insert(at+i, extent);
      added.append({{start,start+extent}, double(extent*10), 0});
      start += extent;
    }
    const auto epoch = tree.generation();
    check(tree.splice(at, remove, added), "valid tree splice");
    check(!tree.correct(0, 200, epoch), "late height correction");
    int prefix = 0;
    for (int i = 0; i < lengths.size(); ++i) {
      check(tree.blocks(i).first == prefix && tree.forBlock(prefix) == i &&
            tree.forBlock(prefix+lengths[i]-1) == i && tree.locate(prefix*10.) == i,
            "rank and Y lookup after splice");
      prefix += lengths[i];
    }
    check(tree.size() == lengths.size() && tree.blockCount() == prefix && tree.total() == prefix*10.,
          "subtree rank and height total");
    check(!tree.splice(tree.size()+1, 0, {}) && !tree.splice(0, -1, {}), "reject invalid splice");
  }
}

static void boundedTable() {
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  doc.setDocumentMargin(0);
  doc.setTextWidth(540);
  QTextCursor insert(&doc);
  insert.insertText("table start");
  QTextTableFormat format;
  format.setBorderCollapse(true);
  format.setBorder(1);
  format.setBorderStyle(QTextFrameFormat::BorderStyle_Solid);
  format.setBorderBrush(Qt::black);
  format.setCellPadding(4);
  format.setColumnWidthConstraints({QTextLength(QTextLength::FixedLength,124),
                                   QTextLength(QTextLength::FixedLength,168),
                                   QTextLength(QTextLength::FixedLength,128)});
  auto *table = insert.insertTable(360,3,format);
  for (int r = 0; r < table->rows(); ++r)
    for (int c = 0; c < table->columns(); ++c) {
      auto cursor = table->cellAt(r,c).firstCursorPosition();
      cursor.insertText(QStringLiteral("行 %1 / %2").arg(r).arg(c));
      if (r%7 == 0 && c == 1) cursor.insertText(" 额外文字用来检查单元格换行");
    }
  table->mergeCells(11,1,3,1);
  table->mergeCells(83,0,2,2);
  insert.movePosition(QTextCursor::End);
  insert.insertText("table end");
  doc.setLayoutEnabled(true);
  auto *layout = doc.documentLayout();
  layout->documentSize();
  Rendering::ViewportFlow flow;
  for (int width : {540, 483}) {
    doc.setTextWidth(width);
    flow.bind(&doc,width);
    for (int n : {0,8,14,79,156,335,353}) {
      const auto target = table->cellAt(n,0).firstCursorPosition().block();
      const auto y = layout->blockBoundingRect(target).top();
      check(flow.cover(target.position(), 0, {0,220}), "table viewport jump");
      auto rows = flow.blocks();
      check(rows.contains(target.blockNumber()) && rows.end-rows.first <= 110, "bounded table residency");
      const auto grid = flow.tableBounds(table->firstCursorPosition().blockNumber(),
                                         table->lastCursorPosition().blockNumber());
      check(grid.isValid() && grid.top() <= 1 && grid.bottom() > 90, "table frame covers resident rows");
      for (int dy = 2; dy < 207; dy+=4)
        for (int x = 4; x < 419; x+=23) {
          const int expected = layout->hitTest({double(x), y+dy}, Qt::FuzzyHit);
          const int actual = flow.hit({double(x),double(dy)});
          if (expected != actual)
            qFatal("table %d hit %d,%d expected %d got %d",n,x,dy,expected,actual);
        }
      QImage native(width,220,QImage::Format_ARGB32_Premultiplied);
      native.fill(Qt::white);
      auto projected = native.copy();
      QPainter reference(&native);
      reference.translate(0,-y);
      doc.drawContents(&reference, QRectF(0,y,width,220));
      reference.end();
      QPainter visible(&projected);
      flow.draw(&visible, QApplication::palette(), QRectF(0,0,width,220), {}, -1);
      visible.end();
      if (native != projected) {
        qWarning() << "table pixel difference" << n << y << rows.first << rows.end;
        if (qEnvironmentVariableIsSet("GUIDANCE_TEST_SHOTS")) {
          native.save("build/band-native.png");
          projected.save("build/band-view.png");
        }
      }
      check(native == projected, "table grid, merged cells and content match across row boundaries");
    }
  }
}

static void boundedRuns() {
  for (bool numbered : {false, true}) {
#if QT_VERSION < QT_VERSION_CHECK(6, 6, 0)
    if (numbered) continue;
#endif
    QTextDocument doc;
    doc.setLayoutEnabled(false);
    doc.setDocumentMargin(0);
    doc.setTextWidth(540);
    QTextCursor insert(&doc);
    insert.beginEditBlock();
    if (numbered) {
      insert.createList(ListMarkers::format("37."));
    } else {
      QTextBlockFormat fence;
      fence.setProperty(QTextFormat::BlockCodeFence, "`");
      fence.setProperty(QTextFormat::BlockCodeLanguage, "cpp");
      fence.setBackground(QColor("#edf1f6"));
      insert.setBlockFormat(fence);
    }
    for (int i = 0; i < 2048; ++i) {
      if (i) insert.insertBlock();
      insert.insertText(QStringLiteral("row %1 abc 中文").arg(i));
    }
    insert.endEditBlock();
    doc.setLayoutEnabled(true);
    doc.documentLayout()->documentSize();
    const auto leaves = Rendering::partition(&doc, 1.);
    for (const auto &leaf : leaves)
      check(leaf.blocks.end-leaf.blocks.first <= Rendering::maxRunRows, "bounded structural leaves");
    Rendering::ViewportFlow flow;
    flow.bind(&doc, 540);
    for (int n : {0, 12, 1025, 2030, 133}) {
      const auto target = doc.findBlockByNumber(n);
      const auto y = doc.documentLayout()->blockBoundingRect(target).top();
      check(flow.cover(target.position(), 0, {0, 220}), "structural jump");
      const auto rows = flow.blocks();
      check(rows.contains(n) && rows.end-rows.first < 64, "screen sized subset of a long run");
      QImage native(540, 220, QImage::Format_ARGB32_Premultiplied);
      native.fill(Qt::white);
      auto projected = native.copy();
      QPainter reference(&native);
      reference.translate(0, -y);
      doc.drawContents(&reference, QRectF(0,y,540,220));
      reference.end();
      QPainter visible(&projected);
      flow.draw(&visible, QApplication::palette(), QRectF(0,0,540,220), {}, -1);
      visible.end();
      check(native == projected, "preserve continuous numbering and code background at leaf edges");
    }
  }
}

static void retainedFrames(QApplication &app) {
  const auto text = QStringLiteral("Row number 0123456789 中文 alpha beta gamma delta epsilon.\n").repeated(450);
  for (bool locked : {false, true}) {
    QTextEdit edit;
    edit.setReadOnly(locked);
    edit.setVerticalScrollBarPolicy(Qt::ScrollBarAlwaysOn);
    edit.setFocusPolicy(Qt::NoFocus);
    edit.resize(620, 340);
    auto *doc = edit.document();
    auto *layout = new Rendering::ViewportLayout(doc);
    doc->setDocumentLayout(layout);
    edit.setPlainText(text);
    // The target row can be projected, but a later row of its frame cannot.
    doc->findBlockByNumber(363).setVisible(false);
    edit.show();
    app.processEvents();
    Rendering::Viewpoint surface(edit);
    const auto good = doc->findBlockByNumber(215);
    const auto bad = doc->findBlockByNumber(360);
    check(surface.pin(good.position()+1, 50), "initial pin for retained frame");
    const auto before = edit.viewport()->grab().toImage();
    const auto cursor = edit.cursorRect(QTextCursor(good));
    const auto span = layout->blocks();
    const int scroll = layout->scroll();
    check(!surface.pin(bad.position()+1, 50), "hidden row stops a partial frame");
    check(layout->current() && layout->scroll() == scroll && layout->blocks().first == span.first &&
          layout->blocks().end == span.end && surface.prepare().row(215) &&
          edit.cursorRect(QTextCursor(good)) == cursor && surface.hit(cursor.center()).block() == good &&
          before == edit.viewport()->grab().toImage(), "failed jump keeps published pixels and geometry");
    edit.resize(310, 340);
    check(surface.pin(doc->findBlockByNumber(110).position(), 50) &&
          surface.prepare().row(110) && !surface.prepare().row(215), "valid jump and resize after a failed target");
  }

  // Inserting above the old frame shifts every suffix row by one.
  // Its outstanding owner must keep its original line and block coordinates.
  QTextDocument doc;
  doc.setPlainText(text);
  for (int row = 50; row < 170; row += 15)
    doc.findBlockByNumber(row+3).setVisible(false);
  QSet<int> auxiliary;
  Rendering::FlowStyle style;
  style.prepare = [&](QTextDocument &, Rendering::BlockRange rows, bool, bool) {
    for (int n = rows.first; n < rows.end; ++n) auxiliary.insert(n);
  };
  style.retainRows = [&](Rendering::BlockRange rows) {
    auxiliary.removeIf([&](int n) { return !rows.contains(n); });
  };
  Rendering::ViewportFlow flow;
  flow.setStyle(style);
  flow.bind(&doc, 620);
  const auto block = doc.findBlockByNumber(215);
  check(flow.cover(block.position(), 50, {0,340}), "hold a suffix row");
  const auto held = flow.row(215);
  check(held.owner && held.lines && held.owner->blocks().first == 215, "lease published row");
  // Each jump admits some new rows before it encounters the hidden row.
  // Auxiliary data such as code scrollbars must have the same lifetime.
  const int residents = flow.residentCount();
  const auto frame = flow.publishedFrame();
  const auto originalRows = auxiliary;
  check(!originalRows.isEmpty(), "initial auxiliary rows");
  for (int row = 50; row < 170; row += 15)
    check(!flow.cover(doc.findBlockByNumber(row).position(), 50, {0,340}) &&
          flow.publishedFrame() == frame && flow.row(215).owner == held.owner &&
          flow.residentCount() == residents && auxiliary == originalRows,
          "a failed cover retained a partial frame");
  const auto box = held.lines->boundingRect();
  const auto width = held.owner->width();
  const auto insert = QStringLiteral("prefix\n");
  QTextCursor(&doc).insertText(insert);
  check(flow.changed(0, int(insert.size())) && block.blockNumber() == 216 &&
        flow.cover(block.position(), 50, {0,340}), "rebase after successful splice");
  const auto shifted = flow.row(216);
  check(shifted.owner && shifted.lines && shifted.owner != held.owner && shifted.owner->blocks().first == 216 &&
        shifted.lines->boundingRect() == box && held.owner->blocks().first == 215,
        "published suffix must not rebase a held row");
  flow.bind(&doc, 220);
  check(flow.cover(block.position(), 50, {0,340}) && flow.row(216).owner &&
        flow.row(216).owner != shifted.owner &&
        held.owner->width() == width && held.lines->boundingRect() == box &&
        shifted.owner->width() == width && shifted.lines->boundingRect() == box,
        "reflow must not overwrite either held projection");
}

static void publicationEdits() {
  enum class Change { Insert, Erase, Replace, Undo, Redo };
  for (bool observed : {false,true}) for (auto change :
        {Change::Insert,Change::Erase,Change::Replace,Change::Undo,Change::Redo}) {
    QTextDocument doc;
    const auto initial = QStringLiteral("before\nunchanged\nafter\n").repeated(120);
    doc.setPlainText(initial);
    auto *layout = new Rendering::ViewportLayout(&doc);
    doc.setDocumentLayout(layout);
    if (observed)
      QObject::connect(&doc,&QTextDocument::contentsChange,layout,
          [layout](int pos, int, int added) { layout->noteChange(pos,added); });
    const QSize size(560,320);
    check(layout->seek(size,0), "bind before editing during a publication");
    auto expected = initial;
    int delivered = 0;
    QObject::connect(layout,&QAbstractTextDocumentLayout::documentSizeChanged,&doc,[&] {
      if (delivered) return;
      ++delivered;
      QTextCursor c(&doc);
      c.setPosition(3);
      c.insertText(QStringLiteral("new\nrow"));
      c.setPosition(0);
      c.insertText(QStringLiteral("prefix\n"));
      expected.insert(3,QStringLiteral("new\nrow")).prepend(QStringLiteral("prefix\n"));
      if (change == Change::Insert) return;
      const auto inserted = expected;
      c.setPosition(2);
      c.setPosition(29,QTextCursor::KeepAnchor);
      c.beginEditBlock();
      c.removeSelectedText();
      expected.remove(2,27);
      if (change != Change::Erase) {
        c.insertText(QStringLiteral("multi\nline\n"));
        expected.insert(2,QStringLiteral("multi\nline\n"));
      }
      c.endEditBlock();
      if (change == Change::Undo || change == Change::Redo) {
        doc.undo();
        if (change == Change::Redo) doc.redo();
        else expected = inserted;
      }
    });
    const QSize changed(460,320);
    const bool placed = layout->seek(changed,0);
    check(delivered && doc.toRawText().replace(QChar::ParagraphSeparator,'\n')==expected,
          "edit entered through the size callback");
    check(placed && layout->current() && !layout->pendingEdit(),
          "size callback edits must leave a usable projection");
    for (auto b=doc.begin(); b.isValid() && layout->blocks().contains(b.blockNumber()); b=b.next()) {
      const auto *shaped = b.layout();
      check(shaped->lineCount()>0, "post-callback layout has at least one line");
      const auto lastLine = shaped->lineAt(shaped->lineCount()-1);
      check(lastLine.isValid() && lastLine.textStart()+lastLine.textLength()==b.length()-1,
            "shaped row must belong to the post-callback text");
    }
    const auto last = doc.lastBlock();
    check(layout->pin(changed,last.position(),110) && layout->blocks().contains(last.blockNumber()),
          "the suffix rank must include every edit made during publication");
  }
}

static void independentLayout(QApplication &app) {
  QTextEdit edit;
  edit.resize(640, 430);
  edit.setVerticalScrollBarPolicy(Qt::ScrollBarAlwaysOn);
  edit.setReadOnly(true);
  auto *doc = edit.document();
  auto *layout = new Rendering::ViewportLayout(doc);
  doc->setDocumentLayout(layout);
  edit.setPlainText(QStringLiteral("中英文 mixed 文字和空格。基线与换行位置始终一致。").repeated(4)
                    .append('\n').repeated(1800));
  edit.show();
  app.processEvents();
  Rendering::viewpoint surface(edit);
  const int last = doc->blockCount() - 1;
  auto *bar = edit.verticalScrollBar();
  const auto revision = doc->revision();
  auto verify = [&](int expected) {
    const auto frame = surface.prepare();
    check(layout->current() && surface.current(frame) && !frame.rows.isEmpty(), "standalone layout frame");
    check(frame.rows.size() < 80 && layout->blocks().end - layout->blocks().first < 80,
          "bounded Qt window");
    if (expected >= 0)
      check(frame.row(expected), "requested block resident");
    check(bar->value() == layout->scroll(), "scroll coordinates agree");
    for (const auto &row : frame.rows) {
      const auto b = doc->findBlockByNumber(row.number);
      check(b.layout()->lineCount() > 0, "Qt receives active line boxes");
      for (int i = 0; i < b.layout()->lineCount(); ++i) {
        const auto line = b.layout()->lineAt(i);
        QTextCursor c(b);
        c.setPosition(b.position() + line.textStart() + line.textLength()/2);
        const auto rect = edit.cursorRect(c);
        if (frame.viewport.contains(rect.center()))
          check(edit.cursorForPosition(rect.center()).position() == c.position() &&
                surface.hit(rect.center()).position() == c.position(), "native and viewpoint hit agree");
      }
    }
    const auto inactive = frame.blocks.first ? doc->begin() : doc->lastBlock();
    const int builds = layout->measuredCount();
    const auto band = surface.estimate(inactive.blockNumber());
    check(band && band->bottom > band->top && !surface.estimate(-1) && !surface.estimate(last+1) &&
          !surface.read(frame, inactive.blockNumber()), "offscreen estimates have no rendering authority");
    check(inactive.layout()->lineCount() == 0 && surface.caret(QTextCursor(inactive)).isEmpty() &&
          layout->blockBoundingRect(inactive).isEmpty() && builds == layout->measuredCount(),
          "no passive layout beyond visible leaves");
    const auto image = edit.viewport()->grab().toImage();
    int ink = 0;
    for (int y = 0; y < image.height(); ++y)
      for (int x = 0; x < image.width(); ++x)
        ink += image.pixelColor(x,y) != edit.palette().base().color();
    check(ink > 100, "viewport must contain text");
    check(revision == doc->revision() && !doc->isUndoAvailable(), "geometry has no edit authority");
  };
  check(surface.seek(0), "initial covering");
  verify(0);
  const auto previousFrame = surface.prepare();
  check(layout->reproject(edit.viewport()->size()) && !surface.read(previousFrame, 0) &&
        surface.precision(0) != Rendering::Viewpoint::Precision::Visible,
        "same-offset geometry republication invalidates the old grant");
  const auto pinned = doc->findBlockByNumber(last/2);
  {
    // Give the measured first line a fractional bearing independent of
    // installed fonts. Neither it nor the screen anchor is a caret pixel.
    constexpr qreal bearing = 0.25, screenY = 30.625;
    Rendering::FlowStyle fractional;
    fractional.align = [](const QTextBlock &block) {
      if (!block.layout()->lineCount()) return;
      auto first = block.layout()->lineAt(0);
      first.setPosition({first.x(), bearing});
    };
    surface.styleWindow(std::move(fractional));
    QTextCursor anchor(pinned);
    check(surface.pin(anchor.position(), screenY), "pin a fractional visual line");
    const int track = bar->value();
    for (int height : {390, 430, 390, 430}) {
      const auto y = surface.lineTop(anchor);
      check(y && *y == screenY, "fractional screen anchor was rounded");
      edit.resize(edit.width(), height);
      check(surface.pin(anchor.position(), *y, track), "restore a fractional line after resize");
      check(bar->value() == track &&
            layout->blockBoundingRect(pinned).top() - track == screenY - bearing,
            "height-only resize moved the projected block");
    }
    surface.styleWindow({});
    check(surface.reproject(), "restore default line metrics");
  }
  check(surface.pin(pinned.position()+10, 30), "middle pin");
  verify(last/2);
  const auto old = edit.cursorRect(QTextCursor(pinned)).top();
  for (int width : {540, 770, 640}) {
    edit.resize(width, 430);
    check(surface.pin(pinned.position()+10, 30), "pin after rewrap");
    verify(last/2);
    check(qAbs(edit.cursorRect(QTextCursor(pinned)).top()-old) <= 1, "pin screen displacement");
  }
  for (double fraction : {0.75, 0.4, 0.1, 0.9, 0.3}) {
    check(surface.seek(qRound(bar->maximum()*fraction)), "random scrollbar jump");
    verify(-1);
  }
  edit.selectAll();
  check(surface.selection().endpoints().ordered().length() == doc->characterCount()-1,
        "all text selectable without full layout");
  check(surface.seek(0), "scroll back to origin");
  verify(0);
  check(surface.selection().endpoints().ordered().length() == doc->characterCount()-1,
        "scroll preserves whole selection");
  // Insert well before the window, then leave it. The old live Qt lines
  // moved by the edit and must still be evicted by their new numbers.
  check(surface.pin(pinned.position()+5, 30), "pin before distant insert");
  const auto previous = layout->blocks();
  QTextCursor noChange(doc);
  noChange.beginEditBlock();
  noChange.endEditBlock();
  check(surface.pin(pinned.position()+5, 30), "empty transaction cannot disable layout");
  const auto grant = surface.prepare();
  LayoutTrace::Sample work;
  QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
  QTextCursor(doc).insertText(QStringLiteral("新增段落\n").repeated(300));
  check(!surface.current(grant) && layout->current() && surface.seek(0), "rebind after distant insert");
  for (int n = previous.first; n < previous.end; ++n)
    check(!doc->findBlockByNumber(n+300).layout()->lineCount(), "shifted stale lines evicted");
  check(!work.partitions && !work.clones && work.leaves < 80, "distant insertion uses the existing index");

  Rendering::Viewpoint peer(edit);
  const auto first = surface.prepare();
  const auto other = peer.prepare();
  surface.styleWindow({});
  check(surface.current(first) && peer.current(other), "unchanged style keeps its measured window");
  Rendering::FlowStyle style;
  style.factor = 1.5;
  surface.styleWindow(style);
  check(!surface.current(first) && !peer.current(other) && !peer.read(peer.prepare(), 0),
        "pending style revokes shared geometry until it is republished");
  check(surface.reproject(), "publish new metrics");
  const auto projected = surface.prepare();
  check(surface.current(projected), "reprojected frame");
  auto font = doc->defaultFont();
  font.setPointSizeF(QFontInfo(font).pointSizeF()+7);
  doc->setDefaultFont(font);
  check(!surface.current(projected) && !surface.read(surface.prepare(), 0),
        "new frame cannot reuse lines measured with an old font");
  check(surface.seek(0), "remeasure after default font change");
  const auto resized = surface.prepare();
  check(surface.current(resized), "font change recovers after remeasurement");
  auto option = doc->defaultTextOption();
  option.setAlignment(Qt::AlignRight);
  doc->setDefaultTextOption(option);
  check(!surface.current(resized) && !layout->current() && surface.seek(0),
        "projected defaults require fresh lines even at the same revision");
  const auto remeasured = surface.prepare();
  check(surface.current(remeasured), "new projection after options change");
  doc->setDocumentLayout(nullptr);
  check(!surface.current(remeasured) && surface.precision(0) == Rendering::Viewpoint::Precision::Estimate,
        "native layout cannot adopt a projected frame");
}

static void readingFrames(QApplication &app) {
  QTextEdit edit;
  edit.setPlainText(QStringLiteral("Heading\n水"));
  auto *doc = edit.document();
  auto word = doc->find(QStringLiteral("水"));
  Ruby::apply(word, {QStringLiteral("みず"), {}});
  auto format = Rendering::Render::lineGrid(word.blockFormat(), edit.fontMetrics().height(), 125);
  format.setProperty(Ruby::Rows, QVariant::fromValue(QList<Ruby::Row>{}));
  word.setBlockFormat(format);
  edit.show();
  app.processEvents();
  Ruby::arrange(doc, word.block(), {});
  Rendering::Viewpoint view(edit), peer(edit);
  auto draws = [&](const Rendering::Viewpoint::Frame &frame) {
    QImage blank(edit.viewport()->size(), QImage::Format_ARGB32_Premultiplied);
    blank.fill(Qt::transparent);
    auto output = blank;
    QPainter painter(&output);
    view.drawReadings(painter, frame);
    painter.end();
    return output != blank;
  };
  const auto frame = view.prepare();
  check(draws(frame) && !draws(peer.prepare()), "only the owning frame can draw readings");
  edit.selectAll();
  check(!draws(frame), "stale readings cannot paint");
  check(view.rowStep(word.block()) > 0 && !peer.rowStep(QTextBlock()), "only valid rows have a step");
  QTextEdit another;
  check(!Rendering::Viewpoint(another).rowStep(word.block()), "foreign blocks cannot supply geometry");
}

static void imageSources(QApplication &app) {
  QTemporaryDir dir;
  const auto file = dir.filePath("viewpoint-original.png");
  QImage input(320, 240, QImage::Format_RGB32);
  for (int y = 0; y < input.height(); ++y)
    for (int x = 0; x < input.width(); ++x)
      input.setPixel(x, y, qRgb(x % 256, y, ((x+y) & 1) * 255));
  check(input.save(file), "local image fixture");

  Rendering::Render::Images images;
  const auto original = images.forDisplay(0, 0, file, {}, input.size());
  check(!original.isNull() && images.bytes() == original.sizeInBytes(), "native image has one owner");
  const auto first = images.forDisplay(0, 0, file, {}, {32, 24});
  const auto other = images.forDisplay(0, 1, file, {}, {64, 48});
  check(images.bytes() == original.sizeInBytes() + first.sizeInBytes() + other.sizeInBytes(),
        "two positions share one original and keep their own reductions");
  const auto resized = images.forDisplay(0, 0, file, {}, {233, 177});
  check(resized == original.scaled(233, 177, Qt::IgnoreAspectRatio, Qt::SmoothTransformation),
        "always resample the original");
  check(images.forDisplay(0, 1, file, {}, other.size()).cacheKey() == other.cacheKey(),
        "other display size survives");
  check(images.forDisplay(1, 0, file, {}, {640, 480}).cacheKey() == original.cacheKey(),
        "enlargement shares the same decode");
  images.retain([](int block, int) { return block == 1; });
  check(images.bytes() == original.sizeInBytes(), "visible duplicate keeps original");
  images.retain([](int, int) { return false; });
  check(!images.bytes(), "last visible occurrence releases original");

  // The budget applies even if all pictures share one visible paragraph.
  // Keep their current reductions usable after the decoded pool fills.
  QImage sheet(1600, 1024, QImage::Format_RGB32);
  QList<QString> paths;
  QList<qint64> keys;
  for (int i = 0; i < 8; ++i) {
    sheet.fill(QColor::fromHsv(i * 35, 255, 230));
    const auto path = dir.filePath(QString::number(i) + ".png");
    check(sheet.save(path), "contact sheet fixture");
    paths.append(path);
    auto tile = images.forDisplay(0, i, path, {}, {50, 32});
    keys.append(tile.cacheKey());
  }
  check(images.bytes() <= 48 * 1024 * 1024, "bounded visible image cache");
  for (int i = 0; i < paths.size(); ++i)
    check(images.forDisplay(0, i, paths[i], {}, {50, 32}).cacheKey() == keys[i],
          "decode pressure preserves displayed pixels");
  images.clear();

  int updates = 0;
  images.requestRepaint([&](const QRegion &) { ++updates; });
  bool pending = false;
  images.forDisplay(0, 0, paths.first(), {}, {50, 32}, &pending);
  check(pending, "interactive image miss queued");
  images.clear();
  check(QTest::qWaitFor([&] { return updates > 0; }) && !images.bytes(),
        "stale decode cannot repopulate detached view");
  // Keep the first file in view at a different position, then give the
  // pending position to a second image before the event loop delivers it.
  const int beforeReply = updates;
  images.forDisplay(1, 3, paths.first(), {}, {50, 32}, &pending);
  check(pending, "queued reduction before a slot change");
  images.forDisplay(1, 4, paths.first(), {}, {100, 64});
  const auto replacement = images.forDisplay(1, 3, paths.last(), {}, {50, 32});
  check(QTest::qWaitFor([&] { return updates > beforeReply; }), "old file reply delivered");
  const bool sameOwner = images.forDisplay(1, 3, paths.last(), {}, {50, 32}).cacheKey() ==
                         replacement.cacheKey();
  images.clear();
  // Measuring a row can synchronously install a new view. No iterator
  // or removal from the old measurement may affect the replacement.
  images.forDisplay(2, 5, {}, input, {80, 60});
  qint64 liveKey = 0;
  images.retain([&](int block, int offset) {
    images.clear();
    liveKey = images.forDisplay(block, offset, {}, input, {40, 30}).cacheKey();
    return false;
  });
  check(liveKey && images.forDisplay(2, 5, {}, input, {40, 30}).cacheKey() == liveKey,
        "an interrupted visibility walk evicted the newer frame");
  check(sameOwner, "an old request evicted the replacement at the same position");
  const auto additional = images.forDisplay(2, 6, {}, input, {37, 22}).cacheKey();
  check(!images.retain([](int, int) { return false; }, [] { return false; }) &&
        images.forDisplay(2, 5, {}, input, {40, 30}).cacheKey() == liveKey &&
        images.forDisplay(2, 6, {}, input, {37, 22}).cacheKey() == additional,
        "a lost frame must leave ALL previously visited positions intact");
  check(!images.retain([](int, int) { return false; }, [&] {
          images.retain([](int, int) { return true; });
          return true;
        }) && images.forDisplay(2, 6, {}, input, {37, 22}).cacheKey() == additional,
        "a nested frame in the final geometry check supersedes the old visibility walk");
  images.clear();
  auto settled = [&](QSize target) {
    QImage result;
    check(QTest::qWaitFor([&] {
      result = images.forDisplay(0, 0, paths.last(), {}, target, &pending);
      return !pending;
    }), "background image reaches its requested size");
    check(result.size() == target && result.pixelColor(0, 0) == sheet.pixelColor(0, 0),
          "current image and target after background decode");
  };
  settled({50, 32});
  const auto visible = [](int, int) { return true; };
  images.retain(visible);
  const auto exact = images.forDisplay(0, 0, paths.last(), {}, {125, 80}, &pending);
  check(!pending && exact.size() == QSize(125, 80), "resident image reaches its final size on first paint");
  settled({125, 80});
  images.forDisplay(0, 1, paths.last(), {}, {250, 160}, &pending);
  check(pending, "repeated occurrences share the frame's resampling budget");
  images.retain(visible);
  check(QTest::qWaitFor([&] {
    const auto result = images.forDisplay(0, 1, paths.last(), {}, {250, 160}, &pending);
    return !pending && result.size() == QSize(250, 160);
  }), "deferred resampling finishes");
  images.clear();

  QTextEdit edit;
  edit.resize(360, 240);
  auto *doc = edit.document();
  new DocumentImages(doc->documentLayout());
  doc->setBaseUrl(QUrl::fromLocalFile(dir.path() + "/"));
  QTextImageFormat image;
  image.setName(QFileInfo(file).fileName());
  image.setWidth(64);
  image.setHeight(48);
  QTextCursor(doc).insertImage(image);
  edit.show();
  app.processEvents();
  Rendering::Viewpoint view(edit);
  auto draw = [&](qreal factor) {
    const auto frame = view.prepare();
    QImage canvas(512, 384, QImage::Format_RGB32);
    canvas.fill(Qt::white);
    view.present(frame, [&] {
      QPainter paint(&canvas);
      paint.scale(factor, factor);
      doc->drawContents(&paint, frame.clip());
    }, [] {});
    return canvas.pixelColor(24, 24);
  };
  draw(1);
  const auto before = view.pixelBytes();
  check(before > original.sizeInBytes(), "display stores the original and reduction");
  edit.resize(460, 290);
  app.processEvents();
  (void)view.prepare();
  check(view.pixelBytes() >= original.sizeInBytes(), "resize retains original");
  draw(2);
  check(view.pixelBytes() > before, "display updates at new scale");
  view.invalidate();
  (void)view.prepare();
  check(view.pixelBytes() >= original.sizeInBytes(), "device change retains original");
  draw(1);
  check(view.pixelBytes() == before, "restore without stale sizes");
  input.fill(Qt::green);
  check(input.save(file) && draw(1) == Qt::green, "replaced file invalidates both images");
  QTextCursor cursor(doc);
  cursor.deleteChar();
  (void)view.prepare();
  check(!view.pixelBytes(), "removing image from visible paragraph releases pixels");
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  navigationContexts();
  estimatedObjects();
  structuralChanges();
  boundedRuns();
  boundedTable();
  publicationEdits();
  independentLayout(app);
  retainedFrames(app);
  readingFrames(app);
  imageSources(app);
  using View = Rendering::viewpoint;
  using P = View::Precision;
  QTextEdit edit, other;
  edit.resize(700,440);
  other.resize(700,440);
  const auto text = QStringLiteral("中文 mixed text，首段和末段不能混淆。\n").repeated(2000);
  edit.setPlainText(text);
  other.setPlainText(text);
  edit.show();
  other.show();
  app.processEvents();
  {
    Rendering::ViewportFlow flow;
    Rendering::FlowStyle style;
    style.deviceRatio = 1.25;
    flow.setStyle(style);
    flow.bind(edit.document(), 700);
    check(flow.cover(0, 0, {0, 440}), "initial DPI frame");
    const auto first = flow.row(0).owner;
    style.bottom = 170;
    flow.setStyle(style);
    flow.bind(edit.document(), 700);
    check(flow.cover(0, 0, {0, 300}) && flow.row(0).owner == first,
          "height change reused the first visible paragraph");
    const auto previousWidth = first->width();
    for (int width : {190, 590, 230, 700}) {
      LayoutTrace::Sample change;
      {
        QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &change);
        flow.bind(edit.document(), width);
        check(flow.cover(0, 0, {0, 300}), "width-only cover");
      }
      check(change.rewraps && !change.partitions && flow.row(0).owner != first &&
            first->width() == previousWidth, "reuse private projections, preserve outstanding leases");
      Rendering::ViewportFlow reference;
      reference.setStyle(style);
      reference.bind(edit.document(), width);
      check(reference.cover(0, 0, {0, 300}), "cold width reference");
      const auto span = flow.blocks();
      check(span.end == reference.blocks().end, "rewrap coverage");
      for (int n = span.first; n < span.end; ++n) {
        const auto row = flow.row(n), fresh = reference.row(n);
        check(row.box == fresh.box && row.lines->lineCount() == fresh.lines->lineCount() &&
              row.lines->formats() == fresh.lines->formats(), "reused geometry matches fresh width");
        for (int line = 0; line < row.lines->lineCount(); ++line) {
          const auto a = row.lines->lineAt(line), b = fresh.lines->lineAt(line);
          check(a.position() == b.position() && a.textLength() == b.textLength() &&
                a.naturalTextWidth() == b.naturalTextWidth(), "no stale width-dependent lines");
        }
      }
    }
    for (qreal scale : {1.375, 1.75, 1.5, 2., 1.25}) {
      const auto prior = flow.row(0).owner;
      style.deviceRatio = scale;
      flow.setStyle(style);
      flow.bind(edit.document(), 700);
      check(flow.cover(0, 0, {0, 300}) && flow.row(0).owner != prior &&
            flow.residentCount() < 40 && !flow.row(1999).lines, "DPR change at fixed logical width");
    }
  }
  View view(edit), independent(other), same(edit);
  const auto prior = view.prepare();
  const auto peer = same.prepare();
  const auto second = independent.prepare();
  check(view.current(prior) && independent.current(second) && !view.current(second) &&
        same.current(peer) && !same.read(prior, 0) && !view.read(peer, 0), "view identity");
  const auto initial = view.prepare();
  auto copy = initial;
  check(copy.rows.first().number == 0 && view.current(copy) && !view.read(prior, 0),
        "reading a copy preserves identity, preparing a new frame replaces it");
  check(!initial.rows.isEmpty() && initial.rows.size() < 80 && view.precision(0) == P::Visible &&
        view.precision(1800) == P::Estimate, "resident set is bounded by the viewport");
  auto *bar = edit.verticalScrollBar();
  const auto row = view.read(initial, 0);
  check(row && row->read() == edit.document()->begin().text() &&
        !view.read(initial, -1) && !view.read(copy, 1800) && !view.read(second, 0),
        "only the owning viewport can issue one visible row");
  const auto topCursor = edit.textCursor();
  view.scrollTo(bar->maximum()/2);
  check(!view.current(initial) && !view.read(initial, 0), "scroll invalidates old frame");
  view.scrollTo(0);
  check(!view.read(copy, 0) && view.precision(0) != P::Visible, "scrolling back does not revive a frame");
  view.scrollTo(bar->maximum()/2);
  const auto middle = view.prepare();
  check(view.current(middle) && view.precision(0) == P::Geometry &&
        view.precision(1900) == P::Estimate && view.precision(middle.rows.first().number) == P::Visible,
        "leaving screen evicts visible data, retains measured height");
  check(view.caret(topCursor).top() < 0 && view.precision(0) != P::Visible, "old caret stays offscreen");
  for (const auto &row : middle.rows) {
    const auto block = edit.document()->findBlockByNumber(row.number);
    check(row.bounds == edit.document()->documentLayout()->blockBoundingRect(block), "exact Qt bounds");
    QTextCursor c(block);
    c.movePosition(QTextCursor::Right, QTextCursor::MoveAnchor, 3);
    const auto point = view.caret(c).center();
    if (middle.viewport.contains(point))
      check(view.hit(point).position() == c.position(), "cursor round trip");
  }
  int phases = 0;
  view.present(initial, [&] { ++phases; }, [&] { ++phases; });
  check(!phases, "discard stale frame");
  view.present(middle, [&] { ++phases; view.scrollTo(0); }, [&] { ++phases; });
  check(phases == 1, "do not mix overlay and body generations");
  const auto overlayFrame = view.prepare();
  view.present(overlayFrame, [&] { ++phases; }, [&] { ++phases; view.scrollTo(bar->maximum()/2); });
  check(phases == 3 && !view.current(overlayFrame), "an overlay can revoke its own frame");
  view.scrollTo(0);
  const auto beforeResize = view.prepare();
  edit.resize(520, 410);
  check(!view.current(beforeResize) && view.precision(0) == P::Estimate, "width invalidates measurements");
  const auto beforeSelection = view.prepare();
  edit.selectAll();
  check(!view.current(beforeSelection) && !view.read(beforeSelection, 0) && view.precision(0) != P::Visible,
        "selection invalidates pending overlay");
  edit.setTextCursor(topCursor);
  check(!view.current(beforeSelection), "returning the cursor cannot revive a frame");
  edit.selectAll();
  const auto selected = view.prepare();
  check(!view.read(selected, 1800), "select all cannot expand a render grant");
  const auto selection = view.selection();
  check(selection.endpoints().ordered().length() == text.size(), "selection does not depend on residency");
  QTextCursor(edit.document()).insertText("新文\n");
  check(!view.current(selected) && !selection.current(edit.document()), "edit invalidates frame and offsets");
  const auto beforeFont = view.prepare();
  auto font = edit.document()->defaultFont();
  font.setPointSizeF(QFontInfo(font).pointSizeF()+5);
  edit.document()->setDefaultFont(font);
  check(!view.current(beforeFont) && view.precision(0) == P::Estimate, "font invalidates native measurements");
  const auto beforeWrap = view.prepare();
  auto option = edit.document()->defaultTextOption();
  option.setWrapMode(QTextOption::NoWrap);
  edit.document()->setDefaultTextOption(option);
  check(!view.current(beforeWrap), "relayout without an edit invalidates native boxes");
  auto *layout = edit.document()->documentLayout();
  auto *originalDevice = layout->paintDevice();
  const auto beforeDevice = view.prepare();
  QImage device(10, 10, QImage::Format_RGB32);
  device.setDevicePixelRatio(2.);
  layout->setPaintDevice(&device);
  check(!view.current(beforeDevice) && view.precision(0) == P::Estimate,
        "paint device changes invalidate measurements independently of the viewport size");
  layout->setPaintDevice(originalDevice);
  const auto beforeReplacement = view.prepare();
  edit.setDocument(new QTextDocument(&edit));
  check(!view.current(beforeReplacement) && view.precision(0) == P::Estimate && independent.current(second),
        "document replacement cannot leak across windows");
  struct SourceLayout final : QPlainTextDocumentLayout {
    using QPlainTextDocumentLayout::QPlainTextDocumentLayout;
    mutable int boxes = 0;
    QRectF blockBoundingRect(const QTextBlock &block) const override {
      ++boxes;
      return QPlainTextDocumentLayout::blockBoundingRect(block);
    }
  };
  struct PlainView final : QPlainTextEdit {
    QPointF layoutOrigin(const QTextBlock &b) const {
      return blockBoundingGeometry(b).topLeft() + contentOffset();
    }
  } raw;
  raw.resize(430, 610);
  auto *plain = new QTextDocument(&raw);
  auto *sourceLayout = new SourceLayout(plain);
  plain->setDocumentLayout(sourceLayout);
  raw.setDocument(plain);
  plain->setDocumentMargin(3.625);
  raw.setPlainText((QStringLiteral("中文 mixed text ").repeated(9) +
                    QStringLiteral("\n\nשלום עולם\n\tshort line\n")).repeated(100));
  raw.show();
  app.processEvents();
  View source(raw, [&](const QTextBlock &b) { return raw.layoutOrigin(b); });
  const auto sourceFrame = [&](bool linear) {
    // Let Qt resolve newly wrapped lines and adjust the scrollbar before
    // counting how many times prepare() visits the same laid-out rows.
    if (linear) source.visibleBlocks();
    sourceLayout->boxes = 0;
    const auto frame = source.prepare();
    check(source.current(frame) && !frame.rows.isEmpty(), "source frame");
    if (linear)
      check(sourceLayout->boxes <= 3*frame.rows.size()+8, "source frame walked its prefix repeatedly");
    for (const auto &row : frame.rows) {
      const auto block = plain->findBlockByNumber(row.number);
      check(row.bounds == QRectF(raw.cursorRect(QTextCursor(block))).translated(frame.offset),
            "source row differs from the native caret rectangle");
      check(row.origin == raw.layoutOrigin(block) + frame.offset,
            "source glyphs must retain the exact floating-point block origin");
    }
    return frame;
  };
  const auto firstSource = sourceFrame(true);
  for (int line : {1, 8, 31, 4, 0}) {
    source.scrollTo(line);
    sourceFrame(true);
  }
  check(!source.current(firstSource), "returning to the source top cannot revive a frame");
  raw.setLineWrapMode(QPlainTextEdit::NoWrap);
  source.scrollAcross(37);
  raw.setCursorWidth(0);
  sourceFrame(true);
  raw.setFocus();
  QInputMethodEvent composing(QStringLiteral("仮名"), {{QInputMethodEvent::Cursor, 1, 1, {}}});
  QApplication::sendEvent(&raw, &composing);
  sourceFrame(false);
  QInputMethodEvent cancel;
  QApplication::sendEvent(&raw, &cancel);
  raw.hide();
  sourceFrame(false);
  raw.show();
  app.processEvents();
  raw.setOverwriteMode(true);
  const auto rawFrame = sourceFrame(false);
  raw.setFont(font);
  check(!source.current(rawFrame) && source.precision(0) == P::Estimate, "source font invalidates frame");
  QTextEdit illustrated;
  illustrated.resize(360, 240);
  auto *doc = illustrated.document();
  new DocumentImages(doc->documentLayout());
  QImage large(640, 640, QImage::Format_ARGB32_Premultiplied);
  large.fill(Qt::red);
  const QUrl url("memory:test");
  doc->addResource(QTextDocument::ImageResource, url, large);
  QTextCursor insert(doc);
  QTextImageFormat img;
  img.setName(url.toString());
  img.setWidth(64);
  img.setHeight(64);
  constexpr int opaque = QTextFormat::UserProperty + 3000;
  img.setProperty(opaque, QVariant::fromValue(static_cast<QObject *>(doc)));
  insert.insertImage(img);
  insert.insertText(QStringLiteral("\nnormal paragraph").repeated(200));
  illustrated.setTextCursor(QTextCursor(doc));
  illustrated.show();
  app.processEvents();
  View pictures(illustrated);
  auto visible = pictures.prepare();
  const auto snapshot = pictures.read(visible, 0);
  check(snapshot && snapshot->objects().size() == 1 &&
        snapshot->objects().first().format.name() == img.name() &&
        snapshot->objects().first().format.width() == img.width() &&
        !snapshot->objects().first().format.hasProperty(opaque) &&
        doc->begin().begin().fragment().charFormat().property(opaque).value<QObject *>() == doc,
        "an image snapshot drops mutable Qt aliases without touching the original");
  QImage target(360, 240, QImage::Format_ARGB32_Premultiplied);
  target.fill(Qt::white);
  auto paintAtScale = [&](qreal factor) {
    pictures.present(visible, [&] {
      QPainter p(&target);
      p.scale(factor, factor);
      doc->drawContents(&p, visible.clip());
    }, [] {});
  };
  paintAtScale(1);
  check(target.pixelColor(20,20) == Qt::red, "first image must paint at native coordinates");
  check(pictures.pixelBytes() > 0 &&
        pictures.pixelBytes() <= 16*1024*1024 && !independent.pixelBytes(), "view owns reduced pixels");
  const auto oneSize = pictures.pixelBytes();
  paintAtScale(2);
  check(pictures.pixelBytes() > oneSize, "higher resolution replaces the previous pixels");
  paintAtScale(1);
  check(pictures.pixelBytes() == oneSize, "returning to the original scale leaves no stale resolutions");
  auto *scroll = illustrated.verticalScrollBar();
  pictures.scrollTo(scroll->maximum());
  pictures.prepare();
  check(!pictures.pixelBytes(), "evict offscreen pixels");
  return 0;
}
} // namespace viewpoint_probe
