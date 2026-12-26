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
    }
  }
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
  const auto pinned = doc->findBlockByNumber(last/2);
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
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  navigationContexts();
  structuralChanges();
  independentLayout(app);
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
    for (qreal scale : {1.375, 1.75, 1.5, 2., 1.25}) {
      const auto prior = flow.row(0).owner;
      style.deviceRatio = scale;
      flow.setStyle(style);
      flow.bind(edit.document(), 700);
      check(flow.cover(0, 0, {0, 300}) && flow.row(0).owner != prior &&
            flow.residentCount() < 40 && !flow.row(1999).lines, "DPR change at fixed logical width");
    }
  }
  View view(edit), independent(other);
  const auto initial = view.prepare();
  const auto second = independent.prepare();
  check(view.current(initial) && independent.current(second) && !view.current(second), "view identity");
  check(!initial.rows.isEmpty() && initial.rows.size() < 80 && view.precision(0) == P::Visible &&
        view.precision(1800) == P::Estimate, "resident set is bounded by the viewport");
  auto *bar = edit.verticalScrollBar();
  const auto topCursor = edit.textCursor();
  bar->setValue(bar->maximum()/2);
  check(!view.current(initial), "scroll invalidates old frame");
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
  view.present(middle, [&] { ++phases; bar->setValue(0); }, [&] { ++phases; });
  check(phases == 1, "do not mix overlay and body generations");
  auto frame = view.prepare();
  edit.resize(520, 410);
  check(!view.current(frame) && view.precision(0) == P::Estimate, "width invalidates measurements");
  frame = view.prepare();
  edit.selectAll();
  check(!view.current(frame), "selection invalidates pending overlay");
  frame = view.prepare();
  const auto selection = view.selection();
  check(selection.endpoints().ordered().length() == text.size(), "selection does not depend on residency");
  QTextCursor(edit.document()).insertText("新文\n");
  check(!view.current(frame) && !selection.current(edit.document()), "edit invalidates frame and offsets");
  frame = view.prepare();
  edit.setDocument(new QTextDocument(&edit));
  check(!view.current(frame) && view.precision(0) == P::Estimate && independent.current(second),
        "document replacement cannot leak across windows");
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
  insert.insertImage(img);
  insert.insertText(QStringLiteral("\nnormal paragraph").repeated(200));
  illustrated.setTextCursor(QTextCursor(doc));
  illustrated.show();
  app.processEvents();
  View pictures(illustrated);
  auto visible = pictures.prepare();
  QImage target(360, 240, QImage::Format_ARGB32_Premultiplied);
  target.fill(Qt::white);
  pictures.present(visible, [&] {
    QPainter p(&target);
    doc->drawContents(&p, visible.clip());
  }, [] {});
  check(target.pixelColor(20,20) == Qt::red, "first image must paint at native coordinates");
  check(pictures.pixelBytes() > 0 &&
        pictures.pixelBytes() <= 16*1024*1024 && !independent.pixelBytes(), "view owns reduced pixels");
  auto *scroll = illustrated.verticalScrollBar();
  scroll->setValue(scroll->maximum());
  pictures.prepare();
  check(!pictures.pixelBytes(), "evict offscreen pixels");
  return 0;
}
} // namespace viewpoint_probe
