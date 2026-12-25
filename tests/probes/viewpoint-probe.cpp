#include "tests/probe.h"
#include <QtTest/QTest>

namespace viewpoint_probe {
static void check(bool condition, const char *message) {
  if (!condition)
    qFatal("viewpoint: %s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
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
