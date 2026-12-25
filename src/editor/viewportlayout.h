#pragma once
#include "editor/viewportflow.h"
#include <QAbstractTextDocumentLayout>

namespace Rendering {
// Qt's own text control, keyboard navigation, input method and accessibility
// must see the very same lines as the painter. No viewport-relative position
// is ever written back to a QTextCursor or the logical document.
class ViewportLayout final : public QAbstractTextDocumentLayout {
  ViewportFlow flow;
  BlockRange installed{};
  QSize viewport;
  int offset = 0;
  double height = 0;
  bool ready = false;
  bool publishing = false;
  bool unsupported = false;
  QTextCursor anchor;
  int anchorY = 0;
  int pendingRevision = -1, pendingPos = 0, pendingAdded = 0;

  void release(BlockRange except = {}) {
    for (auto b = document()->findBlockByNumber(installed.first);
         b.isValid() && b.blockNumber() < installed.end; b = b.next()) {
      if (except.contains(b.blockNumber()))
        continue;
      b.clearLayout();
    }
    installed = {};
  }
  bool install() {
    const auto next = flow.blocks();
    if (next.first == next.end)
      return false;
    const double margin = flow.margin();
    const int scroll = qMax(0, qRound(flow.scrollOrigin()+margin));
    release(next);
    installed = next;
    for (auto b = document()->findBlockByNumber(next.first);
         b.isValid() && b.blockNumber() < next.end; b = b.next()) {
      const auto row = flow.row(b.blockNumber());
      const auto *exact = row.lines;
      if (!exact)
        return false;
      auto *native = b.layout();
      native->setTextOption(exact->textOption());
      const auto formats = flow.scaled() ? row.owner->displayFormats(b.blockNumber()) : exact->formats();
      if (formats != native->formats())
        native->setFormats(formats);
      native->setPosition(row.box.topLeft() + QPointF(0, scroll));
      native->beginLayout();
      bool matches = true;
      for (int i = 0; i < exact->lineCount(); ++i) {
        const auto measured = exact->lineAt(i);
        auto line = native->createLine();
        if (!line.isValid()) {
          matches = false;
          break;
        }
        line.setLeadingIncluded(true);
        line.setLineWidth(measured.width());
        line.setPosition(measured.position());
        if (line.textStart() != measured.textStart() || line.textLength() != measured.textLength() ||
            line.ascent() != measured.ascent()) {
          matches = false;
          break;
        }
      }
      native->endLayout();
      if (!matches)
        return false;
    }
    offset = scroll;
    const auto previous = height;
    height = qMax(double(viewport.height()), margin + flow.estimatedHeight());
    ready = true;
    const int pos = flow.hit({0, 0});
    anchor = QTextCursor(document());
    if (pos >= 0) {
      anchor.setPosition(pos);
      const auto row = flow.row(anchor.blockNumber());
      if (!row.lines)
        return false;
      const auto line = row.lines->lineForTextPosition(anchor.positionInBlock());
      if (!line.isValid())
        return false;
      anchorY = qRound(row.box.top()+line.y());
    } else {
      anchor = {};
    }
    if (height != previous)
      emit documentSizeChanged(documentSize());
    emit update();
    return true;
  }
  template<class Prepare> bool present(QSize size, Prepare prepare) {
    if (unsupported || publishing || size.isEmpty())
      return false;
    QScopedValueRollback<bool> guard(publishing, true);
    ready = false;
    viewport = size;
    flow.bind(document(), size.width());
    if (!prepare(Band{0, double(size.height())}) || !install()) {
      release();
      return false;
    }
    return true;
  }
protected:
  void documentChanged(int position, int, int added) override {
    if (publishing)
      return;
    // Qt marks preedit updates dirty without changing the document.
    // Keep its native composition until inputMethodEvent has finished.
    if (ready && flow.current()) {
      emit update();
      return;
    }
    const bool hadFrame = ready;
    ready = false;
    if (hadFrame) {
      // Qt has already moved the cursor with the edit. Rebind the local
      // structure synchronously, before the text control requests a caret.
      if (pendingRevision == document()->revision()) {
        position = pendingPos;
        added = pendingAdded;
      }
      pendingRevision = -1;
      if (flow.changed(position, added)) {
        if (offset && !anchor.isNull() ? pin(viewport, anchor.position(), anchorY) : seek(viewport, 0))
          return;
      }
      unsupported = true;
    }
    release();
    emit update();
  }
public:
  explicit ViewportLayout(QTextDocument *doc) : QAbstractTextDocumentLayout(doc) {}
  // contentsChange precedes documentChanged. Qt may include unrelated
  // layout format damage in the latter, even for a single character.
  void noteChange(int pos, int added) {
    pendingRevision = document()->revision();
    pendingPos = pos;
    pendingAdded = added;
  }
  bool current() const { return ready && flow.current(); }
  bool updating() const { return publishing; }
  void setStyle(FlowStyle style) { flow.setStyle(std::move(style)); }
  bool refreshComposition(int block) {
    if (!ready || publishing || !flow.refreshRow(block))
      return false;
    return offset && !anchor.isNull() ? pin(viewport, anchor.position(), anchorY) : seek(viewport, 0);
  }
  int step(int n) const {
    const auto row = flow.row(n);
    return row.owner ? row.owner->step(n) : 0;
  }
  int scroll() const { return offset; }
  int measuredCount() const { return flow.measuredCount(); }
  BlockRange blocks() const { return current() ? installed : BlockRange{}; }
  bool pin(QSize size, int position, qreal y) {
    return present(size, [&](Band band) { return flow.cover(position, y, band, true); });
  }
  bool seek(QSize size, int y, bool atEnd = false) {
    const int previousMax = qMax(0, qCeil(height)-viewport.height());
    const bool jump = current() && size == viewport && y > 0 && y < previousMax &&
                      qAbs(y-offset) >= viewport.height();
    return present(size, [&](Band band) {
      if (atEnd)
        return flow.end(band);
      if (!flow.seek(y-flow.margin(), band))
        return false;
      if (!jump)
        return true;
      // A long thumb jump requests a fraction of the track. Measuring
      // that destination changes the range itself. Resolve the same
      // fraction against the corrected range before exposing any pixels.
      // Small pixel scrolls and character anchors keep their own units.
      int range = previousMax;
      for (int pass = 0; pass < 3; ++pass) {
        const int next = qMax(0, qCeil(flow.margin()+flow.estimatedHeight())-size.height());
        if (next == range)
          break;
        range = next;
        const int target = qFloor((y+0.5)*range/previousMax);
        if (!flow.seek(target-flow.margin(), band))
          return false;
      }
      return true;
    });
  }
  QSizeF documentSize() const override { return {qreal(viewport.width()), height}; }
  int pageCount() const override { return 1; }
  QRectF frameBoundingRect(QTextFrame *frame) const override {
    return frame == document()->rootFrame() ? QRectF(QPointF(), documentSize()) : QRectF();
  }
  QRectF blockBoundingRect(const QTextBlock &b) const override {
    if (!current() || !b.isValid() || b.document() != document() || !installed.contains(b.blockNumber()))
      return {};
    return flow.row(b.blockNumber()).box.translated(0, offset);
  }
  int hitTest(const QPointF &point, Qt::HitTestAccuracy accuracy) const override {
    if (!current())
      return -1;
    const auto pos = flow.hit(point - QPointF(0, offset), accuracy);
    if (pos >= 0 || accuracy == Qt::ExactHit)
      return pos;
    if (!installed.first && point.y() <= blockBoundingRect(document()->begin()).top())
      return 0;
    if (installed.end == document()->blockCount())
      return document()->characterCount()-1;
    return -1;
  }
  void draw(QPainter *p, const PaintContext &context) override {
    if (!current())
      return;
    p->save();
    p->translate(0, offset);
    const auto clip = context.clip.isValid() ? context.clip.translated(0, -offset)
                                             : QRectF(QPointF(), QSizeF(viewport));
    flow.draw(p, context.palette, clip, context.selections, context.cursorPosition);
    p->restore();
  }
};
} // namespace Rendering
