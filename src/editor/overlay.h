#pragma once
#include "document/render.h"
#include <QPainter>
#include <QWidget>

namespace Rendering {
// Bind each pass to its priority at compile time. No dispatch table, sorting
// or heap-allocated callbacks on cursor blinks.
template<Overlay::Layer Id, class Draw>
class PaintOverlay final : public Overlay {
  Draw draw;
public:
  static constexpr Layer id = Id;
  static_assert(Id < Layer::Scroll, "Child widgets cannot be painted into the viewport");
  explicit PaintOverlay(Draw fn) : Overlay(Id), draw(std::move(fn)) {}
  void paint(QPainter &painter) const {
    painter.save();
    draw(painter);
    painter.restore();
  }
};

template<Overlay::Layer Id, class Draw>
auto pass(Draw draw) {
  return PaintOverlay<Id, Draw>(std::move(draw));
}

template<class... Passes>
void compose(QWidget *viewport, const QRegion &dirty, const Passes &...passes) {
  static_assert(Overlay::ordered({Passes::id...}), "Duplicate or out-of-order paint overlays");
  QPainter painter(viewport);
  painter.setClipRegion(dirty);
  (passes.paint(painter), ...);
}

// QWidget maintains sibling order across moves and hides. Insert just the
// newly shown child, including when its parent has not yet reached the screen.
template<class Base, Overlay::Layer Id>
class OverlayWidget : public Base, public Overlay {
  static_assert(Id >= Layer::Scroll, "A widget must stack above every paint pass");
public:
  template<class... Args>
  explicit OverlayWidget(Args &&...args)
      : Base(std::forward<Args>(args)...), Overlay(Id) {}

protected:
  void showEvent(QShowEvent *event) final {
    Base::showEvent(event);
    auto *parent = this->parentWidget();
    if (!parent)
      return;
    QWidget *above = nullptr;
    bool seen = false, misplaced = false;
    for (auto *child : parent->children()) {
      if (child == this) {
        seen = true;
        continue;
      }
      auto *other = dynamic_cast<Overlay *>(child);
      auto *widget = qobject_cast<QWidget *>(child);
      if (!other || !widget || widget->isHidden())
        continue;
      if (other->priority() > priority()) {
        if (!above)
          above = widget;
        misplaced |= !seen;
      } else if (other->priority() < priority()) {
        misplaced |= seen;
      }
    }
    if (misplaced) {
      if (above)
        this->stackUnder(above);
      else
        this->raise();
    }
  }
};
} // namespace Rendering
