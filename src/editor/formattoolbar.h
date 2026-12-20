#pragma once
#include <QtWidgets>

// Keep the original action widgets (including split buttons and editable
// combos) in one dockable toolbar. Only take over geometry while wrapping.
class FormatToolBar final : public QToolBar {
  QToolButton *more = nullptr;
  QList<QAction *> overflow;
  bool arranging = false, wrapped = false;

  void arrange() {
    if (arranging || !isVisible())
      return;
    QScopedValueRollback<bool> guard(arranging, true);
    const auto natural = QToolBar::sizeHint();
    // Context bars may temporarily borrow part of this row. Entering a
    // formula must not change the document viewport height under the caret.
    const bool wrap = !isFloating() && orientation() == Qt::Horizontal &&
                      window()->contentsRect().width() < natural.width();
    if (!wrap) {
      if (wrapped) {
        wrapped = false;
        more->hide();
        setMinimumHeight(0);
        layout()->setEnabled(true);
        layout()->invalidate();
        layout()->activate();
      }
      return;
    }
    if (!more) {
      more = new QToolButton(this);
      more->setAutoRaise(true);
      more->setText("»");
      more->setToolTip("更多格式命令");
      connect(more, &QToolButton::clicked, this, [this] {
        auto *menu = new QMenu(this);
        menu->setAttribute(Qt::WA_DeleteOnClose);
        for (auto *action : std::as_const(overflow)) {
          if (auto *widget = qobject_cast<QWidgetAction *>(action)) {
            if (auto *button = qobject_cast<QAbstractButton *>(widget->defaultWidget())) {
              auto *proxy = menu->addAction(button->icon(), button->toolTip(), button, &QAbstractButton::click);
              proxy->setEnabled(button->isEnabled());
            }
          } else {
            menu->addAction(action);
          }
        }
        menu->popup(more->mapToGlobal(QPoint(0, more->height())));
      });
    }
    wrapped = true;
    layout()->setEnabled(false);
    if (auto *extension = findChild<QToolButton *>("qt_toolbar_ext_button", Qt::FindDirectChildrenOnly))
      extension->hide();
    const int margin = style()->pixelMetric(QStyle::PM_ToolBarItemMargin, nullptr, this) +
                       style()->pixelMetric(QStyle::PM_ToolBarFrameWidth, nullptr, this);
    const int space = style()->pixelMetric(QStyle::PM_ToolBarItemSpacing, nullptr, this);
    const int start = margin + (isMovable() ? style()->pixelMetric(QStyle::PM_ToolBarHandleExtent, nullptr, this) : 0);
    const int end = width() - margin;
    const int rowHeight = qMax(1, natural.height() - 2 * margin);
    setMinimumHeight(2 * (rowHeight + margin) + space);
    int x = start, row = 0;
    overflow.clear();
    const auto items = actions();
    for (auto *action : items) {
      QWidget *widget = widgetForAction(action);
      if (!widget)
        continue;
      if (!action->isVisible()) {
        widget->hide();
        continue;
      }
      const auto size = widget->sizeHint().expandedTo(widget->minimumSize()).boundedTo(widget->maximumSize());
      const int w = qMax(1, size.width());
      const int h = action->isSeparator() ? rowHeight : qBound(1, size.height(), rowHeight);
      if (!row && x + w > end) {
        row = 1;
        x = start;
      }
      if (action->isSeparator() && x == start) {
        widget->hide();
        continue;
      }
      if (!overflow.isEmpty() || (row && x + w + more->sizeHint().width() > end)) {
        widget->hide();
        overflow << action;
        continue;
      }
      widget->setGeometry(x, margin + row * (rowHeight + space) + (rowHeight - h) / 2, w, h);
      widget->show();
      x += w + space;
    }
    more->setGeometry(end - more->sizeHint().width(), margin + rowHeight + space,
                      more->sizeHint().width(), rowHeight);
    more->setVisible(!overflow.isEmpty());
  }
  bool event(QEvent *e) override {
    const bool handled = QToolBar::event(e);
    if (e->type() == QEvent::Resize || e->type() == QEvent::Show ||
        e->type() == QEvent::LayoutRequest || e->type() == QEvent::StyleChange)
      arrange();
    return handled;
  }
};
