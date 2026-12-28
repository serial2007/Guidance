#pragma once
#include <QtWidgets>

// A context group occupies a slot in the format row only while active.
class ContextToolBar final : public QToolBar {
  QAction *slot = nullptr;
  bool event(QEvent *event) override {
    const bool handled = QToolBar::event(event);
    // A language change resizes an existing group without toggling its
    // parent action. During manual layout Qt no longer propagates that
    // size change, even when the group could now leave overflow.
    if (event->type() == QEvent::ActionChanged && slot && slot->isVisible()) {
      auto *bar = parentWidget();
      if (bar && bar->layout() && !bar->layout()->isEnabled())
        QCoreApplication::postEvent(bar, new QEvent(QEvent::LayoutRequest));
    }
    return handled;
  }
public:
  void attach(QToolBar *bar) {
    setMovable(false);
    setFloatable(false);
    // The format row already supplies the frame and padding. A second
    // toolbar frame would move the document whenever this group appears.
    setStyleSheet("QToolBar { border: none; margin: 0; padding: 0; }");
    setIconSize(bar->iconSize());
    setSizePolicy(QSizePolicy::Fixed, QSizePolicy::Fixed);
    slot = bar->addWidget(this);
    slot->setVisible(false);
  }
  void setActive(bool active) {
    if (slot && slot->isVisible() != active) {
      slot->setVisible(active);
      if (!active)
        hide();
    }
  }
};

// Keep the original action widgets (including split buttons and editable
// combos) in one dockable toolbar. Only take over geometry while wrapping.
class FlowToolBar final : public QToolBar {
  QToolButton *more = nullptr;
  QList<QAction *> overflow;
  bool arranging = false, wrapped = false;
  bool indivisible = false;
  int rowLimit = 1, requestedRows = 1;
  QRect rowBackground;

public:
  using QToolBar::QToolBar;
  // Custom widgets such as the zoom editor have no native overflow action.
  // Reserve their entire group before Qt distributes space to adjacent bars.
  void keepTogether() { indivisible = true; }
  QSize minimumSizeHint() const override {
    return indivisible ? sizeHint() : QToolBar::minimumSizeHint();
  }
  void setRowLimit(int limit, int available = 3) {
    requestedRows = qBound(1, limit, 3);
    const auto next = qMin(requestedRows, available);
    if (next == rowLimit)
      return;
    rowLimit = next;
    arrange();
    updateGeometry();
  }
  int maximumRows() const { return requestedRows; }
  void setRowBackground(const QRect &area) {
    const auto local = area.isEmpty() ? QRect() : area.translated(-pos());
    if (rowBackground != local) {
      rowBackground = local;
      syncStaticPanel();
      update();
    }
  }

private:
  // Qt can retain an opaque, top-left anchored widget across backing-store
  // resizes. Only the native horizontal Windows dock has this paint contract.
  bool canRetainPanel() const {
#ifdef Q_OS_WIN
    if (isFloating() || orientation() != Qt::Horizontal || isRightToLeft() ||
        !rowBackground.isEmpty() || !qobject_cast<QMainWindow *>(parentWidget()) ||
        parentWidget() != window() || style() != QApplication::style() ||
        testAttribute(Qt::WA_StyleSheet) || window()->testAttribute(Qt::WA_TranslucentBackground) ||
        window()->testAttribute(Qt::WA_StyledBackground) || QGuiApplication::platformName() != "windows")
      return false;
    const auto brush = window()->palette().window();
    const auto name = QLatin1StringView(style()->metaObject()->className());
    return brush.style() == Qt::SolidPattern && brush.isOpaque() &&
           (name == "QWindows11Style" || name == "QWindowsVistaStyle" || name == "QWindowsStyle");
#else
    return false;
#endif
  }
  void syncStaticPanel() {
    const bool retain = canRetainPanel();
    if (retain == testAttribute(Qt::WA_StaticContents)) return;
    setAttribute(Qt::WA_StaticContents, retain);
    setAttribute(Qt::WA_OpaquePaintEvent, retain);
    update();
  }
  void paintEvent(QPaintEvent *event) override {
    if (testAttribute(Qt::WA_StaticContents)) {
      // With opaque painting Qt no longer propagates the window background
      // through gaps between buttons. The system clip limits this to damage.
      QPainter painter(this);
      painter.fillRect(rect(), window()->palette().window());
    }
    if (rowBackground.isEmpty() || isFloating() || orientation() != Qt::Horizontal)
      return QToolBar::paintEvent(event);
    // Each dock paints its slice of the same native panel.
    QStyleOptionToolBar option;
    initStyleOption(&option);
    QStylePainter painter(this);
    auto panel = option;
    panel.rect = rowBackground;
    panel.positionWithinLine = QStyleOptionToolBar::OnlyOne;
    painter.drawControl(QStyle::CE_ToolBar, panel);
    if (option.features.testFlag(QStyleOptionToolBar::Movable)) {
      // Only the leading grip continues across automatic row breaks.
      const bool leading = isRightToLeft() ? rect().right() == rowBackground.right()
                                           : rect().left() == rowBackground.left();
      if (leading) {
        painter.translate(rowBackground.topLeft());
        option.rect.setSize(rowBackground.size());
      }
      option.rect = style()->subElementRect(QStyle::SE_ToolBarHandle, &option, this);
      painter.drawPrimitive(QStyle::PE_IndicatorToolBarHandle, option);
    }
  }

  void reserveExtensionSpace() {
    // Qt can drop just the last item to fit the overflow button. A narrower
    // separator would leave too little room for the fixed-width controls.
    QStyleOptionToolBar option;
    initStyleOption(&option);
    const int extent = style()->pixelMetric(QStyle::PM_ToolBarExtensionExtent, &option, this);
    for (auto *action : actions())
      if (action->isSeparator())
        if (auto *separator = widgetForAction(action))
          separator->setMinimumSize(extent, extent);
  }

  void arrange() {
    if (arranging || !isVisible())
      return;
    QScopedValueRollback<bool> guard(arranging, true);
    const auto natural = QToolBar::sizeHint();
    const bool constrained = !isFloating() && orientation() == Qt::Horizontal &&
                             (width() < natural.width() || height() > natural.height() * 3 / 2);
    auto items = actions();
    QList<QAction *> groups;
    if (constrained)
      for (auto *action : std::as_const(items))
        if (action->isVisible() && dynamic_cast<ContextToolBar *>(widgetForAction(action)))
          groups.append(action);
    // Native overflow hides a whole QWidgetAction, including the language
    // selector. A single row needs the same group priority as wrapped rows.
    const bool wrap = constrained && (rowLimit > 1 || !groups.isEmpty());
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
      more->setToolTip("更多命令");
      connect(more, &QToolButton::clicked, this, [this] {
        auto *menu = new QMenu(this);
        menu->setAttribute(Qt::WA_DeleteOnClose);
        for (auto *action : std::as_const(overflow)) {
          if (auto *widget = qobject_cast<QWidgetAction *>(action)) {
            if (auto *group = qobject_cast<QToolBar *>(widget->defaultWidget())) {
              menu->addActions(group->actions());
            } else if (auto *button = qobject_cast<QAbstractButton *>(widget->defaultWidget())) {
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
    const int moreWidth = more->sizeHint().width();
    int x = start, row = 0;
    overflow.clear();
    // A selection can activate extra commands while the mouse is down.
    // Only permanent commands may grow the toolbar and move the viewport.
    // When tight, keep the contextual group ahead of overflowable buttons.
    int rows = rowLimit;
    const auto itemSize = [](QWidget *widget) {
      return widget->sizeHint().expandedTo(widget->minimumSize()).boundedTo(widget->maximumSize());
    };
    if (!groups.isEmpty()) {
      for (auto *group : groups) items.removeOne(group);
      rows = 1;
      int used = start;
      for (auto *action : std::as_const(items)) {
        auto *widget = widgetForAction(action);
        if (!widget || !action->isVisible()) continue;
        const int w = qMax(1, itemSize(widget).width());
        if (rows < rowLimit && used != start && used + w > end) {
          ++rows;
          used = start;
        }
        if (!action->isSeparator() || used != start)
          used += w + space;
      }
      auto at = std::find_if(items.cbegin(), items.cend(), [](QAction *action) {
        return !qobject_cast<QWidgetAction *>(action);
      }) - items.cbegin();
      // Leave the fixed controls in place when possible. If even those
      // would displace the active tools, give the group the first slot.
      if (rows == 1) {
        int needed = start + moreWidth - space;
        for (auto *group : std::as_const(groups))
          needed += itemSize(widgetForAction(group)).width() + space;
        if (needed > end) {
          // The group itself cannot fit. Keep the permanent controls and
          // offer the group actions through the overflow menu.
          at = items.size();
        } else {
          for (int i = 0; i < at; ++i) {
            auto *widget = widgetForAction(items.at(i));
            if (widget && items.at(i)->isVisible()) needed += itemSize(widget).width() + space;
          }
          if (needed > end) at = 0;
        }
      }
      for (auto *group : groups) items.insert(at++, group);
    }
    for (auto *action : std::as_const(items)) {
      QWidget *widget = widgetForAction(action);
      if (!widget)
        continue;
      if (!action->isVisible()) {
        widget->hide();
        continue;
      }
      const auto size = itemSize(widget);
      const int w = qMax(1, size.width());
      const int h = action->isSeparator() ? rowHeight : qBound(1, size.height(), rowHeight);
      if (row + 1 < rows && x != start && x + w > end) {
        ++row;
        x = start;
      }
      if (action->isSeparator() && x == start) {
        widget->hide();
        continue;
      }
      if (!overflow.isEmpty() || (row + 1 == rows && x + w + moreWidth > end)) {
        widget->hide();
        overflow << action;
        continue;
      }
      widget->setGeometry(x, margin + row * (rowHeight + space) + (rowHeight - h) / 2,
                          qMin(w, qMax(1, end - x)), h);
      widget->show();
      x += w + space;
    }
    setMinimumHeight(2 * margin + (row + 1) * rowHeight + row * space);
    more->setGeometry(end - moreWidth, margin + row * (rowHeight + space), moreWidth, rowHeight);
    more->setVisible(!overflow.isEmpty());
  }
  bool event(QEvent *e) override {
    const bool handled = QToolBar::event(e);
    if (e->type() == QEvent::Show || e->type() == QEvent::Resize || e->type() == QEvent::Move ||
        e->type() == QEvent::LayoutRequest || e->type() == QEvent::ParentChange ||
        e->type() == QEvent::StyleChange || e->type() == QEvent::PaletteChange ||
        e->type() == QEvent::LayoutDirectionChange)
      syncStaticPanel();
    if (e->type() == QEvent::Resize && testAttribute(Qt::WA_StaticContents)) {
      const auto old = static_cast<QResizeEvent *>(e)->oldSize();
      if (old.height() != height()) {
        update();
      } else {
        // Redraw both the previous and current end caps. Include one extra
        // logical pixel for rounding at fractional device scales.
        const int edge = style()->pixelMetric(QStyle::PM_ToolBarFrameWidth, nullptr, this) + 1;
        const int left = qMax(0, qMin(old.width(), width()) - edge);
        update(left, 0, width()-left, height());
      }
    }
    if (e->type() == QEvent::Show || e->type() == QEvent::StyleChange)
      reserveExtensionSpace();
    if (e->type() == QEvent::Resize || e->type() == QEvent::Show || e->type() == QEvent::ActionChanged ||
        e->type() == QEvent::LayoutRequest || e->type() == QEvent::StyleChange)
      arrange();
    return handled;
  }
};
