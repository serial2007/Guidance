#pragma once
#include <QtWidgets>

// A QWidgetAction's default widget can be displayed by only one host.
// Keep a stable slot in the toolbar and lend its actual controls to the
// overflow menu. There is one editing state and one set of connections.
class ContextControl final : public QWidgetAction {
  QWidget *control;
  static QWidget *slot(QWidget *parent) {
    auto *host = new QWidget(parent);
    auto *layout = new QHBoxLayout(host);
    layout->setContentsMargins(0, 0, 0, 0);
    host->setSizePolicy(QSizePolicy::Fixed, QSizePolicy::Fixed);
    return host;
  }
  QWidget *createWidget(QWidget *parent) override {
    auto *menu = qobject_cast<QMenu *>(parent);
    auto *home = defaultWidget();
    if (!menu || control->parentWidget() != home) return nullptr;
    auto *popup = slot(menu);
    home->setFixedSize(home->sizeHint());
    popup->layout()->addWidget(control);
    control->show();
    connect(menu, &QMenu::aboutToHide, this, [this, home] {
      home->layout()->addWidget(control);
      home->setMinimumSize(0, 0);
      home->setMaximumSize(QWIDGETSIZE_MAX, QWIDGETSIZE_MAX);
      control->show();
    }, Qt::SingleShotConnection);
    return popup;
  }
public:
  ContextControl(QWidget *widget, QObject *parent) : QWidgetAction(parent), control(widget) {
    auto *home = slot(nullptr);
    home->layout()->addWidget(widget);
    setDefaultWidget(home);
  }
};

// A context group occupies a slot in the format row only while active.
class ContextToolBar final : public QToolBar {
  QAction *slot = nullptr;
  // A temporary group can consume width, never a taller row. Use the
  // permanent controls as the sizing authority even in native (one-row)
  // layout. Measuring another contextual group would make height depend
  // on which command happened to appear first.
  void matchRow() {
    auto *host=qobject_cast<QToolBar *>(parentWidget());
    if (!host || host->orientation()!=Qt::Horizontal) {
      setMinimumHeight(0);
      setMaximumHeight(QWIDGETSIZE_MAX);
      return;
    }
    int height=host->iconSize().height();
    for (auto *action:host->actions()) {
      if (!action->isVisible() || action->isSeparator()) continue;
      auto *item=host->widgetForAction(action);
      if (!item || dynamic_cast<ContextToolBar *>(item)) continue;
      height=qMax(height,item->sizeHint().expandedTo(item->minimumSize()).boundedTo(item->maximumSize()).height());
    }
    if (height>0 && (minimumHeight()!=height || maximumHeight()!=height)) setFixedHeight(height);
  }
  bool event(QEvent *event) override {
    const bool handled = QToolBar::event(event);
    if (slot && (event->type()==QEvent::Show || event->type()==QEvent::StyleChange ||
                 event->type()==QEvent::FontChange || event->type()==QEvent::ParentChange))
      matchRow();
    // A command label can resize an existing group without toggling its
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
  QAction *addWidget(QWidget *control) {
    auto *action = new ContextControl(control, this);
    addAction(action);
    return action;
  }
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
    connect(bar,&QToolBar::iconSizeChanged,this,[this](QSize size){setIconSize(size); matchRow();});
    connect(bar,&QToolBar::orientationChanged,this,[this]{ matchRow(); });
    matchRow();
  }
  void setActive(bool active) {
    if (slot && slot->isVisible() != active) {
      if (active) matchRow();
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
  QPointer<QMenu> overflowMenu;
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
  // A menu owns the controls only while this row still overflows the
  // same commands. Changing focus or opening a combo box is not a change
  // of context. A hidden row, however, can no longer host a live popup.
  void closeOverflow() {
    auto menu = overflowMenu;
    overflowMenu.clear();
    if (!menu) return;
    if (auto *popup = QApplication::activePopupWidget(); popup && menu->isAncestorOf(popup))
      popup->close();
    if (menu) menu->close();
  }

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
    // Native overflow hides whole QWidgetActions. Use the same priority
    // for active controls at every row limit.
    const bool wrap = constrained && (rowLimit > 1 || !groups.isEmpty());
    if (!wrap) {
      if (wrapped) {
        closeOverflow();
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
        closeOverflow();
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
        overflowMenu = menu;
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
    const auto previous = overflowMenu ? overflow : QList<QAction *>{};
    overflow.clear();
    // A selection can activate extra commands while the mouse is down.
    // Only permanent commands may grow the toolbar and move the viewport.
    // When tight, keep the contextual group ahead of overflowable buttons.
    int rows = rowLimit;
    const auto itemSize = [](QWidget *widget) {
      return widget->sizeHint().expandedTo(widget->minimumSize()).boundedTo(widget->maximumSize());
    };
    QList<QAction *> hiddenGroups;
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
      // Groups attach from outer to inner context. Reserve space for
      // the innermost first. One large group must not hide a smaller one.
      int free = end - start - moreWidth;
      for (int i = groups.size(); i-- > 0;) {
        auto *group = groups.at(i);
        const auto width = itemSize(widgetForAction(group)).width();
        if (width > free) {
          widgetForAction(group)->hide();
          hiddenGroups.append(groups.takeAt(i));
        } else {
          free -= width + space;
        }
      }
      // Keep the fixed controls in place whenever both fit.
      if (rows == 1 && !groups.isEmpty()) {
        for (int i = 0; i < at; ++i) {
          auto *widget = widgetForAction(items.at(i));
          if (widget && items.at(i)->isVisible()) free -= itemSize(widget).width() + space;
        }
        if (free + space < 0) at = 0;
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
    if (!hiddenGroups.isEmpty()) overflow = hiddenGroups + overflow;
    if (overflowMenu && previous != overflow) closeOverflow();
    setMinimumHeight(2 * margin + (row + 1) * rowHeight + row * space);
    more->setGeometry(end - moreWidth, margin + row * (rowHeight + space), moreWidth, rowHeight);
    more->setVisible(!overflow.isEmpty());
  }
  bool event(QEvent *e) override {
    if (e->type() == QEvent::Hide) closeOverflow();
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
