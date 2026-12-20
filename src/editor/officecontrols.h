#pragma once
#include "editor/formatting.h"
#include "document/formula.h"
#include "storage/mdstore.h"
#include "cli/commands.h"
#include "editor/searchpattern.h"
#include <QSvgRenderer>
#include <QtPrintSupport>

class GuidanceMenuBar final : public QMenuBar {
  void paintEvent(QPaintEvent *event) override {
    QMenuBar::paintEvent(event);
    if (style()->objectName() != "fusion")
      return;
    // Fusion draws a separator at the bottom of each item. When the corner
    // controls are taller, use the bar's own background and edge there too.
    QRegion seams;
    for (auto *action : actions()) {
      const auto item = actionGeometry(action);
      if (item.isEmpty() || item.bottom() >= rect().bottom() ||
          (action == activeAction() && action->menu() && action->menu()->isVisible()))
        continue;
      seams += QRect(item.left(), item.bottom() - 1, item.width(), 2);
    }
    seams &= event->region();
    if (seams.isEmpty())
      return;
    QPainter painter(this);
    painter.setClipRegion(seams);
    QStyleOptionMenuItem background;
    background.initFrom(this);
    background.menuItemType = QStyleOptionMenuItem::EmptyArea;
    background.menuRect = rect();
    style()->drawControl(QStyle::CE_MenuBarEmptyArea, &background, &painter, this);
  }
};

// Actions are shared by menus, toolbars and floating panels. Resolve the
// current desktop colors when painting, even for an already copied QIcon.
class InterfaceIcon final : public QIconEngine {
  QIcon light, dark;
  const QIcon &current() const {
    return QApplication::palette().window().color().lightness() < 128 ? dark : light;
  }
  InterfaceIcon(QIcon light, QIcon dark) : light(light), dark(dark) {}
public:
  static QIcon pair(const QIcon &light, const QIcon &dark) {
    return QIcon(new InterfaceIcon(light, dark));
  }
  static QIcon atlas() {
    return svg(R"(<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24">
      <path d="M4 19V5a3 3 0 0 1 3-3h13v16H7a2 2 0 0 0 0 4h13v-4M8 2v16"
        fill="none" stroke="currentColor" stroke-width="1.9" stroke-linejoin="round"/>
      <path fill="#4299ef" d="M12 2h5v9l-2.5-2-2.5 2z"/>
    </svg>)", 24);
  }
  static QIcon entry() {
    return svg(R"(<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24">
      <path d="M5 2h9l6 6v14H5zM14 2v6h6M9 17h5"
        fill="none" stroke="currentColor" stroke-width="1.9" stroke-linejoin="round" stroke-linecap="round"/>
      <path stroke="#16ad99" stroke-width="2.4" stroke-linecap="round" d="M9 12h7"/>
    </svg>)", 24);
  }
  static QIcon svg(const QByteArray &source, int size, QIcon light = {}) {
    auto render = [&](const char *ink) {
      QSvgRenderer renderer(QByteArray(source).replace("currentColor", ink));
      QPixmap pixmap(size * 2, size * 2);
      pixmap.fill(Qt::transparent);
      QPainter painter(&pixmap);
      renderer.render(&painter);
      painter.end();
      pixmap.setDevicePixelRatio(2);
      return QIcon(pixmap);
    };
    return pair(light.isNull() ? render("#000000") : light, render("#fcfcfc"));
  }
  QIconEngine *clone() const override { return new InterfaceIcon(light, dark); }
  void paint(QPainter *p, const QRect &r, QIcon::Mode mode, QIcon::State state) override {
    current().paint(p, r, Qt::AlignCenter, mode, state);
  }
  QPixmap pixmap(const QSize &size, QIcon::Mode mode, QIcon::State state) override {
    return current().pixmap(size, 1.0, mode, state);
  }
};

inline bool linksRequireCtrl() {
  return preferences().value("linksRequireCtrl", false).toBool();
}

struct MarginPreset {
  int id;
  const char *label;
  int width, margin;
  QString widthKey() const { return QString("marginPreset%1Width").arg(id); }
  QString marginKey() const { return QString("marginPreset%1Margin").arg(id); }
  int savedWidth() const { return preferences().value(widthKey(), width).toInt(); }
  int savedMargin() const { return preferences().value(marginKey(), margin).toInt(); }
};

// Settings use persistent IDs, independent of the order in the menu.
inline constexpr MarginPreset marginPresets[] = {
    {0, "铺满", 0, 16}, {3, "紧凑", 1040, 23},
    {1, "适中", 860, 30}, {2, "宽松", 680, 40}};

inline const MarginPreset &currentMarginPreset() {
  const int id = preferences().value("editorMarginPreset", 0).toInt();
  for (const auto &preset : marginPresets)
    if (preset.id == id)
      return preset;
  return marginPresets[0];
}

class ElidedLineEdit : public QLineEdit {
public:
  using QLineEdit::QLineEdit;
  QString missingFamily;
  QString displayLabel() const {
    return !hasFocus() && !missingFamily.isEmpty() && text() == missingFamily
               ? QStringLiteral("（无效）") + text() : text();
  }

protected:
  void paintEvent(QPaintEvent *event) override {
    if (hasFocus()) {
      QLineEdit::paintEvent(event);
      return;
    }
    QPainter painter(this);
    QStyleOptionFrame option;
    initStyleOption(&option);
    option.rect = rect();
    style()->drawPrimitive(QStyle::PE_PanelLineEdit, &option, &painter, this);
    QRect content =
        style()->subElementRect(QStyle::SE_LineEditContents, &option, this);
    const QMargins margins = textMargins();
    content.adjust(margins.left(), margins.top(), -margins.right(),
                   -margins.bottom());
    const QString shown = fontMetrics().elidedText(
        displayLabel(), Qt::ElideRight, qMax(0, content.width()));
    painter.setPen(palette().color(isEnabled() ? QPalette::Active
                                                : QPalette::Disabled,
                                   QPalette::Text));
    // Center the primary font's line box. Centering each shaped string
    // separately lets a fallback CJK prefix move the adjacent digits.
    const QFontMetricsF metrics(painter.font(), painter.device());
    const auto baseline = content.top() + (content.height() + metrics.ascent() - metrics.descent()) / 2;
    painter.setClipRect(content);
    painter.drawText(QPointF(content.left(), qRound(baseline)), shown);
  }
};

// A sunken label and native tool buttons use different vertical insets.
// Align their text against the full row, independent of the frame and state.
inline int statusBaseline(const QWidget *widget, bool latin = false) {
  const auto ink = widget->fontMetrics().tightBoundingRect(latin ? "Markdown" : "默认视图");
  return qRound((widget->height() - ink.height()) / 2.0) - ink.top();
}

class EditorStatusLabel : public QLabel {
protected:
  void paintEvent(QPaintEvent *event) override {
    QFrame::paintEvent(event);
    QPainter painter(this);
    painter.setClipRect(contentsRect());
    painter.setPen(palette().color(foregroundRole()));
    painter.drawText(contentsRect().left(), statusBaseline(this), text());
  }
};

class StatusTextButton : public QToolButton {
public:
  StatusTextButton() { setSizePolicy(QSizePolicy::Fixed, QSizePolicy::Minimum); }

protected:
  void paintEvent(QPaintEvent *) override {
    QStyleOptionToolButton option;
    initStyleOption(&option);
    option.text.clear();
    QStylePainter painter(this);
    painter.drawComplexControl(QStyle::CC_ToolButton, option);
    const auto ink = fontMetrics().tightBoundingRect(text());
    painter.setPen(option.palette.color(QPalette::ButtonText));
    painter.drawText(qRound((width() - ink.width()) / 2.0) - ink.left(),
                     statusBaseline(this, text() == "Markdown"), text());
  }
};

class MarkdownModeButton : public StatusTextButton {
protected:
  void mousePressEvent(QMouseEvent *event) override {
    if (event->button() == Qt::RightButton) {
      setDown(true);
      event->accept();
      return;
    }
    QToolButton::mousePressEvent(event);
  }
  void mouseReleaseEvent(QMouseEvent *event) override {
    if (event->button() == Qt::RightButton) {
      const bool activate = isDown() && rect().contains(event->position().toPoint());
      setDown(false);
      if (activate)
        click();
      event->accept();
      return;
    }
    QToolButton::mouseReleaseEvent(event);
  }
  void keyPressEvent(QKeyEvent *event) override {
    if (event->key() == Qt::Key_Left || event->key() == Qt::Key_Right) {
      click();
      return;
    }
    QToolButton::keyPressEvent(event);
  }
};

class FormatPainterButton : public QToolButton {
public:
  std::function<void()> singleClick;
  std::function<void()> doubleClick;
  bool ignoreNextRelease = false;
  explicit FormatPainterButton(QWidget *parent = nullptr)
      : QToolButton(parent) {}

protected:
  void mouseReleaseEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton) {
      setDown(false);
      if (ignoreNextRelease) {
        ignoreNextRelease = false;
      } else if (singleClick) {
        singleClick();
      }
      event->accept();
      return;
    }
    QToolButton::mouseReleaseEvent(event);
  }
  void mouseDoubleClickEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton) {
      ignoreNextRelease = true;
      if (doubleClick)
        doubleClick();
      event->accept();
      return;
    }
    QToolButton::mouseDoubleClickEvent(event);
  }
};

inline QString formatFontSizeValue(double value) {
  return QString::number(qRound(value * 10.0) / 10.0);
}

class FontSizeValidator : public QDoubleValidator {
public:
  using QDoubleValidator::QDoubleValidator;
  State validate(QString &text, int &pos) const override {
    if (text == "<默认>")
      return Acceptable;
    if (QStringLiteral("<默认>").startsWith(text))
      return Intermediate;
    return QDoubleValidator::validate(text, pos);
  }
};

class LineSpacingBox : public QDoubleSpinBox {
  QPointer<QComboBox> sizeBox;
public:
  explicit LineSpacingBox(QComboBox *size = nullptr) : sizeBox(size) {
    if (sizeBox)
      setLineEdit(new ElidedLineEdit(this));
    setLocale(QLocale::c());
    setDecimals(1);
    setRange(70, 400);
    setSingleStep(12.5);
    setKeyboardTracking(false);
  }
  QString textFromValue(double value) const override {
    return QString::number(value, 'f', value == qRound(value) ? 0 : 1);
  }
  QSize sizeHint() const override {
    auto hint = QDoubleSpinBox::sizeHint();
    if (!sizeBox)
      return hint;
    // Match the editable area of the font controls. The native spin box
    // and combo box can reserve different amounts of space for their frames.
    QStyleOptionComboBox combo;
    combo.initFrom(sizeBox);
    combo.editable = true;
    combo.rect.setSize(sizeBox->sizeHint());
    QStyleOptionSpinBox spin;
    initStyleOption(&spin);
    spin.rect.setSize(hint);
    const auto field = sizeBox->style()->subControlRect(
        QStyle::CC_ComboBox, &combo, QStyle::SC_ComboBoxEditField, sizeBox);
    const auto editor = style()->subControlRect(
        QStyle::CC_SpinBox, &spin, QStyle::SC_SpinBoxEditField, this);
    hint.setHeight(qMax(combo.rect.height(), field.height() + hint.height() - editor.height()));
    return hint;
  }
};

class SearchPanel : public QWidget {
protected:
  void paintEvent(QPaintEvent *) override {
    QColor edge = palette().windowText().color();
    edge.setAlphaF(0.30);
    QPainter(this).fillRect(0, height() - 1, width(), 1, edge);
  }
};
