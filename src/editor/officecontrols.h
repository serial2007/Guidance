#pragma once
#include "editor/formatting.h"
#include "document/formula.h"
#include "storage/mdstore.h"
#include "cli/commands.h"
#include "editor/searchpattern.h"
#include <QSvgRenderer>
#include <functional>
#include <QtPrintSupport>

class GuidanceMenuBar final : public QMenuBar {
  void paintEvent(QPaintEvent *event) override {
    QMenuBar::paintEvent(event);
    // Native styles paint each item independently. At fractional scales the
    // side edges can blend twice and the bottom rule can miss a pixel.
    // Use one full-width native background across all the joins.
    QRegion seams;
    for (auto *action : actions()) {
      const auto item = actionGeometry(action);
      if (item.isEmpty() || action == activeAction())
        continue;
      seams += QRegion(item).subtracted(item.adjusted(1, 0, -1, -2));
    }
    seams &= event->region();
    if (seams.isEmpty())
      return;
    QPainter painter(this);
    painter.setClipRegion(seams);
    painter.fillRect(rect(), window()->palette().window());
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
  using Factory = std::function<QIcon(bool)>;
  const Factory render;
  QIcon cached;
  bool cachedDark = false;
  const QIcon &current() {
    const bool dark = QApplication::palette().window().color().lightness() < 128;
    if (cached.isNull() || dark != cachedDark) {
      cached = render(dark);
      cachedDark = dark;
    }
    return cached;
  }
  explicit InterfaceIcon(Factory draw) : render(std::move(draw)) {}
public:
  // Menus and inactive tool groups share the recipe. Rasterize only the
  // current palette on first use and drop it when the palette changes.
  static QIcon make(Factory draw) {
    return QIcon(new InterfaceIcon(std::move(draw)));
  }
  static QIcon finished(const QPixmap &painted) {
    // A painted pixmap can retain its whole raster engine and path buffers.
    // Only keep the final pixels, at their original device pixel ratio.
    return QIcon(painted.copy());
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
    return make([source, size, light](bool dark) {
      if (!dark && !light.isNull()) return light;
      QSvgRenderer renderer(QByteArray(source).replace("currentColor", dark ? "#fcfcfc" : "#000000"));
      QPixmap pixmap(size * 2, size * 2);
      pixmap.fill(Qt::transparent);
      QPainter painter(&pixmap);
      renderer.render(&painter);
      painter.end();
      pixmap.setDevicePixelRatio(2);
      return finished(pixmap);
    });
  }
  QIconEngine *clone() const override { return new InterfaceIcon(render); }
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
  QString missingFamily, prefix;
  QString displayLabel() const {
    if (hasFocus())
      return text();
    if (!missingFamily.isEmpty() && text() == missingFamily)
      return QStringLiteral("（无效）") + text();
    return prefix + text();
  }

protected:
  void keyPressEvent(QKeyEvent *event) override {
    QLineEdit::keyPressEvent(event);
    // QLineEdit leaves Return unaccepted for a dialog's default button.
    // A parent combo would send it straight back with the refreshed text.
    if (event->key() == Qt::Key_Return || event->key() == Qt::Key_Enter)
      event->accept();
  }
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
    drawLabel(painter, content, displayLabel(), *this);
  }
public:
  static void drawLabel(QPainter &painter, const QRect &content, const QString &text, const QWidget &field) {
    const auto shown = painter.fontMetrics().elidedText(text, Qt::ElideRight, qMax(0, content.width()));
    painter.setPen(field.palette().color(field.isEnabled() ? QPalette::Active : QPalette::Disabled, QPalette::Text));
    const QFontMetricsF metrics(painter.font(), painter.device());
    const auto baseline = content.top() + (content.height() + metrics.ascent() - metrics.descent()) / 2;
    painter.setClipRect(content);
    painter.drawText(QPointF(content.left(), qRound(baseline)), shown);
  }
};

// Give all four format controls the same closed frame and text baseline.
// The heading picker keeps its native, non-editable list and keyboard handling.
class ToolbarComboBox : public ChoiceBox {
protected:
  void paintEvent(QPaintEvent *) override {
    QStyleOptionComboBox option;
    initStyleOption(&option);
    option.editable = true;
    QStylePainter painter(this);
    painter.drawComplexControl(QStyle::CC_ComboBox, option);
    if (!isEditable()) {
      const auto field = style()->subControlRect(QStyle::CC_ComboBox, &option, QStyle::SC_ComboBoxEditField, this);
      ElidedLineEdit::drawLabel(painter, field, currentText(), *this);
    }
  }
};

constexpr bool acceptFormatChoice(bool readOnly, bool reset) {
  return !(readOnly && reset);
}
static_assert(!acceptFormatChoice(true, true) && acceptFormatChoice(false, true) &&
              acceptFormatChoice(true, false) && acceptFormatChoice(false, false),
              "Read-only reset cannot clear global preferences");

// The closed field reports the effective value. Only a user activation
// commits a choice, so inspecting the source of that value is reversible.
class FormatComboBox : public ToolbarComboBox {
  QString effective;
  bool inherited = false;


  void showChoice() {
    const QSignalBlocker block(this);
    const int index = inherited ? 0 : findText(effective);
    setCurrentIndex(index);
    setEditText(index < 0 ? effective : itemText(index));
    lineEdit()->selectAll();
  }
  void showEffective() {
    const QSignalBlocker block(this);
    // Keep the combo's index in sync. Otherwise Qt's editingFinished
    // handler can activate the refreshed display value after Return.
    if (currentIndex() < 0 || itemText(currentIndex()) != effective)
      setCurrentIndex(findText(effective));
    if (currentText() != effective)
      setEditText(effective);
    lineEdit()->setCursorPosition(0);
    lineEdit()->deselect();
  }
public:
  explicit FormatComboBox(const QString &prefix = {}) {
    setEditable(true);
    auto *field = new ElidedLineEdit(this);
    field->prefix = prefix;
    setLineEdit(field);
    setInsertPolicy(NoInsert);
    lineEdit()->installEventFilter(this);
  }
  void present(const QString &value, bool automatic) {
    effective = value;
    inherited = automatic;
    if (!hasFocus() && popup.idle())
      showEffective();
  }
protected:
  void opening() override { showChoice(); }
  void closed() override { showEffective(); }
  bool eventFilter(QObject *object, QEvent *event) override {
    if (object == lineEdit() && event->type() == QEvent::MouseButtonPress &&
               inherited && currentText() == effective) {
      showChoice();
    }
    return ChoiceBox::eventFilter(object, event);
  }
  void focusInEvent(QFocusEvent *event) override {
    QComboBox::focusInEvent(event);
    if (popup.idle() && event->reason() != Qt::PopupFocusReason)
      showChoice();
  }
  void focusOutEvent(QFocusEvent *event) override {
    QComboBox::focusOutEvent(event);
    if (popup.idle())
      showEffective();
  }
  void keyPressEvent(QKeyEvent *event) override {
    if (event->key() == Qt::Key_Escape && popup.idle()) {
      showEffective();
      event->accept();
      return;
    }
    QComboBox::keyPressEvent(event);
  }
};

// A sunken label and native tool buttons use different vertical insets.
// Align their text against the full row, independent of the frame and state.
inline int statusBaseline(const QWidget *widget) {
  const auto ink = widget->fontMetrics().tightBoundingRect("默认视图");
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
                     statusBaseline(this), text());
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

class FormatNumberValidator : public QDoubleValidator {
  bool percent;
public:
  FormatNumberValidator(double low, double high, QObject *parent, bool percent = false)
      : QDoubleValidator(low, high, percent ? -1 : 1, parent), percent(percent) {
    setNotation(StandardNotation);
    setLocale(QLocale::c());
  }
  State validate(QString &text, int &pos) const override {
    if (text == "<默认>")
      return Acceptable;
    if (QStringLiteral("<默认>").startsWith(text))
      return Intermediate;
    auto number = percent && text.endsWith('%') ? text.chopped(1) : text;
    return QDoubleValidator::validate(number, pos);
  }
};

class LineSpacingBox : public QDoubleSpinBox {
public:
  LineSpacingBox() {
    setLocale(QLocale::c());
    setDecimals(std::numeric_limits<double>::max_digits10);
    setRange(Markdown::MinLineHeight, Markdown::MaxLineHeight);
    setSingleStep(12.5);
    setKeyboardTracking(false);
  }
  QString textFromValue(double value) const override {
    return Markdown::lineHeightText(value);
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
