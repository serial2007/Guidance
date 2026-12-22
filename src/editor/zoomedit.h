#pragma once
#include <QtWidgets>

constexpr double MaxZoomFactor = 40.0;
constexpr double boundedZoomSteps(double base, double steps) {
  return qBound(qMin(0.0, 6.0 - base), steps, base * (MaxZoomFactor - 1));
}
static_assert([] {
  for (int base = 5; base <= 200; ++base) {
    if (boundedZoomSteps(base, 0) != 0 ||
        base + boundedZoomSteps(base, -10000) != qMin(base, 6) ||
        base + boundedZoomSteps(base, 10000) != base * 40)
      return false;
  }
  return true;
}(), "Zoom must preserve 100% and keep the same limits after reopening");

class ZoomPercentEdit : public QLineEdit {
  QString previous;
  void finish(bool commit) {
    if (isReadOnly())
      return;
    setReadOnly(true);
    setCursor(Qt::PointingHandCursor);
    setFrame(false);
    auto input = text().trimmed();
    if (input.endsWith('%') || input.endsWith(u'％'))
      input.chop(1);
    bool ok = false;
    const int percent = input.toInt(&ok);
    setText(previous);
    if (commit && ok && percent > 0 && apply)
      apply(percent);
    deselect();
  }

public:
  std::function<void(int)> apply;
  std::function<void()> returnFocus;
  ZoomPercentEdit() {
    setReadOnly(true);
    setCursor(Qt::PointingHandCursor);
    setFocusPolicy(Qt::NoFocus);
    setFrame(false);
    setFixedWidth(qMax(58, fontMetrics().horizontalAdvance("4000%") + 14));
    setStyleSheet("QLineEdit:read-only { background: transparent; border: none; }");
    setAlignment(Qt::AlignCenter);
    setToolTip("双击输入缩放百分比");
  }
protected:
  void mouseDoubleClickEvent(QMouseEvent *) override {
    if (isReadOnly()) {
      previous = text();
      setReadOnly(false);
      setCursor(Qt::IBeamCursor);
      setFrame(true);
      setText(previous.chopped(1));
    }
    setFocus();
    selectAll();
  }
  void keyPressEvent(QKeyEvent *event) override {
    if (!isReadOnly() && (event->key() == Qt::Key_Return ||
        event->key() == Qt::Key_Enter || event->key() == Qt::Key_Escape)) {
      finish(event->key() != Qt::Key_Escape);
      if (returnFocus)
        returnFocus();
      return;
    }
    QLineEdit::keyPressEvent(event);
  }
  void focusOutEvent(QFocusEvent *event) override {
    finish(true);
    QLineEdit::focusOutEvent(event);
  }
};
