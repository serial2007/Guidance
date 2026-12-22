#pragma once
#include <QtWidgets>
#include <functional>

// Qt can hide the popup before emitting activated. An older queued close
// must never restore a value over a subsequent user selection.
class FormatPopup {
  enum Phase { Idle, Open, Closing } phase = Idle;
  unsigned generation = 0;
public:
  constexpr bool idle() const { return phase == Idle; }
  constexpr bool open() const { return phase == Open; }
  constexpr void begin() { ++generation; phase = Open; }
  constexpr unsigned hide() { phase = Closing; return generation; }
  constexpr bool finish(unsigned ticket) {
    if (ticket != generation || phase != Closing)
      return false;
    phase = Idle;
    return true;
  }
};
static_assert([] {
  FormatPopup state;
  state.begin();
  const auto first = state.hide();
  if (state.idle()) return false;
  state.begin();
  const auto next = state.hide();
  return !state.finish(first) && !state.idle() && state.finish(next) &&
         state.idle() && !state.finish(next);
}(), "Only the current popup can restore the effective value, once");

class ChoiceBox : public QComboBox {
protected:
  FormatPopup popup;
  virtual void opening() {}
  virtual void closed() {}
  bool eventFilter(QObject *object, QEvent *event) override {
    if (popup.open() && event->type() == QEvent::Hide && object == view()->window()) {
      QTimer::singleShot(0, this, [this, ticket = popup.hide()] {
        if (popup.finish(ticket))
          closed();
      });
    }
    return QComboBox::eventFilter(object, event);
  }
public:
  using QComboBox::QComboBox;
  std::function<void()> beforeOpen;
  bool selecting() const { return !popup.idle(); }
  void showPopup() override {
    if (popup.open())
      return;
    if (beforeOpen)
      beforeOpen();
    if (!count())
      return;
    popup.begin();
    view()->window()->installEventFilter(this);
    opening();
    QComboBox::showPopup();
    if (popup.open() && !view()->isVisible() && popup.finish(popup.hide()))
      closed();
  }
  // For fields with an immediate action, capture the choice before the
  // action can refresh the list. Programmatic changes are never activations.
  void onChoice(std::function<void(QString)> choose) {
    connect(this, &QComboBox::activated, this, [this, choose](int index) {
      if (index >= 0 && index < count() && isEnabled())
        choose(itemText(index));
    });
    if (isEditable())
      connect(lineEdit(), &QLineEdit::returnPressed, this, [this, choose] {
        if (isEnabled() && !selecting() && lineEdit()->hasAcceptableInput())
          choose(currentText());
      });
  }
};
