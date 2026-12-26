#pragma once
#include <QApplication>
#include <QElapsedTimer>
#include <QPointer>
#include <QProgressDialog>
#include <QThread>
#include <limits>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#endif

namespace DocumentProgress {
// File verification, serialization and publication must never run another
// edit halfway through. QProgressDialog::setValue pumps events when modal.
// Use a passive window and deliver only its own paint requests.
class Scope final {
  inline static thread_local Scope *active = nullptr;
  Scope *parent = nullptr;
  Scope *root = nullptr;
  QPointer<QWidget> owner;
  QPointer<QProgressDialog> dialog;
  QElapsedTimer elapsed;
  bool immediate = false;
  qint64 painted = -1, value = 0, total;
  QString label;
  static constexpr int delay = 200, interval = 32, scale = 10000;
  void display(bool force = false) {
    if (!root) return;
    const auto now = root->elapsed.elapsed();
    if ((!root->immediate && now < delay) || (!force && root->painted >= 0 && now-root->painted < interval))
      return;
    // Paint in an already exposed backing store. A new top-level window
    // would need a platform event loop before its first paint. Headless
    // exports have no visible owner and must remain silent.
    if (!root->owner || !root->owner->isVisible()) return;
    auto &window = root->dialog;
    if (!window) {
      window = new QProgressDialog(label, {}, 0, scale, root->owner);
      window->setObjectName(QStringLiteral("guidanceDocumentProgress"));
      window->setWindowTitle(QStringLiteral("Guidance"));
      window->setCancelButton(nullptr);
      window->setWindowFlags(Qt::Widget);
      window->setAttribute(Qt::WA_TransparentForMouseEvents);
      window->setAutoFillBackground(true);
      window->setWindowModality(Qt::NonModal);
      window->setAutoClose(false);
      window->setAutoReset(false);
      window->setMinimumDuration(std::numeric_limits<int>::max());
      window->setMinimumWidth(qMin(320, root->owner->width()));
      window->resize(window->sizeHint().boundedTo(root->owner->size()));
      window->move(root->owner->rect().center()-window->rect().center());
    }
    root->painted = now;
    if (window->labelText() != label) window->setLabelText(label);
    const int maximum = total > 0 ? scale : 0;
    if (window->maximum() != maximum) window->setRange(0, maximum);
    window->setValue(total > 0 ? int(double(value)/double(total)*scale) : 0);
    if (!window->isVisible()) window->show();
    window->repaint();
    QCoreApplication::sendPostedEvents(window, QEvent::UpdateRequest);
    QCoreApplication::sendPostedEvents(root->owner, QEvent::UpdateRequest);
#ifdef Q_OS_WIN
    // Answer synchronous window-manager probes without dequeuing keyboard,
    // mouse, timer or application events in the middle of a load/save.
    MSG message;
    PeekMessageW(&message, nullptr, WM_NULL, WM_NULL, PM_NOREMOVE | PM_QS_SENDMESSAGE);
#endif
  }
public:
  Scope(const QString &title, qint64 count, QWidget *widget = nullptr)
      : total(count), label(title) {
    auto *app = QCoreApplication::instance();
    if (!app || QThread::currentThread() != app->thread() || !qobject_cast<QApplication *>(app) ||
        QCoreApplication::closingDown())
      return;
    parent = active;
    active = this;
    root = parent ? parent->root : this;
    if (!parent) {
      owner = widget ? widget->window() : QApplication::activeWindow();
      elapsed.start();
    }
  }
  Scope(const Scope &) = delete;
  Scope &operator=(const Scope &) = delete;
  ~Scope() { close(); }
  void close() {
    if (!root) return;
    Q_ASSERT(active == this);
    active = parent;
    if (parent) {
      if (root->dialog) parent->display(true);
    } else {
      delete dialog.data();
    }
    root = nullptr;
  }
  // Show known expensive transitions before entering the first blocking
  // Qt call. Short and already cached switches keep the normal delay.
  void beginLongTask() {
    if (!root || parent) return;
    immediate = true;
    display(true);
  }
  void set(qint64 done) {
    value = qBound<qint64>(0, done, qMax<qint64>(0, total));
    display();
  }
  void phase(const QString &title, qint64 count, qint64 done = 0) {
    const bool changed = label != title;
    label = title;
    total = count;
    if (changed && root && root->dialog) root->painted = -1;
    set(done);
  }
  // A sink is borrowed only for the duration of the synchronous IO call.
  auto bytes(const QString &title) {
    return [this, title](qint64 done, qint64 count) { phase(title, count, done); };
  }
};
} // namespace DocumentProgress
