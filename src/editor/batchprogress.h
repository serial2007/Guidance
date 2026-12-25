#pragma once
#include <QApplication>
#include <QElapsedTimer>
#include <QProgressDialog>
#include <QPointer>
#include <memory>

// A cancellation point is always before publication. No event delivery
// inside an edit block, while holding a writable cursor or between files
// that have already been changed.
class BatchProgress {
  std::unique_ptr<QProgressDialog> dialog;
  QElapsedTimer elapsed;
  QPointer<QWidget> previousFocus;
public:
  BatchProgress(QWidget *owner, QString label, int size, bool enabled,
                QString title = QStringLiteral("全部替换")) {
    if (!enabled)
      return;
    previousFocus = QApplication::focusWidget();
    dialog = std::make_unique<QProgressDialog>(label, QStringLiteral("取消"), 0, qMax(1, size), owner);
    dialog->setObjectName("guidanceBatchProgress");
    dialog->setWindowTitle(title);
    dialog->setWindowModality(Qt::WindowModal);
    dialog->setAutoClose(false);
    dialog->setAutoReset(false);
    dialog->setMinimumDuration(0);
    dialog->setValue(0);
    dialog->show();
    elapsed.start();
  }
  ~BatchProgress() {
    if (!dialog)
      return;
    dialog.reset();
    if (previousFocus && previousFocus->isVisible() && previousFocus->isEnabled()) {
      previousFocus->window()->activateWindow();
      previousFocus->setFocus(Qt::OtherFocusReason);
    }
  }
  bool advance(int value, bool force = false) {
    if (!dialog)
      return true;
    if (dialog->wasCanceled())
      return false;
    if (!force && elapsed.elapsed() < 12)
      return true;
    dialog->setValue(qMin(dialog->maximum(), value));
    QApplication::processEvents(QEventLoop::AllEvents, 4);
    elapsed.restart();
    return !dialog->wasCanceled();
  }
};
