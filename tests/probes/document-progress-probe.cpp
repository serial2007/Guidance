#include "editor/documentprogress.h"
#include <QAction>
#include <QApplication>
#include <QKeyEvent>
#include <QLineEdit>
#include <QPointer>
#include <QProgressBar>
#include <QProgressDialog>
#include <QThread>

namespace document_progress_probe {
static void check(bool ok, const char *what) {
  if (!ok) qFatal("document progress: %s", what);
}

struct Monitor final : QObject {
  QPointer<QProgressDialog> dialog;
  int shows = 0, hides = 0, paints = 0;
  bool eventFilter(QObject *object, QEvent *event) override {
    if (event->type() == QEvent::Show) {
      if (auto *p = qobject_cast<QProgressDialog *>(object);
          p && p->objectName() == "guidanceDocumentProgress") {
        dialog = p;
        ++shows;
      }
    } else if (event->type() == QEvent::Hide && object == dialog.data()) {
      ++hides;
    } else if (event->type() == QEvent::Paint && dialog) {
      if (auto *bar = qobject_cast<QProgressBar *>(object); bar && dialog->isAncestorOf(bar))
        ++paints;
    }
    return false;
  }
};

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QLineEdit owner;
  Monitor monitor;
  app.installEventFilter(&monitor);
  using DocumentProgress::Scope;
  {
    Scope silent("导出", 0);
    QThread::msleep(250);
    silent.set(1);
  }
  check(!monitor.shows, "headless work created a window");
  owner.resize(640, 300);
  owner.show();
  owner.setFocus();
  app.processEvents();
  {
    Scope fast("短操作", 123, &owner);
    fast.set(1);
    fast.set(123);
  }
  app.processEvents();
  check(!monitor.shows, "a short task flashed a progress dialog");

  int triggered = 0;
  QAction action(&owner);
  QObject::connect(&action, &QAction::triggered, &owner, [&] { ++triggered; });
  constexpr qint64 units = qint64(1) << 42;
  {
    Scope save("正在保存文档", units, &owner);
    save.set(0);
    check(!monitor.shows, "progress was visible before any delay");
    // A synchronous operation may have no event loop available. Advancing
    // progress must paint its own bar without dispatching queued user work.
    QMetaObject::invokeMethod(&action, "trigger", Qt::QueuedConnection);
    QCoreApplication::postEvent(&owner, new QKeyEvent(QEvent::KeyPress, Qt::Key_X, Qt::NoModifier, "x"));
    QThread::msleep(300);
    save.set(units/4);
    auto dialog = monitor.dialog;
    check(dialog && dialog->isVisible() && monitor.shows == 1 && monitor.paints > 0,
          "slow synchronous work did not display and paint a progress bar");
    check(dialog->window() == &owner && owner.rect().contains(dialog->geometry()),
          "progress took over or extended outside its owner");
    check(dialog->labelText().contains("保存") && dialog->maximum() > dialog->minimum() &&
          dialog->value() > dialog->minimum() && dialog->value() < dialog->maximum(),
          "large operation lost its label or determinate progress");
    const auto initial = dialog->value();
    const int paints = monitor.paints;
    {
      Scope nested("写入资源", 2, &owner);
      QThread::msleep(60);
      nested.phase("读取资源", 0);
      check(dialog && dialog->labelText() == "读取资源" && dialog->maximum() == 0,
            "indeterminate nested work lost its label or range");
      QThread::msleep(60);
      nested.bytes("写入资源")(1, 2);
      check(dialog->labelText() == "写入资源" && dialog->value() > 0 &&
            dialog->value() < dialog->maximum(), "byte progress did not restore a bounded range");
      nested.set(2);
    }
    check(dialog && dialog->isVisible() && monitor.dialog == dialog &&
          monitor.shows == 1 && !monitor.hides && dialog->labelText() == "正在保存文档" &&
          dialog->value() == initial, "nested completion did not restore its parent");
    QThread::msleep(60);
    save.set(3*units/4);
    check(dialog && dialog->value() > initial && dialog->value() < dialog->maximum() &&
          monitor.paints > paints, "outer operation did not resume and repaint");
    check(!triggered && owner.text().isEmpty(), "a progress update reentered a user action");
    // Simulate an early return, without reporting 100 percent.
  }
  check(!monitor.dialog || !monitor.dialog->isVisible(), "an unfinished scope left its dialog visible");
  app.processEvents();
  check(triggered == 1 && owner.text() == "x", "queued input was lost or replayed");
  {
    Scope next("再次读取", 1, &owner);
    next.set(1);
  }
  app.processEvents();
  check(monitor.shows == 1 && monitor.hides == 1, "a later short operation reused a stale timer");
  return 0;
}
} // namespace document_progress_probe
