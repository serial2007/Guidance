#pragma once
#include "editor/monometrics.h"
#include <QFutureWatcher>
#include <QThreadPool>
#include <QCoreApplication>
#include <QPointer>
#include <QtConcurrent/QtConcurrentRun>

namespace MonoMetrics {
// One speculative measurement for the entire application. Busy work is
// skipped, never queued behind an earlier size. The pool has no link to
// any document and joins its font thread before the GUI shuts down.
class Warmup final {
  QFutureWatcher<Metrics> watcher;
  QMetaObject::Connection completion;
  double point = 0;
  QString family;

  static QThreadPool &pool() {
    static QPointer<QThreadPool> worker;
    if (!worker) {
      auto *thread = new QThreadPool(qGuiApp);
      thread->setMaxThreadCount(1);
      thread->setThreadPriority(QThread::LowPriority);
      QObject::connect(qGuiApp, &QCoreApplication::aboutToQuit, thread,
                       [thread] { thread->waitForDone(); });
      // Some embedders create and destroy QApplication without entering
      // exec(), so they never receive aboutToQuit.
      worker = thread;
      qAddPostRoutine([] { if (worker) worker->waitForDone(); });
    }
    return *worker;
  }
public:
  template<class Current>
  void offer(const Metrics &measured, double step, Current current) {
    const auto size = measured.pointSize;
    if (!measured.valid || !validMetric(step) || (family == measured.monoFamily && point == size))
      return;
    const double delta = size >= point ? step : -step;
    point = size;
    family = measured.monoFamily;
    if (completion || QCoreApplication::closingDown() || pool().activeThreadCount()) return;
    auto &memo = store();
    for (double next : {size + delta, size - delta}) {
      if (!validMetric(next)) continue;
      const auto key = qMakePair(family, next);
      if (memo.cache.contains(key)) continue;
      const auto revision = memo.version;
      completion = QObject::connect(&watcher, &QFutureWatcher<Metrics>::finished, &watcher,
          [this, current, revision, key, size] {
        QObject::disconnect(completion);
        completion = {};
        if (!current() || point != size || revision != fontRevision()) return;
        auto &cache = store().cache;
        const auto result = watcher.result();
        if (result.valid && result.monoFamily == family && result.pointSize == key.second && !cache.contains(key))
          cache.insert(key, new Metrics(result));
      });
      // Only values cross threads. Neither QRawFont nor any page, cursor,
      // device, revision lease or GUI-thread cache is shared with the job.
      watcher.setFuture(QtConcurrent::run(&pool(),
          [name = family, next, revision, fonts = memo.installed, coverage = memo.coverage] {
        auto &local = store();
        if (local.version != revision) return Metrics{};
        local.installed = fonts;
        local.coverage = coverage;
        return get(name, next);
      }));
      return;
    }
  }
};
} // namespace MonoMetrics
