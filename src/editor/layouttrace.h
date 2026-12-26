#pragma once
#include <QElapsedTimer>

// Opt-in, per GUI thread. No clocks, logging or retained documents in normal use.
namespace LayoutTrace {
struct Sample {
  qint64 parse = 0, formula = 0, prepare = 0, layout = 0, history = 0, paint = 0;
  int navigationBuilds = 0, contextBuilds = 0, clones = 0, grids = 0, fine = 0, leaves = 0, rewraps = 0, partitions = 0;
  int deferredRows = 0;
  int fullTexts = 0, fullFragments = 0, sourceResets = 0, measuredTableRows = 0;
  QElapsedTimer event;
  qint64 firstPaint = 0;
  int outlineIndexed = 0, outlineVisited = 0, outlinePatched = 0, splicedRows = 0;
  int outlineBuilds = 0, highlightRows = 0, lexerRows = 0, summaryRows = 0, importMonoRows = 0;
};
inline thread_local Sample *current = nullptr;
class Timer {
  qint64 *sum;
  QElapsedTimer timer;
public:
  explicit Timer(qint64 Sample::*field) : sum(current ? &(current->*field) : nullptr) {
    if (sum)
      timer.start();
  }
  ~Timer() { if (sum) *sum += timer.nsecsElapsed(); }
};
} // namespace LayoutTrace
