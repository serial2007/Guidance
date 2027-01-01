#pragma once
#include "document/rulekernel.h"
#include <QStringView>

namespace Markdown {
// A physical candidate also needs a silent source observation and an
// ordered, one-to-one match to real native rule paragraphs. Neither a
// line of dashes alone nor a zero-width text column grants an edit.
struct RuleOwnership {
  static bool candidate(QStringView line) {
    unsigned mark=0;
    qsizetype count=0;
    for (const auto c:line) {
      const auto unit=c.unicode();
      if (RuleKernel::padding(unit,!mark)) continue;
      if (!RuleKernel::mark(unit) || (mark && mark!=unit)) return false;
      mark=unit;
      ++count;
    }
    return RuleKernel::enough(count);
  }
};
} // namespace Markdown
