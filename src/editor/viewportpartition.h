#pragma once
#include "document/markdown.h"
#include "editor/viewportindex.h"

namespace Rendering {
// Harvest logical metadata only. No layout(), glyph shaping or image requests.
// Each top-level frame, consecutive list family or code run stays indivisible.
inline void appendParagraph(QVector<ViewportIndex::Leaf> &leaves, const QTextBlock &block,
                            double em, double zoom) {
  const auto prev = block.previous();
  const int n = block.blockNumber();
  const double step = qMax(em, LayoutMeta::bodyStep(block)/zoom);
  const double gap = block.blockFormat().topMargin()/zoom;
  const double flow = step * em * (block.length()-1) * 0.75;
  if (!leaves.isEmpty() && prev.isValid() && !QTextCursor(prev).currentTable() &&
      ((block.textList() && prev.textList()) || Markdown::sameCodeBlock(prev, block))) {
    auto &last = leaves.last();
    last.blocks.end = n+1;
    last.minimum += step+gap;
    last.flow += flow;
  } else {
    leaves.append({{n, n+1}, step+gap, flow});
  }
}
inline QVector<ViewportIndex::Leaf> partition(const QTextDocument *doc, double zoom) {
  QVector<ViewportIndex::Leaf> leaves;
  const auto *root = doc->rootFrame();
  const double em = qMax(1., doc->defaultFont().pointSizeF() * 96 / 72 / zoom);
  for (auto it = root->begin(); !it.atEnd(); ++it) {
    const auto block = it.currentBlock();
    if (const auto *frame = it.currentFrame()) {
      const int first = doc->findBlock(frame->firstPosition()).blockNumber();
      const int last = doc->findBlock(frame->lastPosition()).blockNumber();
      const auto *table = qobject_cast<const QTextTable *>(frame);
      leaves.append({{first, last+1}, em * (table ? table->rows() : last-first+1), 0});
      continue;
    }
    if (!block.isValid())
      continue;
    appendParagraph(leaves, block, em, zoom);
  }
  return leaves;
}
} // namespace Rendering
