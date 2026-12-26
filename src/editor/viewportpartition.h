#pragma once
#include "editor/viewpointestimate.h"
#include "editor/viewportindex.h"

namespace Rendering {
// Harvest logical metadata only. No layout(), glyph shaping or image requests.
// Each top-level frame, consecutive list family or code run stays indivisible.
inline void appendParagraph(QVector<ViewportIndex::Leaf> &leaves, const QTextBlock &block,
                            double em, double zoom) {
  const auto prev = block.previous();
  const int n = block.blockNumber();
  const auto [step, flow, images] = Estimates::forBlock(block, em, zoom);
  const double gap = qMax(0., block.blockFormat().topMargin()/zoom);
  if (!leaves.isEmpty() && prev.isValid() && !QTextCursor(prev).currentTable() &&
      ((block.textList() && prev.textList()) || Markdown::sameCodeBlock(prev, block))) {
    auto &last = leaves.last();
    last.blocks.end = n+1;
    last.minimum += step+gap;
    last.flow += flow;
    last.images = last.images + images;
  } else {
    leaves.append({{n, n+1}, step+gap, flow, images});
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
      if (table) {
        ViewpointEstimator::Input metadata{em, em, table->lastPosition()-table->firstPosition()};
        metadata.rows = table->rows();
        metadata.columns = table->columns();
        metadata.padding = Estimates::dimension(table->format().cellPadding()/zoom);
        const auto h = Estimates::table.estimate(metadata);
        leaves.append({{first, last+1}, h.minimum, h.flow});
      } else {
        leaves.append({{first, last+1}, em * (last-first+1), 0});
      }
      continue;
    }
    if (!block.isValid())
      continue;
    appendParagraph(leaves, block, em, zoom);
  }
  return leaves;
}
} // namespace Rendering
