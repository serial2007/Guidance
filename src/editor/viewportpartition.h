#pragma once
#include "editor/viewpointestimate.h"
#include "editor/viewportindex.h"

namespace Rendering {
// Harvest logical metadata only. No layout(), glyph shaping or image requests.
// A visual run may continue across leaves. Its semantic identity and
// numbering belong to the source, never to the partition boundaries.
inline constexpr int maxRunRows = 12;
inline bool joinRun(const QTextBlock &prev, const QTextBlock &block, int count) {
  if (block.textList() && prev.textList()) {
#if QT_VERSION < QT_VERSION_CHECK(6, 6, 0)
    // Older Qt has no QTextListFormat::setStart for continuation markers.
    return true;
#else
    return count < maxRunRows;
#endif
  }
  return count < maxRunRows && Markdown::sameCodeBlock(prev, block);
}
inline void appendParagraph(QVector<ViewportIndex::Leaf> &leaves, const QTextBlock &block,
                            double em, double zoom) {
  const auto prev = block.previous();
  const int n = block.blockNumber();
  const auto [step, flow, images] = Estimates::forBlock(block, em, zoom);
  const double gap = qMax(0., block.blockFormat().topMargin()/zoom);
  if (!leaves.isEmpty() && prev.isValid() && (QTextCursor(prev).currentTable() ||
      joinRun(prev, block, n - leaves.last().blocks.first))) {
    auto &last = leaves.last();
    last.blocks.end = n+1;
    last.minimum += step+gap;
    last.flow += flow;
    last.images = last.images + images;
  } else {
    leaves.append({{n, n+1}, step+gap, flow, images});
  }
}
inline ViewportIndex::Leaf tableEstimate(const QTextTable *table, double em, double zoom) {
  const auto *doc = table->document();
  const int first = doc->findBlock(table->firstPosition()).blockNumber();
  const int last = doc->findBlock(table->lastPosition()).blockNumber();
  ViewpointEstimator::Input metadata{em, em, table->lastPosition()-table->firstPosition()};
  metadata.rows = table->rows();
  metadata.columns = table->columns();
  metadata.padding = Estimates::dimension(table->format().cellPadding()/zoom);
  const auto h = Estimates::table.estimate(metadata);
  return {{first, last+1}, h.minimum, h.flow};
}
// Qt can collapse the editable paragraph immediately before or after
// a table into its frame. Preserve those boundaries as part of the same
// structural unit, including the shared separator of two adjacent grids.
inline void appendTable(QVector<ViewportIndex::Leaf> &leaves, ViewportIndex::Leaf cells) {
  if (!leaves.isEmpty() && leaves.last().blocks.end == cells.blocks.first) {
    auto &left = leaves.last();
    left.blocks.end = cells.blocks.end;
    left.minimum += cells.minimum;
    left.flow += cells.flow;
  } else {
    leaves.append(cells);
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
        appendTable(leaves, tableEstimate(table, em, zoom));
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
