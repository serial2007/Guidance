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
  if (count >= maxRunRows) return false;
  if (Markdown::sameVerbatim(prev, block)) return true;
  // Adjacent tabbed rows share a grid origin when centred or right-aligned.
  // Keep the group bounded even if every row in the document has tabs.
  return !block.textList() && !prev.textList() && !Markdown::verbatim(block) && !Markdown::verbatim(prev) &&
         block.text().contains(u'\t') && prev.text().contains(u'\t');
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
inline int rowBlock(const QTextTable *table, int row) {
  return row < table->rows() ? table->cellAt(row, 0).firstCursorPosition().blockNumber()
                             : table->lastCursorPosition().blockNumber()+1;
}
// Only split on complete row boundaries, never through a spanning cell.
inline int tableBoundary(const QTextTable *table, int row, int direction) {
  while (row > 0 && row < table->rows()) {
    int next = row;
    for (int col = 0; col < table->columns();) {
      const auto cell = table->cellAt(row, col);
      if (cell.row() < row)
        next = direction > 0 ? qMax(next, cell.row()+cell.rowSpan()) : qMin(next, cell.row());
      col += qMax(1, cell.columnSpan());
    }
    if (next == row) break;
    row = next;
  }
  return row;
}
inline ViewportIndex::Leaf tableEstimate(const QTextTable *table, double em, double zoom,
                                        int begin, int end) {
  const int first = rowBlock(table, begin), past = rowBlock(table, end);
  const int key = table->cellAt(begin, 0).firstCursorPosition().position();
  const int stop = end == table->rows() ? table->lastPosition() :
                   table->cellAt(end, 0).firstCursorPosition().position();
  ViewpointEstimator::Input metadata{em, em, stop-key};
  metadata.rows = end - begin;
  metadata.columns = table->columns();
  metadata.padding = Estimates::dimension(table->format().cellPadding()/zoom);
  const auto h = Estimates::table.estimate(metadata);
  return {{first, past}, h.minimum, h.flow};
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
inline void appendRows(QVector<ViewportIndex::Leaf> &leaves, const QTextTable *table,
                       double em, double zoom, int first, int end) {
  for (int row = first; row < end;) {
    const int next = qMin(end, tableBoundary(table, qMin(end, row + maxRunRows), 1));
    const auto cells = tableEstimate(table, em, zoom, row, next);
    if (!row) appendTable(leaves, cells);
    else leaves.append(cells);
    row = next;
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
        appendRows(leaves, table, em, zoom, 0, table->rows());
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
