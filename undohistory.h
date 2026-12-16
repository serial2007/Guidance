#pragma once
#include <QtWidgets>

// QTextDocument does not expose its undo limit publicly. Trim the oldest
// edit blocks from its internal undo stack so Ctrl+Z keeps only the configured
// number of steps without splitting a multi-command block.
#define private public
#include <QtGui/private/qtextdocument_p.h>
#undef private

inline void trimUndoHistory(QTextDocument *doc, int undoLimit,
                             int redoLimit = -1) {
  if (!doc || undoLimit <= 0)
    return;
  auto *priv = QTextDocumentPrivate::get(doc);
  auto stepEnd = [priv](int start) {
    if (start < 0 || start >= priv->undoStack.size())
      return start;
    if (!priv->undoStack.at(start).block_part)
      return start + 1;
    int i = start;
    while (i < priv->undoStack.size() && !priv->undoStack.at(i).block_end)
      ++i;
    return qMin(i + 1, int(priv->undoStack.size()));
  };
  while (priv->undoState > 0 && !priv->undoStack.isEmpty()) {
    int steps = 0;
    for (int i = 0; i < priv->undoState;) {
      const int next = stepEnd(i);
      if (next <= i)
        return;
      i = next;
      if (++steps > undoLimit)
        break;
    }
    if (steps <= undoLimit)
      break;
    const int removeEnd = qMin(stepEnd(0), priv->undoState);
    if (removeEnd <= 0)
      break;
    priv->undoStack.remove(0, removeEnd);
    priv->undoState -= removeEnd;
  }
  if (redoLimit > 0 && priv->undoState < priv->undoStack.size()) {
    int seen = 0;
    int end = priv->undoState;
    for (int i = priv->undoState; i < priv->undoStack.size();) {
      const int next = stepEnd(i);
      if (next <= i)
        break;
      if (seen == redoLimit) {
        end = i;
        break;
      }
      i = next;
      end = i;
      ++seen;
    }
    if (end < priv->undoStack.size()) {
      priv->undoStack.resize(end);
      priv->emitUndoAvailable(priv->isUndoAvailable());
      priv->emitRedoAvailable(priv->isRedoAvailable());
    }
  }
}
