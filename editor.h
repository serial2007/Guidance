#pragma once
#include "document.h"
#include "monopaint.h"
#include "codescroll.h"
#include "office.h"
#include "undohistory.h"
#include <cmath>
#include "formula.h"
#include "sourcestyles.h"
#include "grammarcheck.h"
#include <QEventLoop>
#include <QNetworkAccessManager>
#include <QNetworkReply>
#include <QNetworkRequest>
#include <QScopeGuard>
#include <QStringDecoder>
#include <QStorageInfo>
#include <QSvgRenderer>
#include <numeric>
#include <optional>
#include <climits>
#include <QtWidgets>
#include <qmarkdowntextedit.h>
#include <linenumberarea.h>
#include <unicode/ubrk.h>
#include "codesyntax.h"
#include "filelink.h"

// Qt scrolls to expose the whole caret when placing it or setting a range.
// Restore synchronously, before the next pointer event is hit-tested.
inline auto keepTextView(QAbstractScrollArea *edit) {
  auto *h = edit->horizontalScrollBar();
  auto *v = edit->verticalScrollBar();
  return qScopeGuard([h, v, x = h->value(), y = v->value()] {
    h->setValue(x);
    v->setValue(y);
  });
}

template <typename Edit>
void restartTextSelection(Edit *edit, const QMouseEvent *event) {
  if (event->button() != Qt::LeftButton || event->modifiers().testFlag(Qt::ShiftModifier))
    return;
  if (!edit->textCursor().hasSelection())
    return;
  // Disarm Qt's text drag before the native press sets the new selection anchor.
  const auto keep = keepTextView(edit);
  edit->setTextCursor(edit->cursorForPosition(event->position().toPoint()));
}

inline void setPaperPalette(QAbstractScrollArea *area) {
  // The splitter stylesheet prevents ordinary palette inheritance in Qt.
  const auto &paper = Markdown::paperPalette();
  area->setPalette(paper);
  area->viewport()->setPalette(paper);
  area->verticalScrollBar()->setPalette(paper);
  area->horizontalScrollBar()->setPalette(paper);
}

inline void guidanceApplyHeadingSpacing(QTextBlockFormat &format, int level,
                                        const QTextDocument *doc) {
  if (level <= 0 || !doc)
    return;
  const double bodyHeight = QFontMetricsF(doc->defaultFont()).height();
  const double headingScale = guidanceHeadingScale(level);
  const int top = qMax(3, qRound(bodyHeight * (0.5 + 0.45 * headingScale)));
  const int bottom =
      qMax(3, qRound(bodyHeight * (0.3 + 0.28 * headingScale)));
  format.setTopMargin(top);
  format.setBottomMargin(bottom);
}

// QTextCursor::setCharFormat preserves the object index of an existing
// float. Replace its character to detach the frame and reserve line height.
inline void inlineFloatingImages(QTextDocument *doc) {
  if (doc->rootFrame()->childFrames().isEmpty())
    return;
  struct Float { int pos, length; QTextImageFormat format; };
  QList<Float> floats;
  for (auto b = doc->begin(); b.isValid(); b = b.next())
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto f = frag.charFormat();
      if (f.isImageFormat() && f.objectIndex() >= 0)
        floats.append({frag.position(), frag.length(), f.toImageFormat()});
    }
  QTextCursor edit(doc);
  for (auto &item : floats) {
    item.format.clearProperty(QTextFormat::ObjectIndex);
    edit.setPosition(item.pos);
    edit.setPosition(item.pos + item.length, QTextCursor::KeepAnchor);
    edit.removeSelectedText();
    for (int n = 0; n < item.length; ++n)
      edit.insertImage(item.format);
  }
}

// A large illustration copied immediately after a heading would otherwise
// put the entire title on the image's bottom baseline. Keep small icons inline.
inline void splitHeadingImages(QTextDocument *doc) {
  inlineFloatingImages(doc);
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (!b.blockFormat().headingLevel() || b.textList() || QTextCursor(b).currentTable())
      continue;
    const auto text = b.text();
    int start = text.size();
    bool large = false;
    for (auto it = b.end(); it != b.begin();) {
      const auto frag = (--it).fragment();
      const auto cf = frag.charFormat();
      if (!cf.isImageFormat()) {
        if (!frag.text().trimmed().isEmpty())
          break;
        continue;
      }
      if (FormulaMeta::isFormula(cf))
        break;
      const auto img = cf.toImageFormat();
      auto extent = qMax(ZoomMeta::baseImageWidth(cf), ZoomMeta::baseImageHeight(cf));
      if (extent <= 0) {
        const auto resource = doc->resource(QTextDocument::ImageResource, QUrl(img.name()));
        const auto size = resource.value<QImage>().deviceIndependentSize();
        extent = qMax(size.width(), size.height());
      }
      if (extent < 64)
        break;
      large = true;
      start = frag.position() - b.position();
    }
    if (!large || text.left(start).trimmed().isEmpty())
      continue;
    QTextCursor split(b);
    split.setPosition(b.position() + start);
    split.insertBlock(Markdown::standardParagraphFormat(doc), QTextCharFormat());
  }
}

inline void normalizeHeadings(QTextDocument *doc, double body, double zoom, bool pure) {
  QTextCursor edit(doc);
  edit.beginEditBlock();
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    auto bf = b.blockFormat();
    const int level = bf.headingLevel();
    if (level <= 0)
      continue;
    guidanceApplyHeadingSpacing(bf, level, doc);
    QTextCursor(b).setBlockFormat(bf);
    const double points = body * guidanceHeadingScale(level);
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      auto f = frag.charFormat();
      if (FormulaMeta::isFormula(f)) {
        const double stored = f.doubleProperty(FormulaMeta::FontSize);
        if (!pure && stored > 0 && qAbs(stored - body) > 0.01)
          continue;
        FormulaMeta::setBaseFontSize(f, points, zoom, f.boolProperty(FontMeta::AutoSize));
      } else if (Markdown::supportsScriptFont(f) || (f.fontFixedPitch() && !f.isImageFormat())) {
        // Inline HTML in a Markdown heading loses Qt's inherited size and weight.
        const auto original = f;
        f.clearProperty(QTextFormat::FontSizeAdjustment);
        if (f.fontPointSize() <= 0 && !f.hasProperty(QTextFormat::FontPixelSize))
          ZoomMeta::setDisplayPointSize(f, points * zoom, zoom, true);
        if (!f.hasProperty(QTextFormat::FontWeight))
          f.setFontWeight(QFont::Bold);
        if (original == f)
          continue;
      } else {
        continue;
      }
      edit.setPosition(frag.position());
      edit.setPosition(frag.position() + frag.length(), QTextCursor::KeepAnchor);
      edit.setCharFormat(f);
    }
  }
  edit.endEditBlock();
  doc->clearUndoRedoStacks();
}

inline int guidanceBlockSpacingGap(const QTextDocument *doc) {
  const double bodyHeight =
      doc ? QFontMetricsF(doc->defaultFont()).height() : 15.0;
  return qMax(Markdown::paragraphGap(doc) + 2, qRound(bodyHeight * 0.65));
}

class WritingPage : public QTextEdit {
  enum DragMode { None, ImageResize, TableResize };
  DragMode dragMode = None;
  QTextBlock pressedTask;
  int selectedImage = -1;
  bool forceFullRelayout = true;
  bool mayHaveObjects = false;
  int lastFormulaRevision = -1;
  qreal lastFormulaDpr = -1.0;
  int lastFormulaScroll = -1;
  int dragImagePos = -1;
  int dragHandle = 0;
  QPoint dragStartPos;
  QRect dragStartRect;
  double dragStartFormulaFont = 0.0;
  double dragStartImageW = 0.0;
  double dragStartImageH = 0.0;
  QPointer<QTextTable> dragTable;
  int dragColumn = 0;
  bool dragTableHorizontal = false;
  int dragRow = 0;
  QList<int> dragStartWidths;
  double dragStartExtra = 0;
  int maxContentWidth = 0;
  int minSideMargin = 16;
  bool fittingImages = false;
  bool syncingLayout = false;
  bool adjustingScrollMargin = false;
  bool reflowing = false;
  bool applyingMonoMetrics = false;
  // Interior edits move the endpoints with the document. Only a change of
  // fence boundaries requires rediscovering the runs.
  QList<QPair<QTextBlock, QTextBlock>> numberedFences;
  int codeGutter = 0;
  QTimer layoutTimer, codeCheckTimer;
  QTextBlock dirtyFirst, dirtyLast;
  int baselineStart = -1, baselineEnd = 0;
  QTimer centeredCursorTimer;
  bool centeredCursorOn = true;
  QTextBlock changedCodeLine, changedCodeEnd;
  bool renumberCode = false;
  int currentSide = -1;
  int canvasLeft = 0;
  QCursor marginArrow;
  bool marginDragging = false;
  int marginAnchorBlock = -1;
  bool marginCursorActive = false;

  static QCursor mirroredArrowCursor() {
    QCursor base(Qt::ArrowCursor);
    const QPixmap pixmap = base.pixmap();
    if (!pixmap.isNull()) {
      QImage image = pixmap.toImage().convertToFormat(QImage::Format_ARGB32);
#if QT_VERSION >= QT_VERSION_CHECK(6, 9, 0)
      image.flip(Qt::Horizontal);
#else
      image = image.mirrored(true, false);
#endif
      QPoint hotspot = base.hotSpot();
      hotspot.setX(qMax(0, image.width() - 1 - hotspot.x()));
      return QCursor(QPixmap::fromImage(image), hotspot.x(), hotspot.y());
    }
    QPixmap arrow(24, 24);
    arrow.fill(Qt::transparent);
    QPainter painter(&arrow);
    painter.setRenderHint(QPainter::Antialiasing);
    QPainterPath path;
    const QList<QPointF> points = {
        {22, 1}, {22, 18}, {18, 14}, {14, 22},
        {11, 20}, {15, 13}, {9, 13}};
    path.moveTo(points.first());
    for (int i = 1; i < points.size(); ++i)
      path.lineTo(points.at(i));
    path.closeSubpath();
    painter.setPen(QPen(QColor("#202020"), 1.2));
    painter.setBrush(Qt::white);
    painter.drawPath(path);
    painter.end();
    return QCursor(arrow, 22, 1);
  }
  bool inLeftMargin(const QPoint &pagePos) const {
    const QRect area = viewport()->geometry();
    const int textLeft = area.left() + canvasLeft + qMax(0, currentSide) -
                         horizontalScrollBar()->value();
    return pagePos.x() >= area.left() && pagePos.x() < textLeft &&
           pagePos.y() >= area.top() && pagePos.y() <= area.bottom();
  }
  QTextBlock blockAtPageY(int pageY) const {
    int viewportY = pageY - viewport()->geometry().top();
    viewportY = qBound(0, viewportY, qMax(0, viewport()->height() - 1));
    auto *self = const_cast<WritingPage *>(this);
    return self->cursorForPosition(QPoint(0, viewportY)).block();
  }
  void selectMarginLines(int pageY) {
    const QTextBlock current = blockAtPageY(pageY);
    if (!current.isValid() || marginAnchorBlock < 0 ||
        marginAnchorBlock >= document()->blockCount())
      return;
    const int first = qMin(marginAnchorBlock, current.blockNumber());
    const int last = qMax(marginAnchorBlock, current.blockNumber());
    const QTextBlock firstBlock = document()->findBlockByNumber(first);
    const QTextBlock lastBlock = document()->findBlockByNumber(last);
    if (!firstBlock.isValid() || !lastBlock.isValid())
      return;
    QTextCursor selection(document());
    selection.setPosition(firstBlock.position());
    selection.setPosition(lastBlock.position() + lastBlock.length() - 1,
                          QTextCursor::KeepAnchor);
    setTextCursor(selection);
  }
  int desiredSideMargin(int viewportWidth) const {
    return maxContentWidth > 0
               ? qMax(minSideMargin, (viewportWidth - maxContentWidth) / 2)
               : minSideMargin;
  }
  bool imageRectFor(int imagePos, QRect *rect) const {
    if (imagePos < 0 || imagePos + 1 >= document()->characterCount())
      return false;
    if (document()->characterAt(imagePos) != QChar::ObjectReplacementCharacter)
      return false;
    QTextCursor a(document()), b(document());
    a.setPosition(imagePos);
    b.setPosition(imagePos + 1);
    QTextCursor test = a;
    test.setPosition(imagePos + 1, QTextCursor::KeepAnchor);
    if (!test.charFormat().isImageFormat())
      return false;
    const QRect r1 = cursorRect(a);
    const QRect r2 = cursorRect(b);
    const int width = qMax(1, r2.left() - r1.left());
    const int height = qMax(1, qMax(r1.height(), r2.height()));
    if (rect)
      *rect = QRect(r1.left(), r1.top(), width, height);
    return true;
  }
  bool imageAt(const QPoint &pos, int *imagePos, QRect *rect) const {
    const QTextCursor c = cursorForPosition(pos);
    for (int p : {c.position(), c.position() - 1}) {
      QRect candidate;
      if (!imageRectFor(p, &candidate))
        continue;
      if (candidate.adjusted(-9, -9, 9, 9).contains(pos)) {
        if (imagePos)
          *imagePos = p;
        if (rect)
          *rect = candidate;
        return true;
      }
    }
    return false;
  }
  bool canResizeImage(int pos) const {
    if (isReadOnly() || pos < 0 || pos + 1 >= document()->characterCount())
      return false;
    QTextCursor c(document());
    c.setPosition(pos + 1);
    return c.charFormat().isImageFormat() &&
           !(pureMarkdown && FormulaMeta::isFormula(c.charFormat()));
  }
  static bool nearImageHandle(const QRect &r, const QPoint &p, int &handle) {
    const int t = qBound(2, qMin(r.width(), r.height()) / 4, 8);
    if (!r.adjusted(-t, -t, t, t).contains(p))
      return false;
    const bool left = qAbs(p.x() - r.left()) <= t;
    const bool right = qAbs(p.x() - r.right()) <= t;
    const bool top = qAbs(p.y() - r.top()) <= t;
    const bool bottom = qAbs(p.y() - r.bottom()) <= t;
    handle = 0;
    if (left && (top || bottom))
      handle |= 1;
    if (right && (top || bottom))
      handle |= 2;
    if ((left || right) && top)
      handle |= 4;
    if ((left || right) && bottom)
      handle |= 8;
    if (handle)
      return true;
    // Edge handles (not corners) resize one dimension.
    if (right || left) {
      if (p.y() >= r.top() && p.y() <= r.bottom()) {
        handle = left ? 1 : 2;
        return true;
      }
    }
    if (top || bottom) {
      if (p.x() >= r.left() && p.x() <= r.right()) {
        handle = top ? 4 : 8;
        return true;
      }
    }
    return false;
  }
  bool tableBoundaryAt(const QPoint &pos, QTextTable **tableOut,
                       int *indexOut,
                       bool *horizontalOut = nullptr) const {
    if (pureMarkdown || isReadOnly() || linkPage)
      return false;
    struct Candidate {
      QTextTable *table = nullptr;
      int index = 0;
      bool horizontal = false;
      double distance = 1e9;
    } bestVertical, bestHorizontal;
    auto *layout = document()->documentLayout();
    if (!layout)
      return false;
    const double scrollX = horizontalScrollBar()->value();
    const double scrollY = verticalScrollBar()->value();
    const int tolerance = 4;
    for (auto *table : Markdown::tables(document())) {
      if (!table || table->columns() < 1 || table->rows() < 1)
        continue;
      const QRectF frame = layout->frameBoundingRect(table);
      if (frame.isEmpty())
        continue;
      // Qt's frame starts at the first cell's text, while its width
      // includes the frame margins. Hit-test the actual collapsed grid.
      const auto format = table->format();
      const auto widths = Markdown::widths(table);
      if (widths.size() != table->columns())
        continue;
      const auto first = table->cellAt(0, 0).format().toTableCellFormat();
      const auto leftPad = first.hasProperty(QTextFormat::TableCellLeftPadding)
                               ? first.leftPadding() : format.cellPadding();
      const double left = frame.left() - scrollX - leftPad - 1.5;
      const auto topPad = first.hasProperty(QTextFormat::TableCellTopPadding)
                              ? first.topPadding() : format.cellPadding();
      const double top = frame.top() - scrollY - topPad - 1.5;
      const double bottom = top + frame.height() - 4 - format.topMargin() - format.bottomMargin();
      if (pos.y() < top - tolerance || pos.y() > bottom + tolerance || pos.x() < left - tolerance)
        continue;
      double right = left;
      int col = 0;
      for (int i = 0; i < widths.size(); ++i) {
        right += widths[i];
        if (pos.x() > right)
          col = i + 1;
        const double distance = qAbs(pos.x() - right);
        if (distance <= tolerance && distance < bestVertical.distance) {
          bestVertical.table = table;
          bestVertical.index = i + 1;
          bestVertical.horizontal = false;
          bestVertical.distance = distance;
        }
      }
      if (pos.x() > right + tolerance)
        continue;
      col = qMin(col, table->columns() - 1);
      for (int row = 1; row <= table->rows(); ++row) {
        double y = bottom;
        if (row < table->rows()) {
          const auto cell = table->cellAt(row, col);
          if (cell.row() != row)
            continue;
          const auto style = cell.format().toTableCellFormat();
          const double pad = style.hasProperty(QTextFormat::TableCellTopPadding)
                                 ? style.topPadding() : format.cellPadding();
          y = layout->blockBoundingRect(cell.firstCursorPosition().block()).top() - scrollY - pad - 1.5;
        }
        const double distance = qAbs(pos.y() - y);
        if (distance <= tolerance && distance < bestHorizontal.distance) {
          bestHorizontal.table = table;
          bestHorizontal.index = row;
          bestHorizontal.horizontal = true;
          bestHorizontal.distance = distance;
        }
        if (y > pos.y() + tolerance)
          break;
      }
    }
    const Candidate &best = bestVertical.table ? bestVertical : bestHorizontal;
    if (!best.table)
      return false;
    if (tableOut)
      *tableOut = best.table;
    if (indexOut)
      *indexOut = best.index;
    if (horizontalOut)
      *horizontalOut = best.horizontal;
    return true;
  }
  static int cellTextWidth(QTextTable *table, int position, int fallback) {
    const auto cell = table->cellAt(position);
    const auto sizes = Markdown::widths(table);
    int width = 0;
    for (int i = 0; i < cell.columnSpan(); ++i)
      width += sizes.value(cell.column() + i);
    return width > 0 ? qMax(1, width - 2 * qCeil(table->format().cellPadding()) - 2) : fallback;
  }
  QList<int> contentWidths(QTextTable *table) const {
    const int padding = qCeil(2 * table->format().cellPadding()) + 3;
    QList<int> widths(table->columns(), qMax(20, padding + 8));
    auto *layout = document()->documentLayout();
    layout->frameBoundingRect(table);
    for (int r = 0; r < table->rows(); ++r) {
      for (int c = 0; c < table->columns(); ++c) {
        const auto cell = table->cellAt(r, c);
        if (cell.column() != c || cell.row() != r)
          continue;
        const int last = cell.lastCursorPosition().position();
        for (auto b = cell.firstCursorPosition().block(); b.isValid() && b.position() <= last; b = b.next()) {
          layout->blockBoundingRect(b);
          // maximumWidth is the unwrapped advance, including inline objects.
          const int needed = qCeil(b.layout()->maximumWidth()) + padding;
          for (int i = c; i < c + cell.columnSpan(); ++i)
            widths[i] = qMax(widths[i], qCeil(double(needed) / cell.columnSpan()));
        }
      }
    }
    return widths;
  }
  void resizeTableTo(const QPoint &pos) {
    if (!dragTable || pureMarkdown || isReadOnly())
      return;
    if (dragTableHorizontal) {
      auto edit = dragTable->firstCursorPosition();
      edit.beginEditBlock();
      Markdown::setRowExtra(dragTable, dragRow,
                            qBound(0.0, dragStartExtra + pos.y() - dragStartPos.y(), 8192.0));
      edit.endEditBlock();
      return;
    }
    const int columns = dragTable->columns();
    if (dragStartWidths.size() != columns || dragColumn < 1 || dragColumn > columns)
      return;
    auto widths = dragStartWidths;
    const int total = std::accumulate(widths.cbegin(), widths.cend(), 0);
    const int available = qMax(columns, viewport()->width() - 2 * currentSide - 4);
    const int minimum = qMin(20, available / columns);
    const bool fit = preferences().value("fitLargeTables", true).toBool();
    const int growth = dragColumn < columns ? qMax(0, widths[dragColumn] - minimum)
                          : fit ? qMax(0, available - total)
                                : qMax(0, 4000 - widths.last());
    const int delta = qBound(qMin(0, minimum - widths[dragColumn - 1]),
                             pos.x() - dragStartPos.x(), growth);
    widths[dragColumn - 1] += delta;
    if (dragColumn < columns)
      widths[dragColumn] -= delta;
    if (widths == Markdown::widths(dragTable))
      return;
    auto f = dragTable->format();
    f.clearProperty(TableMeta::BaseWidths);
    f.clearProperty(TableMeta::PercentInfo);
    f.clearProperty(TableMeta::ContentFit);
    Markdown::setColumnSizes(f, widths);
    dragTable->setFormat(f);
  }

  void resizeImageTo(const QPoint &pos) {
    if (!canResizeImage(dragImagePos) || dragStartRect.width() < 1)
      return;
    QTextCursor selected(document());
    selected.setPosition(dragImagePos);
    selected.setPosition(dragImagePos + 1, QTextCursor::KeepAnchor);
    if (!selected.charFormat().isImageFormat())
      return;
    const int dx = pos.x() - dragStartPos.x();
    const int dy = pos.y() - dragStartPos.y();
    const double baseW = qMax(16, dragStartRect.width());
    const double baseH = qMax(16, dragStartRect.height());
    double newW = baseW, newH = baseH;
    const bool left = dragHandle & 1, right = dragHandle & 2;
    const bool top = dragHandle & 4, bottom = dragHandle & 8;
    if ((left || right) && (top || bottom)) {
      newW = qMax(16.0, baseW + (right ? dx : -dx));
      newH = qMax(16.0, newW * baseH / baseW);
    } else if (left || right) {
      newW = qMax(16.0, baseW + (right ? dx : -dx));
    } else if (top || bottom) {
      newH = qMax(16.0, baseH + (bottom ? dy : -dy));
    } else {
      return;
    }
    auto format = selected.charFormat().toImageFormat();
    if (FormulaMeta::isFormula(format)) {
      const double oldW =
          dragStartImageW > 1.0 ? dragStartImageW : qMax(1.0, format.width());
      const double oldH =
          dragStartImageH > 1.0 ? dragStartImageH : qMax(1.0, format.height());
      double factor = 1.0;
      if ((left || right) && (top || bottom)) {
        const double targetW = qMax(16.0, oldW + (right ? dx : -dx));
        factor = targetW / oldW;
      } else if (left || right) {
        const double targetW = qMax(16.0, oldW + (right ? dx : -dx));
        factor = targetW / oldW;
      } else if (top || bottom) {
        const double targetH = qMax(16.0, oldH + (bottom ? dy : -dy));
        factor = targetH / oldH;
      } else {
        return;
      }
      double oldFont = dragStartFormulaFont > 0.1
                           ? dragStartFormulaFont
                           : format.property(FormulaMeta::FontSize).toDouble();
      if (oldFont <= 0.1)
        oldFont = 11.0;
      const double zoom = ZoomMeta::factor(document());
      FormulaMeta::setBaseFontSize(format, oldFont * factor, zoom);
      selected.setCharFormat(format);
      selectedImage = dragImagePos;
      viewport()->update();
      return;
    }
    ZoomMeta::setDisplayImageSize(format, newW, newH,
                                  ZoomMeta::factor(document()));
    format.clearProperty(ImageMeta::WantedWidth);
    format.clearProperty(ImageMeta::WantedHeight);
    selected.setCharFormat(format);
    selectedImage = dragImagePos;
    viewport()->update();
  }

  bool moveLines(int direction) {
    auto *doc = document();
    if (!doc)
      return false;
    QTextCursor original = textCursor();
    const int anchor = original.anchor();
    const int pos = original.position();
    const int selStart = original.selectionStart();
    const int selEnd = original.selectionEnd();
    QTextBlock first = doc->findBlock(selStart);
    QTextBlock last = original.hasSelection() ? doc->findBlock(selEnd)
                                              : first;
    if (original.hasSelection() && last != first &&
        selEnd == last.position())
      last = last.previous();
    if (!first.isValid() || !last.isValid() ||
        last.position() < first.position())
      return false;

    auto inTable = [](const QTextBlock &b) {
      return b.isValid() && QTextCursor(b).currentTable() != nullptr;
    };
    bool anyCode = false, allCode = true;
    for (QTextBlock b = first; b.isValid() && b.position() <= last.position();
         b = b.next()) {
      if (inTable(b))
        return false;
      if (Markdown::code(b))
        anyCode = true;
      else
        allCode = false;
    }
    if (anyCode && !allCode)
      return false;

    QTextBlock neighbor;
    QTextBlock runStart = first, runEnd = last;
    bool wholeCodeRun = false;
    if (allCode && anyCode) {
      while (Markdown::code(runStart.previous()))
        runStart = runStart.previous();
      while (Markdown::code(runEnd.next()))
        runEnd = runEnd.next();
      wholeCodeRun = original.hasSelection() && first == runStart &&
                     last == runEnd;
      if (wholeCodeRun) {
        neighbor = direction < 0 ? runStart.previous() : runEnd.next();
        if (!neighbor.isValid() || Markdown::code(neighbor) ||
            inTable(neighbor))
          return false;
      } else {
        neighbor = direction < 0 ? first.previous() : last.next();
        if (!neighbor.isValid() || !Markdown::code(neighbor))
          return false;
      }
    } else {
      neighbor = direction < 0 ? first.previous() : last.next();
      if (!neighbor.isValid() || Markdown::code(neighbor) || inTable(neighbor))
        return false;
    }

    QList<QTextBlock> order;
    if (direction < 0) {
      for (QTextBlock b = first; b.isValid() && b.position() <= last.position();
           b = b.next())
        order << b;
      order << neighbor;
    } else {
      order << neighbor;
      for (QTextBlock b = first; b.isValid() && b.position() <= last.position();
           b = b.next())
        order << b;
    }

    const QTextBlock startBlock = direction < 0 ? neighbor : first;
    const QTextBlock endBlock = direction < 0 ? last : neighbor;
    QList<int> slotBlocks;
    for (QTextBlock b = startBlock;
         b.isValid() && b.position() <= endBlock.position(); b = b.next())
      slotBlocks << b.blockNumber();
    if (slotBlocks.size() != order.size())
      return false;

    struct TextRun {
      QString text;
      QTextCharFormat format;
    };
    struct MovedBlock {
      QTextBlockFormat blockFormat;
      QTextCharFormat blockCharFormat;
      QList<TextRun> runs;
    };
    QList<MovedBlock> moved;
    moved.reserve(order.size());
    for (const QTextBlock &b : order) {
      MovedBlock item;
      item.blockFormat = b.blockFormat();
      QTextCursor bc(b);
      item.blockCharFormat = bc.blockCharFormat();
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        item.runs.append({frag.text(), frag.charFormat()});
      }
      moved.append(item);
    }

    const int delta = direction < 0 ? -neighbor.length() : neighbor.length();
    const int maxPos = qMax(0, doc->characterCount() - 1);
    const int newAnchor = qBound(0, anchor + delta, maxPos);
    const int newPos = qBound(0, pos + delta, maxPos);
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (int i = slotBlocks.size() - 1; i >= 0; --i) {
      QTextBlock target = doc->findBlockByNumber(slotBlocks.at(i));
      if (!target.isValid())
        continue;
      const int from = target.position();
      const int to = from + target.length() - 1;
      QTextCursor c(doc);
      c.setPosition(from);
      c.setPosition(to, QTextCursor::KeepAnchor);
      c.removeSelectedText();
      for (const auto &run : moved.at(i).runs)
        c.insertText(run.text, run.format);
      QTextBlock updated = doc->findBlock(from);
      if (updated.isValid()) {
        QTextCursor u(updated);
        if (u.blockFormat() != moved.at(i).blockFormat)
          u.setBlockFormat(moved.at(i).blockFormat);
        if (u.blockCharFormat() != moved.at(i).blockCharFormat)
          u.setBlockCharFormat(moved.at(i).blockCharFormat);
      }
    }
    edit.endEditBlock();
    history.setUndoSelection(anchor, pos);

    QTextCursor result(doc);
    result.setPosition(newAnchor);
    result.setPosition(newPos, QTextCursor::KeepAnchor);
    setTextCursor(result);
    reflowLayout();
    setTextCursor(result);
    ensureCursorVisible();
    return true;
  }

public:
  UndoHistory history;
  std::function<void(QMouseEvent *)> selectionFinished;
  QTextCursor objectAt(const QPoint &point) const {
    const int pos = cursorForPosition(point).position();
    for (int index : {pos, pos - 1}) {
      QRect box;
      if (!imageRectFor(index, &box) || !box.contains(point))
        continue;
      QTextCursor c(document());
      c.setPosition(index);
      c.setPosition(index + 1, QTextCursor::KeepAnchor);
      return c;
    }
    return {};
  }
  CodeScroll codeScroll{this, history.automatic};
  ImageFiles imageFiles;
  bool pureMarkdown = false;
  bool linkPage = false;
  QTextBlockFormat paragraphDefault;
  void undoWithCursor() {
    if (history.step(this, false) && afterUndoRedo)
      afterUndoRedo();
  }
  void redoWithCursor() {
    if (history.step(this, true) && afterUndoRedo)
      afterUndoRedo();
  }
  std::function<void(QImage)> insertPicture;
  std::function<void(QTextDocument *)> zoomFragment;
  std::function<void()> afterPaste;
  std::function<void()> formatAsMarkdown;
  std::function<void(const QTextBlock &)> afterInput;
  std::function<void()> enforceListMarkerFonts;
  std::function<void()> afterUndoRedo;
  std::function<void()> leaveInline;
  WritingPage() {
    setPaperPalette(this);
    setFrameShape(QFrame::NoFrame);
    setBackgroundRole(QPalette::Base);
    setAutoFillBackground(true);
    setHorizontalScrollBarPolicy(Qt::ScrollBarAsNeeded);
    setVerticalScrollBarPolicy(Qt::ScrollBarAlwaysOn);
    setMouseTracking(true);
    viewport()->setMouseTracking(true);
    viewport()->installEventFilter(this);
    installEventFilter(this);
    marginArrow = mirroredArrowCursor();
    codeCheckTimer.setSingleShot(true);
    connect(&codeCheckTimer, &QTimer::timeout, this, [this] {
      // contentsChange runs before Qt has laid out the edited line.
      const auto first = std::exchange(changedCodeLine, {});
      const auto last = std::exchange(changedCodeEnd, {});
      const bool renumber = std::exchange(renumberCode, false);
      if (layoutTimer.isActive())
        return;
      const int oldGutter = codeGutter;
      if (renumber)
        updateCodeGutter();
      if (!first.isValid() || !last.isValid() || oldGutter != codeGutter) {
        reflowLayout();
        return;
      }
      for (auto b = first; b.isValid(); b = b.next()) {
        if (renumber)
          applyMonoMetrics(b);
        // A short custom-font code line can still need new four-cell stops.
        if (b.blockFormat().hasProperty(LayoutMeta::TabGrid) || b.text().contains('\t') ||
            !codeScroll.fitsWithoutScroll(b)) {
          reflowLayout();
          return;
        }
        if (b == last)
          break;
      }
      if (renumber)
        viewport()->update();
    });
    layoutTimer.setSingleShot(true);
    connect(&layoutTimer, &QTimer::timeout, this, &WritingPage::finishLayout);
    auto updateInputFont = [this] {
      if (hasFocus())
        QGuiApplication::inputMethod()->update(Qt::ImFont);
    };
    connect(this, &QTextEdit::currentCharFormatChanged, this, updateInputFont);
    connect(this, &QTextEdit::cursorPositionChanged, this, updateInputFont);
    connect(this, &QTextEdit::cursorPositionChanged, this, [this] {
      centeredCursorTimer.stop();
      centeredCursorOn = true;
    });
    connect(&centeredCursorTimer, &QTimer::timeout, this, [this] {
      centeredCursorOn = !centeredCursorOn;
      viewport()->update(blockCaretRect());
    });
    document()->setBaseUrl(QUrl::fromLocalFile(dataDirectory() + "/"));
    document()->setDocumentMargin(0);
    bindDocumentSignals();
    connect(&imageFiles, &ImageFiles::reloaded, this, &WritingPage::reloadImage);
  }
  void syncTextWidth() { reflowLayout(); }
  QRect textColumn() const {
    // Side margins live in document coordinates, including left overflow.
    const int side = qMax(0, currentSide);
    const auto bounds = viewport()->rect();
    return bounds.adjusted(side, 0, -side, 0).translated(canvasLeft - horizontalScrollBar()->value(), 0);
  }
  QPoint contentOrigin() const {
    return {qBound(0, textColumn().left(), qMax(0, viewport()->width() - 1)), 0};
  }
  void updateChineseIndents() {
    auto *doc = document();
    if (!doc)
      return;
    QList<QPair<int, QTextBlockFormat>> changes;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      auto f = b.blockFormat();
      if (!f.intProperty(BlockMeta::ChineseIndent))
        continue;
      const int want = Formatting::chineseIndentWidth(this, b);
      if (qAbs(f.textIndent() - want) > 0.5) {
        f.setTextIndent(want);
        changes.append({b.position(), f});
      }
    }
    if (changes.isEmpty())
      return;
    QScopedValueRollback<bool> layout(history.automatic, true);
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.first);
      edit.setBlockFormat(change.second);
    }
    edit.endEditBlock();
    viewport()->update();
  }
  void setSideLayout(int maxWidth, int minMargin) {
    maxContentWidth = qMax(0, maxWidth);
    minSideMargin = qMax(0, minMargin);
    reflowLayout();
  }
  void setFitLargeTables(bool on) {
    preferences().setValue("fitLargeTables", on);
    preferences().sync();
    reflowLayout();
  }
  void setFitLargeImages(bool on) {
    preferences().setValue("fitLargeImages", on);
    preferences().sync();
    reflowLayout();
  }
  QFont codeNumberFont() const {
    auto font = codeFont();
    font.setPointSizeF(qMax(6.0, document()->defaultFont().pointSizeF() * 0.85));
    return font;
  }
  void fitLargeImages() {
    if (fittingImages)
      return;
    auto *doc = document();
    if (!doc || doc->textWidth() <= 1)
      return;
    const bool fit = preferences().value("fitLargeImages", true).toBool();
    const double factor = ZoomMeta::factor(doc);
    const int vpW = qMax(1, viewport()->width());
    const int side = desiredSideMargin(vpW);
    QList<Markdown::FormatChange> changes;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      const auto bf = b.blockFormat();
      const qreal baseL = LayoutMeta::baseLeft(bf);
      const qreal baseR = LayoutMeta::baseRight(bf);
      int available = qMax(
          40, int(std::floor(double(vpW) - 2.0 * side - baseL - baseR -
                             qMax(0.0, bf.textIndent()))));
      if (auto *table = QTextCursor(b).currentTable())
        available = cellTextWidth(table, b.position(), available);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto cf = frag.charFormat();
        if (!cf.isImageFormat())
          continue;
        // Formulas keep their requested (body-text) font size even when
        // wider than the page; they must not be scaled to fill the width.
        if (FormulaMeta::isFormula(cf))
          continue;
        auto img = cf.toImageFormat();
        const bool hasWanted =
            img.hasProperty(ImageMeta::WantedWidth) &&
            img.hasProperty(ImageMeta::WantedHeight) &&
            img.property(ImageMeta::WantedWidth).toDouble() > 0 &&
            img.property(ImageMeta::WantedHeight).toDouble() > 0;
        double wantedW = hasWanted
                             ? img.property(ImageMeta::WantedWidth).toDouble()
                             : ZoomMeta::baseImageWidth(cf);
        double wantedH = hasWanted
                             ? img.property(ImageMeta::WantedHeight).toDouble()
                             : ZoomMeta::baseImageHeight(cf);
        if (wantedW <= 0 || wantedH <= 0) {
          const QImage source = imageForFormat(cf);
          if (!source.isNull()) {
            if (wantedW > 0)
              wantedH = wantedW * source.height() / source.width();
            else if (wantedH > 0)
              wantedW = wantedH * source.width() / source.height();
            else {
              wantedW = source.deviceIndependentSize().width();
              wantedH = source.deviceIndependentSize().height();
            }
          }
        }
        if (wantedW <= 0 || wantedH <= 0)
          continue;
        const double displayW = wantedW * factor;
        const double displayH = wantedH * factor;
        double targetW = displayW, targetH = displayH;
        const bool needStore = fit && displayW > available;
        if (!needStore) {
          if (!hasWanted) {
            if (qAbs(img.width() - targetW) <= 0.01 &&
                qAbs(img.height() - targetH) <= 0.01)
              continue;
          } else {
            img.clearProperty(ImageMeta::WantedWidth);
            img.clearProperty(ImageMeta::WantedHeight);
          }
        } else {
          const double scale = double(available) / displayW;
          targetW = available;
          targetH = qMax(1.0, std::round(displayH * scale));
          img.setProperty(ImageMeta::WantedWidth, wantedW);
          img.setProperty(ImageMeta::WantedHeight, wantedH);
        }
        const bool geometryChanged =
            std::abs(img.width() - targetW) > 0.01 ||
            std::abs(img.height() - targetH) > 0.01;
        const bool propsChanged = needStore != hasWanted;
        if (!geometryChanged && !propsChanged)
          continue;
        ZoomMeta::setDisplayImageSize(img, targetW, targetH, factor);
        if (needStore) {
          img.setProperty(ZoomMeta::ImageWidth, wantedW);
          img.setProperty(ZoomMeta::ImageHeight, wantedH);
        }
        changes.append({frag.position(), frag.position() + frag.length(), img});
      }
    }
    if (changes.isEmpty())
      return;
    fittingImages = true;
    Markdown::applyFormats(QTextCursor(doc), changes);
    fittingImages = false;
    viewport()->update();
  }
  void applyMonoMetrics(const QTextBlock &onlyBlock = QTextBlock()) {
    if (applyingMonoMetrics)
      return;
    auto *doc = document();
    if (!doc)
      return;
    const double zoom = qMax(0.01, ZoomMeta::factor(doc));
    const bool zoomed = qAbs(zoom - 1.0) > 1e-6;
    const QString codeFamily = codeFontFamily();
    const bool shading = preferences().value("codeShading", true).toBool();
    double defaultBase = doc->defaultFont().pointSizeF();
    if (defaultBase <= 0.1)
      defaultBase = 11.0;
    defaultBase /= zoom;
    if (defaultBase <= 0.1)
      defaultBase = 11.0;
    auto baseFromFormat = [&](const QTextCharFormat &f,
                              double fallbackBase) -> double {
      if (f.boolProperty(FontMeta::AutoSize))
        return fallbackBase;
      if (f.hasProperty(MonoMeta::BasePointSize)) {
        const double value =
            f.property(MonoMeta::BasePointSize).toDouble();
        if (value > 0.1)
          return value;
      }
      if (f.hasProperty(ZoomMeta::PointSize)) {
        const double value = f.property(ZoomMeta::PointSize).toDouble();
        if (value > 0.1)
          return value;
      }
      if (f.fontPointSize() > 0.1)
        return f.fontPointSize() / zoom;
      return fallbackBase;
    };
    auto monoBaseFormat = [&](const QTextCharFormat &in,
                              double base) -> QTextCharFormat {
      QTextCharFormat out = in;
      out.clearProperty(MonoMeta::Cjk);
      out.clearProperty(MonoMeta::BasePointSize);
      out.clearProperty(QTextFormat::FontLetterSpacing);
      out.clearProperty(QTextFormat::FontLetterSpacingType);
      out.clearProperty(QTextFormat::FontStretch);
      out.setFontFamilies({MonoMeta::family(in, codeFamily)});
      out.setFontFixedPitch(true);
      out.setFontPointSize(base * zoom);
      if (zoomed)
        out.setProperty(ZoomMeta::PointSize, base);
      else
        out.clearProperty(ZoomMeta::PointSize);
      return out;
    };
    QList<Markdown::FormatChange> changes;
    QList<QPair<int, QTextCharFormat>> blockChanges;
    for (auto b = onlyBlock.isValid() ? onlyBlock : doc->begin(); b.isValid();
         b = onlyBlock.isValid() ? QTextBlock() : b.next()) {
      const bool blockCode = Markdown::code(b);
      if (!blockCode) {
        // Shading belongs to the rendered line, not the clipboard or the
        // character format inherited when the cursor leaves inline code.
        auto *layout = b.layout();
        auto decorations = layout->formats();
        decorations.removeIf([](const auto &range) {
          return range.format.boolProperty(LayoutMeta::CodeDecoration);
        });
        const auto ranges = Formatting::inlineCodeRanges(b);
        if (shading)
          for (const auto &range : ranges) {
            QTextCharFormat shade;
            shade.setBackground(QColor("#edf1f6"));
            shade.setProperty(LayoutMeta::CodeDecoration, true);
            decorations.append({range.first - b.position(), range.second - range.first, shade});
          }
        if (decorations != layout->formats()) {
          layout->setFormats(decorations);
          doc->markContentsDirty(b.position(), b.length());
        }
        if (ranges.isEmpty())
          continue;
      }
      QTextCursor bc(b);
      const auto bcf = bc.blockCharFormat();
      const auto styleBase = defaultBase * guidanceHeadingScale(b.blockFormat().headingLevel());
      double blockBase = baseFromFormat(bcf, styleBase);
      if (blockCode && !bcf.hasProperty(MonoMeta::BasePointSize) &&
          !bcf.hasProperty(ZoomMeta::PointSize) &&
          bcf.fontPointSize() <= 0.1) {
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto cf = it.fragment().charFormat();
          if (cf.isImageFormat() || FormulaMeta::isFormula(cf) ||
              cf.property(MonoMeta::Cjk).toBool() ||
              cf.hasProperty(MonoMeta::BasePointSize))
            continue;
          if (cf.fontPointSize() > 0.1) {
            blockBase = cf.fontPointSize() / zoom;
            break;
          }
        }
      }
      // Old rich caches can contain a twice-zoomed point size on just the
      // CJK fragment. A contiguous inline code run has one logical size.
      double inlineBase = 0;
      if (bcf.hasProperty(MonoMeta::Cjk) ||
          bcf.hasProperty(MonoMeta::BasePointSize)) {
        auto nf = monoBaseFormat(bcf, blockBase);
        if (nf != bcf)
          blockChanges.append({b.position(), nf});
      }
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (cf.isImageFormat() || FormulaMeta::isFormula(cf)) {
          inlineBase = 0;
          continue;
        }
        if (!blockCode && !cf.fontFixedPitch()) {
          inlineBase = 0;
          continue;
        }
        const QString text = frag.text();
        const bool hadMeta =
            cf.hasProperty(MonoMeta::Cjk) ||
            cf.hasProperty(MonoMeta::BasePointSize);
        if (blockCode && !hadMeta && std::none_of(text.cbegin(), text.cend(),
              [](QChar ch) { return ch.unicode() >= 0x1100; }))
          continue;
        const QList<MonoMetrics::TextRun> runList =
            MonoMetrics::runs(text);
        bool hasWide = false;
        for (const auto &run : runList) {
          if (run.wide) {
            hasWide = true;
            break;
          }
        }
        if (!blockCode && !inlineBase) {
          inlineBase = baseFromFormat(cf, cf.boolProperty(FontMeta::AutoSize) ? styleBase : blockBase);
          for (auto next = it; !next.atEnd(); ++next) {
            const auto part = next.fragment();
            const auto format = part.charFormat();
            if (format.isImageFormat() || !format.fontFixedPitch())
              break;
            const auto chars = part.text();
            if (std::any_of(chars.cbegin(), chars.cend(), [](QChar ch) {
                  return ch.unicode() >= 32 && ch.unicode() < 127;
                })) {
              inlineBase = baseFromFormat(format, format.boolProperty(FontMeta::AutoSize) ? styleBase : blockBase);
              break;
            }
          }
        }
        const double base = blockCode ? blockBase : inlineBase;
        if (!hasWide) {
          if (!hadMeta)
            continue;
          const auto nf = monoBaseFormat(cf, base);
          if (nf != cf)
            changes.append({frag.position(),
                            frag.position() + frag.length(), nf});
          continue;
        }
        const double display = base * zoom;
        const MonoMetrics::Metrics metrics =
            MonoMetrics::get(MonoMeta::family(cf, codeFamily), display);
        for (const auto &run : runList) {
          QTextCharFormat nf = cf;
          if (run.wide) {
            if (!metrics.valid)
              continue;
            MonoMetrics::applyCjkFormat(nf, metrics);
            nf.setFontFixedPitch(true);
            nf.setProperty(MonoMeta::Cjk, true);
            nf.setProperty(MonoMeta::BasePointSize, base);
            if (zoomed)
              nf.setProperty(ZoomMeta::PointSize, base * metrics.scale);
            else
              nf.clearProperty(ZoomMeta::PointSize);
          } else {
            if (!hadMeta)
              continue;
            nf = monoBaseFormat(cf, base);
          }
          if (nf != cf)
            changes.append({frag.position() + run.start,
                            frag.position() + run.start + run.length, nf});
        }
      }
    }
    if (changes.isEmpty() && blockChanges.isEmpty())
      return;
    applyingMonoMetrics = true;
    QScopedValueRollback<bool> layout(history.automatic, true);
    Markdown::applyFormats(QTextCursor(doc), changes, blockChanges);
    applyingMonoMetrics = false;
  }

  auto deferReflow() { return QScopedValueRollback<bool>(reflowing, true); }
  QRect blockCaretRect() const {
    auto rect = cursorRect();
    const auto c = textCursor();
    const int step = LayoutMeta::bodyStep(c.block());
    if (step > 0) {
      const auto line = c.block().layout()->lineForTextPosition(c.positionInBlock());
      if (line.isValid()) {
        rect.translate(0, qRound(line.lineNumber() * step - line.y()));
        rect.setHeight(step);
      }
    }
    return rect;
  }
  QRegion blockSelectionEdges() const {
    const auto c = textCursor();
    QRegion area;
    if (!c.hasSelection() || c.hasComplexSelection())
      return area;
    // Qt repaints the intervening rows, but the two ends only extend to
    // the glyphs' natural line boxes. In a mixed-size paragraph the
    // inverted row can extend well above and below those boxes.
    auto add = [&](int pos) {
      const auto b = document()->findBlock(pos);
      const auto start = cursorRect(QTextCursor(b)).topLeft();
      const auto line = b.layout()->lineForTextPosition(pos - b.position());
      if (line.isValid())
        MonoMetrics::addSelection(area, b, start, c, line.lineNumber());
    };
    add(c.selectionStart());
    add(c.selectionEnd() - 1);
    return area.intersected(viewport()->rect());
  }
  static void alignBodyBaselines(const QTextBlock &block) {
    const int step = LayoutMeta::bodyStep(block);
    if (step <= 0)
      return;
    // Qt subtracts each line's positive font leading from the fixed-height
    // baseline. A fallback glyph or a bold run can change it mid-paragraph.
    // Additional leading belongs between rows, not above the first glyph.
    const auto percent = block.blockFormat().doubleProperty(LayoutMeta::BodyLeading);
    const int natural = percent > 100 ? qFloor(step * 100.0 / percent) : step;
    const int baseline = qRound(natural * 0.8);
    const auto *layout = block.layout();
    for (int i = 0; i < layout->lineCount(); ++i) {
      auto line = layout->lineAt(i);
      line.setPosition({line.x(), i * step + baseline - line.ascent()});
    }
  }
  void alignEditedLines(int start, int end) const {
    auto *doc = document();
    auto first = doc->findBlock(start);
    auto last = doc->findBlock(end);
    if (!first.isValid())
      return;
    // Qt reshapes the whole table even when only one cell changed.
    // Include neighbouring cells before the first paint, including IME edits.
    if (auto *table = QTextCursor(first).currentTable())
      first = table->firstCursorPosition().block();
    if (!last.isValid())
      last = doc->lastBlock();
    if (auto *table = QTextCursor(last).currentTable())
      last = table->lastCursorPosition().block();
    const auto stop = last.next();
    for (auto b = first; b.isValid() && b != stop; b = b.next())
      alignBodyBaselines(b);
    alignTabGroups(first, stop);
  }
  qreal tabGrid(const QTextCharFormat &format, bool code) const {
    auto font = format.font().resolve(document()->defaultFont());
    if (code || format.fontFixedPitch()) {
      const auto family = MonoMeta::family(format, codeFontFamily());
      const auto base = format.doubleProperty(MonoMeta::BasePointSize);
      if (base > 0)
        font.setPointSizeF(base * ZoomMeta::factor(document()));
      font.setFamilies({family});
      font.setLetterSpacing(QFont::AbsoluteSpacing, 0);
      return MonoMetrics::tabWidth(font, viewport());
    }
    // Automatic Latin/CJK runs share a grid, even when the preceding
    // character switches script. A Song full-width glyph occupies one em.
    if (format.hasProperty(FontMeta::Queue))
      font.setFamilies(format.property(FontMeta::Queue).toStringList());
    else if (format.boolProperty(FontMeta::AutoFamily))
      font.setFamilies(document()->defaultFont().families());
    if (isMonospaceFamily(font.family()))
      return MonoMetrics::tabWidth(font, viewport());
    const int em = font.pixelSize() > 0 ? font.pixelSize()
                                        : qRound(font.pointSizeF() * viewport()->logicalDpiY() / 72.0);
    return 2 * qMax(1, em);
  }
  void setTabGrid(const QTextBlock &b, QTextBlockFormat &f) const {
    const auto text = b.text();
    const int tab = text.indexOf('\t');
    if (tab < 0)
      return;
    auto *table = QTextCursor(b).currentTable();
    const bool code = Markdown::code(b);
    // Coalesce adjacent tabs using the same grid, even across script runs.
    QList<QPair<int, qreal>> grids;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      const int start = fragment.position() - b.position();
      const int at = QStringView(text).mid(start, fragment.length()).indexOf(u'\t');
      if (at < 0)
        continue;
      const auto step = tabGrid(fragment.charFormat(), code);
      if (grids.isEmpty() || grids.last().second != step)
        grids.append({start + at, step});
      if (code || text.indexOf('\t', start + fragment.length()) < 0)
        break;
    }
    const auto grid = grids.first().second;
    if (code && qFuzzyCompare(grid, tabStopDistance()))
      return;
    f.setProperty(LayoutMeta::TabGrid, grid);
    if (f.boolProperty(LayoutMeta::ScrollTabs))
      return; // CodeScroll owns the translated stops while clipped.
    const auto *doc = document();
    const int depth = f.indent() + (b.textList() ? b.textList()->format().indent() : 0);
    const qreal indent = depth * doc->indentWidth() + f.textIndent();
    const qreal available = table ? cellTextWidth(table, b.position(), qFloor(doc->textWidth())) : doc->textWidth();
    const qreal width = qMax(1.0, available - f.leftMargin() - f.rightMargin() - indent - 1);
    const qreal offset = code || table ? 0 : f.leftMargin() + indent - canvasLeft - currentSide;
    QList<QTextOption::Tab> stops;
    auto next = [offset](qreal x, qreal step) {
      return (qFloor((x + offset) / step) + 1) * step - offset;
    };
    qreal x = 0;
    if (grids.size() > 1) {
      // Qt accepts one stop list per paragraph. Shape the fields once to
      // find the next multiple of each tab's own grid, excluding earlier tabs.
      QTextLayout measure(b);
      auto option = doc->defaultTextOption();
      option.setWrapMode(QTextOption::NoWrap);
      option.setAlignment(Qt::AlignLeft);
      measure.setTextOption(option);
      measure.beginLayout();
      auto line = measure.createLine();
      line.setNumColumns(b.length());
      measure.endLayout();
      int field = 0, run = 0;
      for (int i = tab; i >= 0; i = text.indexOf('\t', i + 1)) {
        if (run + 1 < grids.size() && i >= grids[run + 1].first)
          ++run;
        x = next(x + qMax(0.0, line.cursorToX(i) - line.cursorToX(field)), grids[run].second);
        if (x >= width)
          break;
        stops.append(QTextOption::Tab(x, QTextOption::LeftTab));
        field = i + 1;
      }
    }
    for (x = next(x, grid); x < width; x += grid)
      stops.append(QTextOption::Tab(x, QTextOption::LeftTab));
    // One last stop at the text edge: Qt wraps subsequent tabs instead
    // of falling back to its unrelated default interval in the margin.
    stops.append(QTextOption::Tab(width, QTextOption::LeftTab));
    f.setTabPositions(stops);
  }
  void alignTabGroups(QTextBlock first, QTextBlock stop) const {
    auto gridOf = [](const QTextBlock &b) {
      if (!b.isValid())
        return 0.0;
      const auto f = b.blockFormat();
      return (f.alignment() & (Qt::AlignHCenter | Qt::AlignRight)) &&
                     !Markdown::code(b) && !QTextCursor(b).currentTable()
                 ? f.doubleProperty(LayoutMeta::TabGrid) : 0.0;
    };
    // Editing or removing the widest row also moves its neighbours.
    while (gridOf(first.previous()))
      first = first.previous();
    while (gridOf(stop))
      stop = stop.next();
    for (auto b = first; b.isValid() && b != stop;) {
      const auto grid = gridOf(b);
      if (!grid) {
        b = b.next();
        continue;
      }
      const auto format = b.blockFormat();
      const bool center = format.alignment().testFlag(Qt::AlignHCenter);
      QList<QTextLine> rows;
      qreal room = document()->textWidth();
      do {
        document()->documentLayout()->blockBoundingRect(b);
        const auto text = b.text();
        const auto *layout = b.layout();
        for (int i = 0; i < layout->lineCount(); ++i) {
          const auto line = layout->lineAt(i);
          if (!QStringView(text).mid(line.textStart(), line.textLength()).contains(u'\t'))
            continue;
          rows.append(line);
          room = qMin(room, line.width() - qMax(line.naturalTextWidth(), line.horizontalAdvance()));
        }
        b = b.next();
      } while (b != stop && gridOf(b) == grid && b.blockFormat().alignment() == format.alignment() &&
               b.blockFormat().rightMargin() == format.rightMargin());
      // Move the group by whole cells only. Subtract Qt's per-line
      // alignment offset, which varies with the text after the last tab.
      const int cells = qMax(0, qFloor(room / grid));
      const qreal shift = grid * (center ? qMin(cells, qRound(room / (2 * grid))) : cells);
      for (auto line : rows) {
        const auto left = document()->textWidth() - format.rightMargin() - line.width();
        const auto offset = line.cursorToX(line.textStart()) - line.x();
        line.setPosition({left + shift - offset, line.y()});
      }
    }
  }
  void stabilizeBodyLines(QTextBlock first = {}, QTextBlock stop = {}) {
    auto *doc = document();
    const bool local = first.isValid();
    if (!local)
      first = doc->begin();
    const auto base = doc->defaultFont();
    const auto english = preferences().value("englishFontOverride").toString();
    QHash<QFont, int> heights;
    QHash<int, int> formatHeights;
    // Qt normally measures only the fonts actually used to shape the text.
    // Measure every family in the effective queue at the displayed size.
    auto compositeHeight = [&](const QTextCharFormat &cf) {
      const bool local = cf.hasProperty(FontMeta::Queue) || cf.hasProperty(FontMeta::English);
      QStringList families = local ? cf.property(FontMeta::Queue).toStringList() : base.families();
      if (families.isEmpty())
        families = base.families();
      const QString latin = local ? cf.stringProperty(FontMeta::English) : english;
      if (!local && !cf.boolProperty(FontMeta::AutoFamily) && cf.hasProperty(QTextFormat::FontFamilies))
        families = cf.fontFamilies().toStringList();
      else if (!latin.isEmpty() && !families.contains(latin))
        families.append(latin);
      auto font = cf.font().resolve(base);
      // Emphasis changes the ink, not the paragraph's line grid.
      font.setWeight(QFont::Normal);
      font.setItalic(false);
      int height = 0;
      for (const auto &family : families) {
        font.setFamilies({family});
        auto it = heights.constFind(font);
        if (it == heights.cend()) {
          const QFontMetricsF metrics(font, viewport());
          it = heights.insert(font, qCeil(qMax(metrics.height(), metrics.lineSpacing())));
        }
        height = qMax(height, it.value());
      }
      return height;
    };
    QList<QPair<int, QTextBlockFormat>> changes;
    const int gap = Markdown::paragraphGap(doc);
    const qreal defaultHeight = paragraphDefault.isEmpty() ? Markdown::DefaultLineHeight
                                                          : paragraphDefault.lineHeight();
    for (auto b = first; b.isValid() && b != stop; b = b.next()) {
      const auto f = b.blockFormat();
      auto logical = LayoutMeta::storedSpacing(f);
      // Qt collapses an empty paragraph onto the following table and
      // excludes it from hit testing unless it has a block background.
      // An explicit NoBrush keeps the editable line without painting it
      // or inserting a character. Two tables share a frame separator;
      // Qt would hide it at the right edge of the first table instead.
      const bool beforeTable = b.length() == 1 && b.next().isValid() &&
          !QTextCursor(b).currentTable() && QTextCursor(b.next()).currentTable() &&
          !(b.previous().isValid() && QTextCursor(b.previous()).currentTable());
      if (beforeTable && !f.hasProperty(QTextFormat::BackgroundBrush))
        logical.setProperty(QTextFormat::BackgroundBrush, QBrush(Qt::NoBrush));
      else if (!beforeTable && f.hasProperty(QTextFormat::BackgroundBrush) &&
               f.background().style() == Qt::NoBrush)
        logical.clearBackground();
      const bool body = Markdown::bodyLine(b);
      if (body) {
        const bool inherited = f.boolProperty(LayoutMeta::ParagraphDefault);
        const bool useDefault = Markdown::inheritsParagraph(logical, gap) &&
                                !(b.length() == 2 && b.begin().fragment().charFormat().isImageFormat());
        const bool preset = useDefault && !paragraphDefault.isEmpty();
        if (inherited && (!preset || !paragraphDefault.hasProperty(QTextFormat::BlockBottomMargin)))
          logical = Markdown::withoutParagraphDefault(logical, doc);
        if (preset)
          logical.merge(paragraphDefault);
        if (local || inherited || preset) {
          // New paragraphs from the clipboard have logical margins only.
          const auto left = logical.hasProperty(LayoutMeta::BaseLeft) ?
              logical.doubleProperty(LayoutMeta::BaseLeft) : logical.leftMargin();
          const auto right = logical.hasProperty(LayoutMeta::BaseRight) ?
              logical.doubleProperty(LayoutMeta::BaseRight) : logical.rightMargin();
          logical.setProperty(LayoutMeta::BaseLeft, left);
          logical.setProperty(LayoutMeta::BaseRight, right);
          logical.setLeftMargin(canvasLeft + currentSide + left);
          logical.setRightMargin(currentSide + right);
          if (qAbs(logical.lineHeight()) < 0.01) {
            logical.setTopMargin(0);
            logical.setBottomMargin(gap);
            logical.setLineHeight(Markdown::DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
          }
        }
        // Remember the last automatic gap. A custom value must not start
        // scaling just because a later zoom step happens to match it.
        const int previous = logical.hasProperty(LayoutMeta::BodyGap) ? logical.intProperty(LayoutMeta::BodyGap) : gap;
        // Imported paragraphs can specify a line height without a margin.
        // Qt reports 0 for an absent margin, even when the default is nonzero.
        const bool automatic = !logical.hasProperty(QTextFormat::BlockBottomMargin) ||
                               (previous > 0 && logical.bottomMargin() == previous);
        if (automatic)
          logical.setBottomMargin(gap);
        logical.setProperty(LayoutMeta::BodyGap, automatic ? gap : 0);
      }
      // Line spacing inherits independently of margins and paragraph kind.
      // In particular an old bottom margin must not pin the old line height.
      if (logical.hasProperty(LayoutMeta::LineSpacing)) {
        const auto spacing = logical.doubleProperty(LayoutMeta::LineSpacing);
        logical.setLineHeight(spacing > 0 ? spacing : defaultHeight, QTextBlockFormat::ProportionalHeight);
      } else if (!logical.hasProperty(LayoutMeta::ParagraphDefault) &&
                 Markdown::defaultLineHeight(logical) && logical.lineHeight() != defaultHeight &&
                 !Markdown::horizontalRule(b) && !Markdown::standaloneFormula(b) &&
                 !(b.length() == 2 && b.begin().fragment().charFormat().isImageFormat())) {
        logical.setProperty(LayoutMeta::BaseLineHeight, logical.lineHeight());
        logical.setLineHeight(defaultHeight, QTextBlockFormat::ProportionalHeight);
      }
      setTabGrid(b, logical);
      // Scale every dialog percentage from the same font queue height.
      // Qt's proportional height alone measures only glyphs on each line.
      const auto percent = logical.lineHeight();
      bool ordinary = !Markdown::code(b) && !Markdown::horizontalRule(b) &&
                      logical.lineHeightType() == QTextBlockFormat::ProportionalHeight &&
                      percent >= 70 && percent <= 400;
      int height = 0;
      if (ordinary && b.begin().atEnd())
        height = compositeHeight(QTextCursor(b).blockCharFormat());
      for (auto it = b.begin(); ordinary && !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const int index = frag.charFormatIndex();
        auto found = formatHeights.constFind(index);
        if (found == formatHeights.cend()) {
          const auto cf = frag.charFormat();
          // Inline code contributes its own font height. Only embedded
          // objects (images and formulas) require Qt's intrinsic sizing.
          const bool text = Markdown::textFormat(cf).objectType() == QTextFormat::NoObject;
          found = formatHeights.insert(index, text ? compositeHeight(cf) : -1);
        }
        ordinary = found.value() >= 0;
        height = qMax(height, found.value());
      }
      if (ordinary && height > 0) {
        logical.setProperty(LayoutMeta::BodyLeading, percent);
        logical.setLineHeight(qCeil(height * percent / 100), QTextBlockFormat::FixedHeight);
      }
      if (logical != f)
        changes.append({b.position(), logical});
    }
    if (!changes.isEmpty()) {
      QTextCursor cursor(doc);
      cursor.beginEditBlock();
      for (const auto &change : changes) {
        cursor.setPosition(change.first);
        cursor.setBlockFormat(change.second);
      }
      cursor.endEditBlock();
    }
    // During initial import install both the text margins and the final
    // line grid before Qt shapes the document for the first time.
    if (!local && !doc->isLayoutEnabled())
      doc->setLayoutEnabled(true);
    for (auto b = first; b.isValid() && b != stop; b = b.next()) {
      if (!b.blockFormat().hasProperty(LayoutMeta::BodyLeading))
        continue;
      doc->documentLayout()->blockBoundingRect(b);
      alignBodyBaselines(b);
    }
    if (stop.isValid())
      alignBodyBaselines(stop);
    alignTabGroups(first, stop);
  }
  static bool ordinaryRange(QTextBlock first, int end) {
    for (auto b = first; b.isValid(); b = b.next()) {
      if (!Markdown::bodyLine(b) || b.blockFormat().intProperty(BlockMeta::ChineseIndent))
        return false;
      for (auto it = b.begin(); !it.atEnd(); ++it)
        if (!Markdown::supportsScriptFont(it.fragment().charFormat()))
          return false;
      if (end < b.position() + b.length())
        return true;
    }
    return false;
  }
  void finishLayout() {
    if (!dirtyFirst.isValid() || !dirtyLast.isValid() || forceFullRelayout) {
      reflowLayout();
      return;
    }
    layoutTimer.stop();
    auto first = std::exchange(dirtyFirst, {});
    auto last = std::exchange(dirtyLast, {});
    QScopedValueRollback<bool> guard(history.automatic, true);
    stabilizeBodyLines(first, last.next());
  }
  void updateCodeGutter() {
    int longest = 0;
    for (const auto &run : std::as_const(numberedFences))
      longest = qMax(longest, run.second.blockNumber() - run.first.blockNumber() + 1);
    codeGutter = longest ? QFontMetrics(codeNumberFont()).horizontalAdvance(QString::number(longest)) + 14 : 0;
  }
  void updateCodeNumbers() {
    numberedFences.clear();
    if (preferences().value("codeLineNumbers", false).toBool()) {
      for (auto b = document()->begin(); b.isValid(); b = b.next()) {
        if (!Markdown::code(b))
          continue;
        const auto first = b;
        while (Markdown::sameCodeBlock(b, b.next()))
          b = b.next();
        numberedFences.append({first, b});
      }
    }
    updateCodeGutter();
  }
  void reflowLayout() {
    if (reflowing)
      return;
    auto *doc = document();
    if (!doc)
      return;
    reflowing = true;
    layoutTimer.stop();
    dirtyFirst = dirtyLast = {};
    codeCheckTimer.stop();
    changedCodeLine = changedCodeEnd = {};
    renumberCode = false;
    QScopedValueRollback<bool> layoutGuard(history.automatic, true);
    if (enforceListMarkerFonts)
      enforceListMarkerFonts();
    const int vpW = qMax(1, viewport()->width());
    const int side = desiredSideMargin(vpW);
    currentSide = side;
    auto mono = codeFont();
    mono.setPointSizeF(doc->defaultFont().pointSizeF());
    const qreal codeTab = MonoMetrics::tabWidth(mono, viewport());
    if (!qFuzzyCompare(codeTab, tabStopDistance()))
      setTabStopDistance(codeTab);
    if (doc->textWidth() <= 1)
      doc->setTextWidth(vpW);
    applyMonoMetrics();
    auto alignFormulas = [&] {
      const double zoom = ZoomMeta::factor(doc);
      struct FormulaFix {
        int from, to;
        QTextCharFormat format;
      };
      QList<FormulaFix> fixes;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        bool metricsReady = false;
        double blockAscent = 0.0, blockDescent = 0.0;
        auto ensureBlockMetrics = [&] {
          if (metricsReady)
            return;
          metricsReady = true;
          QFont baseFont = doc->defaultFont();
          QTextCursor blockCursor(b);
          const QTextCharFormat blockFormat = blockCursor.blockCharFormat();
          if (blockFormat.hasProperty(QTextFormat::FontFamilies)) {
            const QStringList families =
                blockFormat.fontFamilies().toStringList();
            if (!families.isEmpty())
              baseFont.setFamilies(families);
          }
          if (blockFormat.fontPointSize() > 0.01)
            baseFont.setPointSizeF(blockFormat.fontPointSize());
          blockAscent = 0.0;
          blockDescent = 0.0;
          bool hasText = false;
          for (auto textIt = b.begin(); !textIt.atEnd(); ++textIt) {
            const auto cf = textIt.fragment().charFormat();
            if (cf.isImageFormat() || textIt.fragment().text().isEmpty())
              continue;
            hasText = true;
            QFont font = baseFont;
            if (cf.hasProperty(QTextFormat::FontFamilies)) {
              const QStringList families = cf.fontFamilies().toStringList();
              if (!families.isEmpty())
                font.setFamilies(families);
            }
            if (cf.fontPointSize() > 0.01)
              font.setPointSizeF(cf.fontPointSize());
            const QFontMetricsF metrics(font);
            blockAscent = qMax(blockAscent, metrics.ascent());
            blockDescent = qMax(blockDescent, metrics.descent());
          }
          if (!hasText) {
            // Use the same font a Latin character typed beside the formula
            // would get. No dummy character belongs in the document.
            const bool local = blockFormat.hasProperty(FontMeta::Queue) ||
                               blockFormat.hasProperty(FontMeta::English);
            const auto latin = local ? blockFormat.stringProperty(FontMeta::English) :
                                       preferences().value("englishFontOverride").toString();
            if (!latin.isEmpty() && (local || blockFormat.boolProperty(FontMeta::AutoFamily) ||
                                     !blockFormat.hasProperty(QTextFormat::FontFamilies)))
              baseFont.setFamilies({latin});
            const QFontMetricsF metrics(baseFont, viewport());
            blockAscent = metrics.ascent();
            blockDescent = metrics.descent();
          }
        };
        struct InlineFormula {
          int from = 0;
          int to = 0;
          QTextCharFormat original;
          QTextCharFormat format;
          double baseFont = 11.0;
          double unit = 1.0;
          double descent = 0.0;
          double contentH = 0.0;
          double ascentPx = 0.0;
          double descentPx = 0.0;
          int visualLine = 0;
        };
        QList<InlineFormula> inlineItems;
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const auto cf = frag.charFormat();
          if (!FormulaMeta::isFormula(cf))
            continue;
          const double fallbackBase =
              doc->defaultFont().pointSizeF() > 0.1
                  ? doc->defaultFont().pointSizeF() / zoom
                  : 11.0;
          // Always ignore any stored/initial rendered size and recompute
          // formula geometry from its font size and intrinsic SVG metrics.
          auto nf =
              Formula::normalizedFormat(doc, cf, zoom, fallbackBase);
          bool changed = nf != cf;
          const bool display = cf.boolProperty(FormulaMeta::Display) && Markdown::standaloneFormula(b);
          if (!display) {
            const double w10 = nf.property(FormulaMeta::WidthAt10).toDouble();
            const double h10 = nf.property(FormulaMeta::HeightAt10).toDouble();
            double baseFont = nf.property(FormulaMeta::FontSize).toDouble();
            if (baseFont <= 0.1)
              baseFont = 11.0;
            const double unit = baseFont * zoom / 10.0;
            if (w10 > 0 && h10 > 0 && unit > 0.001) {
              InlineFormula item;
              item.from = frag.position();
              item.to = frag.position() + frag.length();
              item.original = cf;
              item.format = nf;
              item.baseFont = baseFont;
              item.unit = unit;
              item.descent = qBound(
                  0.0,
                  nf.hasProperty(FormulaMeta::DescentFraction)
                      ? nf.property(FormulaMeta::DescentFraction).toDouble()
                      : Formula::formulaDescentFraction(doc, nf),
                  1.0);
              item.contentH = h10 * unit;
              item.descentPx = item.contentH * item.descent;
              item.ascentPx = item.contentH - item.descentPx;
              inlineItems.append(item);
              continue;
            }
          } else {
            FormulaMeta::applyGeometry(nf, zoom);
            changed = true;
          }
          if (changed && nf != cf)
            fixes.append({frag.position(), frag.position() + frag.length(), nf});
        }
        if (!inlineItems.isEmpty()) {
          ensureBlockMetrics();
          if (doc->documentLayout()) {
            // Ensure the block layout reflects any formula width changes
            // before grouping formulas by visual line.
            doc->documentLayout()->blockBoundingRect(b);
          }
          QMap<int, QList<int>> visualLines;
          auto *blockLayout = b.layout();
          for (int i = 0; i < inlineItems.size(); ++i) {
            int lineNumber = 0;
            if (blockLayout && blockLayout->lineCount() > 0) {
              const int localPos = qBound(
                  0, inlineItems.at(i).from - b.position(),
                  qMax(0, b.length() - 1));
              const QTextLine line =
                  blockLayout->lineForTextPosition(localPos);
              if (line.lineNumber() >= 0)
                lineNumber = line.lineNumber();
            }
            inlineItems[i].visualLine = lineNumber;
            visualLines[lineNumber].append(i);
          }
          const double eps = 0.05;
          for (auto lineIt = visualLines.begin();
               lineIt != visualLines.end(); ++lineIt) {
            const QList<int> &group = lineIt.value();
            double maxAscent = 0.0;
            double maxDescent = 0.0;
            for (int index : group) {
              maxAscent =
                  qMax(maxAscent, inlineItems.at(index).ascentPx);
              maxDescent =
                  qMax(maxDescent, inlineItems.at(index).descentPx);
            }
            // All inline formulas share the top anchor. When every formula
            // fits the normal line box, align against the font ascent.
            // Otherwise Qt expands the line to the tallest image and moves
            // the text baseline to (Hmax + Af - Df) / 2; choose the shared
            // baseline B and any extra bottom padding needed so every
            // formula baseline lands on that line baseline.
            double baseline = 0.0;
            double extraBottom = 0.0;
            if (maxAscent <= blockAscent + eps &&
                maxDescent <= blockDescent + eps) {
              baseline = blockAscent;
              if (blockLayout && lineIt.key() < blockLayout->lineCount() &&
                  formulaOnlyLine(b, blockLayout->lineAt(lineIt.key())))
                extraBottom = qCeil(blockAscent + blockDescent) - baseline - maxDescent;
            } else {
              // Qt rounds inline image heights to whole pixels when it
              // computes line ascent/descent. Choose an integer line height K
              // so the shared formula baseline B=(K+Af-Df)/2 is both at or
              // below every formula's ascent (padTop >= 0) and consistent
              // with the rounded height Qt will use for the layout.
              const double minKForAscent =
                  2.0 * maxAscent - blockAscent + blockDescent;
              const double maxKForDescent =
                  2.0 * maxDescent + blockAscent - blockDescent;
              const int lineHeightK =
                  qMax(1, qMax(int(std::ceil(minKForAscent - 1e-6)),
                               int(std::floor(maxKForDescent - 1.0 + 1e-6)) +
                                   1));
              baseline =
                  (lineHeightK + blockAscent - blockDescent) / 2.0;
              const double baseMaxH = baseline + maxDescent;
              extraBottom =
                  baseMaxH < lineHeightK - 0.5 ? lineHeightK - baseMaxH : 0.0;
            }
            int extraIndex = group.first();
            for (int index : group) {
              if (inlineItems.at(index).descentPx >
                  inlineItems.at(extraIndex).descentPx + 0.001)
                extraIndex = index;
            }
            for (int index : group) {
              auto &item = inlineItems[index];
              const double padTop = qMax(0.0, baseline - item.ascentPx);
              const double padBottom =
                  index == extraIndex ? extraBottom : 0.0;
              const double padTop10 = padTop / item.unit;
              const double padBottom10 = padBottom / item.unit;
              QTextImageFormat img = item.format.toImageFormat();
              img.setVerticalAlignment(QTextCharFormat::AlignTop);
              img.setProperty(FormulaMeta::DescentFraction, item.descent);
              img.setProperty(FormulaMeta::InlinePadTop, padTop10);
              img.setProperty(FormulaMeta::InlinePadBottom, padBottom10);
              item.format = img;
              FormulaMeta::applyGeometry(item.format, zoom);
              if (item.format != item.original)
                fixes.append(
                    {item.from, item.to, item.format});
            }
          }
        }
      }
      if (!fixes.isEmpty()) {
        QTextCursor edit(doc);
        edit.beginEditBlock();
        for (const auto &fix : fixes) {
          edit.setPosition(fix.from);
          edit.setPosition(fix.to, QTextCursor::KeepAnchor);
          edit.setCharFormat(fix.format);
        }
        edit.endEditBlock();
      }
    };
    const auto wrapMode = codeWrapMode();
    const bool shading = preferences().value("codeBlockShading", false).toBool();
    if (wrapMode != CodeWrap::Scroll)
      codeScroll.rebuild(false);
    const bool codeWrap = wrapMode != CodeWrap::Overflow;
    updateCodeNumbers();
    {
      QList<QPair<int, QTextBlockFormat>> nonBreakChanges;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        if (!Markdown::code(b))
          continue;
        auto f = b.blockFormat();
        const bool want = !codeWrap;
        const auto fill = shading ? QBrush(QColor("#edf1f6")) : QBrush();
        if (f.nonBreakableLines() != want || f.background() != fill) {
          f.setBackground(fill);
          f.setNonBreakableLines(want);
          nonBreakChanges.append({b.position(), f});
        }
      }
      if (!nonBreakChanges.isEmpty()) {
        QTextCursor edit(doc);
        edit.beginEditBlock();
        for (const auto &change : nonBreakChanges) {
          edit.setPosition(change.first);
          edit.setBlockFormat(change.second);
        }
        edit.endEditBlock();
      }
    }
    QHash<int, double> codeLineWidths;
    QSet<int> codeVisualPositions;
    if (!codeWrap) {
      QList<int> runPositions;
      bool runOverflow = false;
      auto flushCodeRun = [&] {
        if (runOverflow)
          for (int pos : runPositions)
            codeVisualPositions.insert(pos);
        runPositions.clear();
        runOverflow = false;
      };
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        if (!Markdown::code(b) || QTextCursor(b).currentTable()) {
          flushCodeRun();
          continue;
        }
        if (!Markdown::sameCodeBlock(b, b.previous()))
          flushCodeRun();
        double maxLineW = 0.0;
        if (auto *lay = b.layout())
          for (int i = 0; i < lay->lineCount(); ++i) {
            const auto line = lay->lineAt(i);
            maxLineW = qMax(maxLineW, line.naturalTextWidth());
          }
        codeLineWidths.insert(b.position(), maxLineW);
        runPositions.append(b.position());
        const auto f = b.blockFormat();
        const qreal baseL = LayoutMeta::baseLeft(f);
        const qreal baseR = LayoutMeta::baseRight(f);
        const double fitLimit = vpW - 2.0 * side - baseL - baseR - codeGutter;
        if (maxLineW > fitLimit + 0.01)
          runOverflow = true;
      }
      flushCodeRun();
    }
    // Derive display widths from the logical columns, never from a previous fit.
    const bool fitTables = preferences().value("fitLargeTables", true).toBool();
    const auto tables = Markdown::tables(doc);
    QHash<QTextTable *, int> wideTableOrigins;
    double leftOverflow = 0.0;
    if (!fitTables && !tables.isEmpty() && !doc->isLayoutEnabled())
      doc->setLayoutEnabled(true);
    for (auto *table : tables) {
      if (!table || table->columns() < 1)
        continue;
      const auto old = table->format();
      const int cols = table->columns();
      if (linkPage && cols == 3 && table->rows() &&
          table->cellAt(0, 1).firstCursorPosition().charFormat().anchorHref().startsWith("guidance:delete/")) {
        const QFontMetricsF metrics(doc->defaultFont());
        QFont latin = doc->defaultFont();
        const auto english = preferences().value("englishFontOverride").toString();
        if (!english.isEmpty())
          latin.setFamily(english);
        const auto brackets = QFontMetricsF(latin).horizontalAdvance("[]");
        const int remove = qCeil(metrics.horizontalAdvance("删除") + brackets) + 18;
        const int pin = qCeil(metrics.horizontalAdvance("取消固定") + brackets) + 18;
        auto f = old;
        f.setBorder(0);
        f.setCellPadding(3);
        Markdown::setColumnSizes(f, {qMax(40, vpW - 2 * side - remove - pin - 8), remove, pin});
        if (f != old)
          table->setFormat(f);
        for (int row = 0; row < table->rows(); ++row)
          for (int col = 0; col < cols; ++col) {
            auto cell = table->cellAt(row, col);
            auto style = cell.format().toTableCellFormat();
            if (style.topBorder() || style.bottomBorder() || style.leftBorder() || style.rightBorder()) {
              style.setBorder(0);
              cell.setFormat(style);
            }
          }
        continue;
      }
      const int available = qMax(cols, vpW - 2 * side - 4);
      const int minimum = qMin(20, available / cols);
      const bool fitContent = old.boolProperty(TableMeta::ContentFit);
      QList<int> widths = fitContent ? contentWidths(table) : Markdown::baseWidths(table);
      QStringList pct;
      if (old.hasProperty(TableMeta::PercentInfo)) {
        pct = old.property(TableMeta::PercentInfo).toStringList();
      } else if (!fitContent && (old.width().type() == QTextLength::PercentageLength ||
                                 widths.size() != cols || widths.contains(0))) {
        // HTML can omit the table width, individual column widths, or both.
        // Resolve auto columns before laying out and hit-testing the grid.
        const auto width = old.width();
        const bool fixed = width.type() == QTextLength::FixedLength && width.rawValue() > 0;
        const double percent = width.type() == QTextLength::PercentageLength && width.rawValue() > 0
                                   ? width.rawValue() : 100;
        const double target = fixed ? width.rawValue() : available * percent / 100;
        const auto cons = old.columnWidthConstraints();
        QList<double> sizes(cols);
        double remaining = target;
        for (int i = 0; i < cols; ++i) {
          const auto length = cons.value(i);
          if (length.type() != QTextLength::VariableLength && length.rawValue() > 0) {
            sizes[i] = length.value(target);
            remaining -= sizes[i];
          }
        }
        const int missing = sizes.count(0);
        const double share = missing ? qMax(double(minimum), remaining / missing) : 0;
        if (!fixed)
          pct << QString::number(percent);
        widths.clear();
        double edge = 0;
        for (double size : std::as_const(sizes)) {
          if (!size)
            size = share;
          if (fixed) {
            widths << qMax(1, qRound(edge + size) - qRound(edge));
            edge += size;
          } else {
            pct << QString::number(100 * size / target);
          }
        }
      }
      auto nf = old;
      const bool relative = !fitContent && pct.size() == cols + 1 && pct.first().toDouble() > 0;
      if (relative) {
        nf.setProperty(TableMeta::PercentInfo, pct);
        widths.clear();
        for (int i = 1; i <= cols; ++i)
          widths << qMax(1, qRound(1000 * pct[i].toDouble()));
      }
      if (widths.size() == cols && !widths.contains(0)) {
        int total = 0;
        for (int w : widths)
          total += w;
        int target = relative ? qRound(available * pct.first().toDouble() / 100)
                              : total;
        if (fitTables)
          target = qMin(target, available);
        if (target != total) {
          if (!relative && !fitContent) {
            QStringList base;
            for (int w : widths)
              base << QString::number(w);
            nf.setProperty(TableMeta::BaseWidths, base);
          }
          target = qMax(minimum * cols, target);
          for (int i = 0; i < cols; ++i) {
            const int weight = widths[i];
            const int share = qRound(double(target) * weight / total);
            widths[i] = qBound(minimum, share, target - minimum * (cols - i - 1));
            total -= weight;
            target -= widths[i];
          }
        } else {
          nf.clearProperty(TableMeta::BaseWidths);
        }
        if (!fitTables && !fitContent) {
          const auto natural = contentWidths(table);
          if (relative) {
            // A filled table can borrow unused space from shorter columns.
            // Only the excess beyond the text column needs to overflow.
            int deficit = 0, spare = 0;
            for (int i = 0; i < cols; ++i) {
              deficit += qMax(0, natural[i] - widths[i]);
              spare += qMax(0, widths[i] - natural[i]);
            }
            for (int i = 0; i < cols && deficit && spare; ++i) {
              const int room = qMax(0, widths[i] - natural[i]);
              const int take = qMin(room, qRound(double(deficit) * room / spare));
              widths[i] -= take;
              deficit -= take;
              spare -= room;
            }
          }
          const auto requested = widths;
          for (int i = 0; i < cols; ++i)
            widths[i] = qMax(widths[i], natural[i]);
          if (!relative && requested != widths) {
            QStringList base;
            for (int w : requested)
              base << QString::number(w);
            nf.setProperty(TableMeta::BaseWidths, base);
          }
        }
        Markdown::setColumnSizes(nf, widths);
        const int grid = std::accumulate(widths.cbegin(), widths.cend(), 4);
        if (!fitTables && grid > vpW - 2 * side) {
          const int x = nf.alignment().testFlag(Qt::AlignRight) ? vpW - side - grid
                      : nf.alignment().testFlag(Qt::AlignHCenter) ? qFloor((vpW - grid) / 2.0)
                                                                  : side;
          wideTableOrigins.insert(table, x);
          leftOverflow = qMax(leftOverflow, double(-x));
        }
      }
      if (nf != old)
        table->setFormat(nf);
    }
    if (mayHaveObjects)
      fitLargeImages();

    struct BlockLayout {
      bool padded = false;
      bool inTable = false;
      double width = 0.0;
      double xw = 0.0;
      double baseL = 0.0;
      double baseR = 0.0;
      Qt::Alignment align = Qt::AlignLeft;
    };
    QHash<int, BlockLayout> layouts;
    auto alignmentOf = [](Qt::Alignment a) {
      if (a.testFlag(Qt::AlignHCenter))
        return Qt::Alignment(Qt::AlignHCenter);
      if (a.testFlag(Qt::AlignRight))
        return Qt::Alignment(Qt::AlignRight);
      return Qt::Alignment(Qt::AlignLeft);
    };
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      BlockLayout info;
      info.inTable = QTextCursor(b).currentTable() != nullptr;
      const auto bf = b.blockFormat();
      if (!info.inTable && Markdown::code(b) && !codeWrap) {
        const double maxLineW = codeLineWidths.value(b.position(), 0.0);
        // Empty lines have zero advance but share the block's overflow margins.
        if (codeVisualPositions.contains(b.position())) {
          info.padded = true;
          info.width = maxLineW + codeGutter;
        }
      } else if (!info.inTable && mayHaveObjects) {
        double maxImageW = 0.0;
        double maxDisplayFormulaW = 0.0;
        double maxInlineFormulaW = 0.0;
        bool hasImage = false;
        bool hasDisplayFormula = false;
        bool hasInlineFormula = false;
        bool hasText = false;
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const auto cf = frag.charFormat();
          if (!cf.isImageFormat()) {
            if (!frag.text().trimmed().isEmpty())
              hasText = true;
            continue;
          }
          const auto img = cf.toImageFormat();
          const double w = img.width() > 0 ? img.width()
                                           : ZoomMeta::baseImageWidth(cf);
          if (FormulaMeta::isFormula(cf)) {
            if (cf.boolProperty(FormulaMeta::Display) && Markdown::standaloneFormula(b)) {
              hasDisplayFormula = true;
              maxDisplayFormulaW = qMax(maxDisplayFormulaW, w);
            } else {
              hasInlineFormula = true;
              maxInlineFormulaW = qMax(maxInlineFormulaW, w);
            }
          } else {
            hasImage = true;
            maxImageW = qMax(maxImageW, w);
          }
        }
        const qreal baseL = LayoutMeta::baseLeft(bf);
        const qreal baseR = LayoutMeta::baseRight(bf);
        const double fitLimit =
            vpW - 2.0 * side - baseL - baseR - qMax(0.0, bf.textIndent());
        bool visual = hasImage && maxImageW > fitLimit + 0.01;
        double visualWidth = maxImageW;
        if (hasDisplayFormula && maxDisplayFormulaW > fitLimit + 0.01) {
          visual = true;
          visualWidth = qMax(visualWidth, maxDisplayFormulaW);
        }
        if (hasInlineFormula && maxInlineFormulaW > 0.0 &&
            ((!hasText && maxInlineFormulaW > fitLimit + 0.01) ||
             maxInlineFormulaW > vpW)) {
          visual = true;
          visualWidth = qMax(visualWidth, maxInlineFormulaW);
        }
        if (visual && visualWidth > 0.0) {
          info.width = visualWidth;
          info.padded = true;
        }
      }
      if (info.padded) {
        info.align = alignmentOf(bf.alignment());
        info.baseL = LayoutMeta::baseLeft(bf);
        info.baseR = LayoutMeta::baseRight(bf);
        const double leftEdge = side + info.baseL;
        const double rightEdge = vpW - side - info.baseR;
        info.xw = info.align.testFlag(Qt::AlignHCenter)
                      ? (leftEdge + rightEdge) / 2.0 - info.width / 2.0
                      : info.align.testFlag(Qt::AlignRight) ? rightEdge - info.width : leftEdge;
        if (info.xw < 0)
          leftOverflow = qMax(leftOverflow, -info.xw);
      }
      layouts.insert(b.position(), info);
    }
    const int L = qMax(0, int(std::ceil(leftOverflow - 1e-6)));
    const qreal docTW = qreal(L + vpW);
    bool layoutWidthChanged = false;
    if (qAbs(doc->textWidth() - docTW) > 0.01) {
      doc->setTextWidth(docTW);
      layoutWidthChanged = true;
    }

    QList<QPair<int, QTextBlockFormat>> blockChanges;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      const BlockLayout info = layouts.value(b.position());
      auto f = b.blockFormat();
      const bool leaveBody = f.boolProperty(LayoutMeta::ParagraphDefault) && !Markdown::bodyLine(b);
      if (leaveBody)
        f = Markdown::withoutParagraphDefault(f, doc);
      const qreal baseL = LayoutMeta::baseLeft(f);
      const qreal baseR = LayoutMeta::baseRight(f);
      qreal newL = baseL, newR = baseR;
      if (!info.inTable) {
        if (info.padded) {
          if (info.align.testFlag(Qt::AlignRight)) {
            newL = 0;
            newR = side + info.baseR;
          } else if (info.align.testFlag(Qt::AlignHCenter)) {
            if (info.width > vpW)
              newL = qMax(0.0, L + info.xw);
            else
              newL = qMax(0.0, L + info.baseL - info.baseR);
            newR = 0;
          } else {
            newL = L + side + info.baseL;
            newR = 0;
          }
        } else {
          newL = L + side + baseL;
          newR = side + baseR;
        }
      }
      const bool propChanged = !f.hasProperty(LayoutMeta::BaseLeft) ||
                               !f.hasProperty(LayoutMeta::BaseRight);
      bool spacingChanged = leaveBody;
      if (f.hasProperty(QTextFormat::LineHeight) &&
          (!std::isfinite(f.lineHeight()) || f.lineHeight() <= 0)) {
        f = LayoutMeta::logicalSpacing(f);
        spacingChanged = true;
      }
      const int headingLevel = f.headingLevel();
      if (Markdown::code(b)) {
        newL += codeGutter;
        if (!info.inTable) {
          const int gap = guidanceBlockSpacingGap(doc);
          const bool prevCode = Markdown::sameCodeBlock(b, b.previous());
          const bool nextCode = Markdown::sameCodeBlock(b, b.next());
          const qreal top = prevCode ? 0.0 : qreal(gap);
          const qreal bottom = (nextCode ? 0 : gap) + f.intProperty(LayoutMeta::ScrollGap);
          if (qAbs(f.topMargin() - top) > 0.01 ||
              qAbs(f.bottomMargin() - bottom) > 0.01) {
            f.setTopMargin(top);
            f.setBottomMargin(bottom);
            spacingChanged = true;
          }
        }
      } else if (b.textList() && !info.inTable && !headingLevel) {
        // A list is a single group. Pasting and leaving a list can give
        // both neighbours its compact item spacing, even across blank lines.
        const auto previous = b.previous(), next = b.next();
        const int gap = guidanceBlockSpacingGap(doc);
        const int top = previous.isValid() && !previous.textList() ? gap : 0;
        const int bottom = next.isValid() && !next.textList() ? gap : 2;
        if (f.topMargin() != top || f.bottomMargin() != bottom) {
          f.setTopMargin(top);
          f.setBottomMargin(bottom);
          spacingChanged = true;
        }
        if (qAbs(f.lineHeight()) < 0.01) {
          f.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
          spacingChanged = true;
        }
      } else if (headingLevel > 0) {
        const qreal oldTop = f.topMargin();
        const qreal oldBottom = f.bottomMargin();
        const qreal oldLineHeight = f.lineHeight();
        const auto oldLineHeightType = f.lineHeightType();
        guidanceApplyHeadingSpacing(f, headingLevel, doc);
        if (qAbs(oldLineHeight) < 0.01)
          f.setLineHeight(Markdown::DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
        if (qAbs(f.topMargin() - oldTop) > 0.01 ||
            qAbs(f.bottomMargin() - oldBottom) > 0.01 ||
            qAbs(f.lineHeight() - oldLineHeight) > 0.01 ||
            (qAbs(oldLineHeight) < 0.01 &&
             f.lineHeightType() != oldLineHeightType))
          spacingChanged = true;
      } else if (!Markdown::code(b) && qAbs(f.lineHeight()) < 0.01) {
        f.setTopMargin(0);
        f.setBottomMargin(Markdown::paragraphGap(doc));
        f.setLineHeight(Markdown::bodyLine(b) ? Markdown::DefaultLineHeight : 100,
                        QTextBlockFormat::ProportionalHeight);
        spacingChanged = true;
      }
      if (mayHaveObjects && !Markdown::code(b) && !info.inTable) {
        if (Markdown::standaloneFormula(b)) {
          const int gap = guidanceBlockSpacingGap(doc);
          if (f.topMargin() < 0.01) {
            f.setTopMargin(gap);
            spacingChanged = true;
          }
          if (f.bottomMargin() < gap - 0.01) {
            f.setBottomMargin(gap);
            spacingChanged = true;
          }
        }
      }
      if (!spacingChanged && qAbs(f.leftMargin() - newL) <= 0.01 &&
          qAbs(f.rightMargin() - newR) <= 0.01 && !propChanged)
        continue;
      f.setProperty(LayoutMeta::BaseLeft, baseL);
      f.setProperty(LayoutMeta::BaseRight, baseR);
      f.setLeftMargin(newL);
      f.setRightMargin(newR);
      blockChanges.append({b.position(), f});
    }
    if (!blockChanges.isEmpty()) {
      QTextCursor edit(doc);
      edit.beginEditBlock();
      for (const auto &change : blockChanges) {
        edit.setPosition(change.first);
        edit.setBlockFormat(change.second);
      }
      edit.endEditBlock();
    }
    // Qt aligns the whole frame including both margins. Give it the same
    // text area as ordinary paragraphs, even with a left overflow canvas.
    for (auto *table : tables) {
      auto tf = table->format();
      const auto before = doc->findBlock(table->firstPosition() - 1);
      const auto after = doc->findBlock(table->lastPosition() + 1);
      const int gap = guidanceBlockSpacingGap(doc);
      // Paragraph margins do not span a frame boundary. Reserve the
      // shared caret line above the second grid when both frames touch.
      const bool shared = before.length() == 1 && before.previous().isValid() &&
                          QTextCursor(before.previous()).currentTable();
      const int top = shared ? qMax(gap, QFontMetrics(doc->defaultFont()).height() + 3) : gap;
      const bool sharedBelow = after.length() == 1 && after.next().isValid() &&
                               QTextCursor(after.next()).currentTable();
      const int bottom = sharedBelow ? 3 : (after.length() > 1 ? gap : 0);
      // Qt stops aligning a frame wider than its parent. Position its grid
      // explicitly on the same overflow canvas used by images and code.
      const int left = L + wideTableOrigins.value(table, side);
      const int right = wideTableOrigins.contains(table)
          ? qMax(0, L + vpW - left - qRound(tf.width().rawValue()) - 4) : side;
      if (tf.leftMargin() != left || tf.rightMargin() != right ||
          tf.topMargin() != top || tf.bottomMargin() != bottom) {
        tf.setLeftMargin(left);
        tf.setRightMargin(right);
        tf.setTopMargin(top);
        tf.setBottomMargin(bottom);
        table->setFormat(tf);
      }
    }
    const int oldCanvasLeft = canvasLeft;
    canvasLeft = L;
    if (doc->isLayoutEnabled() && (layoutWidthChanged || forceFullRelayout)) {
      doc->markContentsDirty(0, doc->characterCount());
      doc->documentLayout()->documentSize();
    }
    // Visual line groups depend on the final margins and column widths.
    if (mayHaveObjects) {
      if (!doc->isLayoutEnabled())
        doc->setLayoutEnabled(true);
      alignFormulas();
    }
    stabilizeBodyLines();
    if (wrapMode == CodeWrap::Scroll)
      codeScroll.rebuild(true);
    // Recompute clipping if the viewport was resized during guarded reflow.
    forceFullRelayout = vpW != qMax(1, viewport()->width());
    if (forceFullRelayout)
      layoutTimer.start(0);
    if (L != oldCanvasLeft) {
      horizontalScrollBar()->setValue(L);
      QTimer::singleShot(0, this, [this] {
        if (!reflowing)
          horizontalScrollBar()->setValue(canvasLeft);
      });
    }
    reflowing = false;
    viewport()->update();
  }
  void noteDocumentReloaded() { forceFullRelayout = true; }
  void bindDocumentSignals() {
    mayHaveObjects = document()->toRawText().contains(QChar::ObjectReplacementCharacter);
    new DocumentImages(document()->documentLayout());
    // A split or join can copy an oversized block's display margins to a
    // normal paragraph. Recompute from the logical margins once per edit.
    connect(document(), &QTextDocument::blockCountChanged, this, [this] {
      if (!reflowing && !history.automatic && !layoutTimer.isActive() && !codeCheckTimer.isActive())
        layoutTimer.start(0);
    });
    connect(document(), &QTextDocument::contentsChange, this, [this](int pos, int removed, int added) {
      // Capture the actual edit before Qt reshapes it. The active cursor may
      // be elsewhere, and a full reflow has no dirtyFirst/dirtyLast pair.
      if (!reflowing && document()->isLayoutEnabled()) {
        baselineStart = pos;
        baselineEnd = pos + added;
      }
      if (!mayHaveObjects && added > 0) {
        if (added == 1)
          mayHaveObjects = document()->characterAt(pos) == QChar::ObjectReplacementCharacter;
        else
          for (auto block = document()->findBlock(pos);
               block.isValid() && block.position() < pos + added; block = block.next())
            if (block.text().contains(QChar::ObjectReplacementCharacter)) {
              mayHaveObjects = true;
              break;
            }
      }
      if (reflowing || history.automatic)
        return;
      const auto b = document()->findBlock(pos);
      if (auto *table = QTextCursor(b).currentTable();
          table && (table->format().boolProperty(TableMeta::ContentFit) ||
                    !preferences().value("fitLargeTables", true).toBool())) {
        dirtyFirst = dirtyLast = {};
        layoutTimer.start(0);
        return;
      }
      const auto old = history.previousBlock(pos);
      const auto last = document()->findBlock(pos + added);
      if (old.isValid() && last.isValid() &&
          (old.length() != b.length() || old.document()->blockCount() != document()->blockCount()) &&
          (b.length() == 1 || old.length() == 1 || b != last) &&
          ((b.previous().isValid() && QTextCursor(b.previous()).currentTable()) ||
           (last.next().isValid() && QTextCursor(last.next()).currentTable()))) {
        dirtyFirst = dirtyLast = {};
        layoutTimer.start(0);
        return;
      }
      // Restrict ordinary edits to the touched paragraphs. Deleting a
      // table, image, list or fence can change the layout outside the edit.
      if (!forceFullRelayout && currentSide >= 0 && !codeCheckTimer.isActive() &&
          (!layoutTimer.isActive() || (dirtyFirst == b && dirtyLast == last)) &&
          old.isValid() && last.isValid() &&
          (old.document()->blockCount() == document()->blockCount() || numberedFences.isEmpty()) &&
          ordinaryRange(old, pos + removed) && ordinaryRange(b, pos + added)) {
        dirtyFirst = b;
        dirtyLast = last;
        layoutTimer.start(0);
        return;
      }
      dirtyFirst = dirtyLast = {};
      auto insideFence = [](QTextBlock line, int end) {
        if (!Markdown::sameCodeBlock(line.previous(), line))
          return false;
        for (; line.isValid(); line = line.next()) {
          if (!Markdown::sameCodeBlock(line, line.next()) ||
              line.blockFormat().topMargin() || line.blockFormat().bottomMargin())
            return false;
          if (end < line.position() + line.length())
            return true;
        }
        return false;
      };
      if (Markdown::code(b) && codeWrapMode() == CodeWrap::Scroll &&
          b.blockFormat().hasProperty(LayoutMeta::BaseLeft) &&
          old.isValid() && Markdown::code(old) && last.isValid() &&
          (!codeCheckTimer.isActive() || (changedCodeLine == b && changedCodeEnd == last)) &&
          !QTextCursor(b).currentTable() &&
          ((pos + removed < old.position() + old.length() && b == last) ||
           (insideFence(old, pos + removed) && insideFence(b, pos + added)))) {
        changedCodeLine = b;
        changedCodeEnd = last;
        renumberCode |= old.document()->blockCount() != document()->blockCount();
        codeCheckTimer.start(0);
        return;
      }
      if (removed || (b.textList() && pos == b.position()) ||
          b.blockFormat().hasProperty(LayoutMeta::BodyLeading) ||
          b.blockFormat().hasProperty(LayoutMeta::TabGrid) || b.text().contains('\t') ||
          b.blockFormat().boolProperty(BlockMeta::HardBreak) ||
          (b.previous().isValid() && b.previous().blockFormat().boolProperty(BlockMeta::HardBreak)) ||
          (Markdown::code(b) && codeWrapMode() != CodeWrap::Wrap) ||
          !b.blockFormat().hasProperty(LayoutMeta::BaseLeft))
        layoutTimer.start(0);
    });
    connect(document(), &QTextDocument::contentsChanged, this, [this] {
      // Even color-only changes reset line positions. Restore the grid
      // before the first paint, including the block at a separator boundary.
      const int start = std::exchange(baselineStart, -1);
      if (start >= 0 && !reflowing)
        alignEditedLines(start, baselineEnd);
      if (selectedImage < 0)
        return;
      if (selectedImage + 1 >= document()->characterCount()) {
        selectedImage = -1;
        return;
      }
      QTextCursor c(document());
      c.setPosition(selectedImage);
      c.setPosition(selectedImage + 1, QTextCursor::KeepAnchor);
      if (!c.charFormat().isImageFormat()) {
        selectedImage = -1;
        viewport()->update();
      }
    });
  }
  void adoptDocument(QTextDocument *newDocument) {
    layoutTimer.stop();
    dirtyFirst = dirtyLast = {};
    baselineStart = -1;
    codeCheckTimer.stop();
    changedCodeLine = changedCodeEnd = {};
    renumberCode = false;
    codeScroll.reset();
    numberedFences.clear();
    codeGutter = 0;
    imageFiles.reset();
    dragMode = None;
    pressedTask = {};
    dragTable = nullptr;
    auto *old = document();
    if (old->parent() == this)
      old->deleteLater();
    newDocument->setParent(this);
    newDocument->setDocumentMargin(0);
    setDocument(newDocument);
    // QTextEdit keeps the previous insertion format when the next document
    // is empty. Start from this document's own block/character properties.
    setTextCursor(QTextCursor(newDocument));
    if (newDocument->isEmpty())
      setCurrentCharFormat(QTextCharFormat());
    bindDocumentSignals();
    loadLinkedImages();
    lastFormulaRevision = -1;
    lastFormulaDpr = -1.0;
    lastFormulaScroll = -1;
  }
  void clearImageSelection() {
    if (selectedImage >= 0) {
      selectedImage = -1;
      viewport()->update();
    }
  }
  QUrl clipboardBase(const QString &html, const QMimeData *mime, QUrl origin = {}) const {
    // Qt exposes only the fragment in html(). CF_HTML also carries the URL
    // of the page it came from, which is needed for relative src and base.
    if (origin.isEmpty())
      origin = document()->baseUrl();
    const auto header = mime->data("application/x-qt-windows-mime;value=\"HTML Format\"").left(8192);
    static const QRegularExpression sourceRe(
        R"((?:^|[\r\n])SourceURL:[ \t]*([^\r\n]+))", QRegularExpression::CaseInsensitiveOption);
    const auto source = sourceRe.match(header.isEmpty() ? html.left(8192) : QString::fromUtf8(header));
    const QUrl location(source.captured(1).trimmed());
    if (location.isValid() && origin == document()->baseUrl() &&
        (location.scheme() == "http" || location.scheme() == "https"))
      origin = location;
    static const QRegularExpression baseRe(
        "<base\\b[^>]*\\bhref\\s*=\\s*(?:\"([^\"]*)\"|'([^']*)'|([^\\s>]+))",
        QRegularExpression::CaseInsensitiveOption);
    const auto baseMatch = baseRe.match(html);
    if (baseMatch.hasMatch()) {
      QString href = baseMatch.captured(1);
      if (href.isEmpty())
        href = baseMatch.captured(2);
      if (href.isEmpty())
        href = baseMatch.captured(3);
      const auto base = origin.resolved(QUrl(href));
      if (origin.isLocalFile() || base.scheme() == "https" || base.scheme() == "http")
        return base;
    }
    return origin;
  }
  QString imageReference(const QUrl &url, const QImage &image) const {
    const auto base = document()->baseUrl();
    if (url.isLocalFile()) {
      const QString path = QFileInfo(url.toLocalFile()).canonicalFilePath();
      const QDir assets(base.resolved(QUrl("assets/")).toLocalFile());
      if (!path.isEmpty() && assets.exists()) {
        const auto rel = QDir(assets.canonicalPath()).relativeFilePath(path);
        if (QDir::isRelativePath(rel) && !rel.startsWith("../")) {
          QUrl ref;
          ref.setPath("assets/" + rel);
          return ref.toString();
        }
      }
    }
    if ((url.scheme() == "https" || url.scheme() == "http" ||
         (url.isLocalFile() && QFileInfo::exists(url.toLocalFile()))) &&
        !preferences().value("copyPastedImages", true).toBool())
      return url.toString(QUrl::FullyEncoded);
    return Formatting::saveAsset(image, base);
  }
  static QNetworkRequest imageRequest(const QUrl &url) {
    QNetworkRequest request(url);
    request.setTransferTimeout(8000);
    request.setHeader(QNetworkRequest::UserAgentHeader, "Mozilla/5.0 Guidance");
    return request;
  }
  void reloadImage(const QString &path, const QImage &image) {
    auto *doc = document();
    const auto base = doc->baseUrl();
    struct Change { int pos, length; QTextImageFormat format; };
    QList<Change> changes;
    bool found = false;
    for (auto block = doc->begin(); block.isValid(); block = block.next()) {
      for (auto it = block.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (!cf.isImageFormat() || FormulaMeta::isFormula(cf))
          continue;
        auto format = cf.toImageFormat();
        if (ImageFiles::localPath(base, ImageFiles::original(format)) != path)
          continue;
        found = true;
        QImage display = image;
        const double angle = format.doubleProperty(ImageMeta::Rotation);
        if (angle != 0) {
          display = image.transformed(QTransform().rotate(angle), Qt::SmoothTransformation);
          // Rotated previews can be shared with unrelated images.
          const auto ref = Formatting::saveAsset(display, base);
          if (ref.isEmpty())
            continue;
          format.setName(ref);
        }
        const QUrl name(format.name());
        doc->addResource(QTextDocument::ImageResource, name, display);
        doc->addResource(QTextDocument::ImageResource, base.resolved(name), display);
        if (format != cf)
          changes.append({frag.position(), frag.length(), format});
      }
    }
    if (!found)
      return;
    if (!changes.isEmpty()) {
      QTextCursor edit(doc);
      edit.beginEditBlock();
      for (const auto &change : changes) {
        edit.setPosition(change.pos);
        edit.setPosition(change.pos + change.length, QTextCursor::KeepAnchor);
        edit.setCharFormat(change.format);
      }
      edit.endEditBlock();
    }
    doc->markContentsDirty(0, doc->characterCount());
    reflowLayout();
    viewport()->update();
  }
  void loadLinkedImages() {
    auto *doc = document();
    QSet<QUrl> urls;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment().charFormat();
        if (!f.isImageFormat() || FormulaMeta::isFormula(f))
          continue;
        const QUrl url(f.toImageFormat().name());
        if (url.scheme() == "http" || url.scheme() == "https")
          urls.insert(url);
        const auto original = ImageFiles::localPath(doc->baseUrl(), ImageFiles::original(f.toImageFormat()));
        if (!original.isEmpty() && imageFiles.wasOpened(original))
          imageFiles.watch(original);
      }
    }
    if (urls.isEmpty())
      return;
    auto *manager = new QNetworkAccessManager(doc);
    for (const auto &url : urls) {
      auto *reply = manager->get(imageRequest(url));
      connect(reply, &QNetworkReply::finished, this, [this, doc, reply, url] {
        reply->deleteLater();
        if (doc != document() || reply->error() != QNetworkReply::NoError)
          return;
        const auto image = QImage::fromData(reply->readAll());
        if (image.isNull())
          return;
        doc->addResource(QTextDocument::ImageResource, url, image);
        doc->markContentsDirty(0, doc->characterCount());
        reflowLayout();
        viewport()->update();
      });
    }
  }
  void preparePastedImages(QTextDocument &fragment, const QImage &pixels = {},
                           const QMimeData *native = nullptr) {
    struct Run { int pos, length; QTextImageFormat format; };
    QList<Run> runs;
    // The external HTML and native fragment have the same object order.
    // Keep formulas editable even after the source draft directory is gone.
    QStringList embedded;
    bool readEmbedded = false;
    int object = 0;
    for (auto b = fragment.begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment();
        if (!f.charFormat().isImageFormat())
          continue;
        const int index = object;
        object += f.length();
        if (FormulaMeta::isFormula(f.charFormat()))
          continue;
        auto format = f.charFormat().toImageFormat();
        const auto path = ImageFiles::localPath(fragment.baseUrl(), format.name());
        if (native && !path.isEmpty() && !QFileInfo::exists(path)) {
          if (!readEmbedded) {
            readEmbedded = true;
            QTextDocument html;
            html.setHtml(native->html());
            for (auto line = html.begin(); line.isValid(); line = line.next())
              for (auto part = line.begin(); !part.atEnd(); ++part) {
                const auto image = part.fragment();
                if (image.charFormat().isImageFormat())
                  for (int i = 0; i < image.length(); ++i)
                    embedded.append(image.charFormat().toImageFormat().name());
              }
          }
          const auto data = embedded.value(index);
          if (data.startsWith("data:image/png;base64,")) {
            format.setName(data);
            format.clearProperty(ImageMeta::Original);
            format.clearProperty(ImageMeta::Rotation);
          }
        }
        runs.append({f.position(), f.length(), format});
      }
    if (runs.isEmpty())
      return;
    const bool web = fragment.baseUrl().scheme() == "https" || fragment.baseUrl().scheme() == "http";
    auto imageUrl = [&](const QTextImageFormat &format) {
      auto url = QUrl(format.name());
      // A protocol-relative web URL must never become a local UNC path.
      if (url.isRelative() && !url.host().isEmpty() && fragment.baseUrl().isLocalFile())
        url.setScheme("https");
      url = fragment.baseUrl().resolved(url);
      if (web && url.scheme() != "http" && url.scheme() != "https" && url.scheme() != "data")
        return QUrl();
      return url;
    };
    QHash<QUrl, QImage> images;
    QNetworkAccessManager manager;
    QEventLoop loop;
    int pending = 0;
    for (const auto &run : runs) {
      const auto url = imageUrl(run.format);
      if (images.contains(url))
        continue;
      QImage image;
      const bool remote = url.scheme() == "http" || url.scheme() == "https";
      if (runs.size() == 1 && (!remote || pixels.width() > 1 || pixels.height() > 1))
        image = pixels;
      if (image.isNull() && url.isLocalFile())
        image.load(url.toLocalFile());
      if (image.isNull() && url.scheme() == "data")
        image = imageForFormat(run.format);
      if (image.isNull() && remote)
        image = qvariant_cast<QImage>(
            document()->resource(QTextDocument::ImageResource, url));
      images.insert(url, image);
      if (!image.isNull() || !remote)
        continue;
      auto *reply = manager.get(imageRequest(url));
      ++pending;
      connect(reply, &QNetworkReply::finished, &loop, [&, reply, url] {
        if (reply->error() == QNetworkReply::NoError)
          images[url] = QImage::fromData(reply->readAll());
        if (!--pending)
          loop.quit();
      });
    }
    if (pending) {
      QTimer::singleShot(8000, &loop, &QEventLoop::quit);
      loop.exec(QEventLoop::ExcludeUserInputEvents);
    }
    for (auto &run : runs) {
      const auto url = imageUrl(run.format);
      const auto image = images.value(url);
      const auto name = imageReference(url, image);
      const auto ref = name.isEmpty() ? url.toString(QUrl::FullyEncoded) : name;
      if (!image.isNull()) {
        const auto local = document()->baseUrl().resolved(QUrl(ref));
        document()->addResource(QTextDocument::ImageResource, local, image);
        fragment.addResource(QTextDocument::ImageResource, fragment.baseUrl().resolved(QUrl(ref)), image);
      }
      if (run.format.name() == ref)
        continue;
      run.format.setName(ref);
      QTextCursor c(&fragment);
      c.setPosition(run.pos);
      c.setPosition(run.pos + run.length, QTextCursor::KeepAnchor);
      c.setCharFormat(run.format);
    }
  }
  QImage clipboardImageFromMime(const QMimeData *data) const {
    if (!data)
      return {};
    // Windows screenshot tools can offer a flattened DIB alongside the
    // original PNG. Prefer the lossless payload, retaining its alpha channel.
    for (const auto &fmt : data->formats()) {
      if (fmt.compare("image/png", Qt::CaseInsensitive) &&
          fmt.compare("application/x-qt-windows-mime;value=\"PNG\"", Qt::CaseInsensitive))
        continue;
      const auto png = QImage::fromData(data->data(fmt), "PNG");
      if (!png.isNull())
        return png;
    }
    if (data->hasImage()) {
      const auto image = qvariant_cast<QImage>(data->imageData());
      if (!image.isNull())
        return image;
    }
    for (const auto &fmt : data->formats()) {
      if (!fmt.startsWith("image/", Qt::CaseInsensitive))
        continue;
      const auto image = QImage::fromData(data->data(fmt));
      if (!image.isNull())
        return image;
    }
    return {};
  }
  QString htmlVisibleText(const QString &html) const {
    if (html.isEmpty())
      return {};
    QString text = QTextDocumentFragment::fromHtml(html).toPlainText();
    text.remove(QChar::ObjectReplacementCharacter);
    text.remove(QChar(0x200b));
    text.remove(QChar(0xfeff));
    return text.simplified();
  }
  bool htmlHasStructuredContent(const QString &html) const {
    static const QRegularExpression re(
        QStringLiteral("<\\s*(?:ul|ol|li|table|tr|td|th|h[1-6]|strong|b|em|i|a|img|pre|code|blockquote|figure|section|article|header|footer)\\b"),
        QRegularExpression::CaseInsensitiveOption);
    return re.match(html).hasMatch();
  }
  // Office puts the list marker in a conditional span, outside the actual
  // paragraph content. Recover the structure before removing CSS in Markdown.
  static QString officeLists(const QString &html) {
    if (!html.contains("!supportLists", Qt::CaseInsensitive))
      return html;
    static const QRegularExpression item(
        R"(<p\b[^>]*\bmso-list\s*:\s*(l\d+\s+level\d+\s+lfo\d+)[^>]*>\s*)"
        R"(<!(?:--)?\[if\s+!supportLists\](?:--)?>((?:(?!</p>)[\s\S])+?)<!(?:--)?\[endif\](?:--)?>([\s\S]*?)</p>)",
        QRegularExpression::CaseInsensitiveOption);
    static const QRegularExpression numbered(R"(^\d{1,9}[.)、]$)");
    QString result, group, tag;
    qsizetype end = 0;
    auto items = item.globalMatch(html);
    while (items.hasNext()) {
      const auto match = items.next();
      // A bounded repeat of the lookahead above exceeds PCRE2's compiled
      // pattern limit on Windows. Check the marker length before parsing it.
      if (match.capturedLength(2) > 2048)
        continue;
      const auto marker = QTextDocumentFragment::fromHtml(match.captured(2)).toPlainText().trimmed();
      const bool ordered = numbered.match(marker).hasMatch();
      if (!ordered && (marker.size() != 1 || !QStringLiteral("•·●○▪■–-\uf0b7").contains(marker)))
        continue;
      const auto gap = QStringView(html).mid(end, match.capturedStart() - end);
      const auto kind = ordered ? QStringLiteral("ol") : QStringLiteral("ul");
      if (kind != tag || group != match.captured(1) || !gap.trimmed().isEmpty()) {
        if (!tag.isEmpty())
          result += "</" + tag + ">";
        tag = kind;
        group = match.captured(1);
        result += gap;
        result += "<" + tag + ">";
      }
      result += "<li>" + match.captured(3) + "</li>";
      end = match.capturedEnd();
    }
    return tag.isEmpty() ? html : result + "</" + tag + ">" + html.mid(end);
  }
  QImage imageForFormat(const QTextCharFormat &cf) const {
    if (!cf.isImageFormat() || FormulaMeta::isFormula(cf))
      return {};
    const QString name = cf.toImageFormat().name().trimmed();
    if (name.isEmpty())
      return {};
    if (name.startsWith("data:", Qt::CaseInsensitive)) {
      const int comma = name.indexOf(',');
      if (comma > 0)
        return QImage::fromData(QByteArray::fromBase64(
            name.mid(comma + 1).toLatin1()));
      return {};
    }
    const QUrl url(name);
    if (url.isLocalFile())
      return QImage(url.toLocalFile());
    auto *doc = document();
    const QUrl resolved = doc->baseUrl().resolved(url);
    QVariant res = doc->resource(QTextDocument::ImageResource, url);
    QImage image = qvariant_cast<QImage>(res);
    if (image.isNull() && res.canConvert<QPixmap>())
      image = qvariant_cast<QPixmap>(res).toImage();
    if (image.isNull() && resolved != url) {
      res = doc->resource(QTextDocument::ImageResource, resolved);
      image = qvariant_cast<QImage>(res);
      if (image.isNull() && res.canConvert<QPixmap>())
        image = qvariant_cast<QPixmap>(res).toImage();
    }
    if (image.isNull() && resolved.isLocalFile())
      image = QImage(resolved.toLocalFile());
    if (image.isNull() && QFile::exists(name))
      image = QImage(name);
    return image;
  }
  QString selectionPlainText(const QTextCursor &c) const {
    auto *doc = document();
    if (!doc || !c.hasSelection())
      return {};
    const int start = c.selectionStart(), end = c.selectionEnd();
    QString result;
    bool firstBlock = true;
    for (auto b = doc->findBlock(start);
         b.isValid() && b.position() < end; b = b.next()) {
      if (!firstBlock)
        result += QLatin1Char('\n');
      firstBlock = false;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const int from = qMax(start, frag.position());
        const int to = qMin(end, frag.position() + frag.length());
        if (from >= to)
          continue;
        const auto cf = frag.charFormat();
        if (FormulaMeta::isFormula(cf)) {
          const QString source =
              cf.property(FormulaMeta::Source).toString().trimmed();
          if (cf.property(FormulaMeta::Display).toBool())
            result += QStringLiteral("$$\n%1\n$$").arg(source);
          else
            result += QStringLiteral("$%1$").arg(source);
        } else if (cf.isImageFormat()) {
          result += cf.toImageFormat().stringProperty(
              QTextFormat::ImageAltText);
        } else {
          result += frag.text().mid(from - frag.position(),
                                    to - from);
        }
      }
    }
    return result;
  }
  QMimeData *selectionMime(bool rich) const {
    const auto c = textCursor();
    auto *doc = document();
    auto *mime = new QMimeData;
    const auto plain = selectionPlainText(c);
    const bool oneImage = c.selectedText().trimmed() == QString(QChar::ObjectReplacementCharacter);
    if (!rich && (!oneImage || FormulaMeta::isFormula(c.charFormat()))) {
      mime->setText(plain);
      return mime;
    }
    QTextDocument fragmentDoc;
    fragmentDoc.setBaseUrl(doc->baseUrl());
    fragmentDoc.setDefaultFont(doc->defaultFont());
    fragmentDoc.setProperty("guidanceZoomFactor", ZoomMeta::factor(doc));
    QTextCursor fc(&fragmentDoc);
    fc.insertFragment(QTextDocumentFragment(c));
    const auto first = doc->findBlock(c.selectionStart());
    if (first.isValid() && !first.textList() && !QTextCursor(first).currentTable() &&
        c.selectionStart() == first.position()) {
      QTextCursor(fragmentDoc.begin()).setBlockFormat(first.blockFormat());
    }
    // Keep editable objects and relative asset references for Guidance.
    // External applications receive a self-contained HTML fragment below.
    const auto internal = rich ? RichDocument::write(&fragmentDoc).toUtf8() : QByteArray();
    const auto markdown = rich ? Markdown::write(&fragmentDoc, true).toUtf8() : QByteArray();
    const auto zoom = qMax(0.01, ZoomMeta::factor(doc));
    auto baseFont = fragmentDoc.defaultFont();
    if (baseFont.pointSizeF() > 0)
      baseFont.setPointSizeF(baseFont.pointSizeF() / zoom);
    fragmentDoc.setDefaultFont(baseFont);
    struct Replacement { int position, length; QTextCharFormat format; };
    QList<Replacement> replacements;
    for (auto b = fragmentDoc.begin(); b.isValid(); b = b.next()) {
      auto block = LayoutMeta::logicalSpacing(b.blockFormat());
      if (block.boolProperty(LayoutMeta::ScrollTabs))
        block.clearProperty(QTextFormat::TabPositions);
      if (block.hasProperty(LayoutMeta::ScrollGap))
        block.setBottomMargin(block.bottomMargin() - block.intProperty(LayoutMeta::ScrollGap));
      for (auto key : {LayoutMeta::BaseLeft, LayoutMeta::BaseRight}) {
        if (!block.hasProperty(key))
          continue;
        if (key == LayoutMeta::BaseLeft)
          block.setLeftMargin(block.doubleProperty(key));
        else
          block.setRightMargin(block.doubleProperty(key));
      }
      if (block != b.blockFormat())
        QTextCursor(b).setBlockFormat(block);
      if (b.textList()) {
        auto marker = b.charFormat();
        FontMeta::restoreFamilies(marker);
        if (b.length() > 1)
          Markdown::listMarkerStyle(marker);
        if (marker != b.charFormat())
          QTextCursor(b).setBlockCharFormat(marker);
      }
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (!cf.isImageFormat()) {
          auto logical = cf;
          FontMeta::restoreFamilies(logical);
          if (cf.fontPointSize() > 0 && zoom != 1.0)
            logical.setFontPointSize(cf.fontPointSize() / zoom);
          if (logical != cf)
            replacements.append({frag.position(), frag.length(), logical});
          continue;
        }
        QImage image;
        if (FormulaMeta::isFormula(cf)) {
          const auto img = cf.toImageFormat();
          const QSize target(qMax(1, qRound(img.width() * 4 / zoom)),
                             qMax(1, qRound(img.height() * 4 / zoom)));
          const QImage rendered = Formula::displayImage(doc, cf, target);
          if (!rendered.isNull()) {
            image = QImage(rendered.size(), QImage::Format_ARGB32_Premultiplied);
            image.fill(Qt::white);
            QPainter painter(&image);
            painter.drawImage(0, 0, rendered);
            painter.end();
          }
        } else {
          image = imageForFormat(cf);
        }
        if (image.isNull())
          continue;
        QByteArray bytes;
        QBuffer buffer(&bytes);
        buffer.open(QIODevice::WriteOnly);
        if (!image.save(&buffer, "PNG"))
          continue;
        if (oneImage) {
          mime->setData("image/png", bytes);
          mime->setImageData(image);
        }
        auto nf = cf.toImageFormat();
        if (nf.width() > 0)
          nf.setWidth(nf.width() / zoom);
        if (nf.height() > 0)
          nf.setHeight(nf.height() / zoom);
        nf.setProperty(QTextFormat::ImageName,
                       QStringLiteral("data:image/png;base64,") +
                           QString::fromLatin1(bytes.toBase64()));
        replacements.append({frag.position(), frag.length(), nf});
      }
    }
    fc.beginEditBlock();
    for (const auto &[position, length, format] : replacements) {
      fc.setPosition(position);
      fc.setPosition(position + length, QTextCursor::KeepAnchor);
      fc.setCharFormat(format);
    }
    fc.endEditBlock();
    auto html = QTextDocumentFragment(&fragmentDoc).toHtml();
    // Office consumers may import only the marked fragment. Qt places the
    // markers inside the first and last paragraph, losing list/table wrappers.
    html.remove("<!--StartFragment-->").remove("<!--EndFragment-->");
    html.replace("<body>", "<body><!--StartFragment-->");
    html.replace("</body>", "<!--EndFragment--></body>");
    mime->setHtml(html);
    if (rich) {
      mime->setData("text/markdown", markdown);
      mime->setData("application/x-guidance-base", doc->baseUrl().toEncoded());
      mime->setData("application/x-guidance-rich", internal);
    }
    mime->setText(plain);
    return mime;
  }
  QMimeData *createMimeDataFromSelection() const override {
    return selectionMime(preferences().value("copyRichByDefault", true).toBool());
  }
  void copyPlain() {
    if (textCursor().hasSelection())
      QApplication::clipboard()->setMimeData(selectionMime(false));
  }
  void copyRich() {
    if (textCursor().hasSelection())
      QApplication::clipboard()->setMimeData(selectionMime(true));
  }
  bool looksLikeMarkdown(const QString &text) const {
    if (text.isEmpty())
      return false;
    if (Formula::containsFormula(text))
      return true;
    static const QRegularExpression blockSyntax(
        QStringLiteral("(?:^|\\n)[ \\t]{0,3}"
                       "(?:#{1,6}(?:[ \\t]|$)|[-+*][ \\t]|"
                       "\\d{1,9}[.)][ \\t]|>[ \\t]?|```|~~~|\\|.*\\|)"));
    if (blockSyntax.match(text).hasMatch())
      return true;
    static const QRegularExpression inlineSyntax(
        QStringLiteral("\\*\\*[^*\\n]+\\*\\*|__[^_\\n]+__|"
                       "~~[^~\\n]+~~|`[^`\\n]+`|"
                       "!?\\[[^\\]\\n]*\\]\\([^)\\n]+\\)"));
    return inlineSyntax.match(text).hasMatch();
  }
  void finishPaste() {
    if (dirtyFirst.isValid() && dirtyLast.isValid() && afterInput) {
      const auto stop = dirtyLast.next();
      for (auto b = dirtyFirst; b.isValid() && b != stop; b = b.next())
        afterInput(b);
      finishLayout();
    } else {
      if (afterPaste)
        afterPaste();
      reflowLayout();
    }
  }
  void insertTextAsMarkdown(const QString &pasted, bool forceMarkdown,
                            bool imagesPrepared = false) {
    auto c = textCursor();
    const bool literalCode =
        Markdown::code(c.block()) || c.charFormat().fontFixedPitch();
    const bool insertAsSource =
        !forceMarkdown &&
        preferences().value("insertAsSource", false).toBool();
    if (literalCode || insertAsSource) {
      c.beginEditBlock();
      if (c.hasSelection() && !joinBodyLines(c))
        c.removeSelectedText();
      c.insertText(pasted);
      c.endEditBlock();
      setTextCursor(c);
      if (!literalCode)
        finishPaste();
      else if (codeCheckTimer.isActive() && !layoutTimer.isActive())
        applyMonoMetrics(c.block());
      else
        reflowLayout();
      return;
    }
    const QString rawLanguage = forceMarkdown ? QString() : RawCode::detect(pasted);
    const bool rawCode = !rawLanguage.isEmpty();
    QString markdownText =
        rawCode ? RawCode::fenced(pasted, rawLanguage) : pasted;
    static const QRegularExpression styledTag(
        R"(<[a-z][^>]*\sstyle\s*=)", QRegularExpression::CaseInsensitiveOption);
    if (pureMarkdown && !rawCode && styledTag.match(pasted).hasMatch()) {
      QTextDocument stripped;
      Markdown::read(&stripped, pasted);
      markdownText = Markdown::write(&stripped, true);
    }
    QTextDocument temp;
    temp.setBaseUrl(document()->baseUrl());
    temp.setDefaultTextOption(document()->defaultTextOption());
    const double zoom = ZoomMeta::factor(document());
    double baseFont = document()->defaultFont().pointSizeF();
    if (baseFont <= 0.1)
      baseFont = 11.0;
    // Formula geometry is scaled by the zoom factor separately, so the
    // stored base font size must match the unzoomed body text size.
    if (zoom > 0.01)
      baseFont /= zoom;
    auto importFont = document()->defaultFont();
    importFont.setPointSizeF(baseFont);
    temp.setDefaultFont(importFont);
    if (!rawCode && Formula::containsFormula(pasted)) {
      Formula::readMarkdown(
          &temp, markdownText,
          [baseFont, zoom, base = temp.baseUrl()](const QString &source, bool display,
                                                 double storedFont) {
            const double font = storedFont > 0.1 ? storedFont : baseFont;
            return Formula::makeFormat(source, display, font, zoom, base);
          });
    } else {
      Markdown::read(&temp, markdownText);
    }
    if (!pureMarkdown && !rawCode && styledTag.match(pasted).hasMatch())
      WebMeta::importColors(&temp);
    normalizeHeadings(&temp, baseFont, 1, pureMarkdown);
    if (!imagesPrepared)
      preparePastedImages(temp);
    c = textCursor();
    c.beginEditBlock();
    if (c.hasSelection() && !joinBodyLines(c))
      c.removeSelectedText();
    // Qt keeps the destination paragraph format for the first line of a
    // fragment. An empty table cell would lose its opening code fence.
    if (c.block().text().isEmpty() && !temp.begin().textList() &&
        (Markdown::code(temp.begin()) || temp.begin().blockFormat().headingLevel() ||
         temp.begin().blockFormat().intProperty(QTextFormat::BlockQuoteLevel)))
      c.setBlockFormat(temp.begin().blockFormat());
    insertBodyFragment(c, temp);
    c.endEditBlock();
    setTextCursor(c);
    finishPaste();
  }
  QString sourceClipboardMarkdown(const QMimeData *mime) {
    if (mime->hasFormat("application/x-guidance-rich")) {
      const auto base = QUrl::fromEncoded(mime->data("application/x-guidance-base"));
      const bool relocate = base.isLocalFile() && base != document()->baseUrl() &&
                            mime->data("text/markdown").contains("![");
      if (!relocate && pureMarkdown)
        return {};
      QTextDocument fragment;
      fragment.setBaseUrl(base);
      if (!RichDocument::read(&fragment, QString::fromUtf8(mime->data("application/x-guidance-rich"))))
        return {};
      if (relocate)
        preparePastedImages(fragment, {}, mime);
      return Markdown::write(&fragment, pureMarkdown);
    }
    const QString html = webImages(mime->html());
    const bool hasImage = html.contains("<img", Qt::CaseInsensitive);
    if (!hasImage && !htmlVisibleText(html).isEmpty())
      return {};
    const auto pixels = clipboardImageFromMime(mime);
    if (pixels.isNull() && !mime->hasUrls() && !hasImage)
      return {};
    QTextDocument fragment;
    fragment.setBaseUrl(clipboardBase(html, mime));
    if (hasImage) {
      fragment.setHtml(html);
      normalizeWebLinks(fragment, !fragment.baseUrl().isLocalFile());
    }
    if (!fragment.toPlainText().contains(QChar::ObjectReplacementCharacter)) {
      QTextCursor insert(&fragment);
      for (const auto &url : mime->urls()) {
        if ((url.isLocalFile() && !QImageReader::imageFormat(url.toLocalFile()).isEmpty()) ||
            (!pixels.isNull() && (url.scheme() == "https" || url.scheme() == "http")))
          insert.insertImage(url.toString(QUrl::FullyEncoded));
      }
      if (fragment.isEmpty()) {
        if (pixels.isNull())
          return {};
        const auto ref = Formatting::saveAsset(pixels, document()->baseUrl());
        if (ref.isEmpty()) {
          QMessageBox::warning(this, "图片", "无法保存图片。");
          return {};
        }
        insert.insertImage(ref);
        return Markdown::write(&fragment, true).trimmed();
      }
    }
    preparePastedImages(fragment, pixels);
    splitHeadingImages(&fragment);
    return Markdown::write(&fragment, true).trimmed();
  }
  enum class Paste { Rich, Markdown, Plain };
  void pasteRich() { pasteMime(QApplication::clipboard()->mimeData(), Paste::Rich); }
  void pasteMarkdown() { pasteMime(QApplication::clipboard()->mimeData(), Paste::Markdown); }
  void pastePlain() { pasteMime(QApplication::clipboard()->mimeData(), Paste::Plain); }
  static QString webImages(QString html) {
    // Qt treats HTML5 figure elements as inline content, which can put the
    // photo on the baseline of the previous paragraph or its edit link.
    static const QRegularExpression figures(R"(<(/?)(?:figure|figcaption)(?=[\s>]))",
                                             QRegularExpression::CaseInsensitiveOption);
    html.replace(figures, "<\\1div");
    // Lazy loaders often put a transparent pixel in src until scrolled into view.
    static const QRegularExpression tags("<img\\b[^>]*>", QRegularExpression::CaseInsensitiveOption);
    static const QRegularExpression src(R"rx(\s(src|data-src|data-original|srcset|data-srcset)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+)))rx",
                                        QRegularExpression::CaseInsensitiveOption);
    auto matches = tags.globalMatch(html);
    QString result;
    qsizetype copied = 0;
    while (matches.hasNext()) {
      const auto m = matches.next();
      auto tag = m.captured();
      QRegularExpressionMatch original;
      QString source, lazy, variants;
      auto attributes = src.globalMatch(tag);
      while (attributes.hasNext()) {
        const auto a = attributes.next();
        const auto value = a.captured(a.lastCapturedIndex()).trimmed();
        const auto name = a.captured(1).toLower();
        if (name == "src") {
          original = a;
          source = value;
        } else if (name.endsWith("srcset"))
          variants = value;
        else if (!value.isEmpty())
          lazy = value;
      }
      if (lazy.isEmpty() && (source.isEmpty() || source.startsWith("data:image/")))
        lazy = variants.section(',', 0, 0).simplified().section(' ', 0, 0);
      if (lazy.isEmpty())
        continue;
      const auto attr = " src=\"" + lazy.replace('"', "&quot;") + "\"";
      if (original.hasMatch())
        tag.replace(original.capturedStart(), original.capturedLength(), attr);
      else
        tag.insert(4, attr);
      result += QStringView(html).mid(copied, m.capturedStart() - copied);
      result += tag;
      copied = m.capturedEnd();
    }
    return copied ? result + html.mid(copied) : html;
  }
  static void normalizeWebLinks(QTextDocument &fragment, bool resolve) {
    const auto base = fragment.baseUrl();
    struct Link { int pos, length; QTextCharFormat format; };
    QList<Link> links;
    for (auto b = fragment.begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        auto format = frag.charFormat();
        const auto href = format.anchorHref();
        // Qt marks the first letter after an HTML id as an anchor and can
        // drop IsAnchor on the rest of a real link. Only href denotes a link.
        format.clearProperty(QTextFormat::AnchorName);
        if (href.isEmpty()) {
          format.clearProperty(QTextFormat::IsAnchor);
          format.clearProperty(QTextFormat::AnchorHref);
        } else {
          format.setAnchor(true);
          if (resolve && QUrl(href).isRelative())
            format.setAnchorHref(base.resolved(QUrl(href)).toString(QUrl::FullyEncoded));
        }
        if (format != frag.charFormat())
          links.append({frag.position(), frag.length(), format});
      }
    QTextCursor edit(&fragment);
    edit.beginEditBlock();
    for (const auto &run : links) {
      edit.setPosition(run.pos);
      edit.setPosition(run.pos + run.length, QTextCursor::KeepAnchor);
      edit.setCharFormat(run.format);
    }
    edit.endEditBlock();
  }
  void pasteMime(const QMimeData *mime, Paste mode, const QUrl &origin = {}) {
    if (!mime || isReadOnly())
      return;
    const auto target = textCursor();
    if (Markdown::code(target.block()) || currentCharFormat().fontFixedPitch()) {
      // Protect code before handling internal fragments, CSS or image URLs.
      auto text = RawCode::normalized(mime->text());
      if (text.isEmpty() && mime->hasHtml())
        text = QTextDocumentFragment::fromHtml(mime->html()).toPlainText();
      if (!text.isEmpty())
        insertTextAsMarkdown(text, false);
      return;
    }
    const bool markdownDefault = mode == Paste::Rich && pureMarkdown;
    if (mode != Paste::Plain && mime->hasFormat("application/x-guidance-rich")) {
      QTextDocument temp;
      const auto base = QUrl::fromEncoded(mime->data("application/x-guidance-base"));
      temp.setBaseUrl(base.isLocalFile() ? base : document()->baseUrl());
      if (RichDocument::read(
              &temp, QString::fromUtf8(
                         mime->data("application/x-guidance-rich")))) {
        if (markdownDefault || mode == Paste::Markdown) {
          bool hasAssets = false;
          for (auto b = temp.begin(); b.isValid() && !hasAssets; b = b.next())
            for (auto it = b.begin(); !it.atEnd(); ++it) {
              const auto f = it.fragment().charFormat();
              if (f.isImageFormat() && !FormulaMeta::isFormula(f)) {
                hasAssets = true;
                break;
              }
            }
          if (!hasAssets && mime->hasFormat("text/markdown")) {
            const auto md = QString::fromUtf8(mime->data("text/markdown"));
            if (!md.isEmpty()) {
              insertTextAsMarkdown(RawCode::normalized(md), true);
              return;
            }
          }
        }
        preparePastedImages(temp, {}, mime);
        if (markdownDefault || mode == Paste::Markdown) {
          insertTextAsMarkdown(Markdown::write(&temp, true), true, true);
          return;
        }
        normalizeHeadings(&temp, document()->defaultFont().pointSizeF() / ZoomMeta::factor(document()), 1, false);
        QTextCursor c = textCursor();
        c.beginEditBlock();
        joinBodyLines(c);
        insertBodyFragment(c, temp);
        c.endEditBlock();
        setTextCursor(c);
        finishPaste();
        return;
      }
    }
    if (mode != Paste::Plain && mime->hasFormat("text/markdown") &&
        !mime->hasFormat("application/x-guidance-rich")) {
      const auto md = QString::fromUtf8(mime->data("text/markdown"));
      if (!md.isEmpty()) {
        insertTextAsMarkdown(RawCode::normalized(md), true);
        return;
      }
    }
    const QString html = webImages(officeLists(mime->html()));
    const QString plain = RawCode::normalized(mime->text());
    const QImage image = clipboardImageFromMime(mime);
    const bool imageOnly = htmlVisibleText(html).isEmpty();
    const bool formulaSource = (mode != Paste::Rich || markdownDefault) &&
                               Formula::containsFormula(plain);
    const bool htmlImage = html.contains("<img", Qt::CaseInsensitive);
    if (mime->hasUrls() && imageOnly && pasteImageFiles(mime->urls()))
      return;
    if (!image.isNull() && imageOnly && !formulaSource && !htmlImage &&
        mime->urls().size() == 1 &&
        (mime->urls().first().scheme() == "https" || mime->urls().first().scheme() == "http")) {
      const auto ref = imageReference(mime->urls().first(), image);
      if (!ref.isEmpty()) {
        document()->addResource(QTextDocument::ImageResource, document()->baseUrl().resolved(QUrl(ref)), image);
        auto c = textCursor();
        c.insertImage(ref);
        setTextCursor(c);
        reflowLayout();
        return;
      }
    }
    if (!image.isNull() && imageOnly && !formulaSource && !htmlImage && insertPicture) {
      insertPicture(image);
      return;
    }
    if (markdownDefault && !plain.isEmpty() &&
        (!htmlHasStructuredContent(html) || (imageOnly && formulaSource))) {
      if (looksLikeMarkdown(plain) || !RawCode::detect(plain).isEmpty()) {
        insertTextAsMarkdown(plain, false);
        return;
      }
      if (!insertTextWithScriptFonts(plain))
        insertPlainText(plain);
      return;
    }
    if (!html.isEmpty() && (mode == Paste::Rich ||
                            (imageOnly && !formulaSource && htmlImage))) {
      if (!plain.isEmpty() && !htmlHasStructuredContent(html) &&
          (!RawCode::detect(plain).isEmpty() || looksLikeMarkdown(plain))) {
        insertTextAsMarkdown(plain, false);
        return;
      }
      QTextDocument fragment;
      fragment.setBaseUrl(clipboardBase(html, mime, origin));
      fragment.setDefaultFont(document()->defaultFont());
      if (markdownDefault && !imageOnly) {
        // Strip web styles before Qt turns CSS into semantic emphasis.
        static const QRegularExpression styles(
            R"rx(<style\b[^>]*>[\s\S]*?</style\s*>|(<[a-z][^<>]*?)\sstyle\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]+))rx",
            QRegularExpression::CaseInsensitiveOption);
        fragment.setHtml(QString(html).replace(styles, "\\1"));
        normalizeWebLinks(fragment, !origin.isEmpty() || !fragment.baseUrl().isLocalFile());
        preparePastedImages(fragment, image);
        splitHeadingImages(&fragment);
        insertTextAsMarkdown(Markdown::write(&fragment, true), true, true);
        return;
      }
      fragment.setHtml(normalizeClipboardHtml(html));
      normalizeWebLinks(fragment, !origin.isEmpty() || !fragment.baseUrl().isLocalFile());
      WebMeta::importColors(&fragment);
      for (auto *table : Markdown::tables(&fragment))
        Markdown::normalizeTable(table);
      preparePastedImages(fragment, image);
      auto c = textCursor();
      if (mode == Paste::Rich && !markdownDefault) {
        c.beginEditBlock();
        joinBodyLines(c);
        insertBodyFragment(c, fragment);
        c.endEditBlock();
      } else {
        // Use the destination's text style. Only the image reference and alt
        // text survive a paste from HTML into Markdown mode.
        auto format = Markdown::textFormat(c.charFormat());
        if (format.isImageFormat())
          format = QTextCharFormat();
        c.beginEditBlock();
        if (c.hasSelection() && !joinBodyLines(c))
          c.removeSelectedText();
        for (auto b = fragment.begin(); b.isValid(); b = b.next()) {
          if (b != fragment.begin())
            c.insertBlock(Markdown::standardParagraphFormat(document()), format);
          for (auto it = b.begin(); !it.atEnd(); ++it) {
            const auto frag = it.fragment();
            const auto cf = frag.charFormat();
            if (!cf.isImageFormat()) {
              c.insertText(frag.text(), format);
              continue;
            }
            QTextImageFormat imageFormat;
            imageFormat.setName(cf.toImageFormat().name());
            imageFormat.setProperty(QTextFormat::ImageAltText,
                                    cf.stringProperty(QTextFormat::ImageAltText));
            for (int n = 0; n < frag.length(); ++n)
              c.insertImage(imageFormat);
          }
        }
        c.endEditBlock();
      }
      setTextCursor(c);
      finishPaste();
      return;
    }
    if (plain.isEmpty())
      return;
    if (mode != Paste::Plain) {
      insertTextAsMarkdown(plain, mode == Paste::Markdown);
      return;
    }
    if (!insertTextWithScriptFonts(plain))
      insertPlainText(plain);
    finishLayout();
  }
  QString normalizeClipboardHtml(const QString &html) const {
    static const QRegularExpression sizeRule(
        R"(font-size\s*:\s*([0-9]+(?:\.[0-9]+)?)\s*(px|pt|em|rem|%))",
        QRegularExpression::CaseInsensitiveOption);
    double baseSize = document()->defaultFont().pointSizeF() / ZoomMeta::factor(document());
    if (baseSize <= 0)
      baseSize = 11.0;
    QString result;
    int last = 0;
    auto it = sizeRule.globalMatch(html);
    while (it.hasNext()) {
      const auto match = it.next();
      const double value = match.captured(1).toDouble();
      const QString unit = match.captured(2).toLower();
      double points = value;
      if (unit == "px")
        points = value * 0.75;
      else if (unit == "em" || unit == "rem")
        points = value * baseSize;
      else if (unit == "%")
        points = value * baseSize / 100.0;
      points = qBound(1.0, points, 400.0);
      result += html.mid(last, match.capturedStart() - last);
      result += QString("font-size:%1pt").arg(points, 0, 'g', 5);
      last = match.capturedEnd();
    }
    result += html.mid(last);
    return result;
  }
  bool insertTextWithScriptFonts(const QString &text) {
    if (text.isEmpty())
      return false;
    QTextCursor c = textCursor();
    const auto f = Markdown::textFormat(currentCharFormat());
    if (Markdown::code(c.block()) || f.fontFixedPitch() ||
        f.objectType() != QTextFormat::NoObject)
      return false;
    QStringList primary;
    QString english;
    bool explicitQueue = false;
    const bool hasQueue = f.hasProperty(FontMeta::Queue) ||
                          f.hasProperty(FontMeta::English);
    const bool autoFamily =
        f.property(FontMeta::AutoFamily).toBool() ||
        !f.hasProperty(QTextFormat::FontFamilies);
    if (hasQueue) {
      explicitQueue = true;
      primary = f.property(FontMeta::Queue).toStringList();
      english = f.property(FontMeta::English).toString();
    } else if (autoFamily) {
      primary = preferences().value("fontQueue").toStringList();
      if (primary.isEmpty())
        primary = document()->defaultFont().families();
      english = preferences().value("englishFontOverride").toString();
    } else {
      return false;
    }
    if (primary.isEmpty() && english.isEmpty())
      return false;
    c.beginEditBlock();
    if (c.hasSelection() && !joinBodyLines(c))
      c.removeSelectedText();
    int i = 0;
    while (i < text.size()) {
      const bool western = Formatting::isWesternCharacter(text.at(i));
      int j = i + 1;
      while (j < text.size() &&
             Formatting::isWesternCharacter(text.at(j)) == western)
        ++j;
      QTextCharFormat nf = f;
      if (western && !english.isEmpty())
        nf.setFontFamilies({english});
      else if (!primary.isEmpty())
        nf.setFontFamilies(primary);
      if (explicitQueue) {
        nf.setProperty(FontMeta::Queue, primary);
        nf.setProperty(FontMeta::English, english);
        nf.clearProperty(FontMeta::AutoFamily);
      } else {
        nf.setProperty(FontMeta::AutoFamily, true);
        nf.clearProperty(FontMeta::Queue);
        nf.clearProperty(FontMeta::English);
      }
      c.insertText(text.mid(i, j - i), nf);
      i = j;
    }
    c.endEditBlock();
    setTextCursor(c);
    ensureCursorVisible();
    return true;
  }
  static QString codeLeadingWhitespace(const QString &line) {
    int i = 0;
    while (i < line.size() && (line.at(i) == QLatin1Char(' ') ||
                               line.at(i) == QLatin1Char('\t')))
      ++i;
    return line.left(i);
  }
  static bool codePairFor(QChar ch, QChar *closing) {
    if (ch == QLatin1Char('('))
      *closing = QLatin1Char(')');
    else if (ch == QLatin1Char('['))
      *closing = QLatin1Char(']');
    else if (ch == QLatin1Char('{'))
      *closing = QLatin1Char('}');
    else if (ch == QLatin1Char('"') || ch == QLatin1Char('\'') ||
             ch == QLatin1Char('`'))
      *closing = ch;
    else
      return false;
    return true;
  }
  static bool codeIsQuote(QChar ch) {
    return ch == QLatin1Char('"') || ch == QLatin1Char('\'') ||
           ch == QLatin1Char('`');
  }
  bool handleCodeBlockKeyPress(QKeyEvent *event) {
    QTextCursor c = textCursor();
    auto *doc = document();
    if (!doc || !Markdown::code(c.block()))
      return false;
    const auto mods = event->modifiers() & ~Qt::KeypadModifier;
    if (mods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier))
      return false;
    const int key = event->key();
    const QString unit = QStringLiteral("    ");
    const bool lineBreak = key == Qt::Key_Return || key == Qt::Key_Enter;
    const bool reverseTab = key == Qt::Key_Backtab ||
                            (key == Qt::Key_Tab &&
                             (mods & Qt::ShiftModifier));
    const bool forwardTab = key == Qt::Key_Tab && !reverseTab;

    if (forwardTab || reverseTab) {
      QTextBlock first = doc->findBlock(c.selectionStart());
      QTextBlock last = c.hasSelection()
                            ? doc->findBlock(qMax(c.selectionStart(),
                                                 c.selectionEnd() - 1))
                            : first;
      if (!c.hasSelection() && !reverseTab) {
        c.beginEditBlock();
        c.insertText(c.positionInBlock() <= codeLeadingWhitespace(c.block().text()).size()
                         ? unit : QStringLiteral("\t"), c.blockCharFormat());
        c.endEditBlock();
        setTextCursor(c);
        ensureCursorVisible();
        return true;
      }
      if (c.hasSelection()) {
        for (QTextBlock b = first; b.isValid() && b.position() <= last.position();
             b = b.next())
          if (!Markdown::code(b))
            return false;
      }
      struct LineEdit {
        int blockNumber;
        int removeCount;
        int insertCount;
      };
      QList<LineEdit> edits;
      for (QTextBlock b = first; b.isValid() && b.position() <= last.position();
           b = b.next()) {
        const QString line = b.text();
        if (reverseTab) {
          int remove = 0;
          if (line.startsWith(QLatin1Char('\t')))
            remove = 1;
          else {
            while (remove < unit.size() && remove < line.size() &&
                   line.at(remove) == QLatin1Char(' '))
              ++remove;
          }
          if (remove > 0)
            edits.append({b.blockNumber(), remove, 0});
        } else {
          edits.append({b.blockNumber(), 0, int(unit.size())});
        }
      }
      if (edits.isEmpty())
        return true;
      const int anchorPos = c.anchor();
      const int cursorPos = c.position();
      auto adjustPosition = [&](int position) {
        int result = position;
        for (const auto &edit : edits) {
          QTextBlock b = doc->findBlockByNumber(edit.blockNumber);
          if (!b.isValid())
            continue;
          const int blockPos = b.position();
          const int blockLen = b.length();
          if (position <= blockPos)
            continue;
          const int local = qMin(position - blockPos, blockLen - 1);
          if (edit.removeCount > 0) {
            const int removed = qMin(local, edit.removeCount);
            result -= removed;
          } else if (edit.insertCount > 0) {
            result += edit.insertCount;
          }
        }
        return result;
      };
      QTextCursor edit(doc);
      edit.beginEditBlock();
      for (int i = edits.size() - 1; i >= 0; --i) {
        QTextBlock b = doc->findBlockByNumber(edits.at(i).blockNumber);
        if (!b.isValid())
          continue;
        QTextCursor lineCursor(doc);
        lineCursor.setPosition(b.position());
        if (edits.at(i).removeCount > 0) {
          lineCursor.setPosition(b.position() + edits.at(i).removeCount,
                                 QTextCursor::KeepAnchor);
          lineCursor.removeSelectedText();
        } else {
          QTextCursor blockCursor(b);
          lineCursor.insertText(unit, blockCursor.blockCharFormat());
        }
      }
      edit.endEditBlock();
      const int maxPos = qMax(0, doc->characterCount() - 1);
      QTextCursor result(doc);
      result.setPosition(qBound(0, adjustPosition(anchorPos), maxPos));
      result.setPosition(qBound(0, adjustPosition(cursorPos), maxPos),
                         QTextCursor::KeepAnchor);
      setTextCursor(result);
      ensureCursorVisible();
      return true;
    }

    if (lineBreak) {
      // Split outer spacing, never duplicate it. This also keeps the layout
      // contiguous before the next event loop or an immediate undo snapshot.
      auto splitLine = [&](const QTextCharFormat &cf) {
        auto left = c.blockFormat();
        auto right = left;
        left.setBottomMargin(0);
        left.clearProperty(LayoutMeta::ScrollGap);
        if (left != c.blockFormat())
          c.setBlockFormat(left);
        right.setTopMargin(0);
        c.insertBlock(right, Markdown::textFormat(cf));
      };
      QTextBlock b = c.block();
      QString line = b.text();
      int p = c.positionInBlock();
      if (!c.hasSelection() && p > 0 && p < line.size() &&
          line.at(p - 1) == QLatin1Char('{') &&
          line.at(p) == QLatin1Char('}')) {
        const QString base = codeLeadingWhitespace(line);
        const QString inner = base + unit;
        const auto cf = Markdown::textFormat(c.charFormat());
        c.beginEditBlock();
        c.movePosition(QTextCursor::Right, QTextCursor::KeepAnchor);
        c.removeSelectedText();
        splitLine(cf);
        c.insertText(inner, cf);
        splitLine(cf);
        c.insertText(base + QStringLiteral("}"), cf);
        c.movePosition(QTextCursor::StartOfBlock);
        c.movePosition(QTextCursor::PreviousBlock);
        c.movePosition(QTextCursor::StartOfBlock);
        c.movePosition(QTextCursor::Right, QTextCursor::MoveAnchor,
                       inner.size());
        c.endEditBlock();
        setTextCursor(c);
        ensureCursorVisible();
        return true;
      }
      c.beginEditBlock();
      if (c.hasSelection())
        c.removeSelectedText();
      b = c.block();
      line = b.text();
      p = c.positionInBlock();
      const QString base = codeLeadingWhitespace(line);
      const QString before = line.left(p).trimmed();
      const QChar last =
          before.isEmpty() ? QChar() : before.at(before.size() - 1);
      const bool increase = last == QLatin1Char('{') ||
                            last == QLatin1Char('(') ||
                            last == QLatin1Char('[');
      const auto cf = Markdown::textFormat(c.charFormat());
      splitLine(cf);
      c.insertText(base + (increase ? unit : QString()), cf);
      c.endEditBlock();
      setTextCursor(c);
      ensureCursorVisible();
      return true;
    }

    if (key == Qt::Key_Backspace && !c.hasSelection()) {
      const QString line = c.block().text();
      const int p = c.positionInBlock();
      if (p > 0 && p < line.size()) {
        const QChar before = line.at(p - 1);
        const QChar after = line.at(p);
        QChar closing;
        const bool pair =
            (codePairFor(before, &closing) && closing == after) ||
            before == after &&
                (before == QLatin1Char('"') || before == QLatin1Char('\'') ||
                 before == QLatin1Char('`'));
        if (pair) {
          const int pos = c.position();
          c.beginEditBlock();
          c.setPosition(pos - 1);
          c.setPosition(pos + 1, QTextCursor::KeepAnchor);
          c.removeSelectedText();
          c.endEditBlock();
          setTextCursor(c);
          return true;
        }
      }
      return false;
    }
    QString typed = event->text();
    if (typed.size() != 1)
      return false;
    const QChar ch = typed.at(0);
    if (!ch.isPrint())
      return false;

    if (!c.hasSelection()) {
      const QString line = c.block().text();
      const int p = c.positionInBlock();
      if (p < line.size()) {
        const QChar next = line.at(p);
        if ((ch == QLatin1Char(')') || ch == QLatin1Char(']') ||
             ch == QLatin1Char('}') || ch == QLatin1Char('"') ||
             ch == QLatin1Char('\'') || ch == QLatin1Char('`')) &&
            next == ch) {
          c.movePosition(QTextCursor::Right);
          setTextCursor(c);
          return true;
        }
      }
    }

    QChar closing;
    if (codePairFor(ch, &closing)) {
      if (c.hasSelection()) {
        const QString selected = c.selectedText();
        c.beginEditBlock();
        c.insertText(QString(ch) + selected + QString(closing));
        const int end = c.position() - 1;
        const int start = end - selected.size();
        c.setPosition(start);
        c.setPosition(end, QTextCursor::KeepAnchor);
        c.endEditBlock();
        setTextCursor(c);
        return true;
      }
      const QString line = c.block().text();
      const int p = c.positionInBlock();
      const QChar next = p < line.size() ? line.at(p) : QChar();
      const QChar prev = p > 0 ? line.at(p - 1) : QChar();
      bool allow = true;
      if (codeIsQuote(ch)) {
        if (!next.isNull() && !next.isSpace() &&
            QStringLiteral(")]};,.:!?").contains(next) == false)
          allow = false;
        if (!prev.isNull() &&
            (prev.isLetterOrNumber() || prev == QLatin1Char('_')))
          allow = false;
      } else if (!next.isNull() && !next.isSpace() &&
                 !QStringLiteral(")]};,.:!?").contains(next)) {
        allow = false;
      }
      if (allow) {
        c.beginEditBlock();
        c.insertText(QString(ch) + QString(closing), c.charFormat());
        c.movePosition(QTextCursor::Left);
        c.endEditBlock();
        setTextCursor(c);
        ensureCursorVisible();
        return true;
      }
      return false;
    }
    return false;
  }

  void leaveCode(QTextBlock edge, bool before) {
    if (!Markdown::code(edge))
      return;
    auto adjacent = [&] { return before ? edge.previous() : edge.next(); };
    while (Markdown::sameCodeBlock(edge, adjacent()))
      edge = adjacent();
    const auto outside = adjacent();
    auto *table = QTextCursor(edge).currentTable();
    const bool sameContainer = outside.isValid() && QTextCursor(outside).currentTable() == table &&
        (!table || table->cellAt(edge.position()) == table->cellAt(outside.position()));
    QTextCursor target(edge);
    if (sameContainer) {
      target = QTextCursor(outside);
      if (before)
        target.movePosition(QTextCursor::EndOfBlock);
    } else {
      if (isReadOnly())
        return;
      auto plain = Markdown::standardParagraphFormat(document());
      if (table)
        plain.setAlignment(edge.blockFormat().alignment());
      target.beginEditBlock();
      if (before) {
        const auto codeFormat = edge.blockFormat();
        auto codeChar = Markdown::textFormat(target.blockCharFormat());
        codeChar.setFontFixedPitch(true);
        target.insertBlock(codeFormat, codeChar);
        target.movePosition(QTextCursor::PreviousBlock);
        target.setBlockFormat(plain);
        if (!table)
          target.setBlockCharFormat(QTextCharFormat());
      } else {
        target.movePosition(QTextCursor::EndOfBlock);
        target.insertBlock(plain, QTextCharFormat());
      }
      target.endEditBlock();
      reflowLayout();
    }
    setTextCursor(target);
    if (target.block().text().isEmpty() || Markdown::special(target.charFormat()))
      setCurrentCharFormat(QTextCharFormat());
    ensureCursorVisible();
  }
  bool leaveCodeAtEdge(bool before) {
    const auto c = textCursor();
    if (c.hasSelection())
      return false;
    const auto b = c.block();
    if (Markdown::code(b)) {
      if (!(before ? c.atBlockStart() : c.atBlockEnd()) ||
          Markdown::sameCodeBlock(b, before ? b.previous() : b.next()))
        return false;
      leaveCode(b, before);
      return true;
    }
    if (!currentCharFormat().fontFixedPitch() || !leaveInline)
      return false;
    const int pos = c.position() - int(before);
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto f = it.fragment();
      if (f.contains(pos) && f.charFormat().fontFixedPitch())
        return false;
    }
    leaveInline();
    return true;
  }
  bool removeWholeInline(QTextCursor c) {
    if (!c.hasSelection() || c.hasComplexSelection() || !leaveInline || isReadOnly())
      return false;
    for (const auto &range : Formatting::inlineCodeRanges(c.block())) {
      if (range.first != c.selectionStart() || range.second != c.selectionEnd())
        continue;
      c.removeSelectedText();
      setTextCursor(c);
      if (currentCharFormat().fontFixedPitch())
        leaveInline();
      return true;
    }
    return false;
  }
  bool removeCodeBlock(QTextCursor c) {
    if (isReadOnly() || c.hasComplexSelection())
      return false;
    const auto first = document()->findBlock(c.selectionStart());
    const auto last = document()->findBlock(c.selectionEnd());
    if (!Markdown::code(first) || c.selectionStart() != first.position() ||
        c.selectionEnd() != last.position() + last.length() - 1 ||
        Markdown::sameCodeBlock(first, first.previous()) ||
        Markdown::sameCodeBlock(last, last.next()))
      return false;
    for (auto b = first; b != last; b = b.next())
      if (!Markdown::sameCodeBlock(b, b.next()))
        return false;
    auto paragraph = Markdown::standardParagraphFormat(document());
    if (c.currentTable())
      paragraph.setAlignment(first.blockFormat().alignment());
    c.beginEditBlock();
    c.removeSelectedText();
    c.setBlockFormat(paragraph);
    // The first block in a cell shares its character format with the cell marker.
    if (!c.currentTable() || c.blockCharFormat().objectType() == QTextFormat::NoObject)
      c.setBlockCharFormat(QTextCharFormat());
    c.endEditBlock();
    setTextCursor(c);
    setCurrentCharFormat(QTextCharFormat());
    reflowLayout();
    ensureCursorVisible();
    return true;
  }
  // The separator after the last selected line survives a join. Qt normally
  // keeps the first block's format, including the separator we just deleted.
  bool selectedBodyLines(const QTextCursor &c) const {
    if (isReadOnly() || c.hasComplexSelection() || !c.hasSelection())
      return false;
    const auto first = document()->findBlock(c.selectionStart());
    const auto last = document()->findBlock(c.selectionEnd());
    if (first == last || !Markdown::bodyLine(last))
      return false;
    for (auto b = first; b != last; b = b.next())
      if (!Markdown::bodyLine(b))
        return false;
    return true;
  }
  // A paragraph separator belongs to the text after the replaced range.
  // Preserve it independently of the first line's font, alignment and indent.
  static void copySeparator(QTextBlockFormat &target, const QTextBlockFormat &source) {
    if (source.boolProperty(BlockMeta::HardBreak))
      target.setProperty(BlockMeta::HardBreak, true);
    else
      target.clearProperty(BlockMeta::HardBreak);
    if (source.hasProperty(QTextFormat::BlockBottomMargin))
      target.setBottomMargin(source.bottomMargin());
    else
      target.clearProperty(QTextFormat::BlockBottomMargin);
    if (source.hasProperty(LayoutMeta::BodyGap))
      target.setProperty(LayoutMeta::BodyGap, source.intProperty(LayoutMeta::BodyGap));
    else
      target.clearProperty(LayoutMeta::BodyGap);
  }
  bool joinBodyLines(QTextCursor &c) {
    if (!selectedBodyLines(c))
      return false;
    const auto tail = document()->findBlock(c.selectionEnd()).blockFormat();
    c.beginEditBlock();
    c.removeSelectedText();
    auto merged = LayoutMeta::logicalSpacing(c.blockFormat());
    copySeparator(merged, tail);
    if (merged.lineHeight() <= 0)
      merged.setLineHeight(Markdown::DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
    if (merged != c.blockFormat())
      c.setBlockFormat(merged);
    c.endEditBlock();
    return true;
  }
  void insertBodyFragment(QTextCursor &c, QTextDocument &fragment) {
    splitHeadingImages(&fragment);
    // RichDocument and CSS carry logical sizes. Scale only the incoming
    // fragment, before insertion, so undo/redo sees the same size metadata.
    if (zoomFragment)
      zoomFragment(&fragment);
    if (c.block().text().isEmpty() && fragment.begin().blockFormat().headingLevel() &&
        !fragment.begin().textList())
      c.setBlockFormat(fragment.begin().blockFormat());
    const bool multiline = fragment.blockCount() > 1 && Markdown::bodyLine(c.block()) &&
                           Markdown::bodyLine(fragment.begin()) && Markdown::bodyLine(fragment.lastBlock());
    const auto tail = LayoutMeta::logicalSpacing(c.blockFormat());
    if (multiline) {
      auto first = tail;
      const auto incoming = fragment.begin().blockFormat();
      copySeparator(first, incoming);
      c.setBlockFormat(first);
    }
    c.insertFragment(QTextDocumentFragment(&fragment));
    if (multiline && Markdown::bodyLine(c.block())) {
      auto last = LayoutMeta::logicalSpacing(c.blockFormat());
      copySeparator(last, tail);
      if (last.lineHeight() <= 0)
        last.setLineHeight(Markdown::DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
      c.setBlockFormat(last);
    }
  }
  void selectAllInContext() {
    auto c = textCursor();
    if (!c.currentTable()) {
      selectAll();
      return;
    }
    const auto keep = keepTextView(this);
    Formatting::selectAll(c);
    setTextCursor(c);
  }
  enum class TableRemoval { Selection, Rows, Columns, Table };
  bool removeTablePart(TableRemoval target) {
    auto c = textCursor();
    auto *table = c.currentTable();
    if (!table || isReadOnly())
      return false;
    const auto cell = table->cellAt(c);
    int row = cell.row(), col = cell.column(), rows = 1, cols = 1;
    if (c.hasComplexSelection())
      c.selectedTableCells(&row, &rows, &col, &cols);
    if (target == TableRemoval::Selection) {
      // Selecting text in one cell is never a structural edit.
      if (!c.hasComplexSelection())
        return false;
      if (cols == table->columns())
        target = TableRemoval::Rows;
      else if (rows == table->rows())
        target = TableRemoval::Columns;
      else
        return false;
    }
    const bool whole = target == TableRemoval::Table ||
                       (target == TableRemoval::Rows && rows == table->rows()) ||
                       (target == TableRemoval::Columns && cols == table->columns());
    const int anchor = c.anchor(), position = c.position();
    c.clearSelection();
    c.beginEditBlock();
    if (whole) {
      c.setPosition(table->firstPosition() - 1);
      table->removeRows(0, table->rows());
    } else {
      if (target == TableRemoval::Rows) {
        table->removeRows(row, rows);
      } else {
        auto widths = Markdown::baseWidths(table);
        const int padding = Markdown::basePadding(table);
        if (widths.size() == table->columns())
          widths.remove(col, cols);
        table->removeColumns(col, cols);
        Markdown::layoutTable(table, widths, padding);
      }
      c.setPosition(table->cellAt(qMin(row, table->rows() - 1),
                                  qMin(col, table->columns() - 1)).firstCursorPosition().position());
    }
    c.endEditBlock();
    history.setUndoSelection(anchor, position);
    setTextCursor(c);
    reflowLayout();
    ensureCursorVisible();
    return true;
  }
  void cut() {
    auto c = textCursor();
    if (!c.hasSelection() || isReadOnly())
      return;
    if (preferences().value("copyRichByDefault", true).toBool())
      copyRich();
    else
      copyPlain();
    if (!removeCodeBlock(c) && !removeWholeInline(c)) {
      if (!joinBodyLines(c))
        c.removeSelectedText();
      setTextCursor(c);
    }
  }
  void keyPressEvent(QKeyEvent *event) override {
    if (event->matches(QKeySequence::SelectAll) && textCursor().currentTable()) {
      selectAllInContext();
      event->accept();
      return;
    }
    const auto lineMods = event->modifiers() & ~Qt::KeypadModifier;
    if (isReadOnly()) {
      if (event->matches(QKeySequence::Copy)) {
        if (preferences().value("copyRichByDefault", true).toBool())
          copyRich();
        else
          copyPlain();
      } else {
        QTextEdit::keyPressEvent(event);
      }
      return;
    }
    if (lineMods == Qt::NoModifier &&
        (event->key() == Qt::Key_Left || event->key() == Qt::Key_Right) &&
        leaveCodeAtEdge(event->key() == Qt::Key_Left)) {
      event->accept();
      return;
    }
    if ((event->key() == Qt::Key_Backspace || event->key() == Qt::Key_Delete) &&
        lineMods == Qt::NoModifier && textCursor().hasSelection() &&
        (removeTablePart(TableRemoval::Selection) ||
         removeCodeBlock(textCursor()) || removeWholeInline(textCursor()))) {
      event->accept();
      return;
    }
    if (lineMods == Qt::NoModifier &&
        (event->key() == Qt::Key_Backspace || event->key() == Qt::Key_Delete)) {
      auto c = textCursor();
      const bool back = event->key() == Qt::Key_Backspace;
      const int anchor = c.anchor(), position = c.position();
      if (!c.hasSelection() && (back ? c.atBlockStart() : c.atBlockEnd()))
        c.movePosition(back ? QTextCursor::PreviousCharacter : QTextCursor::NextCharacter,
                       QTextCursor::KeepAnchor);
      if (joinBodyLines(c)) {
        // The format change covers whole blocks, not the user's selection.
        history.setUndoSelection(anchor, position);
        setTextCursor(c);
        finishLayout();
        ensureCursorVisible();
        event->accept();
        return;
      }
    }
    if ((event->key() == Qt::Key_Up || event->key() == Qt::Key_Down) &&
        lineMods == Qt::AltModifier) {
      const int direction = event->key() == Qt::Key_Up ? -1 : 1;
      moveLines(direction);
      event->accept();
      return;
    }
    const bool ctrlOnly =
        (event->modifiers() & ~Qt::KeypadModifier) == Qt::ControlModifier;
    if (ctrlOnly && event->key() == Qt::Key_Z) {
      undoWithCursor();
      event->accept();
      return;
    }
    if (ctrlOnly && event->key() == Qt::Key_Y) {
      redoWithCursor();
      event->accept();
      return;
    }
    if ((event->modifiers() & ~Qt::KeypadModifier) ==
            (Qt::ControlModifier | Qt::ShiftModifier) &&
        event->key() == Qt::Key_Z) {
      redoWithCursor();
      event->accept();
      return;
    }
    if (ctrlOnly && event->key() == Qt::Key_C) {
      if (preferences().value("copyRichByDefault", true).toBool())
        copyRich();
      else
        copyPlain();
      return;
    }
    if (ctrlOnly && event->key() == Qt::Key_V) {
      if (preferences().value("pasteRichByDefault", true).toBool())
        pasteRich();
      else
        pastePlain();
      return;
    }
    if (event->matches(QKeySequence::Cut)) {
      cut();
      return;
    }
    const bool lineBreak = event->key() == Qt::Key_Return ||
                           event->key() == Qt::Key_Enter;
    const auto handleMods = event->modifiers();
    if (Markdown::code(textCursor().block()) &&
        !(handleMods & (Qt::ControlModifier | Qt::AltModifier |
                        Qt::MetaModifier))) {
      if (handleCodeBlockKeyPress(event)) {
        const QTextBlock current = textCursor().block();
        applyMonoMetrics(current);
        if (current.previous().isValid())
          applyMonoMetrics(current.previous());
        event->accept();
        return;
      }
    }
    const auto textMods = event->modifiers();
    if (!lineBreak && !event->text().isEmpty() &&
        event->text().at(0).isPrint() &&
        !(textMods & (Qt::ControlModifier | Qt::AltModifier |
                      Qt::MetaModifier))) {
      if (insertTextWithScriptFonts(event->text())) {
        if (!textCursor().block().layout()->formats().isEmpty())
          applyMonoMetrics(textCursor().block());
        event->accept();
        return;
      }
    }
    const bool exitInline = lineBreak && !Markdown::code(textCursor().block()) &&
                            currentCharFormat().fontFixedPitch() && leaveInline;
    if (exitInline && !textCursor().hasSelection())
      leaveInline();
    const bool splitBody = lineBreak && !isReadOnly() && !textCursor().hasComplexSelection() &&
        (lineMods == Qt::NoModifier || lineMods == Qt::ShiftModifier) &&
        Markdown::bodyLine(textCursor().block()) &&
        (!textCursor().hasSelection() ||
         document()->findBlock(textCursor().selectionStart()) ==
             document()->findBlock(textCursor().selectionEnd()) || selectedBodyLines(textCursor()));
    if (splitBody) {
      auto c = textCursor();
      const int anchor = c.anchor(), position = c.position();
      c.beginEditBlock();
      if (c.hasSelection() && !joinBodyLines(c))
        c.removeSelectedText();
      auto next = LayoutMeta::logicalSpacing(c.blockFormat());
      if (!next.hasProperty(QTextFormat::BlockBottomMargin))
        next.setBottomMargin(Markdown::paragraphGap(document()));
      auto current = next;
      // The anchor belongs to the original paragraph, not its formatting.
      if (c.atBlockStart() && !c.atBlockEnd())
        current.clearProperty(BlockMeta::Anchors);
      else
        next.clearProperty(BlockMeta::Anchors);
      current.setProperty(BlockMeta::HardBreak, true);
      auto input = currentCharFormat();
      if (Markdown::special(input))
        input = QTextCharFormat();
      c.setBlockFormat(current);
      c.insertBlock(next, input);
      c.endEditBlock();
      history.setUndoSelection(anchor, position);
      setTextCursor(c);
      setCurrentCharFormat(input);
      event->accept();
    } else if (!event->text().isEmpty() && event->text().front().isPrint() &&
               !(textMods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier)) &&
               selectedBodyLines(textCursor())) {
      // Explicit fonts bypass insertTextWithScriptFonts.
      auto c = textCursor();
      const auto input = currentCharFormat();
      c.beginEditBlock();
      joinBodyLines(c);
      c.insertText(event->text(), input);
      c.endEditBlock();
      setTextCursor(c);
      event->accept();
    } else
      QTextEdit::keyPressEvent(event);
    if (exitInline && currentCharFormat().fontFixedPitch())
      leaveInline();
    if (lineBreak && !Markdown::code(textCursor().block())) {
      QTextCursor c = textCursor();
      auto f = c.blockFormat();
      const bool lostSpacing =
          qAbs(f.lineHeight()) < 0.01 && qAbs(f.topMargin()) < 0.01 &&
          qAbs(f.bottomMargin()) < 0.01 && f.headingLevel() == 0 &&
          !f.hasProperty(BlockMeta::ChineseIndent) &&
          !f.hasProperty(QTextFormat::BlockTrailingHorizontalRulerWidth) &&
          !c.currentTable();
      // Return after display math copies the formula's 100% line height
      // and outer margins onto the new, ordinary paragraph.
      const auto previous = c.block().previous();
      const bool afterFormula = !splitBody && c.block().length() == 1 && previous.isValid() &&
                                Markdown::standaloneFormula(previous) && Markdown::bodyLine(c.block());
      if (lostSpacing || afterFormula) {
        const auto standard = Markdown::standardParagraphFormat(document());
        f.setTopMargin(standard.topMargin());
        f.setLineHeight(standard.lineHeight(), standard.lineHeightType());
        f.setBottomMargin(standard.bottomMargin());
        QScopedValueRollback<bool> layout(history.automatic, true);
        QTextCursor fix(c.block());
        fix.setBlockFormat(f);
      }
    }
    if (lineBreak && !splitBody && enforceListMarkerFonts)
      enforceListMarkerFonts();
    {
      const QTextBlock current = textCursor().block();
      applyMonoMetrics(current);
      if (lineBreak && current.previous().isValid())
        applyMonoMetrics(current.previous());
    }
    if (splitBody)
      finishLayout();
    else if (lineBreak)
      layoutTimer.start(0);
  }
  QTextCharFormat inputFontFormat() const {
    const auto f = Markdown::textFormat(currentCharFormat());
    QTextCharFormat font;
    if (f.boolProperty(MonoMeta::Cjk)) {
      // A Latin composition after a Chinese character must not inherit its
      // fallback family, smaller point size, or double-cell padding.
      font.setFontFamilies({MonoMeta::family(f, codeFontFamily())});
      font.setFontPointSize(f.doubleProperty(MonoMeta::BasePointSize) * ZoomMeta::factor(document()));
      font.setFontLetterSpacingType(QFont::AbsoluteSpacing);
      font.setFontLetterSpacing(0);
    } else if (!Markdown::code(textCursor().block()) && Markdown::supportsScriptFont(f)) {
      QString english;
      if (f.hasProperty(FontMeta::English) || f.hasProperty(FontMeta::Queue))
        english = f.stringProperty(FontMeta::English);
      else if (f.boolProperty(FontMeta::AutoFamily) || !f.hasProperty(QTextFormat::FontFamilies))
        english = preferences().value("englishFontOverride").toString();
      if (!english.isEmpty())
        font.setFontFamilies({english});
    }
    return font;
  }
  QVariant inputMethodQuery(Qt::InputMethodQuery query) const override {
    const auto answer = QTextEdit::inputMethodQuery(query);
    if (query != Qt::ImFont)
      return answer;
    const auto format = inputFontFormat();
    if (!format.hasProperty(QTextFormat::FontFamilies))
      return answer;
    return format.font().resolve(answer.value<QFont>());
  }
  void inputMethodEvent(QInputMethodEvent *event) override {
    if (isReadOnly())
      return;
    // Qt can delete the selection on the first preedit, before any commit.
    // Join first, in the same undo transaction as the native IME edit.
    auto replacement = textCursor();
    // Updating a composition marks the entire block dirty in Qt even
    // though no document text or line-height preference has changed.
    const bool preeditOnly = event->commitString().isEmpty() && !event->replacementLength() &&
                             !replacement.hasSelection() && LayoutMeta::bodyStep(replacement.block()) > 0;
    QScopedValueRollback<bool> preedit(history.automatic, history.automatic || preeditOnly);
    const bool join = (!event->commitString().isEmpty() || !event->preeditString().isEmpty() ||
                       event->replacementLength() > 0) && selectedBodyLines(replacement);
    if (join) {
      replacement.beginEditBlock();
      joinBodyLines(replacement);
      setTextCursor(replacement);
    }
    const auto font = event->preeditString().isEmpty() ? QTextCharFormat() : inputFontFormat();
    if (!font.hasProperty(QTextFormat::FontFamilies)) {
      QTextEdit::inputMethodEvent(event);
    } else {
      // The platform candidate window queries ImFont. Qt draws the inline
      // preedit separately, using the preceding character unless overridden.
      auto attrs = event->attributes();
      attrs.prepend({QInputMethodEvent::TextFormat, 0, int(event->preeditString().size()), font});
      QInputMethodEvent composition(event->preeditString(), attrs);
      composition.setCommitString(event->commitString(), event->replacementStart(),
                                  event->replacementLength());
      QTextEdit::inputMethodEvent(&composition);
      event->setAccepted(composition.isAccepted());
    }
    if (join)
      replacement.endEditBlock();
    if (!event->commitString().isEmpty() && afterInput)
      afterInput(textCursor().block());
    applyMonoMetrics(textCursor().block());
    // Qt's preedit range includes the paragraph separator, so its inclusive
    // layout end also resets the next block's baseline before the first paint.
    const auto block = textCursor().block();
    alignEditedLines(block.position(), block.next().isValid() ? block.next().position() : block.position());
  }
  void openImageFile(const QString &path) {
    imageFiles.watch(path);
    QDesktopServices::openUrl(QUrl::fromLocalFile(path));
  }
  void addImageFileActions(QMenu &menu, const QString &path) {
    menu.addAction("打开图片", this, [this, path] { openImageFile(path); });
    menu.addAction("打开方式", this, [this, path] {
      imageFiles.watch(path);
      ImageFiles::openWith(this, path);
    });
    menu.addAction("打开所在目录", this, [path] {
      QDesktopServices::openUrl(QUrl::fromLocalFile(QFileInfo(path).absolutePath()));
    });
  }
  void contextMenuEvent(QContextMenuEvent *event) override {
    QMenu menu(this);
    const bool hasSelection = textCursor().hasSelection();
    auto *undoAction =
        menu.addAction("撤销", this, [this] { undoWithCursor(); });
    undoAction->setEnabled(!isReadOnly() && history.canUndo());
    auto *redoAction =
        menu.addAction("重做", this, [this] { redoWithCursor(); });
    redoAction->setEnabled(!isReadOnly() && history.canRedo());
    menu.addSeparator();
    auto *cutAction = menu.addAction("剪切", this, [this] { cut(); });
    cutAction->setEnabled(hasSelection && !isReadOnly());
    auto *copyRichAction =
        menu.addAction("复制（保留格式）", this, [this] { copyRich(); });
    copyRichAction->setEnabled(hasSelection);
    auto *copyPlainAction =
        menu.addAction("复制为纯文本", this, [this] { copyPlain(); });
    copyPlainAction->setEnabled(hasSelection);
    menu.addSeparator();
    menu.addAction("粘贴（保留格式）", this, [this] { pasteRich(); })->setEnabled(!isReadOnly());
    menu.addAction("粘贴为 Markdown", this, [this] { pasteMarkdown(); })->setEnabled(!isReadOnly());
    menu.addAction("粘贴为纯文本", this, [this] { pastePlain(); })->setEnabled(!isReadOnly());
    menu.addSeparator();
    menu.addAction("格式化为 Markdown", this, [this] { formatAsMarkdown(); })
        ->setEnabled(hasSelection && !isReadOnly() && bool(formatAsMarkdown));
    int imagePos = -1;
    QRect imageBox;
    const QPoint pos = event->pos();
    if (!imageAt(pos, &imagePos, &imageBox))
      imageAt(pos - viewport()->pos(), &imagePos, &imageBox);
    if (imagePos >= 0) {
      QTextCursor ic(document());
      ic.setPosition(imagePos);
      ic.setPosition(imagePos + 1, QTextCursor::KeepAnchor);
      if (ic.charFormat().isImageFormat()) {
        const QString name = ImageFiles::original(ic.charFormat().toImageFormat());
        menu.addSeparator();
        menu.addAction("复制图片", this, [this, imagePos] {
          QTextCursor c(document());
          c.setPosition(imagePos);
          c.setPosition(imagePos + 1, QTextCursor::KeepAnchor);
          setTextCursor(c);
          copyRich();
        });
        const auto filePath = ImageFiles::localPath(document()->baseUrl(), name);
        if (!FormulaMeta::isFormula(ic.charFormat()) && QFileInfo(filePath).isFile())
          addImageFileActions(menu, filePath);
      }
    }
    menu.addSeparator();
    menu.addAction("全选", this, [this] { selectAllInContext(); });
    menu.exec(event->globalPos());
    event->accept();
  }
  bool canInsertFromMimeData(const QMimeData *data) const override {
    if (!data)
      return false;
    for (const auto &fmt : data->formats())
      if (fmt.startsWith("image/", Qt::CaseInsensitive) ||
          !fmt.compare("application/x-qt-windows-mime;value=\"PNG\"", Qt::CaseInsensitive))
        return true;
    return data->hasFormat("text/markdown") || data->hasImage() || data->hasUrls() ||
           QTextEdit::canInsertFromMimeData(data);
  }
  void insertFromMimeData(const QMimeData *data) override {
    pasteMime(data, preferences().value("pasteRichByDefault", true).toBool()
                        ? Paste::Rich : Paste::Plain);
  }
  bool pasteImageFiles(const QList<QUrl> &urls) {
    auto c = textCursor();
    if (Markdown::code(c.block()))
      return false;
    bool handled = false;
    c.beginEditBlock();
    for (const auto &url : urls) {
      if (!url.isLocalFile())
        continue;
      const QImage image(url.toLocalFile());
      if (image.isNull())
        continue;
      const auto name = imageReference(url, image);
      if (name.isEmpty())
        continue;
      QTextImageFormat format;
      format.setName(name);
      c.insertImage(format);
      handled = true;
    }
    c.endEditBlock();
    if (handled) {
      setTextCursor(c);
      reflowLayout();
    }
    return handled;
  }
  void refreshFormulaResources() {
    auto *doc = document();
    if (!doc)
      return;
    double dpr = viewport()->devicePixelRatioF();
    if (dpr <= 0.01) {
      const auto *screen = QGuiApplication::primaryScreen();
      dpr = screen ? qMax(1.0, screen->devicePixelRatio()) : 1.0;
    }
    const int scrollValue = verticalScrollBar() ? verticalScrollBar()->value() : 0;
    const bool exportDirty =
        doc->property("guidanceFormulaResourcesDirty").toBool();
    if (!exportDirty && doc->revision() == lastFormulaRevision &&
        qAbs(dpr - lastFormulaDpr) < 0.01 &&
        scrollValue == lastFormulaScroll)
      return;
    lastFormulaRevision = doc->revision();
    lastFormulaDpr = dpr;
    lastFormulaScroll = scrollValue;
    if (exportDirty)
      doc->setProperty("guidanceFormulaResourcesDirty", false);
    const int viewportH = qMax(1, viewport()->height());
    const int visibleTop = scrollValue - viewportH;
    const int visibleBottom = scrollValue + viewportH * 2;
    bool changed = false;
    const bool linear = doc->rootFrame()->childFrames().isEmpty();
    const auto first = linear ? cursorForPosition(QPoint(0, -viewportH)).block() : doc->begin();
    for (auto b = first; b.isValid(); b = b.next()) {
      const QRectF blockRect = doc->documentLayout()->blockBoundingRect(b);
      if (linear && blockRect.top() > visibleBottom)
        break;
      if (blockRect.isValid() &&
          (blockRect.bottom() < visibleTop || blockRect.top() > visibleBottom))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto cf = it.fragment().charFormat();
        if (!FormulaMeta::isFormula(cf))
          continue;
        const auto img = cf.toImageFormat();
        if (img.name().isEmpty())
          continue;
        // QTextImageFormat already carries the logical dimensions. The SVG
        // overlay paints the pixels; a full raster at 4000% can cost gigabytes.
        const QSize target(1, 1);
        const QUrl nameUrl(img.name());
        const QImage current =
            qvariant_cast<QImage>(doc->resource(QTextDocument::ImageResource,
                                               nameUrl));
        if (!current.isNull() && current.size() == target &&
            current.text(QStringLiteral("guidanceVectorPlaceholder")) ==
                QStringLiteral("1"))
          continue;
        QImage placeholder(target, QImage::Format_ARGB32_Premultiplied);
        placeholder.fill(Qt::transparent);
        placeholder.setText(QStringLiteral("guidanceVectorPlaceholder"),
                            QStringLiteral("1"));
        doc->addResource(QTextDocument::ImageResource, nameUrl, placeholder);
        const QUrl resolved = doc->baseUrl().resolved(nameUrl);
        if (resolved != nameUrl)
          doc->addResource(QTextDocument::ImageResource, resolved, placeholder);
        changed = true;
      }
    }
    if (changed)
      viewport()->update();
  }
  static bool formulaOnlyLine(const QTextBlock &block, const QTextLine &line) {
    if (!line.isValid() || !line.textLength())
      return false;
    const auto *doc = block.document();
    const int first = block.position() + line.textStart();
    for (int pos = first; pos < first + line.textLength(); ++pos)
      if (doc->characterAt(pos) != QChar::ObjectReplacementCharacter)
        return false;
    return true;
  }
  QRectF formulaFrame(int pos, const QTextImageFormat &img) const {
    QTextCursor cursor(document());
    cursor.setPosition(pos);
    QRectF frame(cursorRect(cursor).topLeft(), QSizeF(img.width(), img.height()));
    if (img.hasProperty(FormulaMeta::InlinePadTop)) {
      // Use the final line ascent after font fallback, wrapping and rounding.
      const auto line = cursor.block().layout()->lineForTextPosition(cursor.positionInBlock());
      const double h = img.doubleProperty(FormulaMeta::HeightAt10);
      const double total = FormulaMeta::totalHeightAt10(img, h);
      // Without text Qt reports half the image height as the ascent.
      // The formula's top padding already encodes the text baseline.
      if (line.isValid() && total > 0 && !formulaOnlyLine(cursor.block(), line)) {
        const double baseline = img.doubleProperty(FormulaMeta::InlinePadTop) +
                                h * (1 - img.doubleProperty(FormulaMeta::DescentFraction));
        frame.translate(0, line.ascent() - img.height() * baseline / total);
      }
    }
    return frame;
  }
  void drawFormulaVectorOverlay() {
    auto *doc = document();
    if (!doc)
      return;
    QPainter painter(viewport());
    const int scrollValue =
        verticalScrollBar() ? verticalScrollBar()->value() : 0;
    const int viewportH = qMax(1, viewport()->height());
    const int visibleTop = scrollValue - 64;
    const int visibleBottom = scrollValue + viewportH + 64;
    const bool linear = doc->rootFrame()->childFrames().isEmpty();
    const auto first = linear ? cursorForPosition(QPoint(0, -64)).block() : doc->begin();
    for (auto b = first; b.isValid(); b = b.next()) {
      const QRectF blockRect = doc->documentLayout()->blockBoundingRect(b);
      if (linear && blockRect.top() > visibleBottom)
        break;
      if (blockRect.isValid() &&
          (blockRect.bottom() < visibleTop || blockRect.top() > visibleBottom))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (!FormulaMeta::isFormula(cf))
          continue;
        const auto img = cf.toImageFormat();
        for (int pos = frag.position(); pos < frag.position() + frag.length(); ++pos) {
          const auto frame = formulaFrame(pos, img);
          if (!viewport()->rect().intersects(frame.toAlignedRect()))
            continue;
          Formula::paintFormulaVector(doc, cf, &painter, frame, Formula::inkColor(cf, palette()));
        }
      }
    }
  }
  void drawCodeNumbers() {
    if (!codeGutter)
      return;
    QPainter p(viewport());
    p.setFont(codeNumberFont());
    p.setPen(QColor("#677586"));
    const bool linear = document()->rootFrame()->childFrames().isEmpty();
    auto first = linear ? cursorForPosition(QPoint(0, 0)).block() : document()->begin();
    for (auto b = first; b.isValid(); b = b.next()) {
      if (linear && b.layout()->position().y() > verticalScrollBar()->value() + viewport()->height())
        break;
      if (!Markdown::code(b))
        continue;
      const auto run = std::lower_bound(numberedFences.cbegin(), numberedFences.cend(),
          b.blockNumber(), [](const auto &r, int index) { return r.second.blockNumber() < index; });
      if (run == numberedFences.cend() || b.blockNumber() < run->first.blockNumber())
        continue;
      const int n = b.blockNumber() - run->first.blockNumber() + 1;
      const auto rect = cursorRect(QTextCursor(b));
      if (rect.bottom() < 0 || rect.top() >= viewport()->height())
        continue;
      p.drawText(QRect(rect.left() - codeGutter, rect.top(), codeGutter - 8, rect.height()),
                 Qt::AlignRight | Qt::AlignVCenter, QString::number(n));
    }
  }
  void paintEvent(QPaintEvent *event) override {
    if (mayHaveObjects)
      refreshFormulaResources();
    auto c = textCursor();
    const bool block = cursorWidth() > 1 && hasFocus() && !isReadOnly() &&
                       !c.hasSelection() && c.block().layout()->preeditAreaText().isEmpty();
    const bool body = block && LayoutMeta::bodyStep(c.block()) > 0;
    if (body || c.hasSelection())
      MonoMetrics::drawRichText(this, event->rect());
    else
      QTextEdit::paintEvent(event);
    // Unlike QPlainTextEdit, QTextEdit doesn't expose its blink phase.
    const bool centered = block && !body && !c.atBlockEnd() &&
        c.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor) &&
        c.charFormat().boolProperty(MonoMeta::Cjk) && c.charFormat().fontLetterSpacing() >= 1;
    const int interval = QApplication::cursorFlashTime() / 2;
    if ((!body && !centered) || interval <= 0) {
      centeredCursorTimer.stop();
      centeredCursorOn = true;
    } else if (!centeredCursorTimer.isActive() || centeredCursorTimer.interval() != interval) {
      centeredCursorTimer.start(interval);
    }
    auto inverse = MonoMetrics::centerVisible(
        this, cursorForPosition(event->rect().topLeft()).block(),
        event->rect(), centered && centeredCursorOn);
    drawCodeNumbers();
    if (mayHaveObjects)
      drawFormulaVectorOverlay();
    if (body && centeredCursorOn)
      inverse += blockCaretRect();
    MonoMetrics::invertSelection(viewport(), inverse);
    if (!canResizeImage(selectedImage))
      return;
    QRect rect;
    if (!imageRectFor(selectedImage, &rect))
      return;
    QPainter painter(viewport());
    const QColor color = palette().highlight().color();
    painter.setPen(QPen(color, 1));
    painter.setBrush(Qt::NoBrush);
    painter.drawRect(rect.adjusted(0, 0, -1, -1));
    painter.setBrush(color);
    for (const QPoint &corner :
         {rect.topLeft(), rect.topRight(), rect.bottomLeft(), rect.bottomRight()}) {
      QRect handle(0, 0, 7, 7);
      handle.moveCenter(corner);
      painter.drawRect(handle);
    }
  }
  void wheelEvent(QWheelEvent *event) override {
    if (codeScroll.scrollAt(*event))
      event->accept();
    else
      QTextEdit::wheelEvent(event);
  }
  bool hitsTaskMarker(const QTextBlock &block, const QPoint &pos) const {
    if (isReadOnly() || !block.textList() ||
        block.blockFormat().marker() == QTextBlockFormat::MarkerType::NoMarker)
      return false;
    // Anchor the hit area to the first line, including its indent and scroll
    // offset. Extend into the gutter only, keeping the first character editable.
    const QRect first = cursorRect(QTextCursor(block));
    const QFontMetrics metrics(block.charFormat().font(), viewport());
    const int width = qMax(24, metrics.lineSpacing() + 6);
    const int x = block.textDirection() == Qt::RightToLeft
                      ? pos.x() - first.left() : first.left() - pos.x();
    return x > 0 && x <= width && pos.y() >= first.top() - 2 &&
           pos.y() <= first.top() + qMin(first.height(), metrics.height() + 4) + 1;
  }
  void mouseDoubleClickEvent(QMouseEvent *event) override {
    // Qt delivers the second press of a rapid pair as a double-click.
    const auto pos = event->position().toPoint();
    if (event->button() == Qt::LeftButton && event->modifiers() == Qt::NoModifier &&
        hitsTaskMarker(cursorForPosition(pos).block(), pos)) {
      mousePressEvent(event);
      return;
    }
    QTextEdit::mouseDoubleClickEvent(event);
  }
  void mousePressEvent(QMouseEvent *event) override {
    if (isReadOnly()) {
      restartTextSelection(this, event);
      QTextEdit::mousePressEvent(event);
      return;
    }
    if (event->button() == Qt::LeftButton)
      pressedTask = {};
    if (event->button() == Qt::LeftButton && event->modifiers().testFlag(Qt::ShiftModifier)) {
      clearImageSelection();
      QTextEdit::mousePressEvent(event);
      return;
    }
    if (event->button() == Qt::LeftButton) {
      const QPoint pos = event->position().toPoint();
      int imagePos = -1;
      QRect rect;
      if (imageAt(pos, &imagePos, &rect)) {
        int handle = 0;
        selectedImage = imagePos;
        if (canResizeImage(imagePos) && nearImageHandle(rect, pos, handle)) {
          dragMode = ImageResize;
          history.setResizing(true);
          dragImagePos = imagePos;
          dragHandle = handle;
          dragStartPos = pos;
          dragStartRect = rect;
          dragStartFormulaFont = 0.0;
          dragStartImageW = 0.0;
          dragStartImageH = 0.0;
          QTextCursor dc(document());
          dc.setPosition(imagePos);
          dc.setPosition(imagePos + 1, QTextCursor::KeepAnchor);
          const auto df = dc.charFormat();
          if (FormulaMeta::isFormula(df)) {
            const double zoom = ZoomMeta::factor(document());
            dragStartFormulaFont = FormulaMeta::effectiveFontSize(df, zoom);
            const double w10 = df.property(FormulaMeta::WidthAt10).toDouble();
            const double h10 = df.property(FormulaMeta::HeightAt10).toDouble();
            const double font = dragStartFormulaFont > 0.1
                                    ? dragStartFormulaFont
                                    : df.property(FormulaMeta::FontSize).toDouble();
            if (w10 > 0 && h10 > 0 && font > 0.1) {
              const double unit = font * zoom / 10.0;
              dragStartImageW = w10 * unit;
              dragStartImageH = h10 * unit;
            } else {
              const auto di = df.toImageFormat();
              dragStartImageW = di.width() > 0 ? di.width() : rect.width();
              dragStartImageH = di.height() > 0 ? di.height() : rect.height();
            }
          }
        } else {
          QTextCursor c(document());
          c.setPosition(imagePos);
          c.setPosition(imagePos + 1, QTextCursor::KeepAnchor);
          setTextCursor(c);
        }
        viewport()->update();
        event->accept();
        return;
      }
      QTextTable *table = nullptr;
      int index = 0;
      bool horizontal = false;
      if (tableBoundaryAt(pos, &table, &index, &horizontal)) {
        dragMode = TableResize;
        history.setResizing(true);
        dragTable = table;
        dragStartPos = pos;
        dragTableHorizontal = horizontal;
        if (horizontal) {
          dragRow = index - 1;
          dragStartExtra = Markdown::rowExtra(table, dragRow);
          viewport()->setCursor(Qt::SplitVCursor);
        } else {
          dragColumn = index;
          dragStartWidths = Markdown::widths(table);
          viewport()->setCursor(Qt::SplitHCursor);
        }
        event->accept();
        return;
      }
      if (selectedImage >= 0) {
        selectedImage = -1;
        viewport()->update();
      }
      if (event->modifiers() == Qt::NoModifier) {
        const auto hit = cursorForPosition(pos);
        if (hitsTaskMarker(hit.block(), pos)) {
          pressedTask = hit.block();
          event->accept();
          return;
        }
        // Qt maps the shared empty paragraph to a cell of the next
        // table. The reserved space between the grids is editable.
        if (auto *table = hit.currentTable()) {
          const auto before = document()->findBlock(table->firstPosition() - 1);
          if (before.length() == 1 && before.previous().isValid() &&
              QTextCursor(before.previous()).currentTable()) {
            const auto line = cursorRect(QTextCursor(before));
            if (pos.y() >= line.top() && pos.y() <= line.bottom()) {
              setTextCursor(QTextCursor(before));
              event->accept();
              return;
            }
          }
        }
        const auto b = hit.block();
        const auto box = document()->documentLayout()->blockBoundingRect(b)
                             .translated(-horizontalScrollBar()->value(), -verticalScrollBar()->value());
        const auto caret = cursorRect(hit);
        const int slop = qBound(10, caret.height(), 24);
        if (Markdown::code(b) && b.layout()->lineCount()) {
          const auto line = b.layout()->lineForTextPosition(hit.positionInBlock());
          const qreal right = hit.currentTable() ? box.right() :
              document()->textWidth() - b.blockFormat().rightMargin() - horizontalScrollBar()->value();
          const bool beyondText = line.isValid() &&
              pos.x() > box.left() + line.naturalTextRect().right();
          // The right edge spans the whole run. Only the final paragraph
          // has an exit below it, never the gap between two code lines.
          const bool beside = pos.x() >= right - slop && beyondText;
          const bool below = !Markdown::sameCodeBlock(b, b.next()) &&
              (pos.y() >= box.bottom() ||
               (pos.y() >= box.bottom() - slop / 3 && (b.text().isEmpty() || beyondText)));
          if (beside || below) {
            leaveCode(b, false);
            event->accept();
            return;
          }
        } else if (!Markdown::code(b) && hit.charFormat().fontFixedPitch() &&
                   (pos.x() > caret.right() || pos.y() >= box.bottom())) {
          setTextCursor(hit);
          if (leaveCodeAtEdge(false)) {
            event->accept();
            return;
          }
        }
      }
    }
    restartTextSelection(this, event);
    const auto keep = keepTextView(this);
    QTextEdit::mousePressEvent(event);
  }
  bool linkCursor(const QPoint &pos, bool control) {
    const bool hand = viewport()->rect().contains(pos) && !anchorAt(pos).isEmpty() &&
                      (control || linkPage || !linksRequireCtrl());
    if (hand)
      viewport()->setCursor(Qt::PointingHandCursor);
    else if (viewport()->cursor().shape() == Qt::PointingHandCursor)
      viewport()->setCursor(Qt::IBeamCursor);
    return hand;
  }
  void mouseMoveEvent(QMouseEvent *event) override {
    const QPoint pos = event->position().toPoint();
    if (dragMode == ImageResize) {
      resizeImageTo(pos);
      event->accept();
      return;
    }
    if (dragMode == TableResize) {
      resizeTableTo(pos);
      event->accept();
      return;
    }
    if (!event->buttons() && event->modifiers() == Qt::NoModifier &&
        hitsTaskMarker(cursorForPosition(pos).block(), pos)) {
      viewport()->setCursor(Qt::PointingHandCursor);
      event->accept();
      return;
    }
    if (!event->buttons() && linkCursor(pos, event->modifiers().testFlag(Qt::ControlModifier))) {
      event->accept();
      return;
    }
    int imagePos = -1, handle = 0;
    QRect imageBox;
    if (imageAt(pos, &imagePos, &imageBox) && canResizeImage(imagePos) &&
        nearImageHandle(imageBox, pos, handle)) {
      const bool horizontal = handle & (1 | 2);
      const bool vertical = handle & (4 | 8);
      Qt::CursorShape shape = Qt::SizeHorCursor;
      if (horizontal && vertical)
        shape = (handle == (1 | 4) || handle == (2 | 8)) ? Qt::SizeFDiagCursor
                                                         : Qt::SizeBDiagCursor;
      else if (vertical)
        shape = Qt::SizeVerCursor;
      viewport()->setCursor(shape);
      event->accept();
      return;
    }
    QTextTable *table = nullptr;
    int index = 0;
    bool horizontal = false;
    if (tableBoundaryAt(pos, &table, &index, &horizontal)) {
      viewport()->setCursor(horizontal ? Qt::SplitVCursor
                                       : Qt::SplitHCursor);
      event->accept();
      return;
    }
    if (viewport()->cursor().shape() != Qt::IBeamCursor)
      viewport()->setCursor(Qt::IBeamCursor);
    QTextEdit::mouseMoveEvent(event);
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (watched == viewport() && event->type() == QEvent::Resize &&
        !syncingLayout) {
      forceFullRelayout = true;
      syncingLayout = true;
      updateScrollPastEnd();
      reflowLayout();
      syncingLayout = false;
    }
    if (watched == viewport() && event->type() == QEvent::Leave &&
        dragMode == None)
      viewport()->setCursor(Qt::IBeamCursor);
    if (watched == this) {
      const auto type = event->type();
      if ((type == QEvent::KeyPress || type == QEvent::KeyRelease) &&
          static_cast<QKeyEvent *>(event)->key() == Qt::Key_Control && dragMode == None)
        linkCursor(viewport()->mapFromGlobal(QCursor::pos()), type == QEvent::KeyPress);
      if (type == QEvent::FocusOut && viewport()->cursor().shape() == Qt::PointingHandCursor)
        viewport()->setCursor(Qt::IBeamCursor);
      if (type == QEvent::MouseButtonPress) {
        auto *mouse = static_cast<QMouseEvent *>(event);
        if (mouse->button() == Qt::LeftButton &&
            inLeftMargin(mouse->position().toPoint())) {
          const QTextBlock block = blockAtPageY(mouse->position().toPoint().y());
          if (block.isValid()) {
            marginAnchorBlock = block.blockNumber();
            marginDragging = true;
            selectMarginLines(mouse->position().toPoint().y());
            setFocus();
            return true;
          }
        }
      } else if (type == QEvent::MouseMove) {
        auto *mouse = static_cast<QMouseEvent *>(event);
        const QPoint pos = mouse->position().toPoint();
        if (inLeftMargin(pos)) {
          if (marginDragging)
            selectMarginLines(pos.y());
          if (!marginCursorActive) {
            setCursor(marginArrow);
            marginCursorActive = true;
          }
          return true;
        }
        if (marginCursorActive && !marginDragging) {
          setCursor(Qt::ArrowCursor);
          marginCursorActive = false;
        }
      } else if (type == QEvent::MouseButtonRelease) {
        if (marginDragging) {
          marginDragging = false;
          return true;
        }
      } else if (type == QEvent::Leave) {
        if (marginCursorActive && !marginDragging) {
          setCursor(Qt::ArrowCursor);
          marginCursorActive = false;
        }
      }
    }
    return QTextEdit::eventFilter(watched, event);
  }
  void mouseReleaseEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton && pressedTask.isValid()) {
      const auto block = std::exchange(pressedTask, {});
      const auto pos = event->position().toPoint();
      if (!isReadOnly() && event->modifiers() == Qt::NoModifier && cursorForPosition(pos).block() == block &&
          hitsTaskMarker(block, pos)) {
        using Mark = QTextBlockFormat::MarkerType;
        QTextBlockFormat change;
        change.setMarker(block.blockFormat().marker() == Mark::Checked ? Mark::Unchecked
                                                                      : Mark::Checked);
        QTextCursor(block).mergeBlockFormat(change);
      }
      event->accept();
      return;
    }
    if (dragMode != None) {
      const bool wasImageResize = dragMode == ImageResize;
      const bool wasTableResize = dragMode == TableResize;
      history.setResizing(false);
      dragMode = None;
      dragTable = nullptr;
      dragTableHorizontal = false;
      dragStartWidths.clear();
      dragImagePos = -1;
      viewport()->setCursor(Qt::IBeamCursor);
      if (wasImageResize || wasTableResize)
        reflowLayout();
      event->accept();
      return;
    }
    QTextEdit::mouseReleaseEvent(event);
    if (event->button() == Qt::LeftButton && selectionFinished)
      selectionFinished(event);
  }
  void updateScrollPastEnd() {
    if (adjustingScrollMargin)
      return;
    auto format = document()->rootFrame()->frameFormat();
    // Leave room to scroll even the last heading to the top.
    const int line = QFontMetrics(document()->defaultFont()).lineSpacing();
    const qreal extra = qMax(0, viewport()->height() - line);
    // Document padding scrolls away with the first line.
    const int top = qBound(4, qRound(line * 0.5), 20);
    if (qAbs(format.bottomMargin() - extra) <= 0.5 && format.topMargin() == top)
      return;
    format.setTopMargin(top);
    format.setBottomMargin(extra);
    adjustingScrollMargin = true;
    QScopedValueRollback<bool> layout(history.automatic, true);
    document()->rootFrame()->setFrameFormat(format);
    adjustingScrollMargin = false;
  }
  void resizeEvent(QResizeEvent *event) override {
    QTextEdit::resizeEvent(event);
    forceFullRelayout = true;
    if (!syncingLayout) {
      syncingLayout = true;
      updateScrollPastEnd();
      reflowLayout();
      syncingLayout = false;
    }
  }
};

constexpr double MaxZoomFactor = 40.0;

class ZoomPercentEdit : public QLineEdit {
  QString previous;
  void finish(bool commit) {
    if (isReadOnly())
      return;
    setReadOnly(true);
    setCursor(Qt::PointingHandCursor);
    setFrame(false);
    auto input = text().trimmed();
    if (input.endsWith('%') || input.endsWith(u'％'))
      input.chop(1);
    bool ok = false;
    const int percent = input.toInt(&ok);
    setText(previous);
    if (commit && ok && percent > 0 && apply)
      apply(percent);
    deselect();
  }

public:
  std::function<void(int)> apply;
  std::function<void()> returnFocus;
  ZoomPercentEdit() {
    setReadOnly(true);
    setCursor(Qt::PointingHandCursor);
    setFocusPolicy(Qt::NoFocus);
    setFrame(false);
    setFixedWidth(qMax(58, fontMetrics().horizontalAdvance("4000%") + 14));
    setStyleSheet("QLineEdit:read-only { background: transparent; border: none; }");
    setAlignment(Qt::AlignCenter);
    setToolTip("双击输入缩放百分比");
  }
protected:
  void mouseDoubleClickEvent(QMouseEvent *) override {
    if (isReadOnly()) {
      previous = text();
      setReadOnly(false);
      setCursor(Qt::IBeamCursor);
      setFrame(true);
      setText(previous.chopped(1));
    }
    setFocus();
    selectAll();
  }
  void keyPressEvent(QKeyEvent *event) override {
    if (!isReadOnly() && (event->key() == Qt::Key_Return ||
        event->key() == Qt::Key_Enter || event->key() == Qt::Key_Escape)) {
      finish(event->key() != Qt::Key_Escape);
      if (returnFocus)
        returnFocus();
      return;
    }
    QLineEdit::keyPressEvent(event);
  }
  void focusOutEvent(QFocusEvent *event) override {
    finish(true);
    QLineEdit::focusOutEvent(event);
  }
};

class FormulaSourceEdit : public QPlainTextEdit {
public:
  std::function<void(int)> zoomStep;
  std::function<void(bool, bool)> finish;
  std::function<bool()> display;
  explicit FormulaSourceEdit(QWidget *parent = nullptr)
      : QPlainTextEdit(parent) {
    setPaperPalette(this);
  }
  bool closeDelimiter() {
    auto c = textCursor();
    if (c.hasSelection() || !c.atEnd())
      return false;
    const auto line = c.block().text();
    const bool paired = display();
    if (paired && !line.endsWith('$'))
      return false;
    const int end = line.size() - int(paired);
    int i = end;
    while (i > 0 && line[i - 1] == '\\')
      --i;
    if ((end - i) % 2)
      return false;
    if (paired)
      c.deletePreviousChar();
    finish(true, false);
    return true;
  }

protected:
  void mousePressEvent(QMouseEvent *event) override {
    restartTextSelection(this, event);
    QPlainTextEdit::mousePressEvent(event);
  }
  void paintEvent(QPaintEvent *event) override {
    if (cursorWidth() == 0 && textCursor().hasSelection())
      MonoMetrics::drawUnselected(this, event->rect(), firstVisibleBlock(), contentOffset());
    else
      QPlainTextEdit::paintEvent(event);
    const auto inverse = MonoMetrics::centerVisible(
        this, firstVisibleBlock(), event->rect(), getPaintContext().cursorPosition >= 0);
    MonoMetrics::invertSelection(viewport(), inverse);
  }
  bool event(QEvent *event) override {
    if (event->type() == QEvent::ShortcutOverride) {
      auto *key = static_cast<QKeyEvent *>(event);
      if (key->modifiers().testFlag(Qt::ControlModifier) &&
          (key->key() == Qt::Key_Plus || key->key() == Qt::Key_Equal ||
           key->key() == Qt::Key_Minus || key->key() == Qt::Key_0)) {
        key->accept();
        return true;
      }
    }
    return QPlainTextEdit::event(event);
  }
  void keyPressEvent(QKeyEvent *event) override {
    const int key = event->key();
    const auto mods = event->modifiers() & ~Qt::KeypadModifier;
    const bool ctrl = mods.testFlag(Qt::ControlModifier);
    auto c = textCursor();
    if (ctrl && (key == Qt::Key_Plus || key == Qt::Key_Equal ||
                 key == Qt::Key_Minus || key == Qt::Key_0)) {
      zoomStep(key == Qt::Key_0 ? 0 : key == Qt::Key_Minus ? -1 : 1);
      return;
    }
    if (key == Qt::Key_Escape) {
      finish(false, false);
      return;
    }
    if ((key == Qt::Key_Return || key == Qt::Key_Enter) &&
        (ctrl || (!display() && mods == Qt::NoModifier))) {
      finish(true, false);
      return;
    }
    if (!c.hasSelection() && mods == Qt::NoModifier &&
        ((key == Qt::Key_Left && c.atStart()) || (key == Qt::Key_Right && c.atEnd()))) {
      finish(true, key == Qt::Key_Left);
      return;
    }
    if (!ctrl && event->text() == "$" && closeDelimiter())
      return;
    QPlainTextEdit::keyPressEvent(event);
  }
  void wheelEvent(QWheelEvent *event) override {
    if ((event->modifiers() & Qt::ControlModifier) && zoomStep) {
      const int delta = event->angleDelta().y();
      if (delta != 0) {
        zoomStep(delta > 0 ? 1 : -1);
        event->accept();
        return;
      }
    }
    QPlainTextEdit::wheelEvent(event);
  }
};

// A viewport child, deliberately outside QTextDocument's layout and history.
class FormulaPanel : public QFrame {
  WritingPage *page;
  QToolBar *controls;
  ZoomPercentEdit *percent = new ZoomPercentEdit;
  Formula::Highlighter *highlighter;
  QLabel *caption = new QLabel("LaTeX");
  QHBoxLayout *row = new QHBoxLayout;
  QHBoxLayout *zoomButtons = new QHBoxLayout;
  QHBoxLayout *actions = new QHBoxLayout;
  bool placing = false;
  int scrollBeforeExtension = -1;
  void reveal(int origin, int extent, int available) {
    auto *bar = page->verticalScrollBar();
    const int delta = origin < 0 ? origin : qMax(0, origin + extent - available);
    const int scroll = bar->value() + delta;
    if (scroll > bar->maximum()) {
      if (scrollBeforeExtension < 0)
        scrollBeforeExtension = bar->value();
      bar->setMaximum(scroll);
    }
    bar->setValue(scroll);
  }
  void restoreRange() {
    if (scrollBeforeExtension < 0)
      return;
    auto *bar = page->verticalScrollBar();
    const auto size = page->document()->size().toSize();
    bar->setMaximum(qMax(0, size.height() - page->viewport()->height()));
    bar->setValue(scrollBeforeExtension);
    scrollBeforeExtension = -1;
  }
  static constexpr double BasePoints = 12.0;
  void setPoints(double points) {
    QFont font = codeFont();
    font.setPointSizeF(qBound(6.0, points, BasePoints * MaxZoomFactor));
    input->setFont(font);
    input->document()->setDefaultFont(font);
    input->setTabStopDistance(MonoMetrics::tabWidth(font, input->viewport()));
    highlighter->rehighlight();
    percent->setText(QString::number(qRound(100 * font.pointSizeF() / BasePoints)) + "%");
    place();
  }
public:
  void zoomBy(double ratio) { setPoints(input->font().pointSizeF() * ratio); }
  std::function<void()> syncHistory;
  FormulaSourceEdit *input = new FormulaSourceEdit;
  QComboBox *mode = new QComboBox;
  QDoubleSpinBox *scale = new QDoubleSpinBox;
  QPushButton *download = new QPushButton("下载图片");
  QTextCursor target;
  bool inserting = false;
  FormulaPanel(WritingPage *view, QToolBar *bar)
      : QFrame(view->viewport()), page(view), controls(bar) {
    hide();
    setObjectName("formulaPanel");
    setCursor(Qt::ArrowCursor);
    download->setCursor(Qt::PointingHandCursor);
    mode->setCursor(Qt::PointingHandCursor);
    setAutoFillBackground(true);
    setFrameShape(QFrame::StyledPanel);
    auto *options = new QWidget;
    options->setObjectName("formulaOptions");
    options->setFixedHeight(22);
    auto *top = new QHBoxLayout(options);
    top->setContentsMargins(4, 0, 0, 0);
    mode->addItems({"行内", "行间"});
    mode->setToolTip("公式显示模式");
    scale->setRange(0.1, 20);
    scale->setSingleStep(0.25);
    scale->setValue(1);
    scale->setSuffix("×");
    scale->setToolTip("保存图片缩放比例");
    top->addWidget(new QLabel("公式"));
    top->addWidget(mode);
    top->addWidget(scale);
    top->addWidget(download);
    auto *space = new QWidget;
    space->setSizePolicy(QSizePolicy::Expanding, QSizePolicy::Preferred);
    controls->addWidget(space);
    options->setSizePolicy(QSizePolicy::Fixed, QSizePolicy::Fixed);
    controls->addWidget(options);
    controls->setMinimumWidth(options->sizeHint().width() + 24);
    auto *box = new QVBoxLayout(this);
    box->setContentsMargins(2, 2, 2, 2);
    box->setSpacing(2);
    input->setObjectName("formulaSource");
    input->setTabChangesFocus(false);
    input->setFrameShape(QFrame::NoFrame);
    input->setWordWrapMode(QTextOption::WrapAtWordBoundaryOrAnywhere);
    setWrap(preferences().value("formulaWrap", true).toBool());
    input->setVerticalScrollBarPolicy(Qt::ScrollBarAsNeeded);
    input->setMinimumHeight(20);
    highlighter = new Formula::Highlighter(input->document());
    box->addWidget(input);
    row->setSpacing(2);
    box->addLayout(row);
    row->addWidget(caption);
    for (auto *group : {zoomButtons, actions}) {
      group->setSpacing(2);
      group->addStretch();
      row->addLayout(group);
    }
    auto button = [&](QHBoxLayout *group, const QString &name, auto action) {
      auto *b = new QPushButton(name);
      b->setCursor(Qt::PointingHandCursor);
      b->setFocusPolicy(Qt::NoFocus);
      b->setFixedWidth(qMax(26, b->fontMetrics().horizontalAdvance(name) + 14));
      group->addWidget(b);
      connect(b, &QPushButton::clicked, this, action);
    };
    input->display = [this] { return mode->currentIndex() == 1; };
    input->zoomStep = [this](int step) {
      setPoints(step ? input->font().pointSizeF() + step : BasePoints);
    };
    percent->apply = [this](int value) { setPoints(BasePoints * value / 100); };
    percent->setObjectName("formulaZoomPercent");
    percent->returnFocus = [this] { input->setFocus(); };
    button(zoomButtons, "−", [this] { input->zoomStep(-1); });
    zoomButtons->addWidget(percent);
    button(zoomButtons, "+", [this] { input->zoomStep(1); });
    button(zoomButtons, "重置", [this] { input->zoomStep(0); });
    button(actions, "完成", [this] { input->finish(true, false); });
    button(actions, "取消", [this] { input->finish(false, false); });
    for (auto *scroll : {page->verticalScrollBar(), page->horizontalScrollBar()})
      connect(scroll, &QScrollBar::valueChanged, this, [this] { place(false); });
    connect(input, &QPlainTextEdit::textChanged, this, [this] { place(); });
    connect(mode, &QComboBox::activated, input, [this] { input->setFocus(); });
    connect(mode, &QComboBox::currentIndexChanged, this, [this] { place(); });
  }
  void setWrap(bool on) {
    input->setLineWrapMode(on ? QPlainTextEdit::WidgetWidth : QPlainTextEdit::NoWrap);
    input->setHorizontalScrollBarPolicy(on ? Qt::ScrollBarAlwaysOff : Qt::ScrollBarAsNeeded);
    place();
  }
  void place(bool ensureVisible = true) {
    if (placing || isHidden() || target.isNull() || target.document() != page->document())
      return;
    QScopedValueRollback<bool> guard(placing, true);
    auto bounds = page->viewport()->rect();
    const auto screen = page->screen()->availableGeometry();
    // An existing inline object stays visible even while changing its draft mode.
    const bool below = !input->display() || (!inserting && !target.charFormat().boolProperty(FormulaMeta::Display));
    if (below) {
      const QRect visible(page->viewport()->mapFromGlobal(screen.topLeft()), screen.size());
      const auto area = page->textColumn().intersected(bounds).intersected(visible);
      if (!area.isEmpty())
        bounds = area;
    }
    caption->setVisible(bounds.width() >= 350);
    const auto insets = contentsMargins() + layout()->contentsMargins();
    const int sides = insets.left() + insets.right();
    const int buttonsWidth = zoomButtons->minimumSize().width() + actions->minimumSize().width() + row->spacing();
    row->setDirection(buttonsWidth + sides > bounds.width() ? QBoxLayout::TopToBottom : QBoxLayout::LeftToRight);
    const auto minimum = minimumSizeHint();
    auto anchor = target;
    anchor.setPosition(target.selectionStart());
    auto frame = [&] {
      return inserting ? QRectF(page->cursorRect(anchor))
                       : page->formulaFrame(anchor.position(), target.charFormat().toImageFormat());
    };
    const auto original = frame();
    const int reserve = below ? qCeil(original.bottom()) - qFloor(original.top()) + 2 : 0;
    const int maxHeight = qMin(bounds.height(), qMax(minimum.height(),
        qMin(screen.height() / 3, bounds.height() - reserve)));
    // Measure against the available column, never against the previous panel width.
    auto *doc = input->document();
    const int margin = qCeil(2 * doc->documentMargin());
    const int footer = insets.top() + insets.bottom() + layout()->spacing() + row->sizeHint().height();
    const int padding = margin + input->cursorWidth() + 2;
    const int available = qMax(1, bounds.width() - sides - padding);
    const bool wrap = input->lineWrapMode() != QPlainTextEdit::NoWrap;
    int textHeight = margin + 2, textWidth = 0;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      QTextLayout measure(b.text(), doc->defaultFont(), input->viewport());
      measure.setFormats(b.layout()->formats());
      auto option = doc->defaultTextOption();
      option.setWrapMode(wrap ? input->wordWrapMode() : QTextOption::NoWrap);
      measure.setTextOption(option);
      measure.beginLayout();
      while (true) {
        auto line = measure.createLine();
        if (!line.isValid())
          break;
        line.setLeadingIncluded(true);
        line.setLineWidth(available);
        textWidth = line.lineNumber() ? available :
            qMax(textWidth, qCeil(qMax(line.naturalTextWidth(), line.horizontalAdvance())));
        textHeight += qCeil(line.height());
        if (textHeight + footer > maxHeight && textWidth >= available)
          break;
      }
      measure.endLayout();
      if (textHeight + footer > maxHeight && textWidth >= available)
        break;
    }
    // A scrollbar left over from a narrower draft can itself cause wrapping
    // and keep the scrollbar visible after the text would otherwise fit.
    if (!wrap && textWidth > available)
      textHeight += input->horizontalScrollBar()->sizeHint().height();
    const bool overflow = textHeight + footer > maxHeight;
    input->setVerticalScrollBarPolicy(overflow ? Qt::ScrollBarAsNeeded : Qt::ScrollBarAlwaysOff);
    if (overflow)
      textWidth += input->verticalScrollBar()->sizeHint().width();
    const int width = qMin(bounds.width(), qMax(minimum.width(), textWidth + sides + padding));
    const int height = qMin(maxHeight, qMax(minimum.height(), textHeight + footer));
    if (below) {
      if (ensureVisible) {
        const int extent = qMin(bounds.height(), reserve + height);
        reveal(qCeil(original.bottom()) + 2 + height - extent - bounds.top(), extent, bounds.height());
      }
      setGeometry(bounds.left(), qCeil(frame().bottom()) + 2, width, height);
      return;
    }
    if (ensureVisible)
      reveal(qRound(frame().top()), height, bounds.height());
    const auto rect = frame();
    const auto alignment = anchor.blockFormat().alignment();
    qreal left = rect.left();
    if (alignment.testFlag(Qt::AlignHCenter))
      left = rect.center().x() - width / 2.0;
    else if (alignment.testFlag(Qt::AlignRight))
      left = rect.right() - width;
    setGeometry(qBound(0, qRound(left), bounds.width()-width), qRound(rect.top()), width, height);
  }
  void open(const QTextCursor &cursor, bool create, bool display, const QString &text,
            bool select, bool fromRight) {
    target = cursor;
    inserting = create;
    if (page->textCursor().hasSelection()) {
      auto caret = target;
      caret.setPosition(target.selectionStart());
      page->setTextCursor(caret);
    }
    mode->setCurrentIndex(int(display));
    controls->setVisible(true);
    input->setPlainText(text);
    setPoints(preferences().value("formulaEditorFontSize", BasePoints).toDouble());
    if (select)
      input->selectAll();
    else
      input->moveCursor(fromRight ? QTextCursor::End : QTextCursor::Start);
    show();
    raise();
    place();
    input->setFocus();
    syncHistory();
  }
  void dismiss() {
    preferences().setValue("formulaEditorFontSize", input->font().pointSizeF());
    target = QTextCursor();
    hide();
    auto caret = input->textCursor();
    caret.clearSelection();
    input->setTextCursor(caret);
    restoreRange();
    controls->setVisible(false);
    syncHistory();
  }
};

class MarkdownSourceEdit : public QMarkdownTextEdit {
public:
  struct Link {
    QString href;
    bool image = false;
  };
private:
  Link pressedLink;
public:
  bool linkPage = false;
  bool singleClickLinks() const { return linkPage || !linksRequireCtrl(); }
  void cancelLinkPress() { pressedLink = {}; }
  std::function<void(const QString &)> openImage;
  std::function<void()> selectionFinished;
  MarkdownSourceEdit() {
    setPaperPalette(this);
    lineNumberArea()->setPalette(Markdown::paperPalette());
    viewport()->setMouseTracking(true);
    setVerticalScrollBarPolicy(Qt::ScrollBarAlwaysOn);
    setCenterOnScroll(true);
  }
  std::function<QString(const QMimeData *)> clipboardMarkdown;
  QString imageAt(const QPoint &pos) const {
    return imageAt(characterAtViewportPosition(pos));
  }
  Link linkAt(const QPoint &pos) {
    const auto hit = characterAtViewportPosition(pos);
    if (hit.isNull() || MarkdownHighlighter::isCodeBlock(hit.block().userState()) ||
        (highlighter() && highlighter()->isPosInACodeSpan(hit.blockNumber(), hit.positionInBlock())))
      return {};
    if (const auto image = imageAt(hit); !image.isEmpty())
      return {image, true};
    return {getMarkdownUrlAtPosition(hit.block().text(), hit.positionInBlock())};
  }
  void follow(const Link &link) {
    if (!link.image)
      emit urlClicked(link.href);
    else if (openImage)
      openImage(link.href);
  }
  QString imageAt(const QTextCursor &cursor) const {
    if (cursor.isNull())
      return {};
    const auto block = cursor.block();
    if (!block.isValid() || !block.layout())
      return {};
    const int offset = cursor.positionInBlock();
    for (const auto &range : block.layout()->formats())
      if (offset >= range.start && offset < range.start + range.length)
        return range.format.stringProperty(MarkdownHighlighter::ImageSource);
    return {};
  }
  void copySelection(bool formatted) {
    if (!textCursor().hasSelection())
      return;
    auto *data = new QMimeData;
    const auto value = textCursor().selectedText().replace(QChar::ParagraphSeparator,'\n');
    data->setText(value);
    if (formatted)
      data->setData("text/markdown",value.toUtf8());
    QApplication::clipboard()->setMimeData(data);
  }
  void pasteSelection(bool formatted) {
    auto *mime = QApplication::clipboard()->mimeData();
    if (!mime || isReadOnly())
      return;
    if (formatted || !mime->hasText())
      insertSource(mime, formatted);
    else if (mime->hasText())
      insertPlainText(RawCode::normalized(mime->text()));
  }
  // Deleting the entire contents of a generated span also deletes the
  // now-empty style. Do not expand partial selections, links or code.
  bool removeStyledText(bool cut, bool backwards = false) {
    auto c = textCursor();
    if (isReadOnly() || (cut && !c.hasSelection()) || !c.block().text().contains("</span>"))
      return false;
    if (!c.hasSelection())
      c.movePosition(backwards ? QTextCursor::PreviousCharacter : QTextCursor::NextCharacter,
                     QTextCursor::KeepAnchor);
    const auto b = c.block();
    const int first = c.selectionStart() - b.position(), last = c.selectionEnd() - b.position();
    if (first < 0 || last >= b.length() || !c.hasSelection() ||
        !QStringView(b.text()).mid(last).startsWith(u"</span>") ||
        MarkdownHighlighter::isCodeBlock(b.userState()) ||
        (highlighter() && highlighter()->isPosInACodeSpan(b.blockNumber(), first)))
      return false;
    static const QRegularExpression opener(R"rx(<span style="[^"]*">$)rx");
    const auto open = opener.match(b.text().left(first));
    if (!open.hasMatch() || c.selectedText().contains('<'))
      return false;
    if (cut)
      copy();
    c.setPosition(b.position() + open.capturedStart());
    c.setPosition(b.position() + last + 7, QTextCursor::KeepAnchor);
    c.removeSelectedText();
    setTextCursor(c);
    return true;
  }
  void cutSource() {
    if (!removeStyledText(true))
      cut();
  }
protected:
  bool eventFilter(QObject *object, QEvent *event) override {
    // The Markdown widget implements its own indentation, line moves and cut.
    if (isReadOnly() && event->type() == QEvent::KeyPress)
      return QPlainTextEdit::eventFilter(object, event);
    // Editor owns Ctrl-clicks. The upstream filter also opens links when
    // Ctrl was only pressed at the end of an ordinary selection drag.
    if (object == viewport() && event->type() == QEvent::MouseButtonRelease &&
        static_cast<QMouseEvent *>(event)->button() == Qt::LeftButton) {
      _mouseButtonDown = false;
      return QPlainTextEdit::eventFilter(object, event);
    }
    return QMarkdownTextEdit::eventFilter(object, event);
  }
  void keyReleaseEvent(QKeyEvent *event) override {
    QMarkdownTextEdit::keyReleaseEvent(event);
    if (event->key() == Qt::Key_Control && singleClickLinks() &&
        !linkAt(viewport()->mapFromGlobal(QCursor::pos())).href.isEmpty())
      viewport()->setCursor(Qt::PointingHandCursor);
  }
  void mousePressEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton) {
      pressedLink = event->modifiers() == Qt::NoModifier && singleClickLinks()
                        ? linkAt(event->pos()) : Link{};
    }
    restartTextSelection(this, event);
    const auto keep = keepTextView(this);
    QMarkdownTextEdit::mousePressEvent(event);
  }
  void mouseReleaseEvent(QMouseEvent *event) override {
    QMarkdownTextEdit::mouseReleaseEvent(event);
    if (event->button() != Qt::LeftButton)
      return;
    const auto pressed = std::exchange(pressedLink, {});
    if (pressed.href.isEmpty() || event->modifiers() != Qt::NoModifier || textCursor().hasSelection()) {
      if (selectionFinished)
        selectionFinished();
      return;
    }
    const auto link = linkAt(event->pos());
    if (link.href != pressed.href || link.image != pressed.image)
      return;
    follow(link);
  }
  bool hasMarkdownUrlAt(const QTextCursor &cursor) override {
    return !imageAt(cursor).isEmpty() || QMarkdownTextEdit::hasMarkdownUrlAt(cursor);
  }
  void paintText(QPaintEvent *event) override {
    if (cursorWidth() == 0 && textCursor().hasSelection())
      MonoMetrics::drawUnselected(this, event->rect(), firstVisibleBlock(), contentOffset());
    else
      QPlainTextEdit::paintEvent(event);
    const auto inverse = MonoMetrics::centerVisible(
        this, firstVisibleBlock(), event->rect(), getPaintContext().cursorPosition >= 0);
    MonoMetrics::invertSelection(viewport(), inverse);
  }
  QMimeData *createMimeDataFromSelection() const override {
    auto *mime = new QMimeData;
    mime->setText(textCursor().selectedText().replace(QChar::ParagraphSeparator, '\n'));
    if (preferences().value("copyRichByDefault", true).toBool())
      mime->setData("text/markdown", mime->text().toUtf8());
    return mime;
  }
  bool canInsertFromMimeData(const QMimeData *mime) const override {
    return mime && (mime->hasImage() || mime->hasUrls() || mime->hasFormat("text/markdown") ||
                    mime->hasFormat("image/png") ||
                    mime->hasFormat("application/x-qt-windows-mime;value=\"PNG\"") ||
                    (mime->hasHtml() && mime->html().contains("<img", Qt::CaseInsensitive)) ||
                    QMarkdownTextEdit::canInsertFromMimeData(mime));
  }
  void insertFromMimeData(const QMimeData *mime) override {
    insertSource(mime, preferences().value("pasteRichByDefault", true).toBool());
  }
private:
  void insertSource(const QMimeData *mime, bool preferMarkdown) {
    if (!mime || isReadOnly())
      return;
    const bool markdown = mime->hasFormat("text/markdown") && preferMarkdown;
    if ((!markdown || mime->hasFormat("application/x-guidance-rich")) &&
        clipboardMarkdown && (preferMarkdown || !mime->hasText()) &&
        !MarkdownHighlighter::isCodeBlock(textCursor().block().userState())) {
      const auto fragment = clipboardMarkdown(mime);
      if (!fragment.isEmpty()) {
        insertPlainText(fragment);
        return;
      }
    }
    const auto text = RawCode::normalized(markdown ? QString::fromUtf8(mime->data("text/markdown"))
                                                   : mime->text());
    if (!text.contains('|') || !text.contains('\n')) {
      insertPlainText(text);
      return;
    }
    auto c = textCursor();
    const auto start = document()->findBlock(c.selectionStart()).blockNumber();
    const auto prefix = toPlainText().left(c.selectionStart());
    const auto formatted = SourceFormat::format(prefix + text, false, {}, start);
    c.insertText(formatted.mid(prefix.size()));
    setTextCursor(c);
  }
};

class Editor : public QFrame {
public:
  struct ViewPosition {
    bool raw;
    int anchor, position, top, left, first, y;
    bool sameCursor(const ViewPosition &other) const {
      return raw == other.raw && anchor == other.anchor && position == other.position;
    }
    bool sameView(const ViewPosition &other) const {
      return sameCursor(other) && top == other.top && left == other.left;
    }
  };
  std::function<void(const ViewPosition &)> cursorJumped;

private:
  std::optional<ViewPosition> mouseOrigin, keyOrigin;
  std::optional<QPointF> clickPoint;
  void finishCursorMove(std::optional<ViewPosition> &origin) {
    const auto before = std::exchange(origin, std::nullopt);
    if (!before || !cursorJumped || before->raw != inSource())
      return;
    const auto c = inSource() ? source->textCursor() : page->textCursor();
    if (before->anchor != c.anchor() || before->position != c.position())
      cursorJumped(*before);
  }
  WritingPage *page = new WritingPage;
  FormulaPanel *formulaPanel = nullptr;
  int delimiterEnd = -1;
  QString delimiter;
  bool taskSeparatorPending = false;
  UndoHistory::Stack beforeDelimiter;
  Formatting formatting{page, page->imageFiles};
  Office *office = new Office(page, &formatting);
  MarkdownSourceEdit *source = new MarkdownSourceEdit;
  QString pressedLink;
  MarkdownSourceEdit::Link controlLink;
  QString sourceImageFile(const QString &name) const {
    const auto path = ImageFiles::localPath(page->document()->baseUrl(), name);
    if (path.isEmpty() || !QFileInfo(path).isFile() || QImageReader::imageFormat(path).isEmpty())
      return {};
    return path;
  }
  UndoHistory sourceHistory;
  QStackedWidget *pages = new QStackedWidget;
  QToolButton *sourceMode = nullptr;
  QPlainTextEdit *plainEditor() const {
    if (editingFormula())
      return formulaPanel->input;
    return pages->currentWidget() == source ? source : nullptr;
  }
  QToolBar *tools = new QToolBar;
  QToolBar *tableTools = new QToolBar;
  QList<QAction *> tableLayoutActions;
  QToolBar *codeTools = new QToolBar;
  QToolBar *inlineTools = new QToolBar;
  QAction *language = nullptr;
  QTimer outlineTimer, codeHighlightTimer;
  QAction *bold, *italic, *strike, *underline;
  QAction *unorderedList, *orderedList, *taskList;

  bool loading = false;
  bool grammarCheck = false;
  QList<GrammarCheck::Issue> grammarIssues;
  QTimer grammarTimer;
  bool applyingCodeHighlight = false;
  QString markdown, html;
  QComboBox *lineEndings = new QComboBox;
  QToolButton *formatButton = new QToolButton;
  QAction *formatAll = new QAction("格式化全部", this);
  QAction *formatSelection = new QAction("格式化选中", this);
  void formatSourceAsMarkdown() {
    auto cursor = source->textCursor();
    if (!cursor.hasSelection() || source->isReadOnly())
      return;
    const int start = cursor.selectionStart();
    const QString text = cursor.selectedText();
    // Convert only complete styled runs; leave surrounding Markdown and code literal.
    static const QRegularExpression styled(
        R"rx(<(span|a)\b[^>]*\sstyle\s*=\s*"[^"]*"[^>]*>[^<]*</\1>)rx",
        QRegularExpression::CaseInsensitiveOption);
    auto matches = styled.globalMatch(text);
    QString result;
    int copied = 0;
    while (matches.hasNext()) {
      const auto m = matches.next();
      const auto block = source->document()->findBlock(start + m.capturedStart());
      if (MarkdownHighlighter::isCodeBlock(block.userState()) ||
          (source->highlighter() && source->highlighter()->isPosInACodeSpan(
              block.blockNumber(), start + m.capturedStart() - block.position())))
        continue;
      QTextDocument run;
      run.setHtml(m.captured());
      result += text.mid(copied, m.capturedStart() - copied) + Markdown::write(&run, true);
      copied = m.capturedEnd();
    }
    if (!copied)
      return;
    result += text.mid(copied);
    const int anchor = cursor.anchor(), pos = cursor.position();
    cursor.beginEditBlock();
    cursor.insertText(result);
    cursor.endEditBlock();
    sourceHistory.setUndoSelection(anchor, pos);
    cursor.setPosition(start, QTextCursor::KeepAnchor);
    source->setTextCursor(cursor);
  }
  void formatSource(bool selectionOnly) {
    const auto cursor = source->textCursor();
    if (selectionOnly && !cursor.hasSelection())
      return;
    const QString text = source->toPlainText();
    auto *doc = source->document();
    const int first = selectionOnly ? doc->findBlock(cursor.selectionStart()).blockNumber() : 0;
    const int last = selectionOnly ? doc->findBlock(cursor.selectionEnd() - 1).blockNumber()
                                   : doc->blockCount() - 1;
    const auto formatted = SourceFormat::format(text, true, {}, first, last);
    if (formatted == text)
      return;
    auto origins = sourceHistory.origins;
    origins.reformat(text, formatted);
    const int start = doc->findBlockByNumber(first).position();
    const auto endBlock = doc->findBlockByNumber(last);
    const int end = endBlock.position() + endBlock.length() - 1;
    QTextCursor edit(doc);
    edit.beginEditBlock();
    edit.setPosition(start);
    edit.setPosition(end, QTextCursor::KeepAnchor);
    edit.insertText(formatted.mid(start, end - start + formatted.size() - text.size()));
    edit.endEditBlock();
    sourceHistory.origins = std::move(origins);
    sourceHistory.setUndoSelection(cursor.anchor(), cursor.position());
    if (selectionOnly)
      edit.setPosition(start, QTextCursor::KeepAnchor);
    else
      edit.setPosition(qMin(cursor.position(), doc->characterCount() - 1));
    source->setTextCursor(edit);
    source->setFocus();
  }
  QString serializedText(QString value) const {
    value = RawCode::normalized(value);
    if (lineEndings->currentIndex() == 1)
      value.replace("\n", "\r\n");
    return value;
  }
  bool standaloneFile = false;
  bool automaticSource = false;
  bool contentDirty = false;
  bool sourceChanged = false;
  bool bodyLoaded = false, sourceLoaded = false;
  QString sourceBaseline, baselineMarkdown, baselineHtml;
  QTimer sourceHighlightTimer;
  QTextCursor nextSourceLine;
  static bool longText(const QString &text) {
    return text.size() >= 1024 * 1024 || text.count('\n') >= 10000;
  }
  void setNextSourceLine(const QTextBlock &block) {
    nextSourceLine = block.isValid() ? QTextCursor(block) : QTextCursor();
    if (!nextSourceLine.isNull())
      nextSourceLine.setKeepPositionOnInsert(true);
    source->highlighter()->setPendingStart(nextSourceLine);
  }
  void highlightSourceSlice() {
    if (!sourceLoaded || !inSource() || nextSourceLine.isNull())
      return;
    QScopedValueRollback<bool> guard(loading, true);
    QElapsedTimer elapsed;
    elapsed.start();
    QTextCursor batch(source->document());
    batch.beginEditBlock();
    do {
      const auto block = nextSourceLine.block();
      setNextSourceLine(block.next());
      source->highlighter()->rehighlightBlock(block);
    } while (!nextSourceLine.isNull() && elapsed.elapsed() < 3);
    batch.endEditBlock();
    if (!nextSourceLine.isNull())
      sourceHighlightTimer.start(6);
    else
      outlineTimer.start(0);
  }
  void showSourceText(const QString &text) {
    // Re-entering an unchanged view must not call setPlainText: Qt clears
    // its command stack even when the text is identical.
    if (!sourceLoaded || source->toPlainText() != text) {
      auto stack = sourceLoaded ? sourceHistory.take(source->textCursor(), true)
                                : UndoHistory::Stack{};
      sourceHistory.detach();
      sourceHighlightTimer.stop();
      const bool staged = longText(text);
      setNextSourceLine(staged ? source->document()->begin() : QTextBlock());
      source->setPlainText(text);
      if (staged)
        setNextSourceLine(source->document()->begin());
      sourceHistory.bind(source->document(), &text);
      sourceHistory.resume(source, std::move(stack), false);
    }
    sourceLoaded = true;
    if (!nextSourceLine.isNull())
      sourceHighlightTimer.start(0);
    sourceBaseline = text;
    baselineMarkdown = markdown;
    baselineHtml = html;
    sourceHistory.origins.reset(text, html);
    sourceChanged = false;
  }
  ZoomPercentEdit *scale = new ZoomPercentEdit;
  QStringList appliedDefaultQueue;
  QString appliedEnglishOverride;
  bool applyingScriptFonts = false;
  qreal baseSize = QFontInfo(page->font()).pointSizeF();
  double zoomSteps = 0;
  double sourceBaseSize = 0;
  double sourceZoom = 1;
  quint64 zoomRevision = 0;
  int wheelDelta = 0;
  qreal pinchAccumulator = 0.0;
  QPointer<QWidget> middleZoomView;
  QCursor beforeMiddleZoom;
  qreal middleZoomY = 0;
  QWidget *navPane = new QWidget;
  QSplitter *outlineSplit = nullptr;
  bool fileOutline = false;
  bool outlineRequested = false;
  QString outlineWidthKey() const { return fileOutline ? "markdownOutlineWidth" : "outlineWidth"; }
  QString navigationKey() const { return fileOutline ? "markdownNavigation" : "navigation"; }
  int savedOutlineWidth = 180;
  QTimer outlineWidthTimer, outlineSelectionTimer;
  QTreeWidget *outline = new QTreeWidget;

  void refreshSourceHighlightFormats() {
    if (!source || !source->highlighter())
      return;
    double size = source->font().pointSizeF();
    if (size <= 0)
      size = source->document()->defaultFont().pointSizeF();
    if (size <= 0)
      return;
    source->setTabStopDistance(MonoMetrics::tabWidth(source->font(), source->viewport()));
    source->highlighter()->refreshTextFormats(qMax(1.0, size));
    source->highlighter()->rehighlight();
  }
  bool blockCaret = false;
  QHash<QWidget *, QRegion> caretRegions;
  template <typename Edit> void updateCaret(Edit *edit) {
    int width = 1;
    if (blockCaret && edit->textCursor().hasSelection()) {
      // The selection itself is the block. Don't invert an extra character
      // at the active end, or cut a light rectangle out of a reversed range.
      width = 0;
    } else if (blockCaret) {
      const auto c = edit->textCursor();
      const int pos = c.positionInBlock();
      if (!c.atBlockEnd() &&
          c.document()->characterAt(c.position()) != QChar::ObjectReplacementCharacter) {
        const auto *layout = c.block().layout();
        // Qt can defer shaping until paint after a reload or a zoom change.
        if (!layout->lineCount())
          edit->cursorRect(c);
        const auto line = layout->lineForTextPosition(pos);
        if (line.isValid() && layout->preeditAreaText().isEmpty()) {
          const int next = layout->nextCursorPosition(pos);
          width = qAbs(qRound(line.cursorToX(next)) - qRound(line.cursorToX(pos)));
        }
      }
      if (width < 2) {
        // A blank insertion point takes one Latin space, even after a wide glyph.
        auto format = edit->currentCharFormat();
        if constexpr (std::is_same_v<Edit, WritingPage>)
          format.merge(edit->inputFontFormat());
        const auto font = format.font().resolve(c.document()->defaultFont());
        width = qMax(1, qRound(QFontMetricsF(font, edit->viewport()).horizontalAdvance(u' ')));
      }
    }
    if (edit->cursorWidth() != width) {
      // Only switching between native highlighting and inversion changes
      // the entire existing selection. Starting a drag just moves its edges.
      const bool switchStyle = edit->cursorWidth() == 1 || width == 1;
      edit->setCursorWidth(width);
      if (switchStyle && edit->textCursor().hasSelection())
        edit->viewport()->update();
    }
    // Qt emits cursorPositionChanged before invalidating the old location,
    // then uses the new width for both locations. Keep the actual old bounds.
    auto &previous = caretRegions[edit];
    QRegion current;
    if (blockCaret && width) {
      auto bounds = edit->cursorRect();
      if constexpr (std::is_same_v<Edit, WritingPage>)
        bounds |= edit->blockCaretRect();
      current = bounds.adjusted(-1, -1, 1, 1);
    } else if constexpr (std::is_same_v<Edit, WritingPage>) {
      if (blockCaret)
        current = edit->blockSelectionEdges();
    }
    if (current == previous)
      return;
    const auto dirty = previous | current;
    previous = current;
    edit->viewport()->update(dirty);
  }
  void applyCursorOptions() {
    blockCaret = preferences().value("blockCursor", false).toBool() ||
                 (office->overwriteAction && office->overwriteAction->isChecked());
    updateCaret(page);
    updateCaret(source);
    if (formulaPanel)
      updateCaret(formulaPanel->input);
  }
  // Use one replacement for both keyboard and IME commits, stopping before
  // objects and line breaks even when several characters arrive together.
  static int overwriteLength(const QTextCursor &cursor, const QString &text) {
    if (cursor.hasSelection() || cursor.atBlockEnd() || text.isEmpty() ||
        text.contains('\n') || text.contains('\r'))
      return 0;
    const auto line = cursor.block().text();
    const int start = cursor.positionInBlock();
    int end = start;
    QTextBoundaryFinder incoming(QTextBoundaryFinder::Grapheme, text);
    QTextBoundaryFinder existing(QTextBoundaryFinder::Grapheme, line);
    existing.setPosition(start);
    while (end < line.size() && incoming.toNextBoundary() >= 0) {
      if (line.at(end) == QChar::ObjectReplacementCharacter || line.at(end) == QChar::LineSeparator)
        break;
      const int next = existing.toNextBoundary();
      if (next <= end)
        break;
      end = next;
    }
    return end - start;
  }
  static bool moveCjkWord(QTextCursor &cursor, bool forward, bool select) {
    // Refine Qt's word jump only where it would cross Chinese or Japanese.
    // Let Qt handle paragraph and cell boundaries, and ordinary Latin text.
    auto native = cursor;
    if (cursor.hasComplexSelection() ||
        !native.movePosition(forward ? QTextCursor::NextWord : QTextCursor::PreviousWord) ||
        native.block() != cursor.block())
      return false;
    const auto text = cursor.block().text();
    const int pos = cursor.positionInBlock(), limit = native.positionInBlock();
    static const QRegularExpression cjk(R"([\p{Han}\p{Hiragana}\p{Katakana}])");
    if (!cjk.matchView(QStringView(text).mid(qMin(pos, limit), qAbs(limit - pos))).hasMatch())
      return false;

    // ICU needs the entire paragraph to find the same word in both directions.
    // Its UTF-16 offsets map directly to positions inside a QTextBlock.
    UErrorCode status = U_ZERO_ERROR;
    icu::LocalUBreakIteratorPointer words(
        ubrk_open(UBRK_WORD, "root", QStringView(text).utf16(), text.size(), &status));
    if (U_FAILURE(status))
      return false;
    int at = pos;
    if (!forward)
      while (at > limit && text.at(at - 1).isSpace())
        --at;
    int next = forward ? ubrk_following(words.getAlias(), at) : ubrk_preceding(words.getAlias(), at);
    if (next == UBRK_DONE)
      return false;
    if (forward)
      while (next < limit && text.at(next).isSpace())
        ++next;
    next = forward ? qMin(next, limit) : qMax(next, limit);
    cursor.setPosition(cursor.block().position() + next,
                       select ? QTextCursor::KeepAnchor : QTextCursor::MoveAnchor);
    return true;
  }
  static void indentListItem(const QTextBlock &block, int delta) {
    auto format = block.textList()->format();
    const int depth = format.indent() + delta;
    if (depth < 1)
      return;
    format.setIndent(depth);
    // Rejoin the surrounding list when outdenting so numbering resumes.
    for (bool before : {true, false}) {
      auto b = before ? block.previous() : block.next();
      while (b.isValid() && b.textList() && b.textList()->format().indent() > depth)
        b = before ? b.previous() : b.next();
      auto *other = b.isValid() ? b.textList() : nullptr;
      if (other && other->format().indent() == depth && other->format().style() == format.style()) {
        other->add(block);
        return;
      }
    }
    QTextCursor(block).createList(format);
  }
  static bool beforeBodyText(const QTextCursor &c, bool rich) {
    if (c.atBlockStart())
      return true;
    const auto line = c.block().text();
    if (rich || MarkdownHighlighter::isCodeBlock(c.block().userState()))
      return QStringView(line).left(c.positionInBlock()).trimmed().isEmpty();
    // In source view, Markdown prefixes occupy real cursor positions.
    static const QRegularExpression prefix(
        R"(^[ \t]*(?:>[ \t]*)*(?:(?:[-+*]|\d{1,9}[.)])(?:[ \t]+|$)(?:\[[ xX]\](?:[ \t]+|$))?)?(?:#{1,6}(?:[ \t]+|$))?(?:[*_`]+|~~|\[(?=[^\]]+\]\())?)");
    return c.positionInBlock() <= prefix.match(line).capturedEnd();
  }
  static QTextCharFormat tabFormat(const QTextCursor &c) {
    auto f = c.charFormat();
    if (f.isImageFormat())
      return {};
    if ((c.atBlockStart() || c.atBlockEnd()) && f.isAnchor()) {
      f.clearProperty(QTextFormat::IsAnchor);
      f.clearProperty(QTextFormat::AnchorHref);
    }
    return f;
  }
  template<class Edit> bool handleTab(Edit *edit, bool reverse) {
    auto c = edit->textCursor();
    auto *doc = c.document();
    const bool rich = doc == page->document();
    // Read-only QTextEdit uses Tab for focus traversal before keyPressEvent.
    if (rich && c.currentTable() && (edit->isReadOnly() || !Markdown::code(c.block()))) {
      if (c.movePosition(reverse ? QTextCursor::PreviousCell : QTextCursor::NextCell))
        edit->setTextCursor(c);
      return true;
    }
    if (edit->isReadOnly() || (!rich && doc != source->document()) || (rich && Markdown::code(c.block())))
      return false;
    if (!reverse && !c.hasSelection() && !beforeBodyText(c, rich)) {
      c.beginEditBlock();
      c.insertText("\t", rich ? tabFormat(c) : QTextCharFormat());
      c.endEditBlock();
      edit->setTextCursor(c);
      if (rich)
        page->finishLayout();
      edit->ensureCursorVisible();
      return true;
    }
    const int anchor = c.anchor(), pos = c.position();
    const auto first = doc->findBlock(c.selectionStart());
    const auto last = doc->findBlock(qMax(c.selectionStart(), c.selectionEnd() - 1));
    const bool includeStart = c.hasSelection() && c.selectionStart() == first.position();
    const auto revision = doc->revision();
    auto origins = sourceHistory.origins;
    c.beginEditBlock();
    for (auto b = first; b.isValid() && b != last.next(); b = b.next()) {
      if (rich && b.textList() && !QTextCursor(b).currentTable()) {
        indentListItem(b, reverse ? -1 : 1);
        continue;
      }
      if (rich && (QTextCursor(b).currentTable() || Markdown::code(b) ||
                   Markdown::horizontalRule(b) || Markdown::standaloneFormula(b)))
        continue;
      QTextCursor line(b);
      if (!reverse) {
        if (!rich)
          origins.replace(b.position(), 0, 1);
        line.insertText("\t", rich ? tabFormat(line) : QTextCharFormat());
      } else {
        const auto text = b.text();
        int count = 0;
        if (text.startsWith('\t'))
          count = 1;
        else
          while (count < 4 && count < text.size() && text.at(count) == ' ')
            ++count;
        line.setPosition(b.position() + count, QTextCursor::KeepAnchor);
        if (!rich)
          origins.replace(b.position(), count, 0);
        line.removeSelectedText();
      }
    }
    c.endEditBlock();
    // Qt reports a single replacement spanning every selected line.
    if (!rich)
      sourceHistory.origins = std::move(origins);
    if (doc->revision() != revision)
      (rich ? page->history : sourceHistory).setUndoSelection(anchor, pos);
    if (includeStart) {
      const int end = c.selectionEnd();
      c.setPosition(anchor < pos ? first.position() : end);
      c.setPosition(anchor < pos ? end : first.position(), QTextCursor::KeepAnchor);
    }
    edit->setTextCursor(c);
    edit->ensureCursorVisible();
    return true;
  }
  QObject *preeditSelection = nullptr;
  template <typename Edit> bool handleCaret(Edit *edit, QEvent *event) {
    if (event->type() == QEvent::FocusOut && preeditSelection == edit)
      preeditSelection = nullptr;
    if (event->type() == QEvent::KeyPress) {
      auto *key = static_cast<QKeyEvent *>(event);
      const auto mods = key->modifiers() & ~Qt::KeypadModifier;
      if ((key->key() == Qt::Key_Up || key->key() == Qt::Key_Down) &&
          mods == (Qt::ControlModifier | Qt::AltModifier) &&
          (edit->document() == page->document() || edit->document() == source->document())) {
        auto *bar = edit->verticalScrollBar();
        int step = edit->cursorRect().height();
        if (step <= 0)
          step = QFontMetrics(edit->document()->defaultFont()).lineSpacing();
        step = qBound(4, step, 200);
        bar->setValue(bar->value() + (key->key() == Qt::Key_Up ? -step : step));
        return true;
      }
      if ((key->key() == Qt::Key_Tab || key->key() == Qt::Key_Backtab) &&
          (mods == Qt::NoModifier || mods == Qt::ShiftModifier) &&
          handleTab(edit, key->key() == Qt::Key_Backtab || mods == Qt::ShiftModifier))
        return true;
      if ((key->key() == Qt::Key_Left || key->key() == Qt::Key_Right) &&
          (mods & ~Qt::ShiftModifier) == Qt::ControlModifier) {
        auto cursor = edit->textCursor();
        if (moveCjkWord(cursor, key->key() == Qt::Key_Right, mods.testFlag(Qt::ShiftModifier))) {
          edit->setTextCursor(cursor);
          edit->ensureCursorVisible();
          return true;
        }
      }
      if (key->key() == Qt::Key_Insert && mods == Qt::NoModifier) {
        if (!key->isAutoRepeat())
          office->overwriteAction->trigger();
        return true;
      }
      if (!office->overwriteAction->isChecked() || edit->isReadOnly() ||
          (mods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier)) ||
          key->text().isEmpty() ||
          !(key->text().front().isPrint() || key->text().front().isHighSurrogate()))
        return false;
      const int length = overwriteLength(edit->textCursor(), key->text());
      if (!length)
        return false;
      QInputMethodEvent commit;
      commit.setCommitString(key->text(), 0, length);
      QApplication::sendEvent(edit, &commit);
      return true;
    }
    if (event->type() == QEvent::InputMethod && !edit->isReadOnly()) {
      auto *ime = static_cast<QInputMethodEvent *>(event);
      const auto c = edit->textCursor();
      if (c.hasSelection() && !ime->preeditString().isEmpty())
        preeditSelection = edit;
      if (office->overwriteAction->isChecked() && preeditSelection != edit &&
          !ime->commitString().isEmpty() && !ime->replacementStart() && !ime->replacementLength()) {
        const int length = overwriteLength(c, ime->commitString());
        if (length)
          ime->setCommitString(ime->commitString(), 0, length);
      }
      if (ime->preeditString().isEmpty() || !ime->commitString().isEmpty())
        preeditSelection = nullptr;
    }
    return false;
  }
  void updateHistoryLimits() {
    const int undoLimit =
        qBound(1, preferences().value("undoLimit", 50).toInt(), 2000);
    const int redoLimit =
        qBound(1, preferences().value("redoLimit", 50).toInt(), 2000);
    page->history.setLimits(undoLimit, redoLimit);
    sourceHistory.setLimits(undoLimit, redoLimit);
  }
  void configureUndoLimit() {
    bool ok = false;
    const int current =
        qBound(1, preferences().value("undoLimit", 50).toInt(), 2000);
    const int value = QInputDialog::getInt(this, "撤销历史次数", "保留的撤销步数：",
                                           current, 1, 2000, 1, &ok);
    if (!ok)
      return;
    preferences().setValue("undoLimit", value);
    preferences().sync();
    updateHistoryLimits();
  }
  void configureRedoLimit() {
    bool ok = false;
    const int current =
        qBound(1, preferences().value("redoLimit", 50).toInt(), 2000);
    const int value = QInputDialog::getInt(this, "重做历史次数", "保留的重做步数：",
                                           current, 1, 2000, 1, &ok);
    if (!ok)
      return;
    preferences().setValue("redoLimit", value);
    preferences().sync();
    updateHistoryLimits();
  }
  void applyMarginPreset() {
    QScopedValueRollback<bool> guard(loading, true);
    const auto &preset = currentMarginPreset();
    page->setSideLayout(preset.savedWidth(), preset.savedMargin());
    if (editingFormula())
      formulaPanel->place();
  }
  void customizeMarginPresets() {
    QDialog dialog(this);
    dialog.setWindowTitle("左右留白档位");
    auto *grid = new QGridLayout(&dialog);
    grid->addWidget(new QLabel("档位"), 0, 0);
    grid->addWidget(new QLabel("最大内容宽度"), 0, 1);
    grid->addWidget(new QLabel("最小左右边距"), 0, 2);
    constexpr int count = std::size(marginPresets);
    QList<QSpinBox *> widths, margins;
    for (int i = 0; i < count; ++i) {
      const auto &preset = marginPresets[i];
      grid->addWidget(new QLabel(preset.label), i + 1, 0);
      auto *width = new QSpinBox;
      width->setRange(0, 4000);
      width->setSpecialValueText("铺满");
      width->setSuffix(" px");
      width->setValue(preset.savedWidth());
      widths << width;
      grid->addWidget(width, i + 1, 1);
      auto *margin = new QSpinBox;
      margin->setRange(0, 400);
      margin->setSuffix(" px");
      margin->setValue(preset.savedMargin());
      margins << margin;
      grid->addWidget(margin, i + 1, 2);
    }
    auto *buttons = new QDialogButtonBox(
        QDialogButtonBox::Ok | QDialogButtonBox::Cancel |
        QDialogButtonBox::RestoreDefaults);
    connect(buttons, &QDialogButtonBox::accepted, &dialog, &QDialog::accept);
    connect(buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
    connect(buttons, &QDialogButtonBox::clicked, &dialog,
            [&](QAbstractButton *button) {
              if (buttons->buttonRole(button) != QDialogButtonBox::ResetRole)
                return;
              for (int i = 0; i < count; ++i) {
                widths[i]->setValue(marginPresets[i].width);
                margins[i]->setValue(marginPresets[i].margin);
              }
            });
    grid->addWidget(buttons, count + 1, 0, 1, 3);
    if (dialog.exec() != QDialog::Accepted)
      return;
    for (int i = 0; i < count; ++i) {
      preferences().setValue(marginPresets[i].widthKey(), widths[i]->value());
      preferences().setValue(marginPresets[i].marginKey(), margins[i]->value());
    }
    preferences().sync();
    applyMarginPreset();
  }
  double currentZoomFactor() const {
    if (baseSize <= 0)
      return 1.0;
    return qMax(0.1, (baseSize + zoomSteps) / baseSize);
  }
  double viewBaseSize() const { return inSource() ? sourceBaseSize : baseSize; }
  double viewSteps() const { return inSource() ? (sourceZoom - 1) * sourceBaseSize : zoomSteps; }
  void updateZoomLabel() {
    const auto factor = inSource() ? sourceZoom : currentZoomFactor();
    scale->setText(QString::number(qRound(100 * factor)) + "%");
  }
  void applySourceZoom() {
    auto font = source->font();
    font.setPointSizeF(sourceBaseSize * sourceZoom);
    source->setFont(font);
    source->document()->setDefaultFont(font);
    QMetaObject::invokeMethod(source, "updateLineNumberAreaWidth",
                              Qt::DirectConnection, Q_ARG(int, 0));
    refreshSourceHighlightFormats();
  }
  void applyBodyZoom(double steps) {
    auto *doc = page->document();
    auto font = doc->defaultFont();
    font.setPointSizeF(baseSize + steps);
    {
      auto defer = page->deferReflow();
      QScopedValueRollback<bool> automatic(page->history.automatic, true);
      // The default font, explicit sizes and viewport margins belong to
      // the same zoom step. Do not lay out intermediate font sizes.
      const bool layoutEnabled = doc->isLayoutEnabled();
      doc->setLayoutEnabled(false);
      QTextCursor batch(doc);
      batch.beginEditBlock();
      doc->setDefaultFont(font);
      zoomSteps = steps;
      applyDocumentZoom(currentZoomFactor());
      page->updateScrollPastEnd();
      batch.endEditBlock();
      doc->setLayoutEnabled(layoutEnabled);
    }
    page->updateChineseIndents();
    page->reflowLayout();
    page->viewport()->update();
  }
  void applyDocumentZoom(double factor, QTextDocument *doc = nullptr) {
    if (!doc)
      doc = page->document();
    if (!doc)
      return;
    if (factor <= 0.01)
      factor = 1.0;
    doc->setProperty("guidanceZoomFactor", factor);
    const bool zoomed = qAbs(factor - 1.0) > 1e-6;
    QList<Markdown::FormatChange> changes;
    QList<QPair<int, QTextCharFormat>> blockFormats;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto cf = frag.charFormat();
        bool changed = false;
        if (cf.isImageFormat() && FormulaMeta::isFormula(cf)) {
          auto img = cf.toImageFormat();
          if (cf.boolProperty(FontMeta::AutoSize))
            FormulaMeta::setBaseFontSize(img, headingSize(b.blockFormat().headingLevel()), factor, true);
          else
            FormulaMeta::applyGeometry(img, factor);
          cf = img;
          changed = true;
        } else if (cf.isImageFormat()) {
          auto img = cf.toImageFormat();
          const bool hasZoomW = img.hasProperty(ZoomMeta::ImageWidth);
          const bool hasZoomH = img.hasProperty(ZoomMeta::ImageHeight);
          double baseW = hasZoomW ? img.property(ZoomMeta::ImageWidth).toDouble()
                                  : img.width();
          double baseH = hasZoomH ? img.property(ZoomMeta::ImageHeight).toDouble()
                                  : img.height();
          if (zoomed) {
            if (baseW > 0) {
              img.setProperty(ZoomMeta::ImageWidth, baseW);
              img.setWidth(baseW * factor);
              changed = true;
            }
            if (baseH > 0) {
              img.setProperty(ZoomMeta::ImageHeight, baseH);
              img.setHeight(baseH * factor);
              changed = true;
            }
          } else if (hasZoomW || hasZoomH) {
            if (hasZoomW && baseW > 0)
              img.setWidth(baseW);
            if (hasZoomH && baseH > 0)
              img.setHeight(baseH);
            img.clearProperty(ZoomMeta::ImageWidth);
            img.clearProperty(ZoomMeta::ImageHeight);
            changed = true;
          }
          if (changed)
            cf = img;
        }
        double basePoints = 0;
        if (cf.boolProperty(FontMeta::AutoSize) && !cf.isImageFormat() && !cf.boolProperty(MonoMeta::Cjk)) {
          const double points = headingSize(b.blockFormat().headingLevel()) * factor;
          ZoomMeta::setDisplayPointSize(cf, points, factor, true);
          changed = cf != frag.charFormat();
        } else if (cf.hasProperty(ZoomMeta::PointSize)) {
          basePoints = cf.property(ZoomMeta::PointSize).toDouble();
          if (zoomed) {
            cf.setFontPointSize(basePoints * factor);
            changed = true;
          } else {
            if (basePoints > 0)
              cf.setFontPointSize(basePoints);
            else
              cf.clearProperty(QTextFormat::FontPointSize);
            cf.clearProperty(ZoomMeta::PointSize);
            changed = true;
          }
        } else if (zoomed && cf.hasProperty(QTextFormat::FontPointSize) &&
                   cf.fontPointSize() > 0) {
          basePoints = cf.fontPointSize();
          cf.setProperty(ZoomMeta::PointSize, basePoints);
          cf.setFontPointSize(basePoints * factor);
          changed = true;
        }
        if (changed)
          changes.append({frag.position(), frag.position() + frag.length(), cf});
      }
    }
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      QTextCursor bc(doc);
      bc.setPosition(b.position());
      auto bcf = bc.blockCharFormat();
      bool changed = false;
      if (bcf.boolProperty(FontMeta::AutoSize)) {
        const double points = headingSize(b.blockFormat().headingLevel()) * factor;
        ZoomMeta::setDisplayPointSize(bcf, points, factor, true);
        changed = bcf != bc.blockCharFormat();
      } else if (bcf.hasProperty(ZoomMeta::PointSize)) {
        const double base = bcf.property(ZoomMeta::PointSize).toDouble();
        if (zoomed) {
          bcf.setFontPointSize(base * factor);
        } else {
          if (base > 0)
            bcf.setFontPointSize(base);
          else
            bcf.clearProperty(QTextFormat::FontPointSize);
          bcf.clearProperty(ZoomMeta::PointSize);
        }
        changed = true;
      } else if (zoomed && bcf.hasProperty(QTextFormat::FontPointSize) &&
                 bcf.fontPointSize() > 0) {
        const double base = bcf.fontPointSize();
        bcf.setProperty(ZoomMeta::PointSize, base);
        bcf.setFontPointSize(base * factor);
        changed = true;
      }
      if (changed)
        blockFormats.append({b.position(), bcf});
    }
    if (changes.isEmpty() && blockFormats.isEmpty())
      return;
    QScopedValueRollback<bool> guard(loading, true);
    QScopedValueRollback<bool> layout(page->history.automatic, true);
    Markdown::applyFormats(QTextCursor(doc), changes, blockFormats);
  }
  bool middleZoom(QWidget *view, QEvent *event) {
    const auto type = event->type();
    if (type == QEvent::MouseButtonPress || type == QEvent::MouseButtonDblClick) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      if (mouse->button() != Qt::MiddleButton)
        return false;
      middleZoomView = view;
      middleZoomY = mouse->globalPosition().y();
      beforeMiddleZoom = view->cursor();
      view->setCursor(Qt::SizeVerCursor);
      office->showLinkLocation({});
      return true;
    }
    const bool release = type == QEvent::MouseButtonRelease &&
                         static_cast<QMouseEvent *>(event)->button() == Qt::MiddleButton;
    if (middleZoomView != view)
      return release; // Never paste the X11 selection on a late release.
    if (type == QEvent::MouseMove) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      if (mouse->buttons().testFlag(Qt::MiddleButton)) {
        // Okular's continuous zoom uses screen coordinates so reflowing
        // the editor (especially the floating formula input) adds no motion.
        const qreal y = mouse->globalPosition().y();
        const qreal dy = std::exchange(middleZoomY, y) - y;
        if (dy != 0) {
          const double ratio = 1.0 + dy / 500.0;
          if (formulaPanel && view == formulaPanel->input->viewport())
            formulaPanel->zoomBy(ratio);
          else
            zoom((viewBaseSize() + viewSteps()) * ratio - viewBaseSize());
        }
        return true;
      }
    } else if (!release && type != QEvent::Hide && type != QEvent::UngrabMouse &&
               type != QEvent::WindowDeactivate) {
      return false;
    }
    middleZoomView.clear();
    view->setCursor(beforeMiddleZoom);
    return release;
  }
  void applyPinchDelta(qreal delta) {
    pinchAccumulator += delta;
    const qreal threshold = 0.08;
    const int steps = int(pinchAccumulator / threshold);
    if (steps != 0) {
      pinchAccumulator -= steps * threshold;
      zoom(viewSteps() + steps);
    }
  }
  void zoom(double steps) {
    const auto base = viewBaseSize();
    const double next = qBound(qMin(0.0, 6.0 - base), steps, base * (MaxZoomFactor - 1));
    const bool sourceActive = pages->currentWidget() == source;
    const auto revision = ++zoomRevision;
    const auto anchor = viewportStart();
    const auto original = sourceActive ? source->cursorRect(anchor) : page->cursorRect(anchor);
    const bool atTop = (sourceActive ? source->verticalScrollBar()
                                    : page->verticalScrollBar())->value() == 0;
    QScopedValueRollback<bool> guard(loading, true);
    if (sourceActive) {
      sourceZoom = (base + next) / base;
      applySourceZoom();
      preferences().setValue("sourceZoomFactor", sourceZoom);
    } else {
      applyBodyZoom(next);
      preferences().setValue("bodyZoomFactor", currentZoomFactor());
    }
    applyCursorOptions();
    updateZoomLabel();
    auto restoreZoomAnchor = [this, revision, anchor, original, sourceActive, atTop] {
      if (revision != zoomRevision || anchor.isNull() ||
          sourceActive != (pages->currentWidget() == source) ||
          anchor.document() != (sourceActive ? source->document() : page->document()))
        return;
      const auto rect = sourceActive ? source->cursorRect(anchor) : page->cursorRect(anchor);
      auto *vertical = sourceActive ? source->verticalScrollBar() : page->verticalScrollBar();
      auto *horizontal = sourceActive ? source->horizontalScrollBar() : page->horizontalScrollBar();
      // The first line can start below the viewport edge in a paragraph gap.
      const int y = qRound(double(original.top()) * rect.height() / qMax(1, original.height()));
      const int dy = rect.top() - y;
      const int steps = sourceActive ? qRound(double(dy) / qMax(1, rect.height())) : dy;
      vertical->setValue(atTop ? 0 : vertical->value() + steps);
      horizontal->setValue(horizontal->value() + rect.left() - original.left());
      if (editingFormula())
        formulaPanel->place();
    };
    restoreZoomAnchor();
    QTimer::singleShot(0, this, restoreZoomAnchor);
  }
  QPair<QStringList, QString> defaultScriptFonts() const {
    QStringList primary = preferences().value("fontQueue").toStringList();
    if (primary.isEmpty() && preferences().contains("font"))
      primary << preferences().value("font").toString();
    if (primary.isEmpty())
      primary = page->document()->defaultFont().families();
    const QString english =
        preferences().value("englishFontOverride").toString();
    if (qApp) {
      qApp->setProperty("guidanceFontQueue", primary);
      qApp->setProperty("guidanceEnglishFont", english);
    }
    return {primary, english};
  }
  void applyListMarkerFonts(const QTextBlock &onlyBlock = QTextBlock()) {
    auto *doc = page->document();
    if (!doc)
      return;
    const auto [primary, english] = defaultScriptFonts();
    if (primary.isEmpty() && english.isEmpty())
      return;
    struct Change {
      int position;
      QTextCharFormat format;
    };
    QList<Change> changes;
    for (auto b = onlyBlock.isValid() ? onlyBlock : doc->begin();
         b.isValid(); b = onlyBlock.isValid() ? QTextBlock() : b.next()) {
      if (Markdown::code(b) || !b.textList())
        continue;
      const bool asciiMarker = Formatting::listKind(b) == QTextListFormat::ListDecimal;
      QStringList wanted =
          asciiMarker && !english.isEmpty() ? QStringList{english} : primary;
      if (wanted.isEmpty())
        wanted = english.isEmpty() ? QStringList{} : QStringList{english};
      if (wanted.isEmpty())
        continue;
      QTextCursor bc(b);
      auto cf = bc.blockCharFormat();
      FontMeta::useFallbackIfMissing(cf);
      if (!b.begin().atEnd()) {
        const auto first = b.begin().fragment().charFormat();
        if (!first.isImageFormat())
          Markdown::listMarkerStyle(cf, first);
      }
      const auto families = cf.fontFamilies().toStringList();
      if (cf.boolProperty(FontMeta::AutoFamily) || families.isEmpty() || families == primary ||
          (!english.isEmpty() && families == QStringList{english})) {
        cf.setFontFamilies(wanted);
        cf.setProperty(FontMeta::AutoFamily, true);
      }
      if (cf != bc.blockCharFormat())
        changes.append({b.position(), cf});
    }
    if (changes.isEmpty())
      return;
    QScopedValueRollback<bool> layout(page->history.automatic, true);
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.position);
      edit.setBlockCharFormat(change.format);
    }
    edit.endEditBlock();
    page->viewport()->update();
  }
  void applyDefaultScriptFonts(bool clearUndo = true,
                               const QTextBlock &onlyBlock = QTextBlock()) {
    if (applyingScriptFonts)
      return;
    auto *doc = page->document();
    const auto fonts = defaultScriptFonts();
    const auto &primary = fonts.first;
    const auto &english = fonts.second;
    if (primary.isEmpty() && english.isEmpty())
      return;
    auto matchesAuto = [&](const QTextCharFormat &f) {
      if (!Markdown::supportsScriptFont(f))
        return false;
      if (f.hasProperty(FontMeta::Queue) || f.hasProperty(FontMeta::English))
        return true;
      if (!f.hasProperty(QTextFormat::FontFamilies) ||
          f.property(FontMeta::AutoFamily).toBool())
        return true;
      const QStringList families = f.fontFamilies().toStringList();
      if (!primary.isEmpty() && families == primary)
        return true;
      if (!english.isEmpty() && families == QStringList{english})
        return true;
      if (!appliedDefaultQueue.isEmpty() && families == appliedDefaultQueue)
        return true;
      if (!appliedEnglishOverride.isEmpty() &&
          families == QStringList{appliedEnglishOverride})
        return true;
      return false;
    };
    QList<Markdown::FormatChange> changes;
    for (auto b = onlyBlock.isValid() ? onlyBlock : doc->begin();
         b.isValid(); b = onlyBlock.isValid() ? QTextBlock() : b.next()) {
      if (Markdown::code(b))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto f = frag.charFormat();
        const bool recentLink = page->linkPage && !f.anchorHref().isEmpty();
        if (!recentLink && Markdown::supportsScriptFont(f))
          FontMeta::useFallbackIfMissing(f);
        if (!recentLink && !matchesAuto(f))
          continue;
        const bool explicitQueue =
            f.hasProperty(FontMeta::Queue) || f.hasProperty(FontMeta::English);
        QStringList effectivePrimary =
            explicitQueue ? f.property(FontMeta::Queue).toStringList()
                          : primary;
        if (effectivePrimary.isEmpty())
          effectivePrimary = primary;
        const QString effectiveEnglish =
            explicitQueue ? f.property(FontMeta::English).toString() : english;
        const QString text = frag.text();
        int i = 0;
        while (i < text.size()) {
          const bool western = Formatting::isWesternCharacter(text.at(i));
          int j = i + 1;
          while (j < text.size() &&
                 Formatting::isWesternCharacter(text.at(j)) == western)
            ++j;
          QTextCharFormat nf = f;
          if (recentLink && !f.anchorHref().startsWith("guidance:delete/") &&
              !f.anchorHref().startsWith("guidance:pin/"))
            nf.setForeground(Qt::black);
          if (western && !effectiveEnglish.isEmpty())
            nf.setFontFamilies({effectiveEnglish});
          else if (!effectivePrimary.isEmpty())
            nf.setFontFamilies(effectivePrimary);
          else
            nf.clearProperty(QTextFormat::FontFamilies);
          if (!explicitQueue) {
            nf.clearProperty(FontMeta::Queue);
            nf.clearProperty(FontMeta::English);
            nf.setProperty(FontMeta::AutoFamily, true);
          } else {
            nf.clearProperty(FontMeta::AutoFamily);
          }
          if (nf != frag.charFormat())
            changes.append({frag.position() + i, frag.position() + j, nf});
          i = j;
        }
      }
    }
    if (changes.isEmpty()) {
      appliedDefaultQueue = primary;
      appliedEnglishOverride = english;
      applyListMarkerFonts(onlyBlock);
      return;
    }
    applyingScriptFonts = true;
    QScopedValueRollback<bool> layout(page->history.automatic, true);
    Markdown::applyFormats(QTextCursor(doc), changes);
    if (clearUndo)
      doc->clearUndoRedoStacks();
    appliedDefaultQueue = primary;
    appliedEnglishOverride = english;
    applyingScriptFonts = false;
    applyListMarkerFonts(onlyBlock);
  }
  void applyCodeFont() {
    const QString family = codeFontFamily();
    if (qApp)
      qApp->setProperty("guidanceCodeFont", family);
    QFont mono = codeFont();
    const double sourceSize = source->font().pointSizeF() > 0
                                  ? source->font().pointSizeF()
                                  : source->document()->defaultFont().pointSizeF();
    if (sourceSize > 0)
      mono.setPointSizeF(sourceSize);
    if (source->font() != mono || source->document()->defaultFont() != mono) {
      source->setFont(mono);
      source->document()->setDefaultFont(mono);
      QMetaObject::invokeMethod(source, "updateLineNumberAreaWidth",
                                Qt::DirectConnection, Q_ARG(int, 0));
      refreshSourceHighlightFormats();
    }
    auto *doc = page->document();
    if (!doc)
      return;
    QList<Markdown::FormatChange> changes;
    QList<QPair<int, QTextCharFormat>> blockChanges;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      const bool blockCode = Markdown::code(b);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        const bool inlineCode = !blockCode && cf.fontFixedPitch() &&
                                !cf.isImageFormat() &&
                                !FormulaMeta::isFormula(cf);
        if (!blockCode && !inlineCode)
          continue;
        QTextCharFormat nf = cf;
        nf.setFontFamilies({MonoMeta::family(cf, family)});
        nf.setFontFixedPitch(true);
        if (nf != cf)
          changes.append({frag.position(), frag.position() + frag.length(), nf});
      }
      if (blockCode) {
        QTextCursor bc(b);
        auto bcf = bc.blockCharFormat();
        const auto chosen = MonoMeta::family(bcf, family);
        if (!bcf.fontFixedPitch() ||
            bcf.fontFamilies().toStringList() != QStringList{chosen}) {
          bcf.setFontFamilies({chosen});
          bcf.setFontFixedPitch(true);
          blockChanges.append({b.position(), bcf});
        }
      }
    }
    if (!changes.isEmpty() || !blockChanges.isEmpty()) {
      QScopedValueRollback<bool> layout(page->history.automatic, true);
      Markdown::applyFormats(QTextCursor(doc), changes, blockChanges);
    }
    page->viewport()->update();
  }
  void applyGlobal() {
    QScopedValueRollback<bool> guard(loading, true);
    QFont font = QApplication::font();
    QStringList queue = preferences().value("fontQueue").toStringList();
    if (queue.isEmpty() && preferences().contains("font"))
      queue << preferences().value("font").toString();
    if (!queue.isEmpty())
      font.setFamilies(queue);
    baseSize = preferences().value("fontSize", QFontInfo(font).pointSizeF()).toDouble();
    if (baseSize <= 0 || !std::isfinite(baseSize))
      baseSize = 11;
    page->document()->setDefaultFont(font);
    const auto legacy = preferences().value("zoom", 0).toDouble();
    const auto steps = preferences().contains("bodyZoomFactor")
        ? (preferences().value("bodyZoomFactor").toDouble() - 1) * baseSize : legacy;
    applyBodyZoom(qBound(qMin(0.0, 6.0 - baseSize), steps, baseSize * (MaxZoomFactor - 1)));
    if (!preferences().contains("bodyZoomFactor"))
      preferences().setValue("bodyZoomFactor", currentZoomFactor());
    sourceZoom = qBound(qMin(1.0, 6.0 / sourceBaseSize),
                        preferences().value("sourceZoomFactor", currentZoomFactor()).toDouble(),
                        double(MaxZoomFactor));
    if (!preferences().contains("sourceZoomFactor"))
      preferences().setValue("sourceZoomFactor", sourceZoom);
    applySourceZoom();
    applyCursorOptions();
    updateZoomLabel();
    applyDefaultScriptFonts();
  }

public:
  QIcon icon(const QString &path) const {
    QString svg =
        R"(<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24"><path fill="none" stroke="%1" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" d="%2"/></svg>)";
    return InterfaceIcon::svg(svg.arg("currentColor", path).toUtf8(), 24);
  }

  static QIcon tableIcon(int operation) {
    return InterfaceIcon::pair(tableIcon(operation, false), tableIcon(operation, true));
  }
  static QIcon tableIcon(int operation, bool dark) {
    QPixmap pixmap(48, 48);
    pixmap.fill(Qt::transparent);
    QPainter p(&pixmap);
    p.scale(2, 2);
    p.setRenderHint(QPainter::Antialiasing);
    const QColor fill(dark ? "#232629" : "#ffffff");
    const QColor blue(dark ? "#84caff" : "#2366af");
    const QColor red(dark ? "#ff9999" : "#c53131");
    p.setPen(QPen(QColor(dark ? "#fcfcfc" : "#455568"), 1.6));
    p.setBrush(fill);
    if (operation >= 8) {
      const int x = operation >= 10 ? 2 + (operation - 10) * 4 : operation == 8 ? 2 : 5;
      const int w = operation >= 10 ? 12 : 24 - 2 * x;
      p.drawRect(QRect(x, 6, w, 12));
      p.drawLine(x + w / 2, 6, x + w / 2, 18);
      p.drawLine(x, 12, x + w, 12);
      p.setPen(QPen(blue, 1.7));
      if (operation >= 10) {
        p.drawLine(2, 2, 22, 2);
        p.drawLine(2, 22, 22, 22);
      } else {
        for (int dir : {-1, 1}) {
          const int tip = 12 + dir * (operation == 8 ? 10 : 4);
          const int tail = 12 + dir * (operation == 8 ? 6 : 8);
          p.drawPolyline(QPolygon{{tail, 5}, {tip, 2}, {tail, 0}});
        }
      }
      p.end();
      pixmap.setDevicePixelRatio(2);
      return QIcon(pixmap);
    }
    if (operation == 2 || operation == 3 || operation == 5)
      p.setTransform(QTransform(0, 1, 1, 0, 0, 0), true);
    const bool insert = operation < 4;
    const int top = insert ? (operation % 2 ? 2 : 9) : 3;
    const int bottom = insert ? top + 13 : 21;
    p.drawRect(QRectF(2, top, 20, bottom - top));
    p.drawLine(12, top, 12, bottom);
    p.drawLine(2, 12 + (insert ? (operation % 2 ? -3 : 3) : 0),
               22, 12 + (insert ? (operation % 2 ? -3 : 3) : 0));
    if (operation < 6) {
      const int y = insert ? (operation % 2 ? 20 : 4) : 12;
      p.setPen(QPen(insert ? QColor(dark ? "#83edb1" : "#16854c") : red, 2.4, Qt::SolidLine, Qt::RoundCap));
      p.drawLine(4, y, 20, y);
      if (insert)
        p.drawLine(12, y - 3, 12, y + 3);
    } else {
      p.fillRect(9, 9, 15, 15, fill);
      p.setPen(QPen(operation == 6 ? red : blue, 2.3,
                    Qt::SolidLine, Qt::RoundCap, Qt::RoundJoin));
      p.drawLine(11, 22, 22, 11);
      if (operation == 6)
        p.drawLine(11, 11, 22, 22);
      else {
        p.drawPolyline(QPolygon{{11, 16}, {11, 22}, {17, 22}});
        p.drawPolyline(QPolygon{{16, 11}, {22, 11}, {22, 17}});
      }
    }
    p.end();
    pixmap.setDevicePixelRatio(2);
    return QIcon(pixmap);
  }

private:
  static bool hasBlockImage(const QTextBlock &b) {
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto cf = it.fragment().charFormat();
      if (cf.isImageFormat() && (!FormulaMeta::isFormula(cf) || cf.property(FormulaMeta::Display).toBool()))
        return true;
    }
    return false;
  }
  void spaceParagraphs(QTextDocument *doc) {
    QTextCursor edit(doc);
    edit.beginEditBlock();
    const int paragraphGap = Markdown::paragraphGap(doc);
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      QTextCursor cursor(b);
      auto format = b.blockFormat();
      const QTextBlock nextBlock = b.next();
      const bool sameList =
          b.textList() && nextBlock.isValid() &&
          nextBlock.textList() == b.textList();
      const int headingLevel = format.headingLevel();
      format.setTopMargin(0);
      const int height = headingLevel || Markdown::bodyLine(b) ? Markdown::DefaultLineHeight : 100;
      format.setLineHeight(height != 100 && hasBlockImage(b) ? 100 : height,
                           QTextBlockFormat::ProportionalHeight);
      format.setBottomMargin(sameList ? 2 : (headingLevel ? paragraphGap + 2 : paragraphGap));
      if (headingLevel > 0)
        guidanceApplyHeadingSpacing(format, headingLevel, doc);
      if (Markdown::standaloneFormula(b)) {
        const int gap = guidanceBlockSpacingGap(doc);
        format.setTopMargin(gap);
        format.setBottomMargin(gap);
      }
      if (Markdown::code(b))
        codeAppearance(format);
      cursor.setBlockFormat(format);
    }
    edit.endEditBlock();
    doc->clearUndoRedoStacks();
  }
  double headingSize(int level) const {
    double body = baseSize;
    if (body <= 0)
      body = page->document()->defaultFont().pointSizeF();
    if (body <= 0)
      body = QFontInfo(page->font()).pointSizeF();
    return body * guidanceHeadingScale(level);
  }
  static QString headingTitle(const QTextBlock &block) {
    QString title;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      const auto format = fragment.charFormat();
      if (FormulaMeta::isFormula(format))
        title += format.stringProperty(FormulaMeta::Source);
      else if (format.isImageFormat())
        title += format.stringProperty(QTextFormat::ImageAltText);
      else
        title += fragment.text();
    }
    return title;
  }
  struct Heading { QTextBlock block; int level; QString title; };
  QHash<QString, QString> sourceTitles;
  QString sourceReferences;
  QString sourceHeadingTitle(const QString &line) const {
    // Parse only the heading. Mask math before Markdown sees its underscores,
    // stars and backslashes; the outline needs the TeX, not a rendered image.
    QList<Formula::MarkdownSource> formulas;
    QString masked, prefix;
    Formula::maskMarkdown(line, formulas, masked, &prefix);
    QTextDocument parsed;
    parsed.setUndoRedoEnabled(false);
    parsed.setLayoutEnabled(false);
    parsed.setBaseUrl(page->document()->baseUrl());
    Markdown::read(&parsed, masked + (line.contains('[') ? sourceReferences : QString()));
    if (line.contains("!["))
      splitHeadingImages(&parsed);
    auto title = headingTitle(parsed.begin());
    for (int i = 0; i < formulas.size(); ++i)
      title.replace(Formula::formulaPlaceholder(i, prefix), formulas[i].source);
    return title;
  }
  static bool fencedLine(QStringView line, QString &fence) {
    if (!fence.isEmpty()) {
      if (line.startsWith(fence) && line.count(fence.front()) == line.size())
        fence.clear();
      return true;
    }
    if (!line.startsWith(u"```") && !line.startsWith(u"~~~"))
      return false;
    int count = 3;
    while (count < line.size() && line[count] == line.front())
      ++count;
    fence = line.left(count).toString();
    return true;
  }
  QList<Heading> sourceHeadings(QTextDocument *doc) {
    // Highlighting can still be pending thousands of lines before a heading.
    // Read structural markers separately so the outline is ready on opening.
    QList<Heading> result;
    QString fence, references;
    static const QRegularExpression atx(R"(^(?:>\s*)*(#{1,6})(?:[ \t]|$))");
    static const QRegularExpression underline(R"(^(=+|-+)$)");
    static const QRegularExpression definition(R"(^\[[^\]]+\]:\s*\S)");
    QTextBlock previous;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      const auto text = b.text();
      const auto line = QStringView(text).trimmed();
      const auto prior = std::exchange(previous, QTextBlock());
      if ((fence.isEmpty() && (text.startsWith("    ") ||
                               (text.startsWith('\t') && !atx.matchView(line).hasMatch()))) ||
          fencedLine(line, fence) || line.isEmpty())
        continue;
      if (line.startsWith('#') || line.startsWith('>')) {
        const auto match = atx.matchView(line);
        if (match.hasMatch())
          result.append({b, int(match.capturedLength(1)), text});
      } else if (prior.isValid() && (line.startsWith('=') || line.startsWith('-')) &&
                 underline.matchView(line).hasMatch()) {
        result.append({prior, line.front() == '=' ? 1 : 2, prior.text() + '\n' + text});
      } else if (line.startsWith('[') && definition.matchView(line).hasMatch()) {
        references += "\n\n" + text;
      } else {
        previous = b;
      }
    }
    if (references != sourceReferences) {
      sourceReferences = references;
      sourceTitles.clear();
    }
    QHash<QString, QString> titles;
    for (auto &h : result) {
      const QString line = h.title;
      const auto cached = sourceTitles.constFind(line);
      h.title = cached == sourceTitles.cend() ? sourceHeadingTitle(line) : cached.value();
      titles.insert(line, h.title);
    }
    sourceTitles = std::move(titles);
    return result;
  }
  QTextCursor viewportStart() const {
    return inSource() ? source->cursorForPosition({qRound(source->document()->documentMargin()), 0})
                      : page->cursorForPosition(page->contentOrigin());
  }
  void syncOutlineSelection() {
    if (!outline->isVisible() || !outline->topLevelItemCount())
      return;
    const auto top = viewportStart();
    const int block = top.blockNumber();
    auto *root = outline->invisibleRootItem();
    auto *item = root;
    // Siblings are in document order. Stop at a folded parent so following
    // the viewport never opens a branch the reader deliberately closed.
    while (item == root || item->isExpanded()) {
      int lo = 0, hi = item->childCount();
      while (lo < hi) {
        const int mid = (lo + hi) / 2;
        const auto heading = item->child(mid)->data(0, Qt::UserRole).value<QTextCursor>();
        if (heading.isNull() || heading.document() != top.document())
          return;
        if (heading.blockNumber() <= block)
          lo = mid + 1;
        else
          hi = mid;
      }
      if (!lo)
        break;
      item = item->child(lo - 1);
    }
    if (item == root)
      item = nullptr;
    if (item == outline->currentItem() && (!item || item->isSelected()))
      return;
    outline->setCurrentItem(item, 0, QItemSelectionModel::ClearAndSelect);
    if (item)
      outline->scrollToItem(item, QAbstractItemView::EnsureVisible);
  }
  void updateOutline() {
    outlineTimer.stop();
    const bool raw = inSource();
    auto *doc = raw ? source->document() : page->document();
    QList<Heading> headings;
    if (raw) {
      headings = sourceHeadings(doc);
    } else {
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        const int level = b.blockFormat().headingLevel();
        if (level > 0)
          headings.append({b, level, headingTitle(b)});
      }
    }
    for (auto &h : headings) {
      h.title = h.title.replace(QChar::LineSeparator, ' ').replace('\n', ' ').trimmed();
      if (h.title.isEmpty())
        h.title = QStringLiteral("（空标题）");
    }

    // Cursors follow their headings when text is inserted before them.
    // Preserve each branch independently, including duplicate titles.
    QHash<int, bool> expanded;
    QList<bool> previous;
    bool same = true;
    int current = -1;
    for (QTreeWidgetItemIterator it(outline); *it; ++it) {
      const auto *item = *it;
      const auto cursor = item->data(0, Qt::UserRole).value<QTextCursor>();
      // The disabled placeholder has no cursor. Qt 6.8 cannot call
      // QTextCursor::document() on a null cursor.
      if (cursor.isNull()) {
        same = false;
        continue;
      }
      const auto index = previous.size();
      previous.append(item->isExpanded());
      if (cursor.document() == doc) {
        expanded.insert(cursor.blockNumber(), item->isExpanded());
        if (item == outline->currentItem())
          current = cursor.blockNumber();
      } else if (item == outline->currentItem() && index < headings.size()) {
        current = headings[index].block.blockNumber();
      }
      same = same && index < headings.size() && cursor.document() == doc &&
             cursor.block() == headings[index].block && item->text(0) == headings[index].title &&
             item->data(0, Qt::UserRole + 1).toInt() == headings[index].level;
    }
    if (same && !headings.isEmpty() && previous.size() == headings.size())
      return;
    const int scroll = outline->verticalScrollBar()->value();
    const bool defaultOpen = preferences().value("outlineExpanded", true).toBool();
    QSignalBlocker guard(outline);
    outline->clear();
    if (headings.isEmpty()) {
      auto *empty = new QTreeWidgetItem(outline, {"无标题书签"});
      empty->setFlags(Qt::NoItemFlags);
      return;
    }
    QList<QTreeWidgetItem *> parents;
    int index = 0;
    for (const auto &h : headings) {
      while (!parents.isEmpty() && parents.last()->data(0, Qt::UserRole + 1).toInt() >= h.level)
        parents.removeLast();
      auto *parent = parents.isEmpty() ? outline->invisibleRootItem() : parents.last();
      auto *item = new QTreeWidgetItem(parent, {h.title});
      item->setData(0, Qt::UserRole, QVariant::fromValue(QTextCursor(h.block)));
      item->setData(0, Qt::UserRole + 1, h.level);
      item->setToolTip(0, h.title);
      const int number = h.block.blockNumber();
      item->setExpanded(expanded.isEmpty() ? previous.value(index, defaultOpen)
                                           : expanded.value(number, defaultOpen));
      if (number == current)
        outline->setCurrentItem(item);
      parents.append(item);
      ++index;
    }
    outline->verticalScrollBar()->setValue(scroll);
    outlineSelectionTimer.start();
  }
  void alignToViewportTop(const QTextCursor &cursor, int y = 0) {
    if (inSource()) {
      // QPlainTextEdit scrolls by visual lines, not pixels.
      const auto block = cursor.block();
      source->document()->documentLayout()->blockBoundingRect(block);
      const auto line = block.layout()->lineForTextPosition(cursor.positionInBlock());
      source->verticalScrollBar()->setValue(block.firstLineNumber() + (line.isValid() ? line.lineNumber() : 0));
    } else {
      auto *bar = page->verticalScrollBar();
      bar->setValue(bar->value() + page->cursorRect(cursor).top() - y);
    }
  }
  void goToHeading(QTreeWidgetItem *item) {
    if (!item || !(item->flags() & Qt::ItemIsEnabled))
      return;
    auto cursor = item->data(0, Qt::UserRole).value<QTextCursor>();
    if (cursor.isNull() || cursor.document() != (inSource() ? source->document() : page->document()))
      return;
    goToBlock(cursor.block());
  }
  void goToBlock(const QTextBlock &block) {
    QTextCursor cursor(block);
    cursor.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
    auto jump = [&](auto *view) {
      view->setTextCursor(cursor);
      view->setFocus();
      alignToViewportTop(QTextCursor(cursor.block()));
    };
    if (inSource())
      jump(source);
    else
      jump(page);
  }
  struct MarkdownCursorMap {
    QString plain;
    QVector<int> sourceStart;
  };
  MarkdownCursorMap buildMarkdownCursorMap(const QString &md, bool forStyles = false) const {
    MarkdownCursorMap out;
    auto add = [&](QChar ch, int start) {
      out.plain.append(ch);
      out.sourceStart.append(start);
    };
    const int n = md.size();
    int i = 0;
    bool lineStart = true;
    bool inFence = false;
    QChar fenceChar;
    int fenceLen = 0;
    auto linkEnd = [&](int close) {
      if (close < 0 || close + 1 >= n || md[close + 1] != '(')
        return -1;
      int k = close + 2, depth = 1;
      while (k < n && depth > 0) {
        if (md[k] == '(')
          ++depth;
        else if (md[k] == ')')
          --depth;
        ++k;
      }
      return depth == 0 ? k : -1;
    };
    auto skipTask = [&](int &pos, int lineEnd) {
      if (pos + 2 < lineEnd && md[pos] == '[' &&
          (md[pos + 1] == ' ' || md[pos + 1] == 'x' || md[pos + 1] == 'X') &&
          md[pos + 2] == ']') {
        pos += 3;
        if (pos < lineEnd && (md[pos] == ' ' || md[pos] == '\t'))
          ++pos;
      }
    };
    while (i < n) {
      if (lineStart) {
        int lineEnd = md.indexOf('\n', i);
        if (lineEnd < 0)
          lineEnd = n;
        int p = i;
        int spaces = 0;
        while (p < lineEnd && md[p] == ' ' && spaces < 3) {
          ++p;
          ++spaces;
        }
        if (inFence) {
          if (p < lineEnd && md[p] == fenceChar) {
            int cnt = 0, q = p;
            while (q < lineEnd && md[q] == fenceChar) {
              ++cnt;
              ++q;
            }
            bool onlySpace = true;
            for (int k = q; k < lineEnd; ++k)
              if (md[k] != ' ' && md[k] != '\t' && md[k] != '\r') {
                onlySpace = false;
                break;
              }
            if (cnt >= fenceLen && onlySpace) {
              i = lineEnd < n ? lineEnd + 1 : lineEnd;
              inFence = false;
              lineStart = true;
              continue;
            }
          }
          for (int k = i; k < lineEnd; ++k)
            add(md[k], k);
          if (lineEnd < n) {
            add('\n', lineEnd);
            i = lineEnd + 1;
          } else {
            i = lineEnd;
          }
          lineStart = true;
          continue;
        }
        if (p + 2 < lineEnd &&
            ((md[p] == '`' && md[p + 1] == '`' && md[p + 2] == '`') ||
             (md[p] == '~' && md[p + 1] == '~' && md[p + 2] == '~'))) {
          fenceChar = md[p];
          fenceLen = 0;
          int q = p;
          while (q < lineEnd && md[q] == fenceChar) {
            ++fenceLen;
            ++q;
          }
          inFence = true;
          i = lineEnd < n ? lineEnd + 1 : lineEnd;
          lineStart = true;
          continue;
        }
        int q = p;
        while (q < lineEnd && md[q] == '>') {
          ++q;
          if (q < lineEnd && md[q] == ' ')
            ++q;
        }
        if (q < lineEnd && md[q] == '#') {
          int h = 0, r = q;
          while (r < lineEnd && md[r] == '#' && h < 7) {
            ++h;
            ++r;
          }
          if (h >= 1 && h <= 6 &&
              (r >= lineEnd || md[r] == ' ' || md[r] == '\t')) {
            while (r < lineEnd && (md[r] == ' ' || md[r] == '\t'))
              ++r;
            i = r;
            lineStart = false;
            continue;
          }
        }
        if (q + 1 < lineEnd &&
            (md[q] == '-' || md[q] == '*' || md[q] == '+') &&
            (md[q + 1] == ' ' || md[q + 1] == '\t')) {
          q += 2;
          skipTask(q, lineEnd);
          i = q;
          lineStart = false;
          continue;
        }
        int d = q;
        while (d < lineEnd && md[d].isDigit())
          ++d;
        if (d > q && d + 1 < lineEnd &&
            (md[d] == '.' || md[d] == ')') &&
            (md[d + 1] == ' ' || md[d + 1] == '\t')) {
          q = d + 2;
          skipTask(q, lineEnd);
          i = q;
          lineStart = false;
          continue;
        }
        if (q > p) {
          i = q;
          lineStart = false;
          continue;
        }
        lineStart = false;
      }
      const QChar ch = md[i];
      if (ch == '\n') {
        if (forStyles) {
          add(ch, i++);
          lineStart = true;
          continue;
        }
        int j = i + 1;
        while (j < n && (md[j] == '\r' || md[j] == ' ' || md[j] == '\t'))
          ++j;
        const bool nextIsNewline = j < n && md[j] == '\n';
        if (!out.plain.isEmpty() && out.plain.back() != '\n')
          add('\n', i);
        if (nextIsNewline) {
          while (j < n &&
                 (md[j] == '\n' || md[j] == '\r' || md[j] == ' ' ||
                  md[j] == '\t'))
            ++j;
          i = j;
        } else {
          i = j;
        }
        lineStart = true;
        continue;
      }
      if (ch == '<') {
        int j = i + 1;
        if (j < n && (md[j].isLetter() || md[j] == '/' || md[j] == '!' ||
                      md[j] == '?')) {
          bool quoted = false;
          QChar quote;
          while (j < n && md[j] != '\n') {
            const QChar c = md[j];
            if (quoted) {
              if (c == quote)
                quoted = false;
            } else if (c == '"' || c == '\'') {
              quoted = true;
              quote = c;
            } else if (c == '>') {
              ++j;
              break;
            }
            ++j;
          }
          if (j > i + 1 && md[j - 1] == '>') {
            i = j;
            continue;
          }
        }
      }
      if (ch == '&') {
        const int semi = md.indexOf(';', i + 1);
        if (semi > i + 1 && semi - i <= 12) {
          const QString ent = md.mid(i + 1, semi - i - 1);
          QChar decoded;
          if (ent == "amp")
            decoded = '&';
          else if (ent == "lt")
            decoded = '<';
          else if (ent == "gt")
            decoded = '>';
          else if (ent == "quot")
            decoded = '"';
          else if (ent == "apos")
            decoded = '\'';
          else if (ent == "nbsp")
            decoded = ' ';
          else if (ent.startsWith("#x", Qt::CaseInsensitive)) {
            bool ok = false;
            const uint v = ent.mid(2).toUInt(&ok, 16);
            if (ok && v > 0)
              decoded = QChar(v);
          } else if (ent.startsWith('#')) {
            bool ok = false;
            const uint v = ent.mid(1).toUInt(&ok, 10);
            if (ok && v > 0)
              decoded = QChar(v);
          }
          if (!decoded.isNull()) {
            add(decoded, i);
            i = semi + 1;
            continue;
          }
        }
      }
      if (ch == '\\' && i + 1 < n && md[i + 1].isPunct()) {
        add(md[i + 1], i + 1);
        i += 2;
        continue;
      }
      if (ch == '`') {
        int len = 0;
        while (i + len < n && md[i + len] == '`')
          ++len;
        i += len;
        if (forStyles) {
          const int end = md.indexOf(QString(len, '`'), i);
          if (end >= i) {
            for (; i < end; ++i)
              add(md[i], i);
            i += len;
          }
        }
        continue;
      }
      if (!forStyles && (ch == '*' || ch == '_')) {
        ++i;
        continue;
      }
      const bool image = ch == '!' && i + 1 < n && md[i + 1] == '[';
      if (image || ch == '[') {
        const int end = linkEnd(md.indexOf(']', i + (image ? 2 : 1)));
        if (end >= 0) {
          if (image)
            add(QChar::ObjectReplacementCharacter, i);
          i = image ? end : i + 1;
          continue;
        }
      }
      if (ch == ']') {
        const int end = linkEnd(i);
        if (end >= 0) {
          i = end;
          continue;
        }
      }
      if (ch == '$') {
        if (i + 1 < n && md[i + 1] == '$') {
          const int end = md.indexOf("$$", i + 2);
          if (end > 0) {
            add(QChar::ObjectReplacementCharacter, i);
            i = end + 2;
            continue;
          }
        } else {
          const int end = md.indexOf('$', i + 1);
          const int newline = md.indexOf('\n', i);
          if (end > i + 1 && (newline < 0 || newline > end)) {
            add(QChar::ObjectReplacementCharacter, i);
            i = end + 1;
            continue;
          }
        }
      }
      add(ch, i);
      ++i;
      lineStart = false;
    }
    return out;
  }
  static int mapPlainOffsetBetween(const QString &fromPlain, int fromOffset,
                                   const QString &toPlain) {
    fromOffset = qBound(0, fromOffset, int(fromPlain.size()));
    if (fromPlain == toPlain)
      return qBound(0, fromOffset, int(toPlain.size()));
    if (fromPlain.isEmpty() || toPlain.isEmpty())
      return 0;
    const int contextStart = qMax(0, fromOffset - 18);
    const int contextEnd = qMin(int(fromPlain.size()), fromOffset + 18);
    const QString context = fromPlain.mid(contextStart, contextEnd - contextStart);
    const int targetGuess =
        fromPlain.isEmpty()
            ? 0
            : qRound(double(fromOffset) * toPlain.size() / fromPlain.size());
    int best = -1;
    double bestScore = 1e18;
    if (!context.isEmpty()) {
      int search = 0;
      while (search <= toPlain.size()) {
        const int found = toPlain.indexOf(context, search);
        if (found < 0)
          break;
        const int mapped = found + (fromOffset - contextStart);
        const double score = qAbs(double(mapped - targetGuess));
        if (score < bestScore) {
          bestScore = score;
          best = mapped;
        }
        search = found + 1;
      }
    }
    if (best >= 0)
      return qBound(0, best, int(toPlain.size()));
    int lineCount = 0;
    for (int i = 0; i < fromOffset; ++i)
      if (fromPlain[i] == '\n')
        ++lineCount;
    const int lastNewline = fromPlain.lastIndexOf('\n', qMax(0, fromOffset - 1));
    const int column = fromOffset - (lastNewline + 1);
    int toLineStart = 0;
    if (lineCount > 0) {
      int seen = 0, idx = -1;
      while (seen < lineCount) {
        idx = toPlain.indexOf('\n', idx + 1);
        if (idx < 0)
          break;
        ++seen;
      }
      if (seen == lineCount)
        toLineStart = idx + 1;
      else
        toLineStart = toPlain.size();
    }
    int toLineEnd = toPlain.indexOf('\n', toLineStart);
    if (toLineEnd < 0)
      toLineEnd = toPlain.size();
    return qBound(0, toLineStart + qMin(column, toLineEnd - toLineStart),
                  int(toPlain.size()));
  }
  static int plainOffsetForSource(const MarkdownCursorMap &map, int sourcePos) {
    if (map.sourceStart.isEmpty())
      return 0;
    auto it = std::lower_bound(map.sourceStart.cbegin(),
                               map.sourceStart.cend(), sourcePos);
    return int(it - map.sourceStart.cbegin());
  }
  int sourcePositionForPlain(const MarkdownCursorMap &map, int plainOffset,
                             int mdSize) const {
    plainOffset = qBound(0, plainOffset, int(map.plain.size()));
    if (plainOffset >= map.plain.size())
      return mdSize;
    return map.sourceStart.at(plainOffset);
  }

  void clearGrammarSelections() {
    grammarTimer.stop();
    office->showGrammarCount(-1);
    grammarIssues.clear();
    page->setExtraSelections({});
  }
  void runGrammarCheck() {
    if (!grammarCheck || pages->currentWidget() != page) {
      clearGrammarSelections();
      return;
    }
    QTextDocument *doc = page->document();
    const QString text = doc->toPlainText();
    QVector<bool> skip(text.size(), false);
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      const bool code = Markdown::code(b);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        if (!code && !frag.charFormat().fontFixedPitch())
          continue;
        const auto end = qMin(int(text.size()), frag.position() + frag.length());
        for (int i = frag.position(); i < end; ++i)
          skip[i] = true;
      }
    }
    QString prose = text;
    for (int i = 0; i < skip.size(); ++i)
      if (skip[i] && text[i] != '\n')
        prose[i] = QChar::ObjectReplacementCharacter;
    const auto found = GrammarCheck::check(
        prose, preferences().value("grammarLanguage", "auto").toString());
    QList<GrammarCheck::Issue> filtered;
    for (const auto &issue : found) {
      int s = qBound(0, issue.start, int(text.size()));
      int e = qBound(s, issue.end, int(text.size()));
      if (s >= e)
        continue;
      bool inSkipped = false;
      for (int i = s; i < e && i < skip.size(); ++i)
        if (skip.at(i)) {
          inSkipped = true;
          break;
        }
      if (!inSkipped)
        filtered.append({s, e, issue.message});
    }
    QList<QTextEdit::ExtraSelection> selections;
    for (const auto &issue : filtered) {
      QTextEdit::ExtraSelection sel;
      sel.cursor = QTextCursor(doc);
      sel.cursor.setPosition(issue.start);
      sel.cursor.setPosition(issue.end, QTextCursor::KeepAnchor);
      sel.format.setUnderlineStyle(QTextCharFormat::WaveUnderline);
      sel.format.setUnderlineColor(QColor("#e53935"));
      selections.append(sel);
    }
    page->setExtraSelections(selections);
    grammarIssues = filtered;
    office->showGrammarCount(filtered.size());
  }

  void wirePageDocument() {
    connect(page->document(), &QTextDocument::contentsChange, this, [this](int pos, int, int added) {
      if (loading || page->history.automatic)
        return;
      localCodeEdit = longFences.changed(page->document(), pos, added);
      if (!localCodeEdit)
        longFences.reset();
    });
    connect(page->document(), &QTextDocument::contentsChanged, this, [this] {
      if (!loading && !localCodeEdit)
        outlineTimer.start(120);
    });
    page->history.bind(page->document());
  }
  void installFormulaPlaceholders(QTextDocument *document) {
    for (auto b = document->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto format = it.fragment().charFormat();
        if (!FormulaMeta::isFormula(format))
          continue;
        const QString name = format.toImageFormat().name();
        if (name.isEmpty())
          continue;
        QImage placeholder(1, 1, QImage::Format_ARGB32_Premultiplied);
        placeholder.fill(Qt::transparent);
        const QUrl nameUrl(name);
        document->addResource(QTextDocument::ImageResource, nameUrl,
                              placeholder);
        const QUrl resolved = document->baseUrl().resolved(nameUrl);
        if (resolved != nameUrl)
          document->addResource(QTextDocument::ImageResource, resolved,
                                placeholder);
      }
    }
  }
  bool importBody(QTextDocument *fresh, const QString &markdown, const QString &html, bool preview = false) {
    const auto inheritedFont = page->document()->defaultFont();
    fresh->setUndoRedoEnabled(false);
    fresh->setBaseUrl(page->document()->baseUrl());
    fresh->setDocumentMargin(0);
    fresh->setDefaultFont(inheritedFont);
    fresh->setDefaultTextOption(page->document()->defaultTextOption());
    const bool rich = RichDocument::read(fresh, html);
    const bool hasFormulas = !rich && Formula::containsFormula(markdown);
    if (!rich && (html.isEmpty() || hasFormulas || markdown.contains("```") ||
        markdown.contains('`') ||
        markdown.contains("<!--guidance-tables:") ||
        markdown.contains("<span ") || markdown.contains("![") ||
        markdown.contains("- [") || markdown.contains("> "))) {
      // Qt's Markdown importer copies the document size into inline and
      // fenced code. Import at logical size; applyDocumentZoom scales it once.
      QFont importFont = inheritedFont;
      importFont.setPointSizeF(headingSize(0));
      fresh->setDefaultFont(importFont);
      if (hasFormulas && preview) {
        Formula::readMarkdown(fresh, markdown, {});
      } else if (hasFormulas) {
        const double zoom = currentZoomFactor();
        const double baseFont = baseSize > 0.1 ? baseSize : 11.0;
        Formula::readMarkdown(
            fresh, markdown,
            [baseFont, zoom, base = fresh->baseUrl()](const QString &source, bool display,
                                                       double storedFont) {
              const double font =
                  storedFont > 0.1 ? storedFont : baseFont;
              return Formula::makeFormat(source, display, font, zoom, base);
            });
      } else {
        Markdown::read(fresh, markdown);
      }
      fresh->setDefaultFont(inheritedFont);
    } else if (!rich) {
      static const QRegularExpression bodySize("<body\\b[^>]*>");
      QString content = html;
      fresh->setHtml(content.replace(bodySize, "<body>"));
      for (auto *table : Markdown::tables(fresh))
        Markdown::normalizeTable(table);
    }
    splitHeadingImages(fresh);
    return rich;
  }
  void render() {
    // QTextEdit keeps extra selections across setDocument(). Release their
    // cursors while the old document is still alive, before deleteLater().
    clearGrammarSelections();
    codeHighlightTimer.stop();
    longFences.reset();
    localCodeEdit = false;
    ++highlightGeneration;
    syntaxBuffer.reset();
    bodyLoaded = true;
    page->noteDocumentReloaded();
    page->clearImageSelection();
    auto fresh = std::make_unique<QTextDocument>();
    const bool rich = importBody(fresh.get(), markdown, html);
    installFormulaPlaceholders(fresh.get());
    {
      // setDocument may synchronously resize the viewport (scrollbars).
      // Never derive CJK metrics until the inherited zoom is installed.
      auto defer = page->deferReflow();
      fresh->setLayoutEnabled(false);
      page->adoptDocument(fresh.release());
      if (!rich)
        spaceParagraphs(page->document());
      normalizeHeadings(page->document(), headingSize(0), 1.0, page->pureMarkdown);
      applyDefaultScriptFonts();
      applyCodeFont();
      splitMixedImageBlocks();
      normalizeBlockBackgrounds();
      applyDocumentZoom(currentZoomFactor());
      page->updateChineseIndents();
      applyCodeHighlighting(true);
      page->updateScrollPastEnd();
      auto *doc = page->document();
      // Only content-sized tables and overflow code need pre-layout metrics.
      const auto tables = Markdown::tables(doc);
      if (codeWrapMode() == CodeWrap::Overflow ||
          std::any_of(tables.cbegin(), tables.cend(), [](QTextTable *t) {
            return t->format().boolProperty(TableMeta::ContentFit);
          }))
        doc->setLayoutEnabled(true);
    }
    page->reflowLayout();
    page->document()->setUndoRedoEnabled(true);
    if (rich && (markdown.isEmpty() || (page->pureMarkdown && !sourceChanged)))
      markdown = Markdown::write(page->document(), page->pureMarkdown);
    wirePageDocument();
    updateContext();
    if (!inSource())
      updateOutline();
  }
  void splitMixedImageBlocks() {
    auto *doc = page->document();
    if (!doc)
      return;
    QList<int> positions;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      if (Markdown::code(b) || QTextCursor(b).currentTable())
        continue;
      int lastImageEnd = -1;
      double maxImageW = 0;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (!cf.isImageFormat())
          continue;
        if (FormulaMeta::isFormula(cf))
          continue;
        const auto img = cf.toImageFormat();
        const double w = img.width() > 0 ? img.width()
                                         : ZoomMeta::baseImageWidth(cf);
        maxImageW = qMax(maxImageW, w);
        lastImageEnd = frag.position() + frag.length();
      }
      if (maxImageW < 64.0 || lastImageEnd < 0)
        continue;
      const int blockEnd = b.position() + b.length() - 1;
      if (lastImageEnd >= blockEnd)
        continue;
      const QString trailing = doc->toPlainText().mid(
          lastImageEnd, blockEnd - lastImageEnd);
      if (trailing.trimmed().isEmpty())
        continue;
      positions.append(b.position());
    }
    if (positions.isEmpty())
      return;
    for (int i = positions.size() - 1; i >= 0; --i) {
      QTextBlock b = doc->findBlock(positions.at(i));
      if (!b.isValid() || Markdown::code(b))
        continue;
      int lastImageEnd = -1;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (!cf.isImageFormat())
          continue;
        if (FormulaMeta::isFormula(cf))
          continue;
        lastImageEnd = frag.position() + frag.length();
      }
      const int blockEnd = b.position() + b.length() - 1;
      if (lastImageEnd < 0 || lastImageEnd >= blockEnd)
        continue;
      QTextCursor cut(doc);
      cut.setPosition(lastImageEnd);
      cut.setPosition(blockEnd, QTextCursor::KeepAnchor);
      const QTextDocumentFragment trailing(cut);
      cut.removeSelectedText();
      QTextBlock imageBlock = doc->findBlock(b.position());
      auto bf = imageBlock.blockFormat();
      QTextCursor insert(doc);
      insert.setPosition(imageBlock.position() + imageBlock.length() - 1);
      insert.insertBlock(bf, QTextCharFormat());
      insert.insertFragment(trailing);
    }
    doc->clearUndoRedoStacks();
  }
  void normalizeBlockBackgrounds() {
    auto *doc = page->document();
    if (!doc)
      return;
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      auto format = b.blockFormat();
      bool changed = false;
      if (Markdown::code(b)) {
        codeAppearance(format);
        changed = true;
      } else if (hasBlockImage(b) &&
                 (format.lineHeightType() != QTextBlockFormat::ProportionalHeight ||
                  qAbs(format.lineHeight() - 100.0) > 0.5)) {
        format.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
        changed = true;
      }
      if (changed) {
        QTextCursor c(b);
        c.setBlockFormat(format);
      }
    }
    edit.endEditBlock();
  }
  void codeAppearance(QTextBlockFormat &format) {
    if (preferences().value("codeBlockShading", false).toBool())
      format.setBackground(QColor("#edf1f6"));
    else
      format.clearBackground();
    format.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
    format.setLeftMargin(0);
    format.setRightMargin(0);
    format.setProperty(LayoutMeta::BaseLeft, 0.0);
    format.setProperty(LayoutMeta::BaseRight, 0.0);
    format.setBottomMargin(0);
    format.setTopMargin(0);
    format.setNonBreakableLines(codeWrapMode() == CodeWrap::Overflow);
  }
  // Keep one syntax document for the largest fence. QSyntaxHighlighter then
  // propagates changes only until the multiline state stabilizes again.
  struct SyntaxBuffer {
    QTextDocument doc;
    QString source;
    explicit SyntaxBuffer(const QString &text) : source(text) {
      doc.setUndoRedoEnabled(false);
      doc.setLayoutEnabled(false);
      doc.setDefaultFont(codeFont());
      doc.setPlainText(text);
      doc.documentLayout(); // contentsChange without laying out a second viewport
      auto *highlighter = new MarkdownHighlighter(&doc);
      highlighter->rehighlight();
    }
    void update(const QString &text) {
      if (text == source)
        return;
      // Replace complete changed lines, keeping UTF-16 pairs intact.
      const int limit = qMin(text.size(), source.size());
      int start = 0, end = 0;
      while (start < limit && text[start] == source[start])
        ++start;
      while (start && text[start - 1] != '\n')
        --start;
      while (end < limit - start && text[text.size() - 1 - end] == source[source.size() - 1 - end])
        ++end;
      while (end && text[text.size() - end] != '\n')
        --end;
      QTextCursor edit(&doc);
      edit.setPosition(start);
      edit.setPosition(source.size() - end, QTextCursor::KeepAnchor);
      edit.insertText(text.mid(start, text.size() - start - end));
      source = text;
    }
  };
  std::unique_ptr<SyntaxBuffer> syntaxBuffer;
  CodeSyntax::LongFences longFences;
  bool localCodeEdit = false;
  QThreadPool syntaxPool;
  quint64 highlightGeneration = 0;
  using SyntaxColors = QHash<QString, QVector<QColor>>;
  void applyCodeHighlighting(bool background = false, const SyntaxColors &ready = {}) {
    if (applyingCodeHighlight)
      return;
    auto *doc = page->document();
    if (!doc)
      return;
    QList<QList<QTextBlock>> runs;
    QList<QTextBlock> current;
    longFences.reset();
    auto finishRun = [&] {
      if (current.isEmpty())
        return;
      const auto first = current.first(), last = current.last();
      if (last.position() + last.length() - 1 - first.position() > CodeSyntax::LexerLimit)
        longFences.add(first, last);
      else {
        for (const auto &b : std::as_const(current))
          CodeSyntax::LongFences::clear(b);
        runs.append(current);
      }
      current.clear();
    };
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      if (!current.isEmpty() && !Markdown::sameCodeBlock(current.last(), b))
        finishRun();
      if (Markdown::code(b))
        current.append(b);
      else
        CodeSyntax::LongFences::clear(b);
    }
    finishRun();
    const auto longest = std::max_element(runs.cbegin(), runs.cend(),
        [](const auto &a, const auto &b) { return a.size() < b.size(); });
    if (longest == runs.cend() || longest->size() < 64)
      syntaxBuffer.reset();
    if (runs.isEmpty())
      return;
    if (background && longest->size() >= 128) {
      QList<QPair<QString, QString>> jobs;
      for (const auto &run : std::as_const(runs)) {
        if (run.size() < 128)
          continue;
        const auto lang = run.first().blockFormat()
                              .stringProperty(QTextFormat::BlockCodeLanguage).trimmed().toLower();
        if (lang.isEmpty())
          continue;
        QStringList lines;
        for (const auto &block : run)
          lines.append(block.text());
        jobs.append({lang, lines.join('\n')});
      }
      if (!jobs.isEmpty()) {
        // Only the newest pending edit matters. Keep multiline lexing intact;
        // never hand a QTextBlock or a live document to the worker.
        syntaxPool.clear();
        const auto generation = highlightGeneration;
        syntaxPool.start([this, generation, jobs = std::move(jobs)] {
          SyntaxColors colors;
          for (const auto &job : jobs)
            colors.insert(job.first + '\n' + job.second, CodeSyntax::colors(job.first, job.second));
          QMetaObject::invokeMethod(this, [this, generation, colors = std::move(colors)] {
            if (generation == highlightGeneration && !loading && !inSource())
              applyCodeHighlighting(false, colors);
          }, Qt::QueuedConnection);
        });
        return;
      }
    }
    applyingCodeHighlight = true;
    QScopedValueRollback<bool> guard(loading, true);
    QList<Markdown::FormatChange> changes;
    for (const auto &run : std::as_const(runs)) {
      if (run.isEmpty())
        continue;
      QString lang = run.first()
                         .blockFormat()
                         .stringProperty(QTextFormat::BlockCodeLanguage)
                         .trimmed()
                         .toLower();
      QString code;
      for (int i = 0; i < run.size(); ++i) {
        if (i)
          code += QLatin1Char('\n');
        code += run.at(i).text();
      }
      const auto prepared = ready.isEmpty() ? QVector<QColor>() : ready.value(lang + '\n' + code);
      std::unique_ptr<SyntaxBuffer> temporary;
      auto &buffer = (&run == &*longest && run.size() >= 64) ? syntaxBuffer : temporary;
      if (prepared.isEmpty()) {
        const QString fenced = QString("```%1\n%2\n```").arg(lang, code);
        if (!buffer)
          buffer = std::make_unique<SyntaxBuffer>(fenced);
        else
          buffer->update(fenced);
      }
      for (int i = 0; i < run.size(); ++i) {
        const QTextBlock b = run.at(i);
        const int length = b.length() - 1;
        if (!length)
          continue;
        QVector<QColor> lineColors;
        if (prepared.isEmpty()) {
          const auto tb = buffer->doc.findBlockByNumber(i + 1);
          if (!tb.isValid())
            continue;
          lineColors.resize(length);
          for (const auto &range : tb.layout()->formats()) {
            if (!range.format.hasProperty(QTextFormat::ForegroundBrush))
              continue;
            const QColor color = range.format.foreground().color();
            if (!color.isValid())
              continue;
            const int from = qMax(0, range.start);
            const int to = qMin(length, range.start + range.length);
            for (int p = from; p < to; ++p)
              lineColors[p] = color;
          }
        }
        const int base = b.position();
        const int offset = base - run.first().position();
        if (!prepared.isEmpty() && offset + length > prepared.size())
          continue;
        const auto *colors = prepared.isEmpty() ? lineColors.constData()
                                                 : prepared.constData() + offset;
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const int fstart = frag.position() - base;
          if (fstart < 0 || fstart >= length)
            continue;
          const int fend = qMin(length, fstart + frag.length());
          int pos = fstart;
          while (pos < fend) {
            int next = pos + 1;
            while (next < fend && colors[next] == colors[pos])
              ++next;
            const QColor color = colors[pos];
            auto f = frag.charFormat();
            const bool hasFg = f.hasProperty(QTextFormat::ForegroundBrush);
            bool same = false;
            if (color.isValid())
              same = hasFg && f.foreground().color() == color &&
                     f.foreground().style() != Qt::NoBrush;
            else
              same = !hasFg;
            if (!same) {
              if (color.isValid())
                f.setForeground(color);
              else
                f.clearProperty(QTextFormat::ForegroundBrush);
              changes.append({base + pos, base + next, f});
            }
            pos = next;
          }
        }
      }
    }
    if (!changes.isEmpty()) {
      QScopedValueRollback<bool> layout(page->history.automatic, true);
      Markdown::applyFormats(QTextCursor(doc), changes);
    }
    applyingCodeHighlight = false;
  }
  bool hasInlineCode() const {
    auto c = page->textCursor();
    if (Markdown::code(c.block()))
      return false;
    auto *doc = page->document();
    if (!c.hasSelection())
      return c.charFormat().fontFixedPitch();
    const int start = c.selectionStart(), end = c.selectionEnd();
    for (auto b = doc->findBlock(start); b.isValid() && b.position() < end;
         b = b.next()) {
      if (Markdown::code(b))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        int from = qMax(start, frag.position());
        int to = qMin(end, frag.position() + frag.length());
        if (from < to && frag.charFormat().fontFixedPitch())
          return true;
      }
    }
    return false;
  }
  void updateContext() {
    auto c = page->textCursor();
    bool visual = pages->currentWidget() == page;
    syncListButtons();
    if (formulaPanel)
      office->formulaToolbar()->setVisible(visual && editingFormula());
    bool inCode = visual && Markdown::code(c.block());
    bool inlineActive = visual && hasInlineCode();
    for (auto *a : codeTools->actions())
      a->setEnabled(inCode && (!page->isReadOnly() || a->text() == "复制代码"));
    auto *table = c.currentTable();
    for (auto *a : tableTools->actions())
      a->setEnabled(visual && table && !page->isReadOnly() &&
                    (!page->pureMarkdown || !tableLayoutActions.contains(a)));
    if (table && tableLayoutActions.size() == 6) {
      const auto f = table->format();
      const bool fit = f.boolProperty(TableMeta::ContentFit);
      tableLayoutActions[1]->setChecked(!fit && (f.hasProperty(TableMeta::PercentInfo) ||
                                          f.width().type() == QTextLength::PercentageLength));
      tableLayoutActions[2]->setChecked(fit);
      tableLayoutActions[3]->setChecked(f.alignment().testFlag(Qt::AlignLeft));
      tableLayoutActions[4]->setChecked(f.alignment().testFlag(Qt::AlignHCenter));
      tableLayoutActions[5]->setChecked(f.alignment().testFlag(Qt::AlignRight));
    }
    for (auto *a : inlineTools->actions())
      a->setEnabled(inlineActive && !page->isReadOnly());
    codeTools->setVisible(inCode);
    tableTools->setVisible(visual && c.currentTable());
    inlineTools->setVisible(inlineActive);
    if (inCode && language) {
      auto name =
          c.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
      language->setText("语言：" + (name.isEmpty() ? QString("纯文本") : name));
    }
  }
  QTextCursor codeRange() {
    auto c = page->textCursor();
    auto a = c.block(), b = a;
    while (Markdown::sameCodeBlock(a, a.previous()))
      a = a.previous();
    while (Markdown::sameCodeBlock(b, b.next()))
      b = b.next();
    c.setPosition(a.position());
    c.setPosition(b.position() + b.length() - 1, QTextCursor::KeepAnchor);
    return c;
  }
  void exitCode() {
    page->leaveCode(page->textCursor().block(), false);
    page->setFocus();
    updateContext();
  }
  void blockStyle(bool code, QString lang = {}) {
    auto c = page->textCursor();
    if (!code && Formatting::protectedBlocks(c))
      return;
    if (code && c.hasSelection() && !Markdown::code(c.block())) {
      for (auto b = page->document()->findBlock(c.selectionStart());
           b.isValid() && b.position() < c.selectionEnd(); b = b.next()) {
        if (Markdown::code(b) || QTextCursor(b).currentTable())
          return;
        for (auto it = b.begin(); !it.atEnd(); ++it)
          if (it.fragment().charFormat().isImageFormat())
            return;
      }
    }
    if (code && c.currentTable() && !Markdown::code(c.block()))
      return;
    if (code && Markdown::code(c.block()))
      c = codeRange();
    c.beginEditBlock();
    if (code && !c.hasSelection() && !Markdown::code(c.block()) &&
        !c.block().text().isEmpty()) {
      c.movePosition(QTextCursor::EndOfBlock);
      c.insertBlock(Markdown::standardParagraphFormat(page->document()),
                    QTextCharFormat());
    }
    int start = c.selectionStart(), end = c.selectionEnd();
    auto first = page->document()->findBlock(start);
    bool turnOn =
        code ? !Markdown::code(first)
             : !first.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
    for (auto b = first; b.isValid() && b.position() <= end; b = b.next()) {
      QTextCursor line(b);
      auto f = Markdown::withoutParagraphDefault(b.blockFormat(), page->document());
      if (code) {
        if (turnOn) {
          f = QTextBlockFormat();
          codeAppearance(f);
          f.setProperty(QTextFormat::BlockCodeLanguage, lang);
          f.setProperty(QTextFormat::BlockCodeFence, QString("`"));
        } else {
          const Qt::Alignment alignment = f.alignment();
          f = Markdown::standardParagraphFormat(page->document());
          f.setAlignment(alignment);
        }
        QTextCharFormat cf;
        if (turnOn) {
          cf.setFontFamilies(
              {codeFontFamily()});
          cf.setFontFixedPitch(true);
        }
        line.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
        line.setCharFormat(cf);
        if (!line.currentTable() || line.blockCharFormat().objectType() == QTextFormat::NoObject)
          line.setBlockCharFormat(cf);
      } else {
        f.setProperty(QTextFormat::BlockQuoteLevel, turnOn ? 1 : 0);
        f.setLeftMargin(turnOn ? 30 : 0);
        f.setProperty(LayoutMeta::BaseLeft, turnOn ? 30.0 : 0.0);
      }
      line.setBlockFormat(f);
    }
    c.endEditBlock();
    if (code) {
      c.clearSelection();
      page->setTextCursor(c);
      if (c.block().text().isEmpty())
        page->setCurrentCharFormat(c.blockCharFormat());
    }
    updateContext();
    page->reflowLayout();
    page->setFocus();
  }
  void codeActions() {
    language = codeTools->addAction("语言：纯文本", this, [this] {
      auto c = codeRange();
      bool ok = false;
      auto list = CodeSyntax::languages();
      list.prepend("纯文本");
      auto old = c.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
      if (!old.isEmpty() && !list.contains(old))
        list.prepend(old);
      auto lang =
          QInputDialog::getItem(this, "代码块", "语言", list,
                                qMax(0, int(list.indexOf(old))), true, &ok)
              .trimmed();
      if (!ok)
        return;
      QTextBlockFormat f;
      f.setProperty(QTextFormat::BlockCodeLanguage,
                    lang == "纯文本" ? QString("") : lang);
      c.mergeBlockFormat(f);
      applyCodeHighlighting();
      updateContext();
    });
    codeTools->addAction("复制代码", this, [this] {
      QApplication::clipboard()->setText(
          codeRange().selectedText().replace(QChar::ParagraphSeparator, '\n'));
    });
    codeTools->addAction("退出代码块", this, &Editor::exitCode);
    codeTools->addAction("转为正文", this, [this] {
      if (QMessageBox::question(
              this, "转为正文",
              "将代码块内容变成普通正文？文字会保留，代码块格式会被取消。",
              QMessageBox::Yes | QMessageBox::No, QMessageBox::No) !=
          QMessageBox::Yes)
        return;
      blockStyle(true);
    });
    codeTools->addAction("删除代码块", this, [this] {
      page->removeCodeBlock(codeRange());
      page->setFocus();
      updateContext();
    });
  }
  static QTextBlockFormat::MarkerType selectionTaskMarker(const QTextCursor &c) {
    using Mark = QTextBlockFormat::MarkerType;
    if (c.isNull())
      return Mark::NoMarker;
    const int end = qMax(c.selectionStart(), c.selectionEnd() - 1);
    auto result = Mark::Checked;
    for (auto b = c.document()->findBlock(c.selectionStart()); b.isValid() && b.position() <= end; b = b.next()) {
      const auto marker = b.blockFormat().marker();
      if (!b.textList() || marker == Mark::NoMarker)
        return Mark::NoMarker;
      if (marker == Mark::Unchecked)
        result = Mark::Unchecked;
    }
    return result;
  }
  void task() {
    auto c = page->textCursor();
    if (Formatting::protectedBlocks(c)) {
      syncListButtons();
      return;
    }
    using Mark = QTextBlockFormat::MarkerType;
    const auto current = selectionTaskMarker(c);
    QTextBlockFormat change;
    change.setMarker(current == Mark::Unchecked ? Mark::Checked
                     : current == Mark::Checked ? Mark::NoMarker : Mark::Unchecked);
    const int end = qMax(c.selectionStart(), c.selectionEnd() - 1);
    c.beginEditBlock();
    QTextList *created = nullptr;
    for (auto b = c.document()->findBlock(c.selectionStart()); b.isValid() && b.position() <= end; b = b.next()) {
      QTextCursor line(b);
      if (b.textList())
        created = nullptr;
      else if (created)
        created->add(b);
      else
        created = line.createList(QTextListFormat::ListDisc);
      line.mergeBlockFormat(change);
    }
    c.endEditBlock();
    syncListButtons();
    page->setFocus();
  }
  static void rememberInlineBase(QTextCharFormat &f) {
    if (f.hasProperty(InlineMeta::FamilySet))
      return;
    const bool hasFamily = f.hasProperty(QTextFormat::FontFamilies);
    f.setProperty(InlineMeta::FamilySet, hasFamily);
    f.setProperty(InlineMeta::Family,
                  hasFamily ? f.fontFamilies().toStringList().value(0) : QString());
    f.setProperty(InlineMeta::PointSize, ZoomMeta::basePointSize(f));
  }
  static bool restoreInlineBase(QTextCharFormat &f, const QTextBlock &block) {
    f.clearProperty(MonoMeta::Family);
    f.clearProperty(QTextFormat::FontLetterSpacing);
    f.clearProperty(QTextFormat::FontLetterSpacingType);
    f.clearProperty(QTextFormat::FontStretch);
    f.clearProperty(MonoMeta::Cjk);
    f.clearProperty(MonoMeta::BasePointSize);
    if (!f.hasProperty(InlineMeta::FamilySet))
      return false;
    if (f.property(InlineMeta::FamilySet).toBool()) {
      const QString family = f.property(InlineMeta::Family).toString();
      if (!family.isEmpty())
        f.setFontFamilies({family});
      else
        f.clearProperty(QTextFormat::FontFamilies);
    } else {
      f.clearProperty(QTextFormat::FontFamilies);
    }
    const double size = f.property(InlineMeta::PointSize).toDouble();
    const double factor = ZoomMeta::factor(block.document());
    if (f.boolProperty(FontMeta::AutoSize))
      Formatting::defaultTextSize(f, block.document(), block.blockFormat().headingLevel());
    else if (size > 0)
      ZoomMeta::setDisplayPointSize(f, size * factor, factor);
    else {
      f.clearProperty(QTextFormat::FontPointSize);
      f.clearProperty(ZoomMeta::PointSize);
    }
    f.clearProperty(InlineMeta::FamilySet);
    f.clearProperty(InlineMeta::Family);
    f.clearProperty(InlineMeta::PointSize);
    return true;
  }
  void setInlineCode(bool enable) {
    auto original = page->textCursor();
    if (Markdown::code(original.block()))
      return;
    auto *doc = page->document();
    const double zoom = ZoomMeta::factor(doc);
    int start = original.selectionStart(), end = original.selectionEnd();
    const QString fixedFamily =
        codeFontFamily();
    auto nearestNeighbor = [](const QTextBlock &b, int from, int to,
                              QTextCharFormat &neighbor) {
      bool found = false;
      int best = INT_MAX;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto cf = frag.charFormat();
        if (cf.fontFixedPitch() || Markdown::special(cf) ||
            frag.text().trimmed().isEmpty())
          continue;
        const int fragFrom = frag.position();
        const int fragTo = frag.position() + frag.length();
        const int dist = fragFrom >= to ? fragFrom - to
                         : fragTo <= from ? from - fragTo
                                          : 0;
        if (!found || dist < best) {
          found = true;
          best = dist;
          neighbor = cf;
        }
      }
      return found;
    };
    if (!original.hasSelection()) {
      if (enable) {
        auto f = original.charFormat();
        rememberInlineBase(f);
        f.setFontFixedPitch(true);
        f.setFontFamilies({fixedFamily});
        page->mergeCurrentCharFormat(f);
        updateContext();
        page->setFocus();
        return;
      }
      for (const auto &range : Formatting::inlineCodeRanges(original.block()))
        if (start >= range.first && start <= range.second) {
          start = range.first;
          end = range.second;
          break;
        }
      if (start == end) {
        page->leaveInline();
        return;
      }
    }
    QList<Markdown::FormatChange> changes;
    for (auto b = doc->findBlock(start); b.isValid() && b.position() < end;
         b = b.next()) {
      if (Markdown::code(b))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        int from = qMax(start, frag.position());
        int to = qMin(end, frag.position() + frag.length());
        if (from >= to)
          continue;
        auto f = frag.charFormat();
        if (enable) {
          if (!Markdown::supportsScriptFont(f))
            continue;
          rememberInlineBase(f);
          f.setFontFixedPitch(true);
          f.setFontFamilies({fixedFamily});
        } else {
          if (!f.fontFixedPitch())
            continue;
          f.clearProperty(QTextFormat::FontFixedPitch);
          if (!restoreInlineBase(f, b)) {
            QTextCharFormat neighbor;
            if (!f.isAnchor() && nearestNeighbor(b, from, to, neighbor)) {
              f = neighbor;
              f.clearProperty(QTextFormat::FontFixedPitch);
            } else {
              f.clearProperty(QTextFormat::FontFamilies);
              int level = b.blockFormat().headingLevel();
              if (level > 0) {
                ZoomMeta::setDisplayPointSize(f, headingSize(level) * zoom, zoom, true);
                f.setFontWeight(QFont::Bold);
              } else {
                f.clearProperty(QTextFormat::FontPointSize);
                f.clearProperty(ZoomMeta::PointSize);
              }
            }
          }
        }
        changes.append({from, to, f});
      }
    }
    Markdown::applyFormats(QTextCursor(doc), changes);
    Formatting::restoreSelection(page, original);
    page->applyMonoMetrics();
    updateContext();
    page->setFocus();
  }
  void exitInlineCode() {
    auto c = page->textCursor();
    const int end = c.selectionEnd();
    c.setPosition(end);
    for (const auto &range : Formatting::inlineCodeRanges(c.block()))
      if (end >= range.first && end <= range.second) {
        c.setPosition(range.second);
        break;
      }
    page->setTextCursor(c);
    page->leaveInline();
    page->setFocus();
  }
  void toggleInlineCode() {
    if (Markdown::code(page->textCursor().block()))
      return;
    if (hasInlineCode())
      exitInlineCode();
    else if (page->textCursor().hasSelection() || Markdown::supportsScriptFont(page->currentCharFormat()))
      setInlineCode(true);
  }
  void insertFormula(bool display, const QString &initial = {}) {
    const auto c = page->textCursor();
    if (page->isReadOnly() || Formatting::protectedBlocks(c) || hasInlineCode() ||
        c.hasComplexSelection() || !formulaPanel->isHidden())
      return;
    formulaPanel->open(c, true, display, initial.isNull() ? "latex" : initial,
                       initial.isNull(), true);
  }
  void editFormula(const QTextCursor &target, bool fromRight = false) {
    const auto f = target.charFormat();
    if (!target.hasSelection() || !FormulaMeta::isFormula(f) || page->isReadOnly())
      return;
    page->clearImageSelection();
    formulaPanel->open(target, false, f.boolProperty(FormulaMeta::Display),
                       f.stringProperty(FormulaMeta::Source), false, fromRight);
  }
  void downloadFormula() {
      auto *editor = formulaPanel->input;
      auto *mode = formulaPanel->mode;
      auto *scaleSpin = formulaPanel->scale;
      auto &dialog = *formulaPanel;
      const QString src = editor->toPlainText().trimmed();
      if (src.isEmpty()) {
        QMessageBox::warning(&dialog, "下载图片", "公式内容不能为空。");
        return;
      }
      const bool isDisplay = mode->currentIndex() == 1;
      const QString svg = Formula::mathjaxSvg(src, isDisplay);
      if (svg.isEmpty()) {
        QMessageBox::warning(&dialog, "下载图片", "无法渲染公式。");
        return;
      }
      QString path = QFileDialog::getSaveFileName(
          &dialog, "下载图片", "公式.png",
          "PNG 图片 (*.png);;SVG 图片 (*.svg);;JPEG 图片 (*.jpg *.jpeg)");
      if (path.isEmpty())
        return;
      QString suffix = QFileInfo(path).suffix().toLower();
      const QColor ink = Formula::inkColor(dialog.target.charFormat(), page->palette());
      QSvgRenderer renderer(svg.toUtf8());
      const QRectF box = renderer.viewBoxF();
      if (!renderer.isValid() || box.isEmpty()) {
        QMessageBox::warning(&dialog, "下载图片", "无法渲染公式。");
        return;
      }
      const double factor = scaleSpin->value();
      const double scale = 12.5 * factor;
      const QSize target(qMax(1, qRound(box.width() / 75.0 * scale)),
                         qMax(1, qRound(box.height() / 75.0 * scale)));
      if (suffix == "svg") {
        QString colored = svg;
        colored.replace(QLatin1String("currentColor"), ink.name());
        colored.replace(
            QStringLiteral("<svg "),
            QStringLiteral("<svg width=\"%1\" height=\"%2\" ")
                .arg(target.width())
                .arg(target.height()));
        QSaveFile file(path);
        if (!file.open(QIODevice::WriteOnly) ||
            file.write(colored.toUtf8()) != colored.toUtf8().size() ||
            !file.commit())
          QMessageBox::warning(&dialog, "下载图片", "无法保存图片。");
        return;
      }
      const QImage image = Formula::renderSvgImage(svg, target, ink);
      if (suffix.isEmpty())
        path += ".png";
      if (image.isNull() || !image.save(path))
        QMessageBox::warning(&dialog, "下载图片", "无法保存图片。");
  }
  bool finishFormula(bool accept = true, bool before = false, bool focus = true) {
    if (!formulaPanel || formulaPanel->isHidden())
      return true;
    auto c = formulaPanel->target;
    const bool create = formulaPanel->inserting;
    const bool display = formulaPanel->input->display();
    const auto src = formulaPanel->input->toPlainText().trimmed();
    if (c.isNull() || c.document() != page->document() ||
        (!create && (!c.hasSelection() || !FormulaMeta::isFormula(c.charFormat())))) {
      if (accept) {
        formulaPanel->input->setFocus();
        QToolTip::showText(formulaPanel->mapToGlobal(QPoint()), "原公式已变动，请复制输入内容后按 Esc", formulaPanel);
        return false;
      }
      formulaPanel->dismiss();
      return true;
    }
    const auto old = c.charFormat();
    const bool wasDisplay = !create && old.boolProperty(FormulaMeta::Display);
    const bool changed = accept && !src.isEmpty() && (create || display != wasDisplay ||
                         src != old.stringProperty(FormulaMeta::Source));
    QTextImageFormat next;
    if (changed) {
      const double zoom = currentZoomFactor();
      double size = create ? ZoomMeta::basePointSize(old) : FormulaMeta::effectiveFontSize(old, zoom);
      if (size <= 0.1)
        size = baseSize > 0.1 ? baseSize : 11.0;
      next = Formula::makeFormat(src, display, size, zoom, page->document()->baseUrl());
      if (!page->pureMarkdown && (!create || !Markdown::special(old))) {
        if (old.foreground().style() != Qt::NoBrush)
          next.setForeground(old.foreground());
        if (old.background().style() != Qt::NoBrush)
          next.setBackground(old.background());
      }
      if (next.name().isEmpty()) {
        formulaPanel->input->setFocus();
        QToolTip::showText(formulaPanel->mapToGlobal(QPoint()), "无法渲染公式", formulaPanel);
        return false;
      }
    }
    formulaPanel->dismiss();
    int left = c.selectionStart(), right = c.selectionEnd();
    if (changed) {
      c.beginEditBlock();
      if (create || (display && !wasDisplay)) {
        if (c.hasSelection())
          c.removeSelectedText();
        const auto plain = Markdown::standardParagraphFormat(page->document());
        if (display) {
          const auto f = c.blockFormat();
          if (!c.atBlockStart())
            c.insertBlock(plain, QTextCharFormat());
          if (!c.atBlockEnd()) {
            c.insertBlock(f, QTextCharFormat());
            c.movePosition(QTextCursor::PreviousBlock);
          }
          auto block = plain;
          block.setAlignment(f.hasProperty(QTextFormat::BlockAlignment) ? f.alignment() : Qt::AlignHCenter);
          c.setBlockFormat(block);
        }
        left = c.position();
        c.insertImage(next);
        right = c.position();
        if (display && !c.block().next().isValid()) {
          c.insertBlock(plain, QTextCharFormat());
          right = c.position();
        }
      } else {
        c.setCharFormat(next);
        if (!display && wasDisplay)
          c.setBlockFormat(Markdown::standardParagraphFormat(page->document()));
      }
      c.endEditBlock();
      page->reflowLayout();
    }
    if (!create || changed) {
      c.setPosition(before ? left : right);
      page->setTextCursor(c);
      if (Markdown::special(page->currentCharFormat()))
        page->setCurrentCharFormat(QTextCharFormat());
    } else if (c.hasSelection()) {
      page->setTextCursor(c);
    }
    if (focus) {
      page->setFocus();
      page->ensureCursorVisible();
    }
    return true;
  }
  void extraTools(QToolBar *bar) {
    bar->addAction(icon("M3 20L10 4h2l7 16M6 14h10M16 5h6M19 5v5"),
                   "字体和字号", this,
                   [this] {
                     formatting.fonts([this] { applyGlobal(); },
                                      [this] { applyCodeFont(); });
                     page->reflowLayout();
                   });
    underline = toggle("下划线", QKeySequence::Underline,
                       [](auto &f, bool on) { f.setFontUnderline(on); }, bar);
    underline->setIcon(icon("M5 4v7a7 7 0 0 0 14 0V4M4 22h16"));
    for (bool highlight : {true, false})
      bar->addAction(highlight ? "高亮" : "文字颜色", this, [this, highlight] {
        formatting.applyColor(highlight, Formatting::textColor(highlight), true);
        page->setFocus();
      });
    bar->addAction(icon("M3 4h14M10 4v14M4 19L20 3M16 17l5 5M21 17l-5 5"),
                   "清除选中格式", this, [this] {
                     formatting.changeText([](auto &f) {
                       if (FormulaMeta::isFormula(f)) {
                         f.clearForeground();
                         f.clearBackground();
                       } else {
                         f = QTextCharFormat();
                       }
                     }, !page->pureMarkdown);
                     syncTools();
                     page->setFocus();
                   });
    bar->addSeparator();
    bar->addAction(icon("M4 6h6v8l-5 5m-1-7h6M14 6h6v8l-5 5m-1-7h6"), "引用",
                   this, [this] { blockStyle(false); });
    taskList = bar->addAction(icon("M2 6l2 2 4-5M12 6h10M2 14h6v6H2zM12 17h10"),
                              "任务列表：待办 / 完成 / 普通列表", this, &Editor::task);
    taskList->setCheckable(true);
    auto *inlineCode = bar->addAction(
        icon("M8 7l-5 5 5 5M16 7l5 5-5 5"), "行内代码", this,
        [this] { toggleInlineCode(); });
    inlineCode->setToolTip("行内代码（再次点击退出，保留原代码）");
    auto *code = bar->addAction(icon("M2 4h20v16H2zM6 8l4 4-4 4M13 16h5"),
                                "代码块", QKeySequence("Ctrl+Alt+C"), this,
                                [this] { blockStyle(true); });
    bar->addAction(icon("M3 12h18"), "分隔线", this, [this] {
      auto c = page->textCursor();
      c.insertHtml("<hr>");
      c.insertBlock(Markdown::standardParagraphFormat(page->document()), QTextCharFormat());
      page->setTextCursor(c);
      page->reflowLayout();
    });
    bar->addSeparator();
    auto *inlineFormula = bar->addAction(
        icon("M6 4v16M9 7c-2-2-5-1-5 1 0 3 6 2 6 5 0 2-3 4-5 2M13 9l6 8M19 9l-6 8"),
        "行内公式", this, [this] { insertFormula(false); });
    inlineFormula->setToolTip("插入行内公式（双击公式编辑）");
    auto *displayFormula = bar->addAction(
        icon("M3 3h18M3 21h18M7 8c-2-2-5-1-5 1 0 3 6 2 6 5 0 2-3 4-5 2M12 10l5 6M17 10l-5 6"),
        "行外公式", this, [this] { insertFormula(true); });
    displayFormula->setToolTip("插入行外公式（双击公式编辑）");
    auto *image =
        bar->addAction(icon("M3 4h18v16H3zM3 17l5-5 4 4 4-6 5 6M8 8h1"), "图片",
                       this, [this] { formatting.picture(); page->reflowLayout(); });
    image->setToolTip("插入图片（双击图片编辑尺寸）");
    auto *table =
        bar->addAction(icon("M3 4h18v16H3zM3 10h18M3 15h18M9 4v16M15 4v16"),
                       "表格", this, [this] { formatting.table(page->pureMarkdown); page->reflowLayout(); });
    for (auto *action : {code, displayFormula, image, table}) {
      auto *button = qobject_cast<QToolButton *>(bar->widgetForAction(action));
      if (!button)
        continue;
      button->setToolButtonStyle(Qt::ToolButtonTextBesideIcon);
      if (action == displayFormula)
        button->setText("公式");
    }
    QStringList actions = {"上方插行", "下方插行", "左侧插列", "右侧插列",
                           "删行",     "删列",     "删除表格"};
    for (int i = 0; i < actions.size(); ++i)
      tableTools->addAction(tableIcon(i), actions[i], this, [this, i] {
        if (i >= 4) {
          using Removal = WritingPage::TableRemoval;
          page->removeTablePart(i == 4 ? Removal::Rows : i == 5 ? Removal::Columns : Removal::Table);
          page->setFocus();
          updateContext();
          return;
        }
        auto c = page->textCursor();
        auto *t = c.currentTable();
        if (!t)
          return;
        auto cell = t->cellAt(c);
        c.beginEditBlock();
        auto widths = Markdown::baseWidths(t);
        const auto padding = Markdown::basePadding(t);
        if (i < 2) {
          const auto alignments = Markdown::columnAlignment(t);
          const int row = cell.row() + i;
          t->insertRows(row, 1);
          for (int col = 0; col < t->columns(); ++col) {
            const auto a = alignments[col];
            if (a == '-' || t->cellAt(row, col).row() != row)
              continue;
            QTextBlockFormat block;
            block.setAlignment(a == 'R' ? Qt::AlignRight : a == 'C' ? Qt::AlignHCenter : Qt::AlignLeft);
            t->cellAt(row, col).firstCursorPosition().mergeBlockFormat(block);
          }
        } else {
          if (widths.size() == t->columns())
            widths.insert(cell.column() + i - 2, widths.value(cell.column()));
          t->insertColumns(cell.column() + i - 2, 1);
        }
        Markdown::layoutTable(t, widths, padding);
        c.endEditBlock();
        page->reflowLayout();
        page->setFocus();
        updateContext();
      });
    tableLayoutActions << tableTools->addAction(tableIcon(7), "尺寸", this, [this] {
      if (page->pureMarkdown)
        return;
      formatting.table();
      page->reflowLayout();
      updateContext();
    });
    const QStringList layoutNames{"铺满", "自适应", "表格左对齐", "表格居中", "表格右对齐"};
    for (int i = 0; i < layoutNames.size(); ++i) {
      if (i == 0 || i == 2)
        tableTools->addSeparator();
      auto *action = tableTools->addAction(tableIcon(i + 8), layoutNames[i], this, [this, i] {
        auto *table = page->textCursor().currentTable();
        if (!table || page->pureMarkdown || page->isReadOnly())
          return;
        auto f = table->format();
        if (i < 2) {
          f.clearProperty(TableMeta::PercentInfo);
          f.clearProperty(TableMeta::BaseWidths);
          f.setProperty(TableMeta::ContentFit, i == 1);
          Markdown::setColumnSizes(f, QList<int>(table->columns(), 0));
        } else {
          f.setAlignment(i == 2 ? Qt::AlignLeft : i == 3 ? Qt::AlignHCenter : Qt::AlignRight);
        }
        table->setFormat(f);
        page->reflowLayout();
        page->setFocus();
        updateContext();
      });
      action->setCheckable(true);
      tableLayoutActions << action;
    }
    page->leaveInline = [this] {
      auto f = page->currentCharFormat();
      f.clearProperty(QTextFormat::FontFixedPitch);
      if (!restoreInlineBase(f, page->textCursor().block())) {
        f = Markdown::textFormat(page->textCursor().blockCharFormat());
        if (Markdown::special(f))
          f = QTextCharFormat();
      }
      page->setCurrentCharFormat(f);
      updateContext();
    };
    inlineTools->addAction("退出行内代码", this, &Editor::exitInlineCode);
    inlineTools->addAction("转为正文", this, [this] { setInlineCode(false); });
    codeActions();
    connect(page, &QTextEdit::cursorPositionChanged, this,
            &Editor::updateContext);
    connect(page, &QTextEdit::selectionChanged, this, &Editor::updateContext);
  }
  void syncTools() {
    bool sampled = false, heavy = true, slanted = true, underlined = true, struck = true;
    auto sample = [&](const QTextCharFormat &f) {
      sampled = true;
      heavy &= f.fontWeight() >= QFont::Bold;
      slanted &= f.fontItalic();
      underlined &= f.fontUnderline();
      struck &= f.fontStrikeOut();
    };
    auto c = page->textCursor();
    if (c.hasSelection())
      Formatting::selectedTextRuns(c, [&](int, int, const auto &f) { sample(f); });
    else
      sample(page->currentCharFormat());
    bold->setChecked(sampled && heavy);
    italic->setChecked(sampled && slanted);
    underline->setChecked(sampled && underlined);
    strike->setChecked(sampled && struck);
  }
  void heading(int level) {
    auto original = page->textCursor();
    if (Formatting::protectedBlocks(original))
      return;
    auto c = original;
    c.beginEditBlock();
    const int start = c.selectionStart(), end = qMax(start, c.selectionEnd() - 1);
    const double zoom = ZoomMeta::factor(page->document());
    const double preset = headingSize(level) * zoom;
    auto presetFormat = [&] {
      QTextCharFormat f;
      ZoomMeta::setDisplayPointSize(f, preset, zoom, true);
      f.setFontWeight(level ? QFont::Bold : QFont::Normal);
      return f;
    };
    auto *doc = page->document();
    for (auto b = doc->findBlock(start); b.isValid() && b.position() <= end;
         b = b.next()) {
      if (Markdown::code(b))
        continue;
      auto bf = Markdown::withoutParagraphDefault(b.blockFormat(), doc);
      bf.setHeadingLevel(level);
      if (level > 0) {
        guidanceApplyHeadingSpacing(bf, level, doc);
      } else {
        const auto standard = Markdown::standardParagraphFormat(doc);
        bf.setTopMargin(standard.topMargin());
        bf.setBottomMargin(standard.bottomMargin());
        bf.setLineHeight(standard.lineHeight(), standard.lineHeightType());
      }
      QTextCursor bcursor(doc);
      bcursor.setPosition(b.position());
      bcursor.setBlockFormat(bf);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto f = frag.charFormat();
        if (FormulaMeta::isFormula(f)) {
          FormulaMeta::setBaseFontSize(f, preset / zoom, zoom);
        } else {
          if (!Markdown::supportsScriptFont(f))
            continue;
          f.clearProperty(QTextFormat::FontSizeAdjustment);
          ZoomMeta::setDisplayPointSize(f, preset, zoom, true);
          f.setFontWeight(level ? QFont::Bold : QFont::Normal);
        }
        QTextCursor fc(doc);
        fc.setPosition(frag.position());
        fc.setPosition(frag.position() + frag.length(), QTextCursor::KeepAnchor);
        fc.setCharFormat(f);
      }
      if (b.text().isEmpty()) {
        QTextCursor fc(b);
        fc.mergeBlockCharFormat(presetFormat());
      }
    }
    c.endEditBlock();
    QTextCursor restored = page->textCursor();
    restored.setPosition(original.anchor());
    restored.setPosition(original.position(), QTextCursor::KeepAnchor);
    page->setTextCursor(restored);
    updateOutline();
    page->setFocus();
  }
  static QTextListFormat::Style selectionListKind(const QTextCursor &c) {
    if (!c.hasSelection())
      return Formatting::listKind(c.block());
    auto block = c.document()->findBlock(c.selectionStart());
    const auto kind = Formatting::listKind(block);
    if (kind == QTextListFormat::ListStyleUndefined)
      return kind;
    for (block = block.next(); block.isValid() && block.position() < c.selectionEnd();
         block = block.next())
      if (Formatting::listKind(block) != kind)
        return QTextListFormat::ListStyleUndefined;
    return kind;
  }
  void syncListButtons() {
    const auto c = page->textCursor();
    const bool visual = pages->currentWidget() == page && !editingFormula() && !c.isNull();
    const auto kind = visual ? selectionListKind(c) : QTextListFormat::ListStyleUndefined;
    unorderedList->setChecked(kind == QTextListFormat::ListDisc);
    orderedList->setChecked(kind == QTextListFormat::ListDecimal);
    taskList->setChecked(visual && selectionTaskMarker(c) != QTextBlockFormat::MarkerType::NoMarker);
  }
  void list(QTextListFormat::Style type) {
    auto c = page->textCursor();
    if (Formatting::protectedBlocks(c)) {
      syncListButtons();
      return;
    }
    const auto first = c.document()->findBlock(c.selectionStart());
    const auto last = c.document()->findBlock(qMax(c.selectionStart(), c.selectionEnd() - 1));
    const bool remove = selectionListKind(c) == type && !first.text().startsWith('\t');
    const int anchor = c.anchor(), position = c.position();
    c.beginEditBlock();
    if (remove) {
      for (auto b = first; b.isValid() && b != last.next(); b = b.next()) {
        QTextCursor line(b);
        auto f = line.blockFormat();
        f.setObjectIndex(-1);
        f.clearProperty(QTextFormat::BlockMarker);
        f.setIndent(0);
        line.setBlockFormat(f);
      }
    } else {
      // Leading tabs indent the marker, not the text following it. Remember
      // blocks rather than positions because removing tabs shifts later lines.
      QMap<int, QTextList *> levels;
      for (auto b = first; b.isValid() && b != last.next(); b = b.next()) {
        const auto text = b.text();
        int tabs = 0;
        while (tabs < text.size() && text.at(tabs) == '\t')
          ++tabs;
        const int depth = (b.textList() ? b.textList()->format().indent() : 1) + tabs;
        QTextCursor line(b);
        if (tabs) {
          line.setPosition(b.position() + tabs, QTextCursor::KeepAnchor);
          line.removeSelectedText();
        }
        while (!levels.isEmpty() && levels.lastKey() > depth)
          levels.remove(levels.lastKey());
        if (auto *list = levels.value(depth)) {
          list->add(b);
        } else {
          QTextListFormat format;
          format.setStyle(type);
          format.setIndent(depth);
          levels.insert(depth, line.createList(format));
        }
      }
    }
    c.endEditBlock();
    page->history.setUndoSelection(anchor, position);
    page->reflowLayout();
    page->setFocus();
  }
  QAction *toggle(const QString &name, QKeySequence key,
                  std::function<void(QTextCharFormat &, bool)> change, QToolBar *bar = nullptr) {
    auto *action = (bar ? bar : tools)->addAction(name);
    action->setShortcut(key);
    action->setCheckable(true);
    connect(action, &QAction::triggered, this, [this, change](bool on) {
      const auto c = page->textCursor();
      const auto revision = c.document()->revision();
      formatting.changeText([&](auto &f) { change(f, on); });
      if (c.hasSelection() && c.document()->revision() != revision)
        page->history.setUndoSelection(c.anchor(), c.position());
      syncTools();
      page->setFocus();
    });
    return action;
  }
  void insertLink() {
    auto c = page->textCursor();
    if (Formatting::protectedBlocks(c) || c.hasComplexSelection() ||
        c.selectedText().contains(QChar::ObjectReplacementCharacter) ||
        c.selectedText().contains(QChar::ParagraphSeparator) ||
        formatting.cursorInInlineCode(c))
      return;
    QDialog dialog(this);
    dialog.setWindowTitle("插入链接");
    dialog.resize(500, 160);
    QFormLayout form(&dialog);
    QComboBox kind;
    kind.addItems({"网址", "文件链接", "日记本内页面"});
    form.addRow("类型", &kind);
    QLineEdit address;
    address.setPlaceholderText("https://");
    QPushButton browse("选择文件…");
    auto *targetRow = new QHBoxLayout;
    targetRow->addWidget(&address);
    targetRow->addWidget(&browse);
    form.addRow(targetRow);
    QComboBox pages;
    form.addRow(&pages);
    QLineEdit fragment;
    fragment.setPlaceholderText("标题、段落 ID 或 ^块标识（可选）");
    form.addRow("跳转到", &fragment);
#ifdef Q_OS_WIN
    QCheckBox relative("同一盘符时使用相对路径");
#else
    QCheckBox relative("同一挂载点时使用相对路径");
#endif
    relative.setChecked(preferences().value("relativeFileLinks", true).toBool());
    form.addRow(&relative);
    QDialogButtonBox buttons(QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
    form.addRow(&buttons);
    connect(&buttons, &QDialogButtonBox::accepted, &dialog, &QDialog::accept);
    connect(&buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
    connect(&browse, &QPushButton::clicked, &dialog, [&] {
      const auto file = QFileDialog::getOpenFileName(&dialog, "选择文件", assetDirectory());
      if (!file.isEmpty())
        address.setText(QDir::toNativeSeparators(file));
    });
    auto update = [&](int index) {
      address.setVisible(index != 2);
      address.setPlaceholderText(index == 0 ? "https://" : "文件路径");
      browse.setVisible(index == 1);
      relative.setVisible(index == 1);
      pages.setVisible(index == 2);
      form.setRowVisible(&fragment, index != 0);
      if (index == 2 && !pages.count() && notebookPages)
        notebookPages(pages);
      if (index == 2 && !pages.count())
        pages.setPlaceholderText("没有已保存的公开页面");
      buttons.button(QDialogButtonBox::Ok)->setEnabled(index != 2 || pages.count());
    };
    connect(&kind, &QComboBox::currentIndexChanged, &dialog, update);
    update(0);
    if (dialog.exec() != QDialog::Accepted)
      return;
    auto url = address.text().trimmed();
    QString label = url;
    auto id = fragment.text().trimmed();
    if (kind.currentIndex() == 1) {
      if (url.isEmpty())
        return;
      QString file;
      if (url.startsWith("file:", Qt::CaseInsensitive)) {
        const QUrl local(url);
        file = local.toLocalFile();
        if (id.isEmpty())
          id = local.fragment(QUrl::FullyDecoded);
      } else {
        file = QDir(assetDirectory()).absoluteFilePath(QDir::fromNativeSeparators(url));
        // A file chosen in the picker can itself have '#' in its name.
        const auto hash = url.lastIndexOf('#');
        if (hash > 0 && !QFileInfo::exists(file)) {
          if (id.isEmpty())
            id = QUrl::fromPercentEncoding(url.mid(hash + 1).toUtf8());
          file.truncate(file.lastIndexOf('#'));
        }
      }
      preferences().setValue("relativeFileLinks", relative.isChecked());
      label = QFileInfo(file).fileName();
      url = encodeFileLink(assetDirectory(), file, relative.isChecked());
    } else if (kind.currentIndex() == 2) {
      label = pages.currentText();
      url = encodeFileLink(assetDirectory(), pages.currentData().toString(), true);
    }
    if (url.isEmpty())
      return;
    if (kind.currentIndex() != 0 && !id.isEmpty()) {
      if (id.startsWith('#'))
        id.remove(0, 1);
      if (!id.isEmpty()) {
        QUrl suffix;
        suffix.setFragment(id, QUrl::DecodedMode);
        url += suffix.toString(QUrl::EncodeSpaces).replace('(', "%28").replace(')', "%29").replace("%5E", "^");
      }
    }
    auto old = page->currentCharFormat();
    QTextCharFormat f = old;
    f.setAnchor(true);
    f.setAnchorHref(url);
    f.setFontUnderline(true);
    f.setForeground(page->palette().link());
    c.insertText(c.hasSelection() ? c.selectedText() : label, f);
    page->setTextCursor(c);
    page->setCurrentCharFormat(old);
    page->setFocus();
  }
  static bool literalMarkup(const QTextBlock &block, int offset) {
    QTextCursor at(block);
    at.setPosition(block.position() + offset + 1);
    const auto f = at.charFormat();
    return f.boolProperty(InlineMeta::Escaped) || Markdown::special(f);
  }
  bool typeEmphasis(QTextCursor c, QChar ch) {
    const auto block = c.block();
    const auto text = block.text();
    const int pos = c.positionInBlock();
    int close = pos;
    while (close && text[close - 1] == ch && !literalMarkup(block, close - 1))
      --close;
    const int width = pos - close + 1;
    if (!close || text[close - 1].isSpace() || width > (ch == '*' ? 3 : 2))
      return false;
    // A single closing star cannot consume one half of a double opener.
    // Skip completed inner pairs and never use a literal or code delimiter.
    int open = close;
    while (open > 0) {
      const int end = text.lastIndexOf(ch, open - 1) + 1;
      if (!end)
        return false;
      open = end;
      while (open && text[open - 1] == ch && !literalMarkup(block, open - 1))
        --open;
      if (open == end) {
        --open;
        continue;
      }
      if (end >= close || text[end].isSpace())
        continue;
      if (end - open != width)
        return false;
      if (ch == '_' && open && text[open - 1].isLetterOrNumber())
        return false;
      const int start = block.position() + open;
      const int finish = block.position() + close;
      const auto input = page->currentCharFormat();
      c.insertText(QString(ch), input);
      const int undoPos = c.position();
      c.beginEditBlock();
      c.setPosition(finish, QTextCursor::KeepAnchor);
      c.removeSelectedText();
      c.setPosition(start + width);
      const auto outside = c.charFormat();
      c.setPosition(start, QTextCursor::KeepAnchor);
      c.removeSelectedText();
      c.setPosition(finish - width, QTextCursor::KeepAnchor);
      QTextCharFormat style;
      if (ch == '~')
        style.setFontStrikeOut(true);
      else if (ch == '_')
        style.setFontUnderline(true);
      else {
        if (width >= 2)
          style.setFontWeight(QFont::Bold);
        if (width != 2)
          style.setFontItalic(true);
      }
      QList<QPair<int, int>> ranges;
      Formatting::selectedTextRuns(c, [&](int a, int b, const auto &) {
        ranges.append({a, b});
      });
      for (const auto &[a, b] : ranges) {
        QTextCursor run(block);
        run.setPosition(a);
        run.setPosition(b, QTextCursor::KeepAnchor);
        run.mergeCharFormat(style);
      }
      c.clearSelection();
      c.endEditBlock();
      page->history.setUndoSelection(undoPos, undoPos);
      page->setTextCursor(c);
      page->setCurrentCharFormat(outside);
      page->ensureCursorVisible();
      return true;
    }
    return false;
  }
  static QRegularExpressionMatch blockPrefix(const QString &prefix) {
    static const QRegularExpression marker(
        R"(^(?:#{1,6}|>|---|(?:```|~~~)(?<language>[\w+#.-]*)|(?<tabs>\t*)(?:[-+*]|(?<number>[0-9]{1,9})[.)]))$)");
    return marker.match(prefix);
  }
  static void applyListPrefix(QTextCursor &c, const QRegularExpressionMatch &match) {
    const int tabs = match.capturedLength("tabs");
    const bool ordered = match.hasCaptured("number");
    const auto style = ordered ? QTextListFormat::ListDecimal : QTextListFormat::ListDisc;
    const int start = match.captured("number").toInt();
    const bool paren = ordered && match.captured().endsWith(')');
    const auto previous = c.block().previous();
    auto *list = previous.isValid() ? previous.textList() : nullptr;
    if (list && (list->format().indent() != tabs + 1 || list->format().style() != style ||
                 previous.blockFormat().marker() != QTextBlockFormat::MarkerType::NoMarker))
      list = nullptr;
    if (ordered && list) {
      int first = 1;
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
      first = list->format().start();
#endif
      if (start != first + list->itemNumber(previous) + 1 || paren != (list->format().numberSuffix() == ")"))
        list = nullptr;
    }
    if (list) {
      list->add(c.block());
    } else {
      QTextListFormat format;
      format.setStyle(style);
      format.setIndent(tabs + 1);
      if (paren)
        format.setNumberSuffix(")");
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
      if (ordered)
        format.setStart(start);
#endif
      c.createList(format);
    }
  }
  bool typeBlockPrefix(QTextCursor c) {
    if (page->isReadOnly() || c.hasSelection() || !c.positionInBlock())
      return false;
    const auto first = c.document()->characterAt(c.block().position());
    if (!first.isDigit() && !QStringLiteral("#>-+*`~\t").contains(first))
      return false;
    // The text to the right of the caret is the content, not part of the marker.
    const auto prefix = c.block().text().left(c.positionInBlock());
    const auto match = blockPrefix(prefix);
    if (!match.hasMatch() || !Markdown::bodyLine(c.block()) || Formatting::protectedBlocks(c))
      return false;
    for (int i = 0; i < prefix.size(); ++i)
      if (literalMarkup(c.block(), i))
        return false;
    const bool fence = match.hasCaptured("language");
    if (fence && c.block().text().contains(QChar::ObjectReplacementCharacter))
      return false;
    if (prefix == "---")
      return insertRule(c);
    const int undoPos = c.position();
    c.beginEditBlock();
    c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
    c.removeSelectedText();
    if (match.hasCaptured("tabs")) {
      applyListPrefix(c, match);
      page->setTextCursor(c);
      syncListButtons();
    } else {
      if (fence && !c.atBlockEnd()) {
        // Convert the existing line instead of appending an empty code block.
        c.movePosition(QTextCursor::EndOfBlock);
        c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
      }
      page->setTextCursor(c);
      if (prefix.startsWith('#'))
        heading(prefix.size());
      else
        blockStyle(fence, match.captured("language"));
    }
    c.endEditBlock();
    page->history.setUndoSelection(undoPos, undoPos);
    if (match.hasCaptured("tabs") || prefix.startsWith('#'))
      page->reflowLayout();
    return true;
  }
  bool typeTask(QTextCursor c) {
    static const QRegularExpression taskPrefix(R"(^(\t*)(?:[-*+] )?\[([ xX])$)");
    const auto m = taskPrefix.match(c.block().text().left(c.positionInBlock()));
    if (!m.hasMatch() || (!c.currentList() && !Markdown::bodyLine(c.block())) || Formatting::protectedBlocks(c))
      return false;
    for (int i = m.capturedLength(1); i < c.positionInBlock(); ++i)
      if (literalMarkup(c.block(), i))
        return false;
    using Mark = QTextBlockFormat::MarkerType;
    c.insertText("]");
    const int undoPos = c.position();
    c.beginEditBlock();
    c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
    c.removeSelectedText();
    if (!c.currentList()) {
      QTextListFormat list;
      list.setStyle(QTextListFormat::ListDisc);
      list.setIndent(1 + m.capturedLength(1));
      c.createList(list);
    }
    auto format = c.blockFormat();
    format.setMarker(m.captured(2) == " " ? Mark::Unchecked : Mark::Checked);
    c.setBlockFormat(format);
    c.endEditBlock();
    page->history.setUndoSelection(undoPos, undoPos);
    page->setTextCursor(c);
    applyListMarkerFonts(c.block());
    taskSeparatorPending = true;
    return true;
  }
  bool typePunctuation(QChar ch) {
    auto c = page->textCursor();
    if (page->isReadOnly() || c.hasSelection() || Markdown::code(c.block()) ||
        Markdown::special(page->currentCharFormat()))
      return false;
    if (c.positionInBlock() && c.document()->characterAt(c.position() - 1) == '\\' &&
        !literalMarkup(c.block(), c.positionInBlock() - 1)) {
      auto input = page->currentCharFormat();
      auto literal = input;
      literal.setProperty(InlineMeta::Escaped, true);
      c.beginEditBlock();
      c.deletePreviousChar();
      c.insertText(QString(ch), literal);
      c.endEditBlock();
      page->setTextCursor(c);
      page->setCurrentCharFormat(input);
      return true;
    }
    if (ch == ']')
      return typeTask(c);
    return (ch == '*' || ch == '~' || ch == '_') && typeEmphasis(c, ch);
  }
  bool typeHorizontalRule(const QString &text) {
    auto c = page->textCursor();
    if (page->isReadOnly() || c.hasSelection() || !c.atBlockEnd() ||
        c.positionInBlock() + text.size() != 3 || c.block().text() + text != "---" ||
        !Markdown::bodyLine(c.block()) || Markdown::special(page->currentCharFormat()))
      return false;
    for (auto it = c.block().begin(); !it.atEnd(); ++it)
      if (Markdown::special(it.fragment().charFormat()) ||
          it.fragment().charFormat().boolProperty(InlineMeta::Escaped))
        return false;

    // Keep the literal line one undo away from the automatic conversion.
    if (!page->insertTextWithScriptFonts(text))
      page->insertPlainText(text);
    return insertRule(page->textCursor());
  }
  bool insertRule(QTextCursor c) {
    const int end = c.position();
    auto rule = Markdown::standardParagraphFormat(page->document());
    const auto body = c.atBlockEnd() ? rule : c.blockFormat();
    rule.setProperty(QTextFormat::BlockTrailingHorizontalRulerWidth,
                     QTextLength(QTextLength::PercentageLength, 100));
    c.beginEditBlock();
    c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
    c.removeSelectedText();
    c.setBlockFormat(rule);
    c.insertBlock(body, QTextCharFormat());
    c.endEditBlock();
    page->history.setUndoSelection(end, end);
    page->setTextCursor(c);
    page->reflowLayout();
    page->ensureCursorVisible();
    return true;
  }
  bool typeDelimiter(const QString &text) {
    const bool afterTask = std::exchange(taskSeparatorPending, false);
    if (delimiter.isEmpty() && text.size() == 1 && QStringLiteral("\\`$*~_[]-+#.>)").contains(text[0]) &&
        typePunctuation(text[0]))
      return true;
    if (delimiter.isEmpty() && text == " ") {
      const auto c = page->textCursor();
      if (typeBlockPrefix(c))
        return true;
      if (!c.hasSelection() && c.currentList() && c.atBlockStart() && (afterTask || c.atBlockEnd()) &&
          c.blockFormat().marker() != QTextBlockFormat::MarkerType::NoMarker)
        return true;
    }
    if (delimiter.isEmpty() && text != "`" && text != "$")
      return text.startsWith('-') && typeHorizontalRule(text);
    auto c = page->textCursor();
    if (page->isReadOnly() || c.hasSelection() || text.isEmpty() || !text.front().isPrint()) {
      delimiter.clear();
      return false;
    }
    const bool block = Markdown::code(c.block());
    const bool inCode = page->currentCharFormat().fontFixedPitch();
    const auto left = c.block().text().left(c.positionInBlock());
    if (c.position() != delimiterEnd || !left.endsWith(delimiter))
      delimiter.clear();
    const auto pending = std::exchange(delimiter, {});
    auto original = std::exchange(beforeDelimiter, {});
    auto consume = [&] {
      c.setPosition(c.position() - pending.size(), QTextCursor::KeepAnchor);
      c.removeSelectedText();
      page->setTextCursor(c);
      // An incomplete delimiter is ordinary editable text. Once resolved,
      // neither cancelling nor undoing the object may bring it back.
      page->history.resume(page, std::move(original), false);
    };
    const bool tick = text == "`";
    const bool dollar = text == "$";
    if (inCode && !block) {
      if (tick) {
        for (const auto &range : Formatting::inlineCodeRanges(c.block()))
          if (range.second == c.position()) {
            exitInlineCode();
            return true;
          }
      }
      return false;
    }
    if (block && (!tick || !c.atBlockEnd() || Markdown::sameCodeBlock(c.block(), c.block().next())))
      return false;
    if (!block && pending == "`" && !tick) {
      auto format = page->currentCharFormat();
      consume();
      c.beginEditBlock();
      rememberInlineBase(format);
      format.setFontFixedPitch(true);
      format.setFontFamilies({codeFontFamily()});
      c.insertText(text, format);
      c.endEditBlock();
      page->setTextCursor(c);
      page->applyMonoMetrics(c.block());
      return true;
    }
    if (!block && pending == "$" && !Formatting::protectedBlocks(c)) {
      const auto format = page->currentCharFormat();
      consume();
      page->setCurrentCharFormat(format);
      insertFormula(dollar, dollar ? QStringLiteral("") : text);
      return true;
    }
    if ((!tick && !dollar) || (!block && Markdown::special(page->currentCharFormat())))
      return false;
    int slash = left.size();
    while (slash && left.at(slash - 1) == '\\')
      --slash;
    if ((left.size() - slash) % 2)
      return false;
    if (tick && pending == "``" && (block || !c.currentTable())) {
      // Before existing text, wait for a space so a language can follow the fence.
      if (!block && left == pending && !c.atBlockEnd())
        return false;
      consume();
      c.beginEditBlock();
      if (block && c.atBlockStart() && Markdown::sameCodeBlock(c.block(), c.block().previous()))
        c.deletePreviousChar();
      page->setTextCursor(c);
      if (block)
        exitCode();
      else
        blockStyle(true);
      c.endEditBlock();
      return true;
    }
    // The first delimiter is real text until the next keystroke resolves it.
    // Suppress the code editor's ordinary paired-backtick completion here.
    if (!tick || pending != "`")
      original = page->history.snapshot();
    if (!page->insertTextWithScriptFonts(text)) {
      c.insertText(text, Markdown::textFormat(page->currentCharFormat()));
      page->setTextCursor(c);
    }
    beforeDelimiter = std::move(original);
    delimiter = tick && pending == "`" ? QStringLiteral("``") : text;
    delimiterEnd = page->textCursor().position();
    return true;
  }
  bool commitMarkup(QObject *target, QInputMethodEvent *event) {
    const auto text = event->commitString();
    if (text.isEmpty() || !event->preeditString().isEmpty() ||
        event->replacementLength() || event->replacementStart())
      return false;
    const bool math = target == formulaPanel->input;
    const auto cursor = math ? formulaPanel->input->textCursor() : page->textCursor();
    if (cursor.hasSelection() || page->isReadOnly())
      return false;
    // An IME can commit the whole marker and its space in one event.
    if (!math && text.size() > 1 && text.contains(' ') &&
        Markdown::bodyLine(cursor.block()) && !Markdown::special(page->currentCharFormat())) {
      const auto space = text.indexOf(' ');
      const auto prefix = cursor.block().text().left(cursor.positionInBlock()) + text.left(space);
      if (blockPrefix(prefix).hasMatch()) {
        for (const auto &part : {text.left(space), QStringLiteral(" "), text.mid(space + 1)}) {
          if (part.isEmpty())
            continue;
          QInputMethodEvent input;
          input.setCommitString(part);
          QApplication::sendEvent(page, &input);
        }
        return true;
      }
    }
    // Some IMEs deliver a whole opening fence or a delimiter together
    // with the first word. Keep ordinary text runs in one IME transaction.
    const auto split = [math](QChar ch) {
      return ch == '$' || (!math && QStringLiteral("`*~_[]\\").contains(ch));
    };
    if (text.size() > 1 && std::any_of(text.cbegin(), text.cend(), split)) {
      for (qsizetype i = 0; i < text.size();) {
        auto end = i + 1;
        if (!split(text[i]) && !(i && text[i-1] == ']' && text[i] == ' '))
          while (end < text.size() && !split(text[end]))
            ++end;
        QInputMethodEvent part;
        part.setCommitString(text.mid(i, end - i));
        QApplication::sendEvent(editingFormula() ? static_cast<QWidget *>(formulaPanel->input) : page, &part);
        i = end;
      }
      return true;
    }
    if (math)
      return text == "$" && formulaPanel->input->closeDelimiter();
    return typeDelimiter(text);
  }
  bool followPressedLink(QMouseEvent *mouse) {
    const auto pressed = std::exchange(pressedLink, {});
    if (pressed.isEmpty() || mouse->modifiers() != Qt::NoModifier || page->textCursor().hasSelection() ||
        page->anchorAt(mouse->position().toPoint()) != pressed)
      return false;
    mouseOrigin.reset();
    if (activateLink)
      activateLink(pressed);
    return true;
  }
  bool eventFilter(QObject *object, QEvent *event) override {
    if ((object == page->viewport() || object == source->viewport() ||
         (formulaPanel && object == formulaPanel->input->viewport())) &&
        middleZoom(static_cast<QWidget *>(object), event))
      return true;
    if (object == page->viewport() || object == source->viewport()) {
      if (event->type() == QEvent::MouseButtonPress || event->type() == QEvent::MouseButtonDblClick) {
        const auto *mouse = static_cast<QMouseEvent *>(event);
        mouseOrigin.reset();
        clickPoint.reset();
        if (event->type() == QEvent::MouseButtonPress && mouse->button() == Qt::LeftButton &&
            !(mouse->modifiers() & ~Qt::ShiftModifier)) {
          mouseOrigin = viewPosition();
          clickPoint = mouse->globalPosition();
        }
      } else if (event->type() == QEvent::MouseMove && clickPoint) {
        // A small tremor across a glyph midpoint must not start a selection.
        // Once dragging, allow fine adjustments all the way back to the anchor.
        const auto *mouse = static_cast<QMouseEvent *>(event);
        if (mouse->buttons() == Qt::LeftButton &&
            (mouse->globalPosition() - *clickPoint).manhattanLength() < 3)
          return true;
        clickPoint.reset();
      } else if (event->type() == QEvent::MouseButtonRelease) {
        const auto *mouse = static_cast<QMouseEvent *>(event);
        // A drag stays a drag even if the selection collapses again, or
        // another copy of the same URL lies under the release point.
        if (mouse->button() == Qt::LeftButton &&
            (!clickPoint || (mouse->globalPosition() - *clickPoint).manhattanLength() >= 3)) {
          pressedLink.clear();
          source->cancelLinkPress();
          if (!controlLink.href.isEmpty()) {
            controlLink = {};
            clickPoint.reset();
            return true;
          }
        }
        clickPoint.reset();
      }
      // Qt replaces the second press with a double-click. Keep link activation
      // on release, including the normal drag and modifier checks.
      if (event->type() == QEvent::MouseButtonDblClick) {
        const auto *mouse = static_cast<QMouseEvent *>(event);
        const auto pos = mouse->position().toPoint();
        const bool rich = object == page->viewport();
        const bool follow = mouse->modifiers().testFlag(Qt::ControlModifier) ||
            (mouse->modifiers() == Qt::NoModifier &&
             (rich ? page->linkPage || !linksRequireCtrl() : source->singleClickLinks()));
        if (mouse->button() == Qt::LeftButton && follow &&
            !(rich ? page->anchorAt(pos) : source->linkAt(pos).href).isEmpty()) {
          QMouseEvent press(QEvent::MouseButtonPress, mouse->position(), mouse->scenePosition(),
                            mouse->globalPosition(), mouse->button(), mouse->buttons(),
                            mouse->modifiers(), mouse->pointingDevice());
          QApplication::sendEvent(object, &press);
          return true;
        }
      }
      if (event->type() == QEvent::MouseMove) {
        const auto *mouse = static_cast<QMouseEvent *>(event);
        const auto pos = mouse->position().toPoint();
        const auto href = mouse->buttons() ? QString()
            : object == page->viewport() ? page->anchorAt(pos) : source->linkAt(pos).href;
        office->showLinkLocation(!href.isEmpty() && linkLocation ? linkLocation(href) : href);
        if (!href.isEmpty() && object == source->viewport() &&
            mouse->modifiers() == Qt::NoModifier && source->singleClickLinks()) {
          source->viewport()->setCursor(Qt::PointingHandCursor);
          return true;
        }
      } else if (event->type() == QEvent::Leave || event->type() == QEvent::Hide) {
        office->showLinkLocation({});
      }
    }
    if (event->type() == QEvent::Paint && blockCaret) {
      if (object == page->viewport())
        updateCaret(page);
      else if (object == source->viewport())
        updateCaret(source);
      else if (formulaPanel && object == formulaPanel->input->viewport())
        updateCaret(formulaPanel->input);
    }
    if ((object == page || object == source) &&
        (event->type() == QEvent::KeyPress || event->type() == QEvent::KeyRelease)) {
      const auto *key = static_cast<QKeyEvent *>(event);
      const int k = key->key();
      if (!key->isAutoRepeat() && !(key->modifiers() & (Qt::AltModifier | Qt::MetaModifier)) &&
          (k == Qt::Key_Home || k == Qt::Key_End || k == Qt::Key_PageUp || k == Qt::Key_PageDown ||
           k == Qt::Key_Left || k == Qt::Key_Right || k == Qt::Key_Up || k == Qt::Key_Down)) {
        if (event->type() == QEvent::KeyPress)
          keyOrigin = viewPosition();
        else
          finishCursorMove(keyOrigin);
      }
    }
    if (office->overwriteAction) {
      if (object == page && handleCaret(page, event))
        return true;
      if (object == source && handleCaret(source, event))
        return true;
      if (formulaPanel && object == formulaPanel->input && handleCaret(formulaPanel->input, event))
        return true;
      if (formulaPanel && object == formulaPanel->input->viewport())
        return false;
    }
    if (formulaPanel && !formulaPanel->isHidden() && object == page->viewport()) {
      if (event->type() == QEvent::Resize)
        QTimer::singleShot(0, formulaPanel, [this] { formulaPanel->place(); });
      if ((event->type() == QEvent::MouseButtonPress ||
           event->type() == QEvent::MouseButtonDblClick) &&
          !finishFormula(true, false, false))
        return true;
    }
    if (event->type() == QEvent::InputMethod && !page->isReadOnly() && formulaPanel &&
        (object == page || object == formulaPanel->input)) {
      auto *ime = static_cast<QInputMethodEvent *>(event);
      if (commitMarkup(object, ime)) {
        ime->accept();
        return true;
      }
    }
    if (event->type() == QEvent::KeyPress) {
      auto *key = static_cast<QKeyEvent *>(event);
      const bool target =
          object == page || object == page->viewport() ||
          object == source || object == source->viewport();
      const auto mods = key->modifiers() & ~Qt::KeypadModifier;
      if ((target || (formulaPanel && object == formulaPanel->input)) &&
          mods == Qt::AltModifier && key->key() == Qt::Key_Z) {
        office->wrapAction->trigger();
        return true;
      }
      if (target && mods == Qt::ControlModifier &&
          (key->key() == Qt::Key_F || key->key() == Qt::Key_H)) {
        if (!key->isAutoRepeat())
          office->toggleSearch(key->key() == Qt::Key_H);
        return true;
      }
    }
    if (grammarCheck && event->type() == QEvent::ToolTip && object == page->viewport()) {
      auto *help = static_cast<QHelpEvent *>(event);
      const int pos = page->cursorForPosition(help->pos()).position();
      for (const auto &issue : grammarIssues) {
        if (pos >= issue.start && pos < issue.end) {
          QToolTip::showText(help->globalPos(), issue.message, page->viewport());
          return true;
        }
      }
      QToolTip::hideText();
      return true;
    }
    if (object == page->viewport() && !page->isReadOnly() && !office->paintingSelection() &&
        event->type() == QEvent::MouseButtonDblClick) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      if (mouse->button() != Qt::LeftButton || mouse->modifiers() != Qt::NoModifier)
        return false;
      auto c = page->objectAt(mouse->position().toPoint());
      if (!c.isNull()) {
        if (FormulaMeta::isFormula(c.charFormat())) {
          editFormula(c);
          return true;
        }
        formatting.picture({}, c);
        page->reflowLayout();
        return true;
      }
    }
    if (event->type() == QEvent::NativeGesture) {
      const bool viewTarget =
          object == page || object == page->viewport() ||
          object == source || object == source->viewport();
      auto *gesture = static_cast<QNativeGestureEvent *>(event);
      if (viewTarget && gesture->gestureType() == Qt::ZoomNativeGesture) {
        qreal value = gesture->value();
        const qreal delta =
            qAbs(value) > 0.5 ? std::log(qMax<qreal>(0.01, value)) : value;
        applyPinchDelta(delta);
        gesture->accept();
        return true;
      }
      if (gesture->gestureType() == Qt::BeginNativeGesture ||
          gesture->gestureType() == Qt::EndNativeGesture) {
        pinchAccumulator = 0.0;
      }
    }
    if (event->type() == QEvent::Gesture) {
      const bool viewTarget =
          object == page || object == page->viewport() ||
          object == source || object == source->viewport();
      auto *gestureEvent = static_cast<QGestureEvent *>(event);
      for (QGesture *gesture : gestureEvent->gestures()) {
        if (!viewTarget || gesture->gestureType() != Qt::PinchGesture)
          continue;
        auto *pinch = static_cast<QPinchGesture *>(gesture);
        if (pinch->state() == Qt::GestureFinished ||
            pinch->state() == Qt::GestureCanceled) {
          pinchAccumulator = 0.0;
        } else if (pinch->changeFlags() & QPinchGesture::ScaleFactorChanged) {
          const qreal factor = pinch->scaleFactor();
          if (factor > 0.0)
            applyPinchDelta(std::log(factor));
        }
        gestureEvent->accept(pinch);
        return true;
      }
    }
    if (event->type() == QEvent::Wheel) {
      auto *wheel = static_cast<QWheelEvent *>(event);
      if (wheel->modifiers().testFlag(Qt::ControlModifier)) {
        wheelDelta += wheel->angleDelta().y();
        if (int count = wheelDelta / 120) {
          zoom(viewSteps() + count);
          wheelDelta %= 120;
        }
        wheel->accept();
        return true;
      }
    }
    if ((object == page->viewport() || object == source->viewport()) &&
        (event->type() == QEvent::MouseButtonPress || event->type() == QEvent::MouseButtonRelease)) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      if (mouse->button() == Qt::LeftButton) {
        const bool control = mouse->modifiers().testFlag(Qt::ControlModifier);
        const bool rich = object == page->viewport();
        const auto pos = mouse->position().toPoint();
        auto target = [&] {
          return rich ? MarkdownSourceEdit::Link{page->anchorAt(pos)} : source->linkAt(pos);
        };
        if (event->type() == QEvent::MouseButtonPress) {
          pressedLink = rich && mouse->modifiers() == Qt::NoModifier && (page->linkPage || !linksRequireCtrl())
                            ? page->anchorAt(pos) : QString();
          controlLink = control ? target() : MarkdownSourceEdit::Link{};
          if (!controlLink.href.isEmpty())
            clickPoint = mouse->globalPosition();
          return !controlLink.href.isEmpty();
        }
        // A captured press owns its release even when Ctrl was released
        // early or the pointer left the link. Never rebrush the old selection.
        if (!controlLink.href.isEmpty()) {
          const auto pressed = std::exchange(controlLink, {});
          const auto hit = target();
          if (control && hit.href == pressed.href && hit.image == pressed.image) {
            if (!rich)
              source->follow(hit);
            else if (activateLink)
              activateLink(hit.href);
          }
          return true;
        }
      }
    }
    if (object == source->viewport() && event->type() == QEvent::ContextMenu) {
      auto *contextEvent = static_cast<QContextMenuEvent *>(event);
      QMenu menu(this);
      menu.addAction("撤销", this, [this] { sourceHistory.step(source, false); })
          ->setEnabled(!source->isReadOnly() && sourceHistory.canUndo());
      menu.addAction("重做", this, [this] { sourceHistory.step(source, true); })
          ->setEnabled(!source->isReadOnly() && sourceHistory.canRedo());
      menu.addSeparator();
      const bool selected = source->textCursor().hasSelection();
      menu.addAction("剪切", source, [this] { source->cutSource(); })->setEnabled(selected && !source->isReadOnly());
      menu.addAction("复制", source, &QPlainTextEdit::copy)->setEnabled(selected);
      menu.addAction("复制为纯文本", source, [this] { source->copySelection(false); })->setEnabled(selected);
      const bool paste = !source->isReadOnly() && source->canPaste();
      menu.addAction("粘贴", source, &QPlainTextEdit::paste)->setEnabled(paste);
      menu.addAction("粘贴为纯文本", source, [this] { source->pasteSelection(false); })->setEnabled(paste);
      menu.addAction("全选", source, &QPlainTextEdit::selectAll);
      const auto image = sourceImageFile(source->imageAt(contextEvent->pos()));
      if (!image.isEmpty()) {
        menu.addSeparator();
        menu.addAction("复制图片", this, [image] {
          const auto pixels = ImageFiles::read(image);
          if (!pixels.isNull())
            QApplication::clipboard()->setImage(pixels);
        });
        page->addImageFileActions(menu, image);
      }
      menu.addSeparator();
      menu.addAction(formatAll);
      menu.addAction(formatSelection);
      menu.addAction("格式化为 Markdown", this, &Editor::formatSourceAsMarkdown)
          ->setEnabled(selected && !source->isReadOnly());
      menu.exec(contextEvent->globalPos());
      return true;
    }
    if (page->isReadOnly())
      return false;
    if (object == source && event->type() == QEvent::KeyPress) {
      auto *key = static_cast<QKeyEvent *>(event);
      const auto mods = key->modifiers() & ~Qt::KeypadModifier;
      if (key->matches(QKeySequence::Cut) && source->removeStyledText(true))
        return true;
      if (mods == Qt::NoModifier && (key->key() == Qt::Key_Delete || key->key() == Qt::Key_Backspace) &&
          source->removeStyledText(false, key->key() == Qt::Key_Backspace))
        return true;
      if (key->key() == Qt::Key_V && mods == Qt::ControlModifier) {
        source->pasteSelection(preferences().value("pasteRichByDefault", true).toBool());
        return true;
      }
      if ((key->key() == Qt::Key_Z || key->key() == Qt::Key_Y) &&
          (mods == Qt::ControlModifier ||
           (mods == (Qt::ControlModifier | Qt::ShiftModifier) &&
            key->key() == Qt::Key_Z))) {
        const bool redo =
            key->key() == Qt::Key_Y ||
            (mods & Qt::ShiftModifier);
        sourceHistory.step(source, redo);
        return true;
      }
    }
    if (object != page || event->type() != QEvent::KeyPress)
      return false;
    auto *key = static_cast<QKeyEvent *>(event);
    const auto mods = key->modifiers() & ~Qt::KeypadModifier;
    if (mods == Qt::NoModifier && (key->key() == Qt::Key_Left || key->key() == Qt::Key_Right) &&
        !page->textCursor().hasSelection() && !page->isReadOnly()) {
      const bool fromRight = key->key() == Qt::Key_Left;
      auto cursor = page->textCursor();
      const int pos = cursor.position() - int(fromRight);
      if (pos >= 0 && page->document()->characterAt(pos) == QChar::ObjectReplacementCharacter) {
        cursor.setPosition(pos);
        cursor.setPosition(pos + 1, QTextCursor::KeepAnchor);
        if (FormulaMeta::isFormula(cursor.charFormat())) {
          delimiter.clear();
          editFormula(cursor, fromRight);
          return true;
        }
      }
    }
    if (key->key() != Qt::Key_Shift && key->key() != Qt::Key_CapsLock) {
      if (mods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier))
        delimiter.clear();
      // A compose key can carry no text before the IME commits the word.
      else if (!key->text().isEmpty() && typeDelimiter(key->text()))
        return true;
    }
    if ((key->key() == Qt::Key_Return || key->key() == Qt::Key_Enter) &&
        key->modifiers().testFlag(Qt::ControlModifier) && Markdown::code(page->textCursor().block())) {
      exitCode();
      return true;
    }
    return false;
  }

public:
  bool isReadOnly() const { return page->isReadOnly(); }
  void setReadOnly(bool on) {
    if (isReadOnly() == on)
      return;
    page->setReadOnly(on);
    source->setReadOnly(on);
    lineEndings->setEnabled(!on);
    formatButton->setEnabled(!on);
    formatAll->setEnabled(!on);
    formatSelection->setEnabled(!on && source->textCursor().hasSelection());
    office->updateWriteAccess();
    page->history.changed();
    updateContext();
  }
  std::function<void(const QString &, const QString &)> edited;
  std::function<void()> touched;
  std::function<void()> openMarkdown;
  std::function<void()> newMarkdown;
  std::function<void(const QString &)> activateLink;
  std::function<void(QComboBox &)> notebookPages;
  std::function<QString(const QString &)> linkLocation;
  const Office::FileActions &fileActions() const { return office->files; }
  void addModeIndicators(QHBoxLayout *layout) {
    auto add = [layout](const QString &name) {
      auto *button = new QToolButton;
      button->setText(name);
      button->setToolTip("点击退出" + name);
      button->setAutoRaise(true);
      button->setFocusPolicy(Qt::NoFocus);
      button->hide();
      layout->addWidget(button);
      return button;
    };
    auto *raw = add("源码");
    connect(raw, &QToolButton::clicked, this, [this] { showSource(false); });
    connect(pages, &QStackedWidget::currentChanged, raw, [this, raw] { raw->setVisible(inSource()); });
    auto *overwrite = add("改写模式");
    connect(overwrite, &QToolButton::clicked, office->overwriteAction, &QAction::trigger);
    connect(office->overwriteAction, &QAction::changed, overwrite, [this, overwrite] {
      overwrite->setVisible(office->overwriteAction->isEnabled() && office->overwriteAction->isChecked());
    });
    layout->addWidget(office->painterModeButton());
  }
  void setPrivateView(bool on) { office->setPrivateView(on); }
  bool crossFileSearchOpen() const { return office->crossFileSearchOpen(); }
  void setupFileSearch(std::function<QString()> entryId, std::function<QString()> entryName,
                       std::function<bool()> entryPrivate,
                       std::function<Office::FileResult(const Office::FileSearch &)> scan) {
    office->currentEntryId = [this, entryId] { return editingFormula() ? QString() : entryId(); };
    office->currentEntryName = std::move(entryName);
    office->currentEntryPrivate = std::move(entryPrivate);
    office->searchFiles = std::move(scan);
  }
  bool containsMatch(const QString &body, const QString &rich, const Office::FileSearch &query) {
    if (!query.pattern.mayOccurIn(body, rich))
      return false;
    auto normalized = RawCode::normalized(body);
    QTextDocument preview;
    preview.setLayoutEnabled(false);
    if (inSource()) {
      if (!rich.isEmpty() && (page->pureMarkdown || normalized.isEmpty()) &&
          importBody(&preview, normalized, rich, true))
        normalized = Markdown::write(&preview, page->pureMarkdown);
      preview.setPlainText(longText(normalized) ? normalized : SourceFormat::format(normalized));
    } else {
      importBody(&preview, normalized, rich, true);
    }
    return !query.pattern.find(&preview, 0).isNull();
  }
  void setupOpenMarkdown(std::function<void()> open, std::function<bool(const QString &)> allowed) {
    openMarkdown = std::move(open);
    office->canOpenDocument = std::move(allowed);
  }
  void setupNewMarkdown(std::function<void()> create) {
    newMarkdown = std::move(create);
  }
  QMenuBar *takeMenuBar() {
    QMenuBar *bar = office->menuWidget();
    office->setParent(this);
    office->hide();
    return bar;
  }
  void setupResetLayout(std::function<void()> reset) {
    office->resetLayout = std::move(reset);
  }
  void setupDataLocation(std::function<bool(const QString &)> choose) {
    office->chooseDataLocation = std::move(choose);
  }
  void resetLayoutState() {
    outlineRequested = false;
    preferences().setValue(navigationKey(), false);
    setOutlinePaneVisible(false);
  }
  static constexpr QSize sidebarButtonSize{22, 22};
  QToolBar *addSidebarHeader(QVBoxLayout *panel, const QString &closeTip,
                             const std::function<void()> &onClose) {
    auto *header = new QHBoxLayout;
    header->setSpacing(0);
    auto *bar = new QToolBar;
    bar->setIconSize({16, 16});
    bar->setFixedHeight(43);
    bar->setStyleSheet("QToolBar {border:none; padding: 0 1px; spacing:0px;}");
    header->addWidget(bar, 1);
    auto *close = new QToolButton;
    close->setIcon(icon("M6 6l12 12M18 6L6 18"));
    close->setIconSize(bar->iconSize());
    close->setAutoRaise(true);
    close->setToolTip(closeTip);
    close->setAccessibleName(closeTip);
    header->addWidget(close);
    connect(close, &QToolButton::clicked, this, onClose);
    panel->addLayout(header);
    return bar;
  }
  std::function<void(bool)> outlineToggled;
  int requestedOutlineWidth() const {
    return outlineRequested ? qMax(navPane->minimumWidth(), savedOutlineWidth) + 4 : 0;
  }
  void applyOutlineWidth() {
    if (!outlineSplit || !navPane || !navPane->isVisible())
      return;
    int total = outlineSplit->width();
    if (total <= 10)
      total = navPane->width() + pages->width();
    if (total <= 10)
      total = 1000;
    const int width = qBound(80, savedOutlineWidth, qMax(80, total - 160));
    outlineSplit->setSizes({width, qMax(100, total - width)});
    outlineSelectionTimer.start();
  }
  void restoreOutline(bool fileMode) {
    fileOutline = fileMode;
    savedOutlineWidth = qBound(80, preferences().value(outlineWidthKey(), 180).toInt(), 1200);
    outlineRequested = preferences().value(navigationKey(), fileMode).toBool();
    setOutlinePaneVisible(outlineRequested);
  }
  void setPureMarkdownMode(bool on) {
    if (office)
      office->setPureMarkdownMode(on);
  }
  void setLinkPage(bool on) {
    page->linkPage = source->linkPage = on;
    if (!on && page->viewport()->cursor().shape() == Qt::PointingHandCursor)
      page->viewport()->setCursor(Qt::IBeamCursor);
  }
  void setFileLayout(bool standalone) {
    standaloneFile = standalone;
    layout()->setContentsMargins(standalone ? QMargins(10, 8, 10, 10) : QMargins());
    // palette(base) in a stylesheet reads the desktop, not the paper.
    page->setStyleSheet(standalone ? "QTextEdit { border: 1px solid #b4b4b4; }" : "");
    source->setStyleSheet(standalone ? "QPlainTextEdit { border: 1px solid #b4b4b4; }" : "");
    page->setFrameStyle(standalone ? int(QFrame::StyledPanel) | QFrame::Sunken : QFrame::NoFrame);
  }
  bool inSource() const { return pages->currentWidget() == source; }
  bool importWebPage(QUrl url, QString &error) {
    if (!isEnabled() || page->isReadOnly() || editingFormula()) {
      error = "请先选择可编辑的正文。";
      return false;
    }
    constexpr qint64 limit = 32LL << 20;
    QByteArray bytes, charset;
    error = "无法读取网页：" + url.toDisplayString();
    if (url.isLocalFile()) {
      QFile file(url.toLocalFile());
      if (!file.open(QIODevice::ReadOnly) || file.size() > limit)
        return false;
      bytes = file.read(limit + 1);
    } else if ((url.scheme() == "https" || url.scheme() == "http") && !url.host().isEmpty()) {
      QNetworkAccessManager manager;
      auto request = WritingPage::imageRequest(url);
      request.setTransferTimeout(15000);
      auto *reply = manager.get(request);
      QEventLoop loop;
      QProgressDialog progress("正在读取网页…", "取消", 0, 0, this);
      progress.setWindowModality(Qt::WindowModal);
      progress.setMinimumDuration(0);
      progress.setValue(0);
      connect(&progress, &QProgressDialog::canceled, reply, &QNetworkReply::abort);
      connect(reply, &QNetworkReply::readyRead, reply, [reply] {
        if (reply->bytesAvailable() > limit)
          reply->abort();
      });
      connect(reply, &QNetworkReply::finished, &loop, &QEventLoop::quit);
      QTimer::singleShot(30000, reply, &QNetworkReply::abort);
      if (!reply->isFinished())
        loop.exec();
      if (progress.wasCanceled()) {
        error.clear();
        return false;
      }
      if (reply->error() != QNetworkReply::NoError) {
        error = reply->errorString();
        return false;
      }
      url = reply->url();
      const auto type = reply->rawHeader("Content-Type");
      const auto media = type.split(';').first().trimmed().toLower();
      if (!media.isEmpty() && media != "text/html" && media != "application/xhtml+xml" &&
          media != "text/plain") {
        error = "网址返回的不是 HTML 网页。";
        return false;
      }
      bytes = reply->readAll();
      static const QRegularExpression encoding("charset\\s*=\\s*['\"]?([a-z0-9._-]+)",
                                                QRegularExpression::CaseInsensitiveOption);
      charset = encoding.match(QString::fromLatin1(type)).captured(1).toLatin1();
    }
    if (bytes.isEmpty() || bytes.size() > limit)
      return false;
    auto decoder = charset.isEmpty() ? QStringDecoder::decoderForHtml(bytes) : QStringDecoder(charset);
    const QString html = decoder.isValid() ? QString(decoder(bytes)) : QString::fromUtf8(bytes);
    if (html.trimmed().isEmpty() || html.contains(QChar::Null) ||
        (!html.contains("<img", Qt::CaseInsensitive) && page->htmlVisibleText(html).isEmpty())) {
      error = "网页中没有可复制的内容。";
      return false;
    }
    if (inSource()) {
      QTextDocument fragment;
      QMimeData mime;
      fragment.setBaseUrl(page->clipboardBase(html, &mime, url));
      fragment.setHtml(WritingPage::webImages(html));
      WritingPage::normalizeWebLinks(fragment, true);
      page->preparePastedImages(fragment);
      splitHeadingImages(&fragment);
      source->insertPlainText(Markdown::write(&fragment, true));
    } else {
      QMimeData mime;
      mime.setHtml(html);
      page->pasteMime(&mime, WritingPage::Paste::Rich, url);
    }
    error.clear();
    return true;
  }
  void showSource(bool on) { sourceMode->setChecked(on); }
  QAction *outlineAction() const { return office->navAction; }
  bool outlineVisible() const { return !navPane->isHidden(); }
  void setOutlinePaneVisible(bool visible) {
    office->navAction->setChecked(visible);
    office->navAction->setToolTip(visible ? "隐藏大纲窗口 (F12)" : "显示大纲窗口 (F12)");
    navPane->setVisible(visible);
    if (outlineSplit)
      outlineSplit->setHandleWidth(visible ? 4 : 0);
    if (visible)
      outlineWidthTimer.start(0);
    else
      outlineWidthTimer.stop();
  }
  QList<QToolBar *> toolbars() const { return office->toolbars(); }
  QList<QToolBar *> contextToolbars() const {
    return office->contextToolbars();
  }
  void syncToolbarChecks() { office->syncToolbarChecks(); }
  void refreshContext() { updateContext(); }
  explicit Editor() {
    outlineWidthTimer.setSingleShot(true);
    connect(&outlineWidthTimer, &QTimer::timeout, this, &Editor::applyOutlineWidth);
    page->pureMarkdown = preferences().value("pureMarkdown", false).toBool();
    grammarCheck = preferences().value("grammarCheck", false).toBool();
    if (qApp)
      qApp->setProperty("guidanceCodeFont", codeFontFamily());
    QFont codeFont = ::codeFont();
    sourceBaseSize = codeFont.pointSizeF() > 0 ? codeFont.pointSizeF() : 11.0;
    codeFont.setFixedPitch(true);
    codeFont.setStyleHint(QFont::Monospace);
    source->setFont(codeFont);
    source->document()->setDefaultFont(codeFont);
    source->setLineNumbersCurrentLineColor(QColor("#245da4"));
    source->highlighter()->setSourceContrast(true);
    source->setLineNumbersOtherLineColor(QColor("#505967"));
    source->setLineNumberEnabled(preferences().value("sourceLineNumbers", true).toBool());
    auto *layout = new QVBoxLayout(this);
    layout->setContentsMargins(0, 0, 0, 0);
    layout->setSpacing(0);
    tools->setIconSize({17, 17});
    tools->setToolButtonStyle(Qt::ToolButtonIconOnly);
    auto *bar = new QToolBar;
    auto *smaller = new QToolButton;
    auto *larger = new QToolButton;
    auto *reset = new QToolButton;
    reset->setObjectName("zoomReset");
    reset->setIcon(icon("M4 10a8 8 0 1 1 1 7M4 4v6h6"));
    reset->setToolTip("恢复 100% (Ctrl+0)");
    smaller->setIcon(icon("M5 12h14"));
    larger->setIcon(icon("M5 12h14M12 5v14"));
    smaller->setToolTip("缩小 (Ctrl+-)");
    larger->setToolTip("放大 (Ctrl++)");
    scale->setObjectName("zoomPercent");
    scale->apply = [this](int percent) { zoom(viewBaseSize() * (percent / 100.0 - 1)); };
    scale->returnFocus = [this] { pages->currentWidget()->setFocus(); };
    scale->setText("100%");
    scale->setFixedHeight(22);
    for (auto *button : {smaller, larger, reset}) {
      button->setAutoRaise(true);
      button->setFocusPolicy(Qt::NoFocus);
      button->setFixedHeight(22);
      bar->addWidget(button);
      if (button == smaller)
        bar->addWidget(scale);
    }
    connect(smaller, &QToolButton::clicked, this,
            [this] { zoom(viewSteps() - 1); });
    connect(larger, &QToolButton::clicked, this,
            [this] { zoom(viewSteps() + 1); });
    connect(reset, &QToolButton::clicked, this, [this] { zoom(0); });
    addAction("放大", QKeySequence("Ctrl++"), larger, &QToolButton::click)
        ->setShortcuts({QKeySequence("Ctrl++"), QKeySequence("Ctrl+="),
                        QKeySequence("Ctrl+Shift+=")});
    addAction("缩小", QKeySequence("Ctrl+-"), smaller, &QToolButton::click)
        ->setShortcuts({QKeySequence("Ctrl+-"), QKeySequence("Ctrl+Shift+-")});
    addAction("恢复默认大小", QKeySequence("Ctrl+0"), reset,
              &QToolButton::click);
    auto *mode = new QToolButton;
    sourceMode = mode;
    mode->setFixedHeight(22);
    mode->setAutoRaise(true);
    mode->setIcon(icon("M7 6l-6 6 6 6M17 6l6 6-6 6M14 3l-4 18"));
    mode->setToolTip("源码");
    mode->setCheckable(true);
    bar->addWidget(mode);
    lineEndings->setObjectName("sourceLineEnding");
    lineEndings->setToolTip("换行格式（保存时生效）");
    lineEndings->addItems({"LF", "CRLF"});
    auto *sourceControls = new QWidget;
    auto *controls = new QHBoxLayout(sourceControls);
    controls->setContentsMargins(0, 0, 0, 0);
    controls->setSpacing(3);
    formatButton->setIcon(icon("M4 5h16M4 10h12M4 15h8M14 18l3 3 5-7"));
    formatButton->setAutoRaise(true);
    formatButton->setToolTip("格式化表格和公式");
    formatButton->setPopupMode(QToolButton::MenuButtonPopup);
    auto *formatMenu = new QMenu(formatButton);
    formatMenu->addActions({formatAll, formatSelection});
    formatButton->setMenu(formatMenu);
    connect(formatAll, &QAction::triggered, this, [this] { formatSource(false); });
    connect(formatSelection, &QAction::triggered, this, [this] { formatSource(true); });
    formatSelection->setEnabled(false);
    connect(source, &QPlainTextEdit::copyAvailable, this, [this](bool selected) {
      formatSelection->setEnabled(selected && !source->isReadOnly());
    });
    connect(formatButton, &QToolButton::clicked, this, [this] {
      formatSource(source->textCursor().hasSelection());
    });
    auto *wrap = new QToolButton;
    wrap->setObjectName("sourceWrap");
    wrap->setIcon(icon("M3 5h18M3 11h14a4 4 0 0 1 0 8h-5m3-3-3 3 3 3M3 18h4"));
    wrap->setToolTip("源码自动换行 (Alt+Z)");
    wrap->setAutoRaise(true);
    wrap->setCheckable(true);
    wrap->setChecked(preferences().value("sourceWrap", true).toBool());
    auto applyWrap = [this](bool on) {
      source->setLineWrapMode(on ? QPlainTextEdit::WidgetWidth : QPlainTextEdit::NoWrap);
    };
    applyWrap(wrap->isChecked());
    connect(wrap, &QToolButton::toggled, this, [applyWrap](bool on) {
      preferences().setValue("sourceWrap", on);
      applyWrap(on);
    });
    office->toggleSourceWrap = [this, wrap] {
      if (editingFormula()) {
        const bool on = formulaPanel->input->lineWrapMode() == QPlainTextEdit::NoWrap;
        preferences().setValue("formulaWrap", on);
        formulaPanel->setWrap(on);
        formulaPanel->input->ensureCursorVisible();
      } else {
        wrap->toggle();
        source->ensureCursorVisible();
      }
    };
    controls->addWidget(formatButton);
    controls->addWidget(wrap);
    controls->addWidget(lineEndings);
    sourceControls->hide();
    connect(lineEndings, &QComboBox::currentIndexChanged, this, [this] {
      if (!loading && !isReadOnly() && inSource() && edited) {
        if (contentDirty)
          flushContent();
        else
          edited(serializedText(markdown), html);
      }
    });
    auto *extra = new QToolBar;
    extra->setIconSize(tools->iconSize());
    extraTools(extra);
    for (auto *context : {tableTools, codeTools, inlineTools}) {
      context->setToolButtonStyle(context == tableTools ? Qt::ToolButtonIconOnly
                                                       : Qt::ToolButtonTextOnly);
      context->hide();
    }
    source->openImage = [this](const QString &name) {
      const auto path = sourceImageFile(name);
      if (!path.isEmpty())
        page->openImageFile(path);
      else if (const auto url = QUrl(name); url.scheme() == "https" || url.scheme() == "http")
        QDesktopServices::openUrl(url);
    };
    source->clipboardMarkdown = [this](const QMimeData *mime) {
      return page->sourceClipboardMarkdown(mime);
    };
    page->zoomFragment = [this](QTextDocument *fragment) {
      applyDocumentZoom(currentZoomFactor(), fragment);
    };
    page->insertPicture = [this](QImage image) {
      formatting.insertPastedImage(image);
      page->reflowLayout();
    };
    page->afterInput = [this](const QTextBlock &block) {
      applyDefaultScriptFonts(false, block);
    };
    page->formatAsMarkdown = [this] {
      if (!page->textCursor().hasSelection() || page->isReadOnly())
        return;
      formatting.applyDefaultFont(true);
      page->reflowLayout();
      updateContext();
    };
    page->afterPaste = [this] {
      QScopedValueRollback<bool> guard(page->history.automatic, true);
      applyDefaultScriptFonts(false);
      applyCodeFont();
      normalizeBlockBackgrounds();
      page->updateChineseIndents();
      applyCodeHighlighting();
    };
    page->afterUndoRedo = [this] {
      QScopedValueRollback<bool> guard(page->history.automatic, true);
      applyDocumentZoom(currentZoomFactor());
      page->reflowLayout();
      updateContext();
    };
    page->enforceListMarkerFonts = [this] { applyListMarkerFonts(); };
    applyGlobal();
    auto *navLayout = new QVBoxLayout(navPane);
    navLayout->setContentsMargins(4, 0, 4, 4);
    navLayout->setSpacing(0);
    auto *navBar = addSidebarHeader(navLayout, "关闭大纲", [this] { outlineAction()->trigger(); });
    // Match the entry toolbar's text metrics without making the title clickable.
    auto *navTitle = new QToolButton;
    navTitle->setText("大纲");
    navTitle->setToolButtonStyle(Qt::ToolButtonTextOnly);
    navTitle->setAutoRaise(true);
    navTitle->setFocusPolicy(Qt::NoFocus);
    navTitle->setAttribute(Qt::WA_TransparentForMouseEvents);
    navBar->addWidget(navTitle);
    outline->setObjectName("headingOutline");
    outline->setHeaderHidden(true);
    outline->setIndentation(16);
    outline->setUniformRowHeights(true);
    outline->setExpandsOnDoubleClick(false);
    outline->setAccessibleName("大纲");
    auto *options = new QMenu(navPane);
    auto *expand = options->addAction(icon("M6 9l6-6 6 6M6 15l6 6 6-6"), "全部展开",
                                      outline, &QTreeWidget::expandAll);
    auto *collapse = options->addAction(icon("M6 3l6 6 6-6M6 21l6-6 6 6"), "全部折叠",
                                        outline, &QTreeWidget::collapseAll);
    for (auto *action : {expand, collapse}) {
      navBar->addAction(action);
      navBar->widgetForAction(action)->setFixedSize(sidebarButtonSize);
    }
    options->addSeparator();
    auto *defaults = new QActionGroup(options);
    for (bool open : {true, false}) {
      auto *action = options->addAction(open ? "默认展开" : "默认折叠");
      defaults->addAction(action);
      action->setCheckable(true);
      action->setChecked(open == preferences().value("outlineExpanded", true).toBool());
      connect(action, &QAction::triggered, this, [this, open] {
        preferences().setValue("outlineExpanded", open);
        preferences().sync();
        if (open)
          outline->expandAll();
        else
          outline->collapseAll();
      });
    }
    auto *more = new QToolButton;
    more->setText("⋯");
    more->setFixedSize(sidebarButtonSize);
    more->setAccessibleName("大纲选项");
    more->setToolTip("大纲选项");
    more->setAutoRaise(true);
    more->setMenu(options);
    more->setPopupMode(QToolButton::InstantPopup);
    navBar->addWidget(more);
    outline->setContextMenuPolicy(Qt::CustomContextMenu);
    connect(outline, &QTreeWidget::customContextMenuRequested, options, [this, options](QPoint pos) {
      options->popup(outline->viewport()->mapToGlobal(pos));
    });
    navLayout->addWidget(outline, 1);
    navPane->setMinimumWidth(120);
    outlineSplit = new QSplitter(Qt::Horizontal);
    outlineSplit->setObjectName("outlineSplit");
    outlineSplit->setStyleSheet(
        "QSplitter#outlineSplit::handle:horizontal { background: palette(window); "
        "border-right: 1px solid #b4b4b4; }");
    outlineSplit->setChildrenCollapsible(false);
    outlineSplit->setHandleWidth(4);
    outlineSplit->addWidget(navPane);
    outlineSplit->addWidget(pages);
    outlineSplit->setStretchFactor(1, 1);
    outlineSplit->setSizes({180, 820});
    // Persist the user's drag, not a temporary constraint in a narrow window.
    connect(outlineSplit, &QSplitter::splitterMoved, this,
            [this](int, int) {
              if (navPane && navPane->isVisible() &&
                  navPane->width() >= 80) {
                savedOutlineWidth = navPane->width();
                preferences().setValue(outlineWidthKey(), savedOutlineWidth);
                preferences().sync();
              }
            });
    layout->addWidget(outlineSplit, 1);
    pages->addWidget(page);
    pages->addWidget(source);
    setFocusProxy(page);
    page->installEventFilter(this);
    page->viewport()->installEventFilter(this);
    source->installEventFilter(this);
    source->viewport()->installEventFilter(this);
    for (auto *bar : {page->verticalScrollBar(), page->horizontalScrollBar(),
                      source->verticalScrollBar(), source->horizontalScrollBar()})
      connect(bar, &QScrollBar::valueChanged, this, [this] { office->showLinkLocation({}); });
    for (QWidget *target :
         {static_cast<QWidget *>(page), page->viewport(),
          static_cast<QWidget *>(source), source->viewport()})
      target->grabGesture(Qt::PinchGesture);
    tools->addSeparator();
    bold = toggle("加粗", QKeySequence::Bold, [](auto &f, bool on) {
      f.setFontWeight(on ? QFont::Bold : QFont::Normal);
    });
    italic = toggle("斜体", QKeySequence::Italic,
                    [](auto &f, bool on) { f.setFontItalic(on); });
    strike = toggle("删除线", QKeySequence("Ctrl+Shift+X"),
                    [](auto &f, bool on) { f.setFontStrikeOut(on); });
    bold->setIcon(icon("M6 4h7a4 4 0 010 8H6zM6 12h8a4 4 0 010 8H6zM7 4v16"));
    italic->setIcon(icon("M11 4h9M4 20h9M15 4L9 20"));
    strike->setIcon(
        icon("M18 7c0-5-12-5-12 0 0 2 2 3 5 4M17 15c3 6-10 8-12 2M3 12h18"));
    tools->addAction(
        icon("M9 5H7a5 5 0 000 10h3M15 5h2a5 5 0 010 10h-3M7 10h10"), "链接",
        QKeySequence("Ctrl+K"), this, &Editor::insertLink);
    tools->addSeparator();
    unorderedList = tools->addAction(
        icon("M9 5h12M9 12h12M9 19h12M3 5h1M3 12h1M3 19h1"), "无序列表",
        this, [this] { list(QTextListFormat::ListDisc); });
    orderedList = tools->addAction(
        icon("M10 6h11M10 17h11M3 4l2-1v6M3 15c1-3 6-1 3 2l-3 3h4"), "有序列表",
        this, [this] { list(QTextListFormat::ListDecimal); });
    unorderedList->setCheckable(true);
    orderedList->setCheckable(true);
    connect(page, &QTextEdit::textChanged, this, &Editor::syncListButtons);
    tools->addSeparator();
    auto *undo = tools->addAction(
        icon("M4 11l5-5M4 11l5 5M4 11h11q6 0 6 7"), "撤销", this, [this] {
          if (editingFormula())
            formulaPanel->input->undo();
          else if (pages->currentWidget() == source)
            sourceHistory.step(source, false);
          else
            page->undoWithCursor();
        });
    auto *redo = tools->addAction(
        icon("M20 11l-5-5M20 11l-5 5M20 11H9q-6 0-6 7"), "重做", this, [this] {
          if (editingFormula())
            formulaPanel->input->redo();
          else if (pages->currentWidget() == source)
            sourceHistory.step(source, true);
          else
            page->redoWithCursor();
        });
    auto syncHistory = [this, undo, redo] {
      if (editingFormula()) {
        undo->setEnabled(formulaPanel->input->document()->isUndoAvailable());
        redo->setEnabled(formulaPanel->input->document()->isRedoAvailable());
        return;
      }
      const auto &active = pages->currentWidget() == source ? sourceHistory : page->history;
      undo->setEnabled(!isReadOnly() && active.canUndo());
      redo->setEnabled(!isReadOnly() && active.canRedo());
    };
    // Navigation panes keep keyboard focus after selecting an entry. Text
    // fields still take precedence through Qt's ShortcutOverride event.
    undo->setShortcut(QKeySequence("Ctrl+Z"));
    redo->setShortcuts({QKeySequence("Ctrl+Y"), QKeySequence("Ctrl+Shift+Z")});
    page->history.changed = sourceHistory.changed = syncHistory;
    connect(pages, &QStackedWidget::currentChanged, this, syncHistory);
    connect(page, &QTextEdit::currentCharFormatChanged, this,
            &Editor::syncTools);
    connect(page, &QTextEdit::cursorPositionChanged, this, &Editor::syncTools);
    connect(page, &QTextEdit::selectionChanged, this, &Editor::syncTools);
    connect(page, &QTextEdit::textChanged, this, [this] {
      if (page->textCursor().hasSelection())
        syncTools();
    });
    connect(page, &QTextEdit::textChanged, this, [this] {
      if (loading || isReadOnly() || pages->currentWidget() != page)
        return;
      if (page->history.automatic)
        return;
      // Saving, switching entries and entering source mode all flush
      // explicitly. Do not serialize the entire document on typing pauses.
      if (!contentDirty && touched)
        touched();
      contentDirty = true;
      if (!applyingCodeHighlight && !localCodeEdit) {
        ++highlightGeneration;
        codeHighlightTimer.start(10);
      }
      if (grammarCheck)
        grammarTimer.start();
    });
    connect(source, &QMarkdownTextEdit::urlClicked, this, [this](const QString &href) {
      if (activateLink)
        activateLink(href);
    });
    sourceHighlightTimer.setSingleShot(true);
    connect(&sourceHighlightTimer, &QTimer::timeout, this, &Editor::highlightSourceSlice);
    connect(source->document(), &QTextDocument::contentsChange, this, [this](int, int removed, int added) {
      if (loading || isReadOnly() || pages->currentWidget() != source)
        return;
      if (!removed && !added)
        return;
      if (!contentDirty && touched)
        touched();
      contentDirty = true;
      if (sourceHighlightTimer.isActive())
        sourceHighlightTimer.start(60);
      outlineTimer.start(120);
    });
    connect(mode, &QToolButton::toggled, this, [this, mode, sourceControls](bool raw) {
      const bool replacing = loading;
      if (!replacing && !flushContent()) {
        QSignalBlocker block(mode);
        mode->setChecked(!raw);
        return;
      }
      if (!replacing)
        automaticSource = false;
      sourceControls->setVisible(raw);
      loading = true;
      mode->setToolTip(raw ? "返回排版" : "源码");
      if (raw && !replacing) {
        const QString richPlain = page->document()->toPlainText();
        const int richPos = page->textCursor().position();
        const QString sourceText = longText(markdown) ? markdown : SourceFormat::format(markdown);
        showSourceText(sourceText);
        const MarkdownCursorMap map = buildMarkdownCursorMap(sourceText);
        const int plainPos =
            mapPlainOffsetBetween(richPlain, richPos, map.plain);
        const int sourcePos =
            sourcePositionForPlain(map, plainPos, sourceText.size());
        QTextCursor cursor(source->document());
        cursor.setPosition(qBound(
            0, sourcePos, qMax(0, source->document()->characterCount() - 1)));
        source->setTextCursor(cursor);
        source->ensureCursorVisible();
      } else if (!replacing) {
        const QString sourceText = sourceChanged ? markdown : sourceBaseline;
        const int sourcePos = source->textCursor().position();
        if (sourceChanged || !bodyLoaded) {
          auto stack = bodyLoaded ? page->history.take(page->textCursor(), true)
                                  : UndoHistory::Stack{};
          render();
          page->history.resume(page, std::move(stack), false);
          sourceChanged = false;
        }
        const MarkdownCursorMap map = buildMarkdownCursorMap(sourceText);
        const int plainPos = plainOffsetForSource(map, sourcePos);
        const QString richPlain = page->document()->toPlainText();
        const int richPos =
            mapPlainOffsetBetween(map.plain, plainPos, richPlain);
        QTextCursor cursor(page->document());
        cursor.setPosition(qBound(
            0, richPos, qMax(0, page->document()->characterCount() - 1)));
        page->setTextCursor(cursor);
        page->ensureCursorVisible();
      }
      pages->setCurrentWidget(raw ? static_cast<QWidget *>(source) : page);
      office->resetSearchTarget(false);
      applyCursorOptions();
      if (!replacing)
        updateOutline();
      ++zoomRevision;
      wheelDelta = 0;
      pinchAccumulator = 0;
      updateZoomLabel();
      office->setPlainEditing(raw);
      updateContext();
      setFocusProxy(pages->currentWidget());
      pages->currentWidget()->setFocus();
      loading = replacing;
      if (raw)
        clearGrammarSelections();
      else if (grammarCheck)
        grammarTimer.start();
    });
    outlineTimer.setSingleShot(true);
    connect(&outlineTimer, &QTimer::timeout, this, &Editor::updateOutline);
    // Let Qt finish updating the viewport before reading the top block.
    outlineSelectionTimer.setSingleShot(true);
    connect(&outlineSelectionTimer, &QTimer::timeout, this, &Editor::syncOutlineSelection);
    auto follow = [this] { outlineSelectionTimer.start(); };
    for (auto *bar : {page->verticalScrollBar(), source->verticalScrollBar()})
      connect(bar, &QScrollBar::valueChanged, this, follow);
    connect(outline, &QTreeWidget::itemExpanded, this, follow);
    connect(outline, &QTreeWidget::itemCollapsed, this, follow);
    syntaxPool.setMaxThreadCount(1);
    codeHighlightTimer.setSingleShot(true);
    connect(&codeHighlightTimer, &QTimer::timeout, this, [this] {
      if (!loading && pages->currentWidget() == page)
        applyCodeHighlighting(true);
    });
    connect(page->document(), &QTextDocument::contentsChanged, this, [this] {
      if (!loading)
        outlineTimer.start(120);
    });
    auto jump = [this](QTreeWidgetItem *item) {
      const auto before = viewPosition();
      goToHeading(item);
      if (cursorJumped)
        cursorJumped(before);
    };
    // Release commits one navigation step for the whole selection gesture.
    page->selectionFinished = [this](QMouseEvent *mouse) {
      if (followPressedLink(mouse))
        return;
      finishCursorMove(mouseOrigin);
      // Checkbox clicks and resize handles consume their own releases.
      // Only a completed editor selection can apply the current brush.
      office->applyPainterSelection();
    };
    source->selectionFinished = [this] { finishCursorMove(mouseOrigin); };
    connect(outline, &QTreeWidget::itemClicked, this, jump);
    connect(outline, &QTreeWidget::itemActivated, this, jump);
    office->openFontOptions = [this] {
      formatting.fonts([this] { applyGlobal(); },
                       [this] { applyCodeFont(); });
      page->reflowLayout();
    };
    office->setMarginPreset = [this](int index) {
      preferences().setValue("editorMarginPreset", index);
      preferences().sync();
      applyMarginPreset();
    };
    office->editMarginPresets = [this] { customizeMarginPresets(); };
    office->setFitLargeImages = [this](bool on) { page->setFitLargeImages(on); };
    office->reflowPage = [this] { page->reflowLayout(); };
    office->paragraphDefaultsChanged = [this] {
      page->paragraphDefault = office->paragraphDefault();
      page->reflowLayout();
    };
    office->insertCodeBlock = [this](const QString &code, const QString &lang) {
      page->insertTextAsMarkdown(RawCode::fenced(code, lang), false);
    };
    office->setFitLargeTables = [this](bool on) { page->setFitLargeTables(on); };
    office->setSourceNumbers = [this](bool on) { source->setLineNumberEnabled(on); };
    office->configureUndoLimit = [this] { configureUndoLimit(); };
    office->configureRedoLimit = [this] { configureRedoLimit(); };
    office->openMarkdownFile = [this] {
      if (openMarkdown)
        openMarkdown();
    };
    office->newMarkdownFile = [this] {
      if (newMarkdown)
        newMarkdown();
    };
    office->cutSelection = [this] {
      if (inSource()) source->cutSource();
      else if (auto *edit = plainEditor()) edit->cut();
      else page->cut();
    };
    office->copyRich = [this] {
      if (inSource()) source->copySelection(true);
      else if (auto *edit = plainEditor()) edit->copy();
      else page->copyRich();
    };
    office->copyPlain = [this] {
      if (inSource()) source->copySelection(false);
      else if (auto *edit = plainEditor()) edit->copy();
      else page->copyPlain();
    };
    office->pasteRich = [this] {
      if (inSource()) source->pasteSelection(true);
      else if (auto *edit = plainEditor()) edit->paste();
      else page->pasteRich();
    };
    office->pasteMarkdown = [this] {
      if (inSource()) {
        source->pasteSelection(true);
      } else if (auto *edit = plainEditor()) {
        if (auto *mime = QApplication::clipboard()->mimeData())
          edit->insertPlainText(mime->text());
      } else {
        page->pasteMarkdown();
      }
    };
    office->pastePlain = [this] {
      if (inSource()) source->pasteSelection(false);
      else if (auto *edit = plainEditor()) edit->paste();
      else page->pastePlain();
    };
    office->blockCursor = [this](bool on) {
      preferences().setValue("blockCursor", on);
      applyCursorOptions();
    };
    office->activeDocument = [this]() -> QTextDocument * {
      if (auto *edit = plainEditor())
        return edit->document();
      return page->document();
    };
    office->sourceOrigins = [this] {
      return plainEditor() == source ? &sourceHistory.origins : nullptr;
    };
    office->exportText = [this](bool md) {
      if (pages->currentWidget() == source)
        return serializedText(source->toPlainText());
      return serializedText(md ? Markdown::write(page->document(), page->pureMarkdown)
                               : page->toPlainText());
    };
    office->activeCursor = [this]() {
      if (auto *edit = plainEditor())
        return edit->textCursor();
      return page->textCursor();
    };
    office->setActiveCursor = [this](const QTextCursor &cursor) {
      if (auto *edit = plainEditor()) {
        edit->setTextCursor(cursor);
        edit->ensureCursorVisible();
      } else {
        page->setTextCursor(cursor);
        page->ensureCursorVisible();
      }
    };
    office->selectAllActive = [this] {
      if (auto *edit = plainEditor())
        edit->selectAll();
      else
        page->selectAllInContext();
    };
    office->focusActive = [this] {
      if (auto *edit = plainEditor())
        edit->setFocus();
      else if (auto *current = pages->currentWidget())
        current->setFocus();
    };
    office->setGrammarCheck = [this](bool on) {
      grammarCheck = on;
      if (on)
        runGrammarCheck();
      else
        clearGrammarSelections();
    };
    office->nextGrammarIssue = [this] {
      if (plainEditor())
        return;
      if (grammarTimer.isActive()) {
        grammarTimer.stop();
        runGrammarCheck();
      }
      if (grammarIssues.isEmpty())
        return;
      auto c = office->activeCursor();
      auto it = std::find_if(grammarIssues.cbegin(), grammarIssues.cend(),
                             [&](const auto &issue) {
                               return issue.start >= c.selectionEnd();
                             });
      if (it == grammarIssues.cend())
        it = grammarIssues.cbegin();
      c.setPosition(it->start);
      c.setPosition(it->end, QTextCursor::KeepAnchor);
      office->setActiveCursor(c);
      office->focusActive();
      const auto rect = page->cursorRect();
      auto *view = page->viewport();
      QToolTip::showText(view->mapToGlobal(rect.bottomLeft()), it->message, view);
    };
    grammarTimer.setSingleShot(true);
    grammarTimer.setInterval(350);
    connect(&grammarTimer, &QTimer::timeout, this,
            &Editor::runGrammarCheck);
    office->setPureMarkdown = [this](bool on) {
      page->pureMarkdown = on;
      updateContext();
      page->viewport()->update();
      if (loading)
        return;
      if (pages->currentWidget() == source) {
        flushContent();
        if (sourceChanged || !bodyLoaded) {
          // The rendered page still belongs to the previous source revision.
          // Never overwrite unsaved source with that stale document.
          return;
        }
        const QString oldText = sourceBaseline;
        const int oldPos = source->textCursor().position();
        const MarkdownCursorMap oldMap = buildMarkdownCursorMap(oldText);
        const int plainPos = plainOffsetForSource(oldMap, oldPos);
        const QString newText =
            Markdown::write(page->document(), on);
        const MarkdownCursorMap newMap = buildMarkdownCursorMap(newText);
        const int newPlain =
            mapPlainOffsetBetween(oldMap.plain, plainPos, newMap.plain);
        const int newPos =
            sourcePositionForPlain(newMap, newPlain, newText.size());
        loading = true;
        markdown = newText;
        showSourceText(newText);
        QTextCursor cursor(source->document());
        cursor.setPosition(qBound(
            0, newPos, qMax(0, source->document()->characterCount() - 1)));
        source->setTextCursor(cursor);
        source->ensureCursorVisible();
        loading = false;
      } else {
        markdown = Markdown::write(page->document(), on);
      }
    };
    office->build(layout, sourceControls, tools, extra, tableTools, codeTools, inlineTools,
                  mode, bar, [this](int level) { heading(level); });
    formulaPanel = new FormulaPanel(page, office->formulaToolbar());
    formulaPanel->input->installEventFilter(this);
    formulaPanel->input->viewport()->installEventFilter(this);
    auto updatePageCaret = [this] {
      if (blockCaret)
        updateCaret(page);
    };
    connect(page, &QTextEdit::cursorPositionChanged, this, updatePageCaret);
    connect(page, &QTextEdit::selectionChanged, this, updatePageCaret);
    connect(source, &QPlainTextEdit::cursorPositionChanged, this, [this] {
      if (blockCaret)
        updateCaret(source);
    });
    connect(formulaPanel->input, &QPlainTextEdit::cursorPositionChanged, this, [this] {
      if (blockCaret)
        updateCaret(formulaPanel->input);
    });
    addAction(office->overwriteAction);
    connect(office->overwriteAction, &QAction::toggled, this, [this] {
      delimiter.clear();
      applyCursorOptions();
    });
    connect(formulaPanel->input, &QPlainTextEdit::undoAvailable, this, syncHistory);
    connect(formulaPanel->input, &QPlainTextEdit::redoAvailable, this, syncHistory);
    formulaPanel->syncHistory = [this, syncHistory] {
      office->setPlainEditing(editingFormula() || pages->currentWidget() == source);
      syncHistory();
    };
    connect(page, &QTextEdit::selectionChanged, this, [this] {
      if (!editingFormula() || !page->textCursor().hasSelection())
        return;
      auto selection = page->textCursor();
      if (!finishFormula(true, false, false))
        selection.clearSelection();
      page->setTextCursor(selection);
    });
    formulaPanel->input->finish = [this](bool accept, bool before) {
      finishFormula(accept, before);
    };
    connect(formulaPanel->download, &QPushButton::clicked, this, &Editor::downloadFormula);
    connect(page, &QTextEdit::cursorPositionChanged, this, [this] {
      taskSeparatorPending = false;
      if (page->textCursor().position() == delimiterEnd && !page->textCursor().hasSelection())
        return;
      delimiter.clear();
      beforeDelimiter = {};
    });
    connect(office->navAction, &QAction::triggered, this, [this](bool on) {
      outlineRequested = on;
      preferences().setValue(navigationKey(), on);
      if (outlineToggled)
        outlineToggled(on);
      else
        setOutlinePaneVisible(on);
    });
    restoreOutline(false);
    applyCursorOptions();
    applyMarginPreset();
    wirePageDocument();
    sourceHistory.bind(source->document());
    applyCodeFont();
    updateHistoryLimits();
    updateOutline();
  }
  bool isPureMarkdown() const { return page->pureMarkdown; }
  QSet<QString> formulaAssets() const {
    QSet<QString> result;
    if (!bodyLoaded || sourceChanged)
      return result;
    for (auto b = page->document()->begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto cf = it.fragment().charFormat();
        if (!FormulaMeta::isFormula(cf))
          continue;
        const QString name = cf.toImageFormat().name();
        if (name.startsWith("assets/formula-") && name.lastIndexOf('/') == 6 &&
            !name.contains('\\') && !name.contains(':'))
          result.insert(name);
      }
    return result;
  }
  // Keep standalone text portable. Only rendered styles that Markdown cannot
  // express need an HTML companion. Never serialize a stale hidden preview.
  QString standaloneText(QString &rich) {
    rich.clear();
    if (page->pureMarkdown)
      return currentMarkdown();
    QTextDocument parsed;
    auto *doc = page->document();
    if (sourceChanged || !bodyLoaded) {
      parsed.setBaseUrl(doc->baseUrl());
      parsed.setDefaultFont(doc->defaultFont());
      if (!RichDocument::read(&parsed, html)) {
        if (!markdown.contains("<span ", Qt::CaseInsensitive) &&
            !markdown.contains("<a ", Qt::CaseInsensitive) &&
            !markdown.contains("<!--guidance-"))
          return currentMarkdown();
        parseSource(&parsed, markdown);
      }
      doc = &parsed;
    }
    const QFont font = doc->defaultFont();
    bool styled = false;
    for (auto b = doc->begin(); b.isValid() && !styled; b = b.next()) {
      const auto bf = Markdown::withoutParagraphDefault(b.blockFormat(), doc);
      if (bf.doubleProperty(LayoutMeta::LineSpacing) > 0)
        styled = true;
      else if (Markdown::bodyLine(b) &&
          (bf.alignment() & (Qt::AlignHCenter | Qt::AlignRight | Qt::AlignJustify) ||
           bf.hasProperty(LayoutMeta::ParagraphDefault) ||
           bf.textIndent() || bf.indent() || bf.doubleProperty(LayoutMeta::BaseLeft) ||
           bf.doubleProperty(LayoutMeta::BaseRight) ||
           !Markdown::defaultLineHeight(bf)))
        styled = true;
      for (auto it = b.begin(); !it.atEnd() && !styled; ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (FormulaMeta::isFormula(cf)) {
          const double size = FormulaMeta::effectiveFontSize(cf, ZoomMeta::factor(doc));
          styled = cf.foreground().style() != Qt::NoBrush || cf.background().style() != Qt::NoBrush ||
                   qAbs(size - headingSize(bf.headingLevel())) > 0.05;
        } else if (cf.isImageFormat()) {
          styled = cf.hasProperty(ImageMeta::WantedWidth) || cf.hasProperty(ImageMeta::Rotation);
        } else if (!Markdown::code(b)) {
          styled = WebMeta::localColors(cf) || cf.hasProperty(FontMeta::Queue) || cf.hasProperty(InlineMeta::PointSize) ||
                   cf.boolProperty(InlineMeta::FamilySet) ||
                   (!cf.fontFixedPitch() && (cf.fontOverline() || cf.fontLetterSpacing() != 0 ||
                                            cf.fontWordSpacing() != 0 || cf.fontCapitalization() != QFont::MixedCase)) ||
                   !Markdown::span(frag, bf.headingLevel() > 0, &font).isEmpty();
        }
      }
    }
    for (auto *table : Markdown::tables(doc)) {
      if (!Markdown::tableOptions(table).isEmpty())
        styled = true;
      for (int row = 0; !styled && row < table->rows(); ++row)
        for (int col = 0; !styled && col < table->columns(); ++col)
          styled = table->cellAt(row, col).format().background().style() != Qt::NoBrush;
    }
    if (styled)
      rich = RichDocument::write(doc);
    else if (!markdown.contains("<!--guidance-") && !markdown.contains("<span ", Qt::CaseInsensitive) &&
             !markdown.contains("<a ", Qt::CaseInsensitive))
      return currentMarkdown();
    return serializedText(Markdown::write(doc, true));
  }
  QString currentMarkdown() {
    if (contentDirty)
      flushContent();
    return serializedText(markdown);
  }
  QString lineEndingName() const { return lineEndings->currentText(); }
  bool editingFormula() const { return formulaPanel && !formulaPanel->isHidden(); }
  QTextCursor editingCursor() const { return office->activeCursor(); }
  void setEditingCursor(const QTextCursor &cursor) { office->setActiveCursor(cursor); }
  bool stepHistory(bool redo) {
    if (isReadOnly() || editingFormula())
      return false;
    if (inSource())
      return sourceHistory.step(source, redo);
    if (redo ? !page->history.canRedo() : !page->history.canUndo())
      return false;
    if (redo)
      page->redoWithCursor();
    else
      page->undoWithCursor();
    return true;
  }
private:
  void parseSource(QTextDocument *doc, const QString &text) {
    Formula::readMarkdown(doc, text, [&](const QString &src, bool display, double size) {
      return Formula::makeFormat(src, display, size > 0 ? size : headingSize(0), 1, doc->baseUrl());
    });
  }
public:
  QString sourceCache(const QString &sourceText, const SourceFormat::Origins &origins) {
    if (origins.rich.isEmpty() || origins.runs.isEmpty() || (standaloneFile && page->pureMarkdown))
      return {};
    if (origins.intact() && sourceText == origins.text)
      return origins.rich;
    QTextDocument parsed, original;
    auto font = page->document()->defaultFont();
    font.setPointSizeF(headingSize(0));
    for (auto *doc : {&parsed, &original}) {
      doc->setUndoRedoEnabled(false);
      doc->setLayoutEnabled(false);
      doc->setBaseUrl(page->document()->baseUrl());
      doc->setDefaultFont(font);
      parseSource(doc, doc == &parsed ? sourceText : origins.text);
      spaceParagraphs(doc);
    }
    if (!SourceStyles::restore(&parsed, buildMarkdownCursorMap(sourceText, true), origins,
                               buildMarkdownCursorMap(origins.text, true), &original))
      return {};
    return RichDocument::write(&parsed);
  }
  bool flushContent(bool commitFormula = true) {
    if (commitFormula && !finishFormula(true, false, false))
      return false;
    if (!contentDirty)
      return true;
    contentDirty = false;
    if (inSource()) {
      const auto current = source->toPlainText();
      const auto &origins = sourceHistory.origins;
      sourceChanged = current != sourceBaseline || !origins.intact() || origins.rich != baselineHtml;
      markdown = sourceChanged ? SourceStyles::remapObjects(current, origins) : baselineMarkdown;
      html = sourceChanged ? sourceCache(markdown, origins) : baselineHtml;
    } else {
      markdown = Markdown::write(page->document(), page->pureMarkdown);
      html = standaloneFile && page->pureMarkdown && !page->linkPage
                 ? QString() : RichDocument::write(page->document());
    }
    if (edited)
      edited(serializedText(markdown), html);
    return true;
  }
  void setAssetDirectory(const QString &dir, bool relocate = false) {
    const auto oldBase = page->document()->baseUrl();
    page->document()->setBaseUrl(QUrl::fromLocalFile(dir + "/"));
    if (relocate)
      page->imageFiles.relocate(oldBase, page->document()->baseUrl());
  }
  QString assetDirectory() const { return page->document()->baseUrl().toLocalFile(); }
  ViewPosition viewPosition() const {
    const bool raw = inSource();
    const auto cursor = raw ? source->textCursor() : page->textCursor();
    const auto edge = viewportStart();
    auto *view = raw ? static_cast<QAbstractScrollArea *>(source) : page;
    return {raw, cursor.anchor(), cursor.position(), view->verticalScrollBar()->value(),
            view->horizontalScrollBar()->value(), edge.position(),
            (raw ? source->cursorRect(edge) : page->cursorRect(edge)).top()};
  }
  void restoreView(const ViewPosition &saved, bool revealCursor = false) {
    mouseOrigin.reset();
    keyOrigin.reset();
    // A late outline resize can rewrap the body and reset source scrolling.
    if (outlineWidthTimer.isActive() && isVisible()) {
      outlineWidthTimer.stop();
      applyOutlineWidth();
    }
    if (inSource() != saved.raw)
      showSource(saved.raw);
    auto restore = [&](auto *view) {
      QTextCursor cursor(view->document());
      const int end = view->document()->characterCount() - 1;
      cursor.setPosition(qBound(0, saved.anchor, end));
      cursor.setPosition(qBound(0, saved.position, end), QTextCursor::KeepAnchor);
      view->setTextCursor(cursor);
      view->horizontalScrollBar()->setValue(saved.left);
      view->verticalScrollBar()->setValue(saved.top);
      if (saved.top > 0) {
        cursor.setPosition(qBound(0, saved.first, end));
        alignToViewportTop(cursor, saved.y);
      }
      if (revealCursor) {
        // Scrolling alone creates no jump. The previous caret (or the entire
        // previous selection) may have left the screen before the next click.
        auto anchor = view->textCursor();
        anchor.setPosition(anchor.anchor());
        const auto range = view->cursorRect(anchor).united(view->cursorRect());
        if (!view->viewport()->rect().intersects(range))
          view->ensureCursorVisible();
      }
    };
    if (inSource())
      restore(source);
    else
      restore(page);
  }
  bool jumpToFragment(const QString &fragment) {
    if (fragment.isEmpty())
      return false;
    updateOutline();
    auto slug = [](QString title) {
      static const QRegularExpression punctuation(R"([^\p{L}\p{N}_\s-])");
      return title.toLower().remove(punctuation).simplified().replace(' ', '-');
    };
    QHash<QString, int> used;
    const auto wanted = fragment.toLower();
    for (QTreeWidgetItemIterator it(outline); *it; ++it) {
      auto *item = *it;
      if (!(item->flags() & Qt::ItemIsEnabled))
        continue;
      const auto base = slug(item->text(0));
      auto id = base;
      while (used.contains(id))
        id = base + '-' + QString::number(++used[base]);
      used.insert(id, 0);
      if (item->text(0) == fragment || id == wanted) {
        goToHeading(item);
        return true;
      }
    }
    const bool raw = inSource();
    auto *doc = raw ? source->document() : page->document();
    const auto marker = fragment.startsWith('^') ? fragment : "{#" + fragment + '}';
    static const QRegularExpression htmlAnchor(
        R"rx(\\.|(`+).*?\1|(<(a|span)\s+(?:[^>"']|"[^"]*"|'[^']*')+>)</\3>)rx",
        QRegularExpression::CaseInsensitiveOption);
    QString fence;
    QTextBlock exact;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      if (Markdown::code(b))
        continue;
      const auto line = b.text().trimmed();
      if (raw && fencedLine(line, fence))
        continue;
      if (!exact.isValid() && line == fragment)
        exact = b;
      const int start = line.size() - marker.size();
      if (line.endsWith(marker) && (!start || line.at(start - 1).isSpace())) {
        if (!raw) {
          QTextCursor last(b);
          last.setPosition(b.position() + b.text().lastIndexOf(marker) + 1);
          if (last.charFormat().fontFixedPitch())
            continue;
        }
        auto target = b;
        if (!start && fragment.startsWith('^')) {
          // A standalone Obsidian block ID refers to the preceding paragraph.
          auto previous = b.previous();
          while (previous.isValid() && previous.text().trimmed().isEmpty())
            previous = previous.previous();
          if (previous.isValid())
            target = previous;
        }
        goToBlock(target);
        return true;
      }
      bool anchor = b.blockFormat().property(BlockMeta::Anchors).toStringList().contains(fragment);
      bool standalone = line.isEmpty();
      if (raw && line.contains('<')) {
        for (const auto &match : htmlAnchor.globalMatch(line)) {
          if (match.hasCaptured(2) && SourceFormat::anchorId(match.captured(2)) == fragment) {
            anchor = true;
            standalone = match.capturedLength() == line.size();
            break;
          }
        }
      }
      if (anchor) {
        auto target = b;
        if (standalone)
          do {
            target = target.next();
          } while (target.isValid() && target.text().trimmed().isEmpty());
        goToBlock(target.isValid() ? target : b);
        return true;
      }
    }
    if (exact.isValid()) {
      goToBlock(exact);
      return true;
    }
    return false;
  }
  std::unique_ptr<EntryHistory> takeHistory() {
    auto saved = std::make_unique<EntryHistory>();
    if (bodyLoaded)
      saved->body = page->history.take(page->textCursor(), sourceChanged);
    if (sourceLoaded) {
      saved->source = sourceHistory.take(source->textCursor());
      if (!saved->source.empty())
        saved->sourceText = source->toPlainText();
    }
    if (saved->body.empty() && saved->source.empty())
      return {};
    return saved;
  }
  void loadFile(const QString &body, const QString &rich) {
    // The old document has already been saved or discarded by the caller.
    // Do not render it when changing the initial view of a different file.
    loading = true;
    setPureMarkdownMode(rich.isEmpty());
    const bool quick = rich.isEmpty() && longText(body);
    if (automaticSource || (quick && !inSource())) {
      automaticSource = quick;
      showSource(quick);
    }
    load(body, rich);
  }
  void reloadView(const QString &body, const QString &rich, const QString &ending, bool file = false) {
    auto saved = viewPosition();
    auto contents = [&] { return (saved.raw ? source->document() : page->document())->toRawText(); };
    const auto before = contents();
    if (file) {
      loading = true;
      setPureMarkdownMode(rich.isEmpty());
    }
    load(body, rich, ending);
    // Raw text preserves the document's UTF-16 offsets, including objects and table cells.
    const auto after = contents();
    const int limit = qMin(before.size(), after.size());
    int prefix = 0, suffix = 0;
    while (prefix < limit && before[prefix] == after[prefix])
      ++prefix;
    while (suffix < limit - prefix && before[before.size() - suffix - 1] == after[after.size() - suffix - 1])
      ++suffix;
    auto relocate = [&](int pos) -> int {
      if (pos < prefix || prefix == before.size())
        return pos;
      if (pos >= before.size() - suffix)
        return pos + after.size() - before.size();
      // Edits on both sides: follow a unique unchanged passage if it survived.
      const int start = qMax(0, pos - 48);
      const auto context = QStringView(before).mid(start, pos - start + 48);
      const auto match = after.indexOf(context);
      if (!context.isEmpty() && match >= 0 && after.indexOf(context, match + 1) < 0)
        return match + pos - start;
      return qMin<qsizetype>(pos, after.size() - suffix);
    };
    saved.anchor = relocate(saved.anchor);
    saved.position = relocate(saved.position);
    saved.first = relocate(saved.first);
    restoreView(saved);
  }
  void load(const QString &body, const QString &rich, const QString &ending = {},
            std::unique_ptr<EntryHistory> saved = {}) {
    mouseOrigin.reset();
    keyOrigin.reset();
    ++zoomRevision;
    sourceHighlightTimer.stop();
    outlineTimer.stop();
    outline->clear();
    preeditSelection = nullptr;
    office->showLinkLocation({});
    delimiter.clear();
    beforeDelimiter = {};
    if (!formulaPanel->isHidden())
      formulaPanel->dismiss();
    page->clearImageSelection();
    contentDirty = false;
    loading = true;
    page->paragraphDefault = office->paragraphDefault();
    const auto pairs = body.count("\r\n");
    const auto singles = body.count('\n') + body.count('\r') - 2 * pairs;
    const bool crlf = pairs + singles == 0 ? ending == "CRLF"
                      : pairs == singles ? body.indexOf('\r') == body.indexOf('\n') - 1
                                               && body.indexOf('\r') >= 0
                                         : pairs > singles;
    lineEndings->setCurrentIndex(crlf ? 1 : 0);
    markdown = RawCode::normalized(body);
    html = rich;
    sourceLoaded = bodyLoaded = sourceChanged = false;
    sourceBaseline.clear();
    sourceTitles.clear();
    sourceReferences.clear();
    baselineMarkdown.clear();
    baselineHtml.clear();
    const bool raw = pages->currentWidget() == source;
    if (!raw || (saved && !saved->body.empty()) || !rich.isEmpty()) {
      render();
      if (!rich.isEmpty() && !page->pureMarkdown && standaloneFile)
        markdown = Markdown::write(page->document(), false);
      if (saved)
        page->history.resume(page, std::move(saved->body));
    }
    if (saved && !saved->source.empty()) {
      showSourceText(saved->sourceText);
      sourceHistory.resume(source, std::move(saved->source));
    }
    if (raw) {
      showSourceText(longText(markdown) ? markdown : SourceFormat::format(markdown));
      updateOutline();
    }
    applyCursorOptions();
    syncTools();
    office->resetSearchTarget();
    loading = false;
    if (grammarCheck && pages->currentWidget() == page)
      grammarTimer.start();
  }
};
