#pragma once
#include "document.h"
#include "office.h"
#include "undohistory.h"
#include <cmath>
#include "formula.h"
#include <QEventLoop>
#include <QNetworkAccessManager>
#include <QNetworkReply>
#include <QNetworkRequest>
#include <QSvgRenderer>
#include <climits>
#include <QtWidgets>
#include <qmarkdowntextedit.h>

class CursorUndoItem : public QAbstractUndoItem {
public:
  CursorUndoItem(std::function<void()> undoFn, std::function<void()> redoFn)
      : undoFn(std::move(undoFn)), redoFn(std::move(redoFn)) {}
  void undo() override {
    if (undoFn)
      undoFn();
  }
  void redo() override {
    if (redoFn)
      redoFn();
  }

private:
  std::function<void()> undoFn;
  std::function<void()> redoFn;
};

class WritingPage : public QTextEdit {
  enum DragMode { None, ImageResize, TableResize };
  DragMode dragMode = None;
  int selectedImage = -1;
  int dragImagePos = -1;
  int dragHandle = 0;
  QPoint dragStartPos;
  QRect dragStartRect;
  bool dragFormula = false;
  double dragStartFormulaFont = 0.0;
  double dragStartImageW = 0.0;
  double dragStartImageH = 0.0;
  QTextTable *dragTable = nullptr;
  int dragColumn = 0;
  bool dragTableHorizontal = false;
  int dragRow = 0;
  QList<int> dragStartWidths;
  QList<int> dragColumnMins;
  QList<double> dragStartRowHeights;
  QList<double> dragStartRowPaddings;
  int maxContentWidth = 0;
  int minSideMargin = 16;
  bool fittingImages = false;
  bool fittingTables = false;
  bool syncingLayout = false;
  bool adjustingScrollMargin = false;
  bool reflowing = false;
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
      QImage image = pixmap.toImage()
                         .convertToFormat(QImage::Format_ARGB32)
                         .flipped(Qt::Horizontal);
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
  void updateSideMargins() { setViewportMargins(0, 20, 0, 16); }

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
  static bool nearImageHandle(const QRect &r, const QPoint &p, int &handle) {
    const int t = 8;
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
  double tableCellPaddingSum(const QTextTableCell &cell,
                             double tablePad) const {
    const auto cf = cell.format().toTableCellFormat();
    const double top = cf.hasProperty(QTextFormat::TableCellTopPadding)
                           ? cf.topPadding()
                           : tablePad;
    const double bottom =
        cf.hasProperty(QTextFormat::TableCellBottomPadding)
            ? cf.bottomPadding()
            : tablePad;
    return top + bottom;
  }
  bool tableBoundaryAt(const QPoint &pos, QTextTable **tableOut,
                       int *indexOut,
                       bool *horizontalOut = nullptr) const {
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
    const int tolerance = 8;
    for (auto *table : Markdown::tables(document())) {
      if (!table || table->columns() < 1 || table->rows() < 1)
        continue;
      const QRectF frame = layout->frameBoundingRect(table);
      if (frame.isEmpty())
        continue;
      const double left = frame.left() - scrollX;
      const double right = frame.right() - scrollX;
      const double top = frame.top() - scrollY;
      const double bottom = frame.bottom() - scrollY;
      if (pos.y() >= top - tolerance && pos.y() <= bottom + tolerance) {
        const double distance = qAbs(pos.x() - right);
        if (distance <= tolerance && distance < bestVertical.distance) {
          bestVertical.table = table;
          bestVertical.index = table->columns();
          bestVertical.horizontal = false;
          bestVertical.distance = distance;
        }
      }
      if (pos.x() >= left - tolerance && pos.x() <= right + tolerance) {
        const double distance = qAbs(pos.y() - bottom);
        if (distance <= tolerance && distance < bestHorizontal.distance) {
          bestHorizontal.table = table;
          bestHorizontal.index = table->rows();
          bestHorizontal.horizontal = true;
          bestHorizontal.distance = distance;
        }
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
  QList<int> tableColumnWidths(QTextTable *table) const {
    QList<int> result;
    const auto constraints = table->format().columnWidthConstraints();
    const auto width = table->format().width();
    qreal total = width.type() == QTextLength::FixedLength
                      ? width.rawValue()
                      : document()->textWidth() * width.rawValue() / 100.0;
    if (total <= 0)
      total = qMax(1, viewport()->width());
    if (constraints.size() != table->columns()) {
      for (int i = 0; i < table->columns(); ++i)
        result << qMax(30, qRound(total / table->columns()));
      return result;
    }
    for (const auto &length : constraints) {
      result << (length.type() == QTextLength::FixedLength
                     ? qRound(length.rawValue())
                     : qRound(total * length.rawValue() / 100.0));
    }
    return result;
  }
  QList<int> tableColumnMinimums(QTextTable *table) const {
    QList<int> minimums(table->columns(), 1);
    if (!table)
      return minimums;
    auto *doc = document();
    const QFont baseFont = doc->defaultFont();
    for (int r = 0; r < table->rows(); ++r) {
      for (int c = 0; c < table->columns(); ++c) {
        const auto cell = table->cellAt(r, c);
        if (!cell.isValid())
          continue;
        QTextCursor first = cell.firstCursorPosition();
        QTextCursor last = cell.lastCursorPosition();
        double cellMin = 0.0;
        for (auto b = first.block();
             b.isValid() && b.position() <= last.position(); b = b.next()) {
          QFont font = baseFont;
          const auto cf = b.begin() != b.end()
                              ? b.begin().fragment().charFormat()
                              : b.charFormat();
          if (cf.fontPointSize() > 0)
            font.setPointSizeF(cf.fontPointSize());
          const auto families = cf.fontFamilies().toStringList();
          if (!families.isEmpty())
            font.setFamilies(families);
          const QFontMetricsF fm(font, viewport());
          const double space = fm.horizontalAdvance(QChar::Space);
          double content = 0.0;
          if (auto *lay = b.layout()) {
            for (int i = 0; i < lay->lineCount(); ++i)
              content = qMax(content, lay->lineAt(i).naturalTextWidth());
          }
          if (content <= 0.0)
            content = fm.horizontalAdvance(b.text());
          cellMin = qMax(cellMin, qMax(space, content));
        }
        if (cellMin <= 0.0)
          cellMin = QFontMetricsF(baseFont, viewport()).horizontalAdvance(
              QChar::Space);
        minimums[c] =
            qMax(minimums[c], qMax(1, int(std::ceil(cellMin))));
      }
    }
    return minimums;
  }
  void resizeTableTo(const QPoint &pos) {
    if (!dragTable)
      return;
    if (dragTableHorizontal) {
      const double totalH = [&] {
        double sum = 0.0;
        for (double h : dragStartRowHeights)
          sum += h;
        return sum;
      }();
      if (totalH <= 0.01)
        return;
      const double dy = pos.y() - dragStartPos.y();
      const double tablePad = dragTable->format().cellPadding();
      const double baseSum = 2.0 * tablePad;
      QTextCursor edit(dragTable->firstCursorPosition());
      edit.beginEditBlock();
      int flat = 0;
      for (int row = 0; row < dragTable->rows(); ++row) {
        const double share =
            dragStartRowHeights.value(row, 0.0) / totalH;
        for (int col = 0; col < dragTable->columns(); ++col) {
          auto cell = dragTable->cellAt(row, col);
          const double startSum =
              dragStartRowPaddings.value(flat, baseSum);
          flat++;
          const double startExtra = qMax(0.0, startSum - baseSum);
          const double extra = qMax(0.0, startExtra + dy * share);
          const double newSum = baseSum + extra;
          auto cf = cell.format().toTableCellFormat();
          cf.setTopPadding(tablePad + extra / 2.0);
          cf.setBottomPadding(tablePad + extra - extra / 2.0);
          cell.setFormat(cf);
        }
      }
      edit.endEditBlock();
      viewport()->update();
      return;
    }
    const int columns = dragTable->columns();
    if (dragStartWidths.size() < columns || dragColumn != columns)
      return;
    const int delta = pos.x() - dragStartPos.x();
    int totalStart = 0;
    for (int w : dragStartWidths)
      totalStart += w;
    if (totalStart <= 0)
      return;
    double factor = double(qMax(1, totalStart + delta)) / totalStart;
    double minFactor = 0.0;
    for (int i = 0; i < columns; ++i) {
      const int minWidth = dragColumnMins.value(i, 1);
      if (dragStartWidths[i] > 0)
        minFactor = qMax(minFactor,
                         double(minWidth) / dragStartWidths[i]);
    }
    factor = qMax(factor, minFactor);
    QList<int> widths;
    for (int i = 0; i < columns; ++i) {
      const int minWidth = dragColumnMins.value(i, 1);
      widths << qMax(minWidth,
                     int(std::round(dragStartWidths[i] * factor)));
    }
    QTextCursor edit(dragTable->firstCursorPosition());
    edit.beginEditBlock();
    Markdown::layoutTable(dragTable, widths,
                          qRound(dragTable->format().cellPadding()));
    edit.endEditBlock();
    viewport()->update();
  }

  void resizeImageTo(const QPoint &pos) {
    if (dragImagePos < 0 || dragStartRect.width() < 1)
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
    QPointer<WritingPage> self(this);
    auto restoreCursor = [self](int cursorAnchor, int cursorPos) {
      if (self)
        self->setPendingUndoCursor(cursorAnchor, cursorPos);
    };
    auto *priv = QTextDocumentPrivate::get(doc);
    QTextCursor edit(doc);
    edit.beginEditBlock();
    priv->appendUndoItem(new CursorUndoItem(
        [restoreCursor, anchor, pos] { restoreCursor(anchor, pos); }, {}));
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
    priv->appendUndoItem(new CursorUndoItem(
        {}, [restoreCursor, newAnchor, newPos] {
          restoreCursor(newAnchor, newPos);
        }));
    edit.endEditBlock();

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
  void undoWithCursor() {
    QTextEdit::undo();
    applyPendingUndoCursor();
    if (afterUndoRedo)
      afterUndoRedo();
  }
  void redoWithCursor() {
    QTextEdit::redo();
    applyPendingUndoCursor();
    if (afterUndoRedo)
      afterUndoRedo();
  }
  std::function<void(QImage)> insertPicture;
  std::function<void()> afterPaste;
  std::function<void()> afterInput;
  std::function<void()> afterUndoRedo;
  WritingPage() {
    setFrameShape(QFrame::NoFrame);
    setBackgroundRole(QPalette::Base);
    setAutoFillBackground(true);
    setHorizontalScrollBarPolicy(Qt::ScrollBarAsNeeded);
    setMouseTracking(true);
    viewport()->setMouseTracking(true);
    viewport()->installEventFilter(this);
    installEventFilter(this);
    marginArrow = mirroredArrowCursor();
    updateSideMargins();
    document()->setBaseUrl(QUrl::fromLocalFile(dataDirectory() + "/"));
    document()->setDocumentMargin(0);
    connect(document(), &QTextDocument::contentsChanged, this, [this] {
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
  void syncTextWidth() { reflowLayout(); }
  int chineseIndentWidth(const QTextBlock &b) const {
    auto *doc = document();
    double size = doc->defaultFont().pointSizeF();
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto cf = frag.charFormat();
      if (cf.fontPointSize() > 0 && !frag.text().trimmed().isEmpty()) {
        size = cf.fontPointSize();
        break;
      }
    }
    QFont font = doc->defaultFont();
    if (size > 0)
      font.setPointSizeF(size);
    return qMax(0, qRound(QFontMetricsF(font, viewport())
                              .horizontalAdvance(QStringLiteral("中中"))));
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
      const int want = chineseIndentWidth(b);
      if (qAbs(f.textIndent() - want) > 0.5) {
        f.setTextIndent(want);
        changes.append({b.position(), f});
      }
    }
    if (changes.isEmpty())
      return;
    auto *priv = QTextDocumentPrivate::get(doc);
    const bool undoWas = priv->undoEnabled;
    priv->undoEnabled = false;
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.first);
      edit.setBlockFormat(change.second);
    }
    edit.endEditBlock();
    priv->undoEnabled = undoWas;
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
  void setCodeWrap(bool on) {
    preferences().setValue("codeWrap", on);
    preferences().sync();
    reflowLayout();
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
    struct Change {
      int from, to;
      QTextCharFormat format;
    };
    QList<Change> changes;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      const auto bf = b.blockFormat();
      const qreal baseL =
          bf.hasProperty(LayoutMeta::BaseLeft)
              ? bf.property(LayoutMeta::BaseLeft).toDouble()
              : bf.leftMargin();
      const qreal baseR =
          bf.hasProperty(LayoutMeta::BaseRight)
              ? bf.property(LayoutMeta::BaseRight).toDouble()
              : bf.rightMargin();
      const int available = qMax(
          40, int(std::floor(double(vpW) - 2.0 * side - baseL - baseR -
                             qMax(0.0, bf.textIndent()))));
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto cf = frag.charFormat();
        if (!cf.isImageFormat())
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
          QImage source(
              doc->baseUrl().resolved(QUrl(img.name())).toLocalFile());
          if (!source.isNull()) {
            if (wantedW <= 0)
              wantedW = source.width();
            if (wantedH <= 0)
              wantedH = source.height();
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
          if (qAbs(factor - 1.0) > 1e-6) {
            img.setProperty(ZoomMeta::ImageWidth, wantedW);
            img.setProperty(ZoomMeta::ImageHeight, wantedH);
          }
        }
        const bool geometryChanged =
            std::abs(img.width() - targetW) > 0.01 ||
            std::abs(img.height() - targetH) > 0.01;
        const bool propsChanged = needStore != hasWanted;
        if (!geometryChanged && !propsChanged)
          continue;
        img.setWidth(targetW);
        img.setHeight(targetH);
        changes.append({frag.position(), frag.position() + frag.length(), img});
      }
    }
    if (changes.isEmpty())
      return;
    fittingImages = true;
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.from);
      edit.setPosition(change.to, QTextCursor::KeepAnchor);
      edit.setCharFormat(change.format);
    }
    edit.endEditBlock();
    fittingImages = false;
    viewport()->update();
  }
  void fitTablesToWidth() {
    if (fittingTables)
      return;
    auto *doc = document();
    if (!doc || doc->textWidth() <= 1)
      return;
    const bool fit = preferences().value("fitLargeTables", true).toBool();
    const int vpW = qMax(1, viewport()->width());
    const int side = desiredSideMargin(vpW);
    const int maxWidth = qMax(20, vpW - 2 * side);
    fittingTables = true;
    for (auto *table : Markdown::tables(doc)) {
      if (!table || table->columns() < 1)
        continue;
      const auto old = table->format();
      const auto alignment = old.alignment();
      const bool hasBase = old.hasProperty(TableMeta::BaseWidths);
      const bool hasBasePad = old.hasProperty(TableMeta::BasePadding);
      if (!fit) {
        if (hasBase || hasBasePad) {
          QList<int> baseWidths;
          if (hasBase) {
            for (const QString &value :
                 old.property(TableMeta::BaseWidths).toStringList())
              baseWidths << value.toInt();
          }
          if (baseWidths.size() != table->columns())
            baseWidths = tableColumnWidths(table);
          int basePad = hasBasePad
                            ? old.property(TableMeta::BasePadding).toInt()
                            : qRound(old.cellPadding());
          Markdown::layoutTable(table, baseWidths, basePad);
          auto fmt = table->format();
          fmt.setAlignment(alignment);
          fmt.clearProperty(TableMeta::BaseWidths);
          fmt.clearProperty(TableMeta::BasePadding);
          table->setFormat(fmt);
        }
        continue;
      }
      if (old.width().type() != QTextLength::FixedLength && !hasBase)
        continue;
      QList<int> baseWidths;
      if (hasBase) {
        for (const QString &value :
             old.property(TableMeta::BaseWidths).toStringList())
          baseWidths << value.toInt();
      } else {
        baseWidths = tableColumnWidths(table);
      }
      if (baseWidths.size() != table->columns())
        continue;
      int basePad = hasBasePad ? old.property(TableMeta::BasePadding).toInt()
                               : qRound(old.cellPadding());
      auto apply = [&](const QList<int> &widths, int pad) -> qreal {
        Markdown::layoutTable(table, widths, pad);
        auto fmt = table->format();
        fmt.setAlignment(alignment);
        table->setFormat(fmt);
        auto *layout = doc->documentLayout();
        if (!layout)
          return 0.0;
        layout->documentSize();
        return layout->frameBoundingRect(table).width();
      };
      const double baseW = apply(baseWidths, basePad);
      if (baseW <= maxWidth + 0.5) {
        if (hasBase || hasBasePad) {
          auto fmt = table->format();
          fmt.clearProperty(TableMeta::BaseWidths);
          fmt.clearProperty(TableMeta::BasePadding);
          table->setFormat(fmt);
        }
        continue;
      }
      const double zeroW = apply(baseWidths, 0);
      QList<int> chosenWidths = baseWidths;
      int chosenPad = 0;
      if (zeroW <= maxWidth + 0.5) {
        int lo = 0, hi = basePad;
        while (lo < hi) {
          const int mid = (lo + hi + 1) / 2;
          const double w = apply(baseWidths, mid);
          if (w <= maxWidth + 0.5)
            lo = mid;
          else
            hi = mid - 1;
        }
        chosenPad = lo;
        apply(baseWidths, chosenPad);
      } else {
        const int count = baseWidths.size();
        const double ratio = maxWidth / qMax(1.0, zeroW);
        QList<int> scaled;
        for (int w : baseWidths)
          scaled << qMax(20, int(std::floor(w * ratio)));
        double current = apply(scaled, 0);
        int guard = 0;
        while (current > maxWidth + 0.5 && guard++ < count * 4 + 10) {
          double overflow = current - maxWidth;
          bool changed = false;
          for (int i = count - 1; i >= 0 && overflow > 0.01; --i) {
            const int reducible = scaled[i] - 20;
            if (reducible <= 0)
              continue;
            const int cut = qMin(reducible,
                                 qMax(1, int(std::ceil(overflow))));
            scaled[i] -= cut;
            overflow -= cut;
            changed = true;
          }
          if (!changed)
            break;
          current = apply(scaled, 0);
        }
        chosenWidths = scaled;
        chosenPad = 0;
        apply(chosenWidths, chosenPad);
      }
      auto fmt = table->format();
      QStringList baseList;
      for (int w : baseWidths)
        baseList << QString::number(w);
      fmt.setProperty(TableMeta::BaseWidths, baseList);
      fmt.setProperty(TableMeta::BasePadding, basePad);
      fmt.setAlignment(alignment);
      table->setFormat(fmt);
    }
    fittingTables = false;
  }

  void reflowLayout() {
    if (reflowing)
      return;
    auto *doc = document();
    if (!doc)
      return;
    reflowing = true;
    auto *priv = QTextDocumentPrivate::get(doc);
    const bool undoWas = priv->undoEnabled;
    priv->undoEnabled = false;
    const int vpW = qMax(1, viewport()->width());
    const int side = desiredSideMargin(vpW);
    currentSide = side;
    if (doc->textWidth() <= 1)
      doc->setTextWidth(vpW);
    {
      const double zoom = ZoomMeta::factor(doc);
      struct FormulaFix {
        int from, to;
        QTextCharFormat format;
      };
      QList<FormulaFix> fixes;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const auto cf = frag.charFormat();
          if (!FormulaMeta::isFormula(cf))
            continue;
          double scale = 1.0;
          const double font = FormulaMeta::effectiveFontSize(cf, zoom, &scale);
          if (font <= 0.1 || qAbs(scale - 1.0) <= 0.002)
            continue;
          auto nf = cf;
          FormulaMeta::setBaseFontSize(nf, font, zoom);
          if (nf != cf)
            fixes.append({frag.position(), frag.position() + frag.length(), nf});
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
    }
    fitLargeImages();
    const bool codeWrap = preferences().value("codeWrap", true).toBool();
    {
      QList<QPair<int, QTextBlockFormat>> nonBreakChanges;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        if (!Markdown::code(b) || QTextCursor(b).currentTable())
          continue;
        auto f = b.blockFormat();
        const bool want = !codeWrap;
        if (f.nonBreakableLines() != want) {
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
        double maxLineW = 0.0;
        if (auto *lay = b.layout())
          for (int i = 0; i < lay->lineCount(); ++i) {
            const auto line = lay->lineAt(i);
            maxLineW = qMax(maxLineW, line.naturalTextWidth());
          }
        codeLineWidths.insert(b.position(), maxLineW);
        runPositions.append(b.position());
        const auto f = b.blockFormat();
        const qreal baseL =
            f.hasProperty(LayoutMeta::BaseLeft)
                ? f.property(LayoutMeta::BaseLeft).toDouble()
                : f.leftMargin();
        const qreal baseR =
            f.hasProperty(LayoutMeta::BaseRight)
                ? f.property(LayoutMeta::BaseRight).toDouble()
                : f.rightMargin();
        const double fitLimit = vpW - 2.0 * side - baseL - baseR;
        if (maxLineW > fitLimit + 0.01)
          runOverflow = true;
      }
      flushCodeRun();
    }
    // Convert percentage-width tables to viewport-relative fixed widths.
    for (auto *table : Markdown::tables(doc)) {
      if (!table || table->columns() < 1)
        continue;
      const auto old = table->format();
      const int cols = table->columns();
      QStringList pct;
      if (old.hasProperty(TableMeta::PercentInfo)) {
        pct = old.property(TableMeta::PercentInfo).toStringList();
      } else if (old.width().type() == QTextLength::PercentageLength) {
        pct << QString::number(old.width().rawValue());
        const auto cons = old.columnWidthConstraints();
        if (cons.size() == cols) {
          for (const auto &length : cons)
            pct << QString::number(length.type() == QTextLength::PercentageLength
                                       ? length.rawValue()
                                       : 0.0);
        } else {
          for (int i = 0; i < cols; ++i)
            pct << QString::number(100.0 / cols);
        }
      }
      if (pct.size() != cols + 1)
        continue;
      const double tablePct = pct.at(0).toDouble();
      double sum = 0.0;
      QList<double> colPct;
      bool valid = tablePct > 0.0;
      for (int i = 1; i <= cols; ++i) {
        const double v = pct.at(i).toDouble();
        if (v <= 0.0) {
          valid = false;
          break;
        }
        colPct << v;
        sum += v;
      }
      if (!valid || sum <= 0.0)
        continue;
      const int targetTotal =
          qMax(20, qRound((vpW - 8) * tablePct / 100.0));
      QList<int> widths;
      int remaining = targetTotal;
      for (int i = 0; i < cols; ++i) {
        int w = i == cols - 1
                    ? remaining
                    : qMax(20, int(std::round(targetTotal * colPct.at(i) /
                                              sum)));
        w = qBound(20, w, qMax(20, remaining - 20 * (cols - 1 - i)));
        widths << w;
        remaining -= w;
      }
      Markdown::layoutTable(table, widths, qRound(old.cellPadding()));
      auto nf = table->format();
      nf.setProperty(TableMeta::PercentInfo, pct);
      nf.setAlignment(old.alignment());
      table->setFormat(nf);
    }
    fitTablesToWidth();

    struct BlockLayout {
      bool visual = false;
      bool code = false;
      bool padded = false;
      bool inTable = false;
      double width = 0.0;
      double xw = 0.0;
      double baseL = 0.0;
      double baseR = 0.0;
      Qt::Alignment align = Qt::AlignLeft;
    };
    QHash<int, BlockLayout> layouts;
    double leftOverflow = 0.0;
    auto alignmentOf = [](Qt::Alignment a) {
      if (a.testFlag(Qt::AlignHCenter))
        return Qt::Alignment(Qt::AlignHCenter);
      if (a.testFlag(Qt::AlignRight))
        return Qt::Alignment(Qt::AlignRight);
      return Qt::Alignment(Qt::AlignLeft);
    };
    auto addOverflow = [&](const BlockLayout &info) {
      if (info.width <= vpW)
        return;
      double over = 0.0;
      if (info.align.testFlag(Qt::AlignHCenter))
        over = (info.width - vpW) / 2.0;
      else if (info.align.testFlag(Qt::AlignRight))
        over = info.width - vpW;
      leftOverflow = qMax(leftOverflow, over);
    };
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      BlockLayout info;
      info.inTable = QTextCursor(b).currentTable() != nullptr;
      const auto bf = b.blockFormat();
      if (!info.inTable && Markdown::code(b) && !codeWrap) {
        const double maxLineW = codeLineWidths.value(b.position(), 0.0);
        if (maxLineW > 0.0 && codeVisualPositions.contains(b.position())) {
          info.visual = true;
          info.code = true;
          info.padded = true;
          info.width = maxLineW;
          info.align = alignmentOf(bf.alignment());
          info.baseL = bf.hasProperty(LayoutMeta::BaseLeft)
                           ? bf.property(LayoutMeta::BaseLeft).toDouble()
                           : bf.leftMargin();
          info.baseR = bf.hasProperty(LayoutMeta::BaseRight)
                           ? bf.property(LayoutMeta::BaseRight).toDouble()
                           : bf.rightMargin();
          const double leftEdge = side + info.baseL;
          const double rightEdge = vpW - side - info.baseR;
          info.xw = info.align.testFlag(Qt::AlignHCenter)
                        ? (leftEdge + rightEdge) / 2.0 - info.width / 2.0
                        : info.align.testFlag(Qt::AlignRight)
                              ? rightEdge - info.width
                              : leftEdge;
          if (info.xw < 0)
            leftOverflow = qMax(leftOverflow, -info.xw);
        }
      } else if (!info.inTable) {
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
            if (cf.property(FormulaMeta::Display).toBool()) {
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
        const qreal baseL =
            bf.hasProperty(LayoutMeta::BaseLeft)
                ? bf.property(LayoutMeta::BaseLeft).toDouble()
                : bf.leftMargin();
        const qreal baseR =
            bf.hasProperty(LayoutMeta::BaseRight)
                ? bf.property(LayoutMeta::BaseRight).toDouble()
                : bf.rightMargin();
        const double fitLimit =
            vpW - 2.0 * side - baseL - baseR - qMax(0.0, bf.textIndent());
        bool visual = hasImage && maxImageW > fitLimit + 0.01;
        bool formulaVisual = false;
        double visualWidth = maxImageW;
        if (hasDisplayFormula && maxDisplayFormulaW > fitLimit + 0.01) {
          visual = true;
          formulaVisual = true;
          visualWidth = qMax(visualWidth, maxDisplayFormulaW);
        }
        if (hasInlineFormula && maxInlineFormulaW > 0.0 &&
            ((!hasText && maxInlineFormulaW > fitLimit + 0.01) ||
             maxInlineFormulaW > vpW)) {
          visual = true;
          formulaVisual = true;
          visualWidth = qMax(visualWidth, maxInlineFormulaW);
        }
        if (visual && visualWidth > 0.0) {
          info.visual = true;
          info.width = visualWidth;
          info.align = alignmentOf(bf.alignment());
          info.padded = true;
          info.baseL = baseL;
          info.baseR = baseR;
          const double leftEdge = side + baseL;
          const double rightEdge = vpW - side - baseR;
          info.xw =
              info.align.testFlag(Qt::AlignHCenter)
                  ? (leftEdge + rightEdge) / 2.0 - info.width / 2.0
                  : info.align.testFlag(Qt::AlignRight)
                        ? rightEdge - info.width
                        : leftEdge;
          if (info.xw < 0)
            leftOverflow = qMax(leftOverflow, -info.xw);
          (void)formulaVisual;
        }
      }
      layouts.insert(b.position(), info);
    }
    struct TableLayout {
      QTextTable *table = nullptr;
      double width = 0.0;
      Qt::Alignment align = Qt::AlignLeft;
      qreal inset = 0.0;
    };
    QList<TableLayout> tableLayouts;
    for (auto *table : Markdown::tables(doc)) {
      if (!table)
        continue;
      const auto tf = table->format();
      double W = 0.0;
      if (tf.width().type() == QTextLength::FixedLength)
        W = tf.width().rawValue();
      else if (tf.width().type() == QTextLength::PercentageLength)
        W = vpW * tf.width().rawValue() / 100.0;
      if (W <= 0.0)
        continue;
      const auto align = alignmentOf(tf.alignment());
      const double leftEdge = side;
      const double rightEdge = vpW - side;
      const double xw =
          align.testFlag(Qt::AlignHCenter)
              ? (leftEdge + rightEdge) / 2.0 - W / 2.0
              : align.testFlag(Qt::AlignRight) ? rightEdge - W : leftEdge;
      if (xw < 0)
        leftOverflow = qMax(leftOverflow, -xw);
      tableLayouts.append(
          {table, W, align,
           qreal(tf.cellPadding()) + 2.0 * qreal(tf.border())});
    }
    const int L = qMax(0, int(std::ceil(leftOverflow - 1e-6)));
    const qreal docTW = qreal(L + vpW);
    if (qAbs(doc->textWidth() - docTW) > 0.01)
      doc->setTextWidth(docTW);

    QList<QPair<int, QTextBlockFormat>> blockChanges;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      const BlockLayout info = layouts.value(b.position());
      auto f = b.blockFormat();
      const qreal baseL =
          f.hasProperty(LayoutMeta::BaseLeft)
              ? f.property(LayoutMeta::BaseLeft).toDouble()
              : f.leftMargin();
      const qreal baseR =
          f.hasProperty(LayoutMeta::BaseRight)
              ? f.property(LayoutMeta::BaseRight).toDouble()
              : f.rightMargin();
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
        } else if (info.visual) {
          const double xw =
              info.align.testFlag(Qt::AlignHCenter)
                  ? (vpW - info.width) / 2.0
                  : info.align.testFlag(Qt::AlignRight)
                        ? vpW - info.width
                        : 0.0;
          if (info.width <= vpW)
            newL = L + baseL;
          else
            newL = qMax(0.0, L + xw) + baseL;
          newR = baseR;
        } else {
          newL = L + side + baseL;
          newR = side + baseR;
        }
      }
      const bool propChanged = !f.hasProperty(LayoutMeta::BaseLeft) ||
                               !f.hasProperty(LayoutMeta::BaseRight);
      if (qAbs(f.leftMargin() - newL) <= 0.01 &&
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
    for (const TableLayout &info : tableLayouts) {
      auto *table = info.table;
      auto tf = table->format();
      const double leftEdge = side;
      const double rightEdge = vpW - side;
      const double xw =
          info.align.testFlag(Qt::AlignHCenter)
              ? (leftEdge + rightEdge) / 2.0 - info.width / 2.0
              : info.align.testFlag(Qt::AlignRight)
                    ? rightEdge - info.width
                    : leftEdge;
      const double desiredX = L + xw;
      double nativeOffset = 0.0;
      if (info.width <= docTW) {
        if (info.align.testFlag(Qt::AlignHCenter))
          nativeOffset = (docTW - info.width) / 2.0;
        else if (info.align.testFlag(Qt::AlignRight))
          nativeOffset = docTW - info.width;
      }
      const qreal lm = desiredX - info.inset - nativeOffset;
      tf.setLeftMargin(lm);
      table->setFormat(tf);
    }
    const int oldCanvasLeft = canvasLeft;
    canvasLeft = L;
    document()->markContentsDirty(0, document()->characterCount());
    priv->undoEnabled = undoWas;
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
  void clearImageSelection() {
    if (selectedImage >= 0) {
      selectedImage = -1;
      viewport()->update();
    }
  }
  QString copyImageSourceToAsset(const QString &source,
                                 const QUrl &baseUrl = {}) {
    const QString src = source.trimmed();
    if (src.isEmpty())
      return {};
    if (src.startsWith("assets/"))
      return src;
    QImage image;
    if (src.startsWith("data:", Qt::CaseInsensitive)) {
      const int comma = src.indexOf(',');
      if (comma < 0)
        return {};
      image = QImage::fromData(
          QByteArray::fromBase64(src.mid(comma + 1).toLatin1()));
    } else {
      QUrl url(src);
      if (src.startsWith("//")) {
        const QString scheme = baseUrl.isValid() && !baseUrl.scheme().isEmpty()
                                   ? baseUrl.scheme()
                                   : QString("https");
        url = QUrl(scheme + ":" + src);
      } else if (url.isRelative() && baseUrl.isValid()) {
        url = baseUrl.resolved(url);
      }
      if (url.isLocalFile()) {
        image = QImage(url.toLocalFile());
      } else if (QFile::exists(src)) {
        image = QImage(src);
      } else if (url.scheme() == "http" || url.scheme() == "https") {
        QNetworkAccessManager manager;
        QNetworkRequest request(url);
        request.setAttribute(QNetworkRequest::RedirectPolicyAttribute,
                             QNetworkRequest::NoLessSafeRedirectPolicy);
        request.setHeader(QNetworkRequest::UserAgentHeader,
                          "Mozilla/5.0 Guidance");
        QNetworkReply *reply = manager.get(request);
        QEventLoop loop;
        QTimer timer;
        timer.setSingleShot(true);
        QObject::connect(reply, &QNetworkReply::finished, &loop,
                         &QEventLoop::quit);
        QObject::connect(&timer, &QTimer::timeout, reply,
                         &QNetworkReply::abort);
        timer.start(8000);
        if (reply->isRunning())
          loop.exec();
        const QByteArray bytes = reply->readAll();
        reply->deleteLater();
        if (!bytes.isEmpty())
          image = QImage::fromData(bytes);
      }
    }
    if (image.isNull())
      return {};
    return Formatting::saveAsset(image);
  }
  QString localizeHtmlImages(const QString &html) {
    static const QRegularExpression tagRe(
        "<img\\b[^>]*>", QRegularExpression::CaseInsensitiveOption);
    static const QRegularExpression srcRe(
        "\\bsrc\\s*=\\s*(?:\"([^\"]*)\"|'([^']*)'|([^\\s>]+))",
        QRegularExpression::CaseInsensitiveOption);
    static const QRegularExpression baseRe(
        "<base\\b[^>]*\\bhref\\s*=\\s*(?:\"([^\"]*)\"|'([^']*)'|([^\\s>]+))",
        QRegularExpression::CaseInsensitiveOption);
    QUrl baseUrl;
    const auto baseMatch = baseRe.match(html);
    if (baseMatch.hasMatch()) {
      QString href = baseMatch.captured(1);
      if (href.isEmpty())
        href = baseMatch.captured(2);
      if (href.isEmpty())
        href = baseMatch.captured(3);
      baseUrl = QUrl(href);
    }
    QString result;
    int last = 0;
    auto it = tagRe.globalMatch(html);
    while (it.hasNext()) {
      const auto match = it.next();
      const QString tag = match.captured(0);
      const auto srcMatch = srcRe.match(tag);
      if (!srcMatch.hasMatch())
        continue;
      QString src = srcMatch.captured(1);
      if (src.isEmpty())
        src = srcMatch.captured(2);
      if (src.isEmpty())
        src = srcMatch.captured(3);
      const QString stored = copyImageSourceToAsset(src, baseUrl);
      if (stored.isEmpty())
        continue;
      QString newTag = tag;
      newTag.replace(srcMatch.capturedStart(), srcMatch.capturedLength(),
                     "src=\"" + stored + "\"");
      result += html.mid(last, match.capturedStart() - last) + newTag;
      last = match.capturedEnd();
    }
    result += html.mid(last);
    return result;
  }
  void copyPlain() {
    auto c = textCursor();
    if (!c.hasSelection())
      return;
    QApplication::clipboard()->setText(
        c.selectedText().replace(QChar::ParagraphSeparator, '\n'));
  }
  void copyRich() {
    if (preferences().value("pureMarkdown", false).toBool()) {
      copyPlain();
      return;
    }
    auto c = textCursor();
    if (!c.hasSelection())
      return;
    auto *mime = new QMimeData;
    mime->setText(c.selectedText().replace(QChar::ParagraphSeparator, '\n'));
    mime->setHtml(QTextDocumentFragment(c).toHtml());
    std::unique_ptr<QTextDocument> copy(document()->clone());
    QTextCursor trim(copy.get());
    const int start = c.selectionStart(), end = c.selectionEnd(),
              len = end - start;
    if (start > 0) {
      trim.setPosition(0);
      trim.setPosition(start, QTextCursor::KeepAnchor);
      trim.removeSelectedText();
    }
    const int total = qMax(0, copy->characterCount() - 1);
    if (len < total) {
      trim.setPosition(len);
      trim.setPosition(total, QTextCursor::KeepAnchor);
      trim.removeSelectedText();
    }
    mime->setData("application/x-guidance-rich",
                  RichDocument::write(copy.get()).toUtf8());
    QApplication::clipboard()->setMimeData(mime);
  }
  void pasteRich() {
    if (preferences().value("pureMarkdown", false).toBool()) {
      pastePlain();
      return;
    }
    auto *mime = QApplication::clipboard()->mimeData();
    if (!mime)
      return;
    if (mime->hasFormat("application/x-guidance-rich")) {
      QTextDocument temp;
      temp.setBaseUrl(document()->baseUrl());
      if (RichDocument::read(
              &temp, QString::fromUtf8(
                         mime->data("application/x-guidance-rich")))) {
        QTextCursor c = textCursor();
        c.insertFragment(QTextDocumentFragment(&temp));
        setTextCursor(c);
        if (afterPaste)
          afterPaste();
        reflowLayout();
        return;
      }
    }
    if (mime->hasHtml()) {
      auto c = textCursor();
      QString html = normalizeClipboardHtml(mime->html());
      if (preferences().value("copyPastedImages", true).toBool())
        html = localizeHtmlImages(html);
      c.insertHtml(html);
      setTextCursor(c);
      if (afterPaste)
        afterPaste();
      reflowLayout();
      return;
    }
    if (mime->hasImage() || mime->hasUrls()) {
      insertFromMimeData(mime);
      return;
    }
    if (mime->hasText()) {
      const QString pasted = mime->text();
      auto c = textCursor();
      const bool literalCode =
          Markdown::code(c.block()) || c.charFormat().fontFixedPitch() ||
          c.charFormat().isImageFormat();
      const bool insertAsSource =
          preferences().value("insertAsSource", false).toBool();
      if (literalCode || insertAsSource) {
        c.beginEditBlock();
        if (c.hasSelection())
          c.removeSelectedText();
        c.insertText(pasted);
        c.endEditBlock();
        setTextCursor(c);
        if (!literalCode && afterPaste)
          afterPaste();
        reflowLayout();
        return;
      }
      QTextDocument temp;
      temp.setBaseUrl(document()->baseUrl());
      const double zoom = ZoomMeta::factor(document());
      double baseFont = document()->defaultFont().pointSizeF();
      if (baseFont <= 0.1)
        baseFont = 11.0;
      if (Formula::containsFormula(pasted)) {
        Formula::readMarkdown(
            &temp, pasted,
            [baseFont, zoom](const QString &source, bool display,
                             double storedFont) {
              const double font = storedFont > 0.1 ? storedFont : baseFont;
              return Formula::makeFormat(source, display, font, zoom);
            });
      } else {
        Markdown::read(&temp, pasted);
      }
      c.beginEditBlock();
      if (c.hasSelection())
        c.removeSelectedText();
      c.insertFragment(QTextDocumentFragment(&temp));
      c.endEditBlock();
      setTextCursor(c);
      if (afterPaste)
        afterPaste();
      reflowLayout();
    }
  }
  void pastePlain() {
    auto *mime = QApplication::clipboard()->mimeData();
    if (!mime)
      return;
    auto c = textCursor();
    c.insertText(mime->text());
    setTextCursor(c);
    reflowLayout();
  }
  QString normalizeClipboardHtml(QString html) const {
    static const QRegularExpression sizeRule(
        R"(font-size\s*:\s*([0-9]+(?:\.[0-9]+)?)\s*(px|pt|em|rem|%))",
        QRegularExpression::CaseInsensitiveOption);
    double baseSize = document()->defaultFont().pointSizeF();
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
    QTextCharFormat f = c.charFormat();
    if (Markdown::code(c.block()) || f.fontFixedPitch() ||
        f.isImageFormat() || f.objectType() != QTextFormat::NoObject)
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
    if (c.hasSelection())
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
  int pendingUndoAnchor = -1;
  int pendingUndoPos = -1;
  bool pendingUndoScheduled = false;
  void setPendingUndoCursor(int cursorAnchor, int cursorPos) {
    pendingUndoAnchor = cursorAnchor;
    pendingUndoPos = cursorPos;
    if (!pendingUndoScheduled) {
      pendingUndoScheduled = true;
      QTimer::singleShot(0, this, [this] {
        pendingUndoScheduled = false;
        applyPendingUndoCursor();
      });
    }
  }
  void applyPendingUndoCursor() {
    if (pendingUndoAnchor < 0 || pendingUndoPos < 0)
      return;
    auto *document = this->document();
    const int limit = qMax(0, document->characterCount() - 1);
    QTextCursor c(document);
    c.setPosition(qBound(0, pendingUndoAnchor, limit));
    c.setPosition(qBound(0, pendingUndoPos, limit), QTextCursor::KeepAnchor);
    pendingUndoAnchor = -1;
    pendingUndoPos = -1;
    setTextCursor(c);
    ensureCursorVisible();
  }
  void scrollViewByLine(int direction) {
    auto *bar = verticalScrollBar();
    if (!bar)
      return;
    int step = cursorRect().height();
    if (step <= 0)
      step = QFontMetrics(document()->defaultFont()).lineSpacing();
    step = qBound(4, step, 200);
    bar->setValue(bar->value() + direction * step);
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
        c.insertText(unit, c.blockCharFormat());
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
      QTextBlock b = c.block();
      QString line = b.text();
      int p = c.positionInBlock();
      if (!c.hasSelection() && p > 0 && p < line.size() &&
          line.at(p - 1) == QLatin1Char('{') &&
          line.at(p) == QLatin1Char('}')) {
        const QString base = codeLeadingWhitespace(line);
        const QString inner = base + unit;
        QTextBlockFormat bf = b.blockFormat();
        QTextCharFormat cf = c.charFormat();
        c.beginEditBlock();
        c.movePosition(QTextCursor::Right, QTextCursor::KeepAnchor);
        c.removeSelectedText();
        c.insertBlock(bf, cf);
        c.insertText(inner, cf);
        c.insertBlock(bf, cf);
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
      const QTextBlockFormat bf = b.blockFormat();
      const QTextCharFormat cf = c.charFormat();
      c.insertBlock(bf, cf);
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

    if (key == Qt::Key_Backspace && !c.hasSelection()) {
      // handled below, key is not Backspace here but keep structure simple
    }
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

  void keyPressEvent(QKeyEvent *event) override {
    const auto lineMods = event->modifiers() & ~Qt::KeypadModifier;
    if ((event->key() == Qt::Key_Up || event->key() == Qt::Key_Down) &&
        lineMods == (Qt::ControlModifier | Qt::AltModifier)) {
      scrollViewByLine(event->key() == Qt::Key_Up ? -1 : 1);
      event->accept();
      return;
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
    if (ctrlOnly && event->key() == Qt::Key_X) {
      auto c = textCursor();
      if (!c.hasSelection()) {
        event->ignore();
        return;
      }
      const bool rich = preferences().value("copyRichByDefault", true).toBool();
      if (rich)
        copyRich();
      else
        copyPlain();
      c.removeSelectedText();
      setTextCursor(c);
      return;
    }
    const auto handleMods = event->modifiers();
    if (Markdown::code(textCursor().block()) &&
        !(handleMods & (Qt::ControlModifier | Qt::AltModifier |
                        Qt::MetaModifier))) {
      if (handleCodeBlockKeyPress(event)) {
        event->accept();
        return;
      }
    }
    const bool lineBreak = event->key() == Qt::Key_Return ||
                           event->key() == Qt::Key_Enter;
    const auto textMods = event->modifiers();
    if (!lineBreak && !event->text().isEmpty() &&
        event->text().at(0).isPrint() &&
        !(textMods & (Qt::ControlModifier | Qt::AltModifier |
                      Qt::MetaModifier))) {
      if (insertTextWithScriptFonts(event->text())) {
        event->accept();
        return;
      }
    }
    const int blocksBefore = lineBreak ? document()->blockCount() : 0;
    QTextEdit::keyPressEvent(event);
    if (lineBreak && document()->blockCount() == blocksBefore) {
      QTextCursor c = textCursor();
      c.beginEditBlock();
      if (c.hasSelection())
        c.removeSelectedText();
      c.insertBlock();
      c.endEditBlock();
      setTextCursor(c);
    }
    if (lineBreak) {
      QTimer::singleShot(0, this, [this] {
        if (!reflowing)
          reflowLayout();
      });
    }
  }
  void inputMethodEvent(QInputMethodEvent *event) override {
    QTextEdit::inputMethodEvent(event);
  }
  void contextMenuEvent(QContextMenuEvent *event) override {
    QMenu menu(this);
    const bool hasSelection = textCursor().hasSelection();
    auto *undoAction =
        menu.addAction("撤销", this, [this] { undoWithCursor(); });
    undoAction->setEnabled(document()->isUndoAvailable());
    auto *redoAction =
        menu.addAction("重做", this, [this] { redoWithCursor(); });
    redoAction->setEnabled(document()->isRedoAvailable());
    menu.addSeparator();
    auto *cutAction = menu.addAction("剪切", this, [this] { cut(); });
    cutAction->setEnabled(hasSelection);
    auto *copyRichAction =
        menu.addAction("复制（保留格式）", this, [this] { copyRich(); });
    copyRichAction->setEnabled(hasSelection);
    auto *copyPlainAction =
        menu.addAction("复制为纯文本", this, [this] { copyPlain(); });
    copyPlainAction->setEnabled(hasSelection);
    menu.addSeparator();
    menu.addAction("粘贴（保留格式）", this, [this] { pasteRich(); });
    menu.addAction("粘贴为纯文本", this, [this] { pastePlain(); });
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
        const QString name = ic.charFormat().toImageFormat().name();
        const QString filePath =
            document()->baseUrl().resolved(QUrl(name)).toLocalFile();
        if (QFile::exists(filePath)) {
          menu.addSeparator();
          menu.addAction("打开图片", this, [filePath] {
            QDesktopServices::openUrl(QUrl::fromLocalFile(filePath));
          });
          menu.addAction("打开所在目录", this, [filePath] {
            QDesktopServices::openUrl(
                QUrl::fromLocalFile(QFileInfo(filePath).absolutePath()));
          });
        }
      }
    }
    menu.addSeparator();
    menu.addAction("全选", this, [this] { selectAll(); });
    menu.exec(event->globalPos());
    event->accept();
  }
  bool canInsertFromMimeData(const QMimeData *data) const override {
    return data->hasImage() || data->hasUrls() ||
           QTextEdit::canInsertFromMimeData(data);
  }
  void insertFromMimeData(const QMimeData *data) override {
    const bool copyAssets =
        preferences().value("copyPastedImages", true).toBool();
    if (data->hasImage()) {
      insertPicture(qvariant_cast<QImage>(data->imageData()));
      return;
    }
    if (data->hasUrls()) {
      bool handled = false;
      for (auto url : data->urls())
        if (url.isLocalFile()) {
          QImage image(url.toLocalFile());
          if (!image.isNull()) {
            if (copyAssets) {
              insertPicture(image);
            } else {
              QTextCursor c = textCursor();
              QTextImageFormat format;
              format.setName(url.toLocalFile());
              format.setWidth(image.width());
              format.setHeight(image.height());
              c.insertImage(format);
              setTextCursor(c);
              reflowLayout();
            }
            handled = true;
          }
        }
      if (handled)
        return;
    }
    QTextEdit::insertFromMimeData(data);
  }
  void refreshFormulaResources() {
    auto *doc = document();
    if (!doc)
      return;
    bool changed = false;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto cf = it.fragment().charFormat();
        if (!FormulaMeta::isFormula(cf))
          continue;
        const auto img = cf.toImageFormat();
        if (img.name().isEmpty())
          continue;
        double dpr = viewport()->devicePixelRatioF();
        if (dpr <= 0.01) {
          const auto *screen = QGuiApplication::primaryScreen();
          dpr = screen ? qMax(1.0, screen->devicePixelRatio()) : 1.0;
        }
        const QSize target(qMax(1, qRound(img.width() * dpr)),
                           qMax(1, qRound(img.height() * dpr)));
        const QUrl nameUrl(img.name());
        const QImage current =
            qvariant_cast<QImage>(doc->resource(QTextDocument::ImageResource,
                                               nameUrl));
        if (!current.isNull() && current.size() == target)
          continue;
        const QImage display = Formula::displayImage(doc, cf, target);
        if (display.isNull())
          continue;
        doc->addResource(QTextDocument::ImageResource, nameUrl, display);
        const QUrl resolved = doc->baseUrl().resolved(nameUrl);
        if (resolved != nameUrl)
          doc->addResource(QTextDocument::ImageResource, resolved, display);
        changed = true;
      }
    }
    if (changed)
      viewport()->update();
  }
  void paintEvent(QPaintEvent *event) override {
    refreshFormulaResources();
    QTextEdit::paintEvent(event);
    if (selectedImage < 0)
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
  void mousePressEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton) {
      const QPoint pos = event->position().toPoint();
      int imagePos = -1;
      QRect rect;
      if (imageAt(pos, &imagePos, &rect)) {
        int handle = 0;
        selectedImage = imagePos;
        if (nearImageHandle(rect, pos, handle)) {
          dragMode = ImageResize;
          dragImagePos = imagePos;
          dragHandle = handle;
          dragStartPos = pos;
          dragStartRect = rect;
          dragFormula = false;
          dragStartFormulaFont = 0.0;
          dragStartImageW = 0.0;
          dragStartImageH = 0.0;
          QTextCursor dc(document());
          dc.setPosition(imagePos);
          dc.setPosition(imagePos + 1, QTextCursor::KeepAnchor);
          const auto df = dc.charFormat();
          if (FormulaMeta::isFormula(df)) {
            dragFormula = true;
            const double zoom = ZoomMeta::factor(document());
            dragStartFormulaFont = FormulaMeta::effectiveFontSize(df, zoom);
            const auto di = df.toImageFormat();
            dragStartImageW = di.width() > 0 ? di.width() : rect.width();
            dragStartImageH = di.height() > 0 ? di.height() : rect.height();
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
        dragTable = table;
        dragStartPos = pos;
        dragTableHorizontal = horizontal;
        if (horizontal) {
          dragRow = index - 1;
          dragStartRowPaddings.clear();
          const double tablePad = table->format().cellPadding();
          for (int row = 0; row < table->rows(); ++row)
            for (int col = 0; col < table->columns(); ++col)
              dragStartRowPaddings << tableCellPaddingSum(
                  table->cellAt(row, col), tablePad);
          const auto frame = document()->documentLayout()->frameBoundingRect(table);
          const double scrollY = verticalScrollBar()->value();
          dragStartRowHeights.clear();
          for (int row = 0; row < table->rows(); ++row) {
            const double top =
                row == 0
                    ? frame.top()
                    : cursorRect(table->cellAt(row, 0)
                                     .firstCursorPosition())
                              .top() +
                          scrollY;
            const double bottom =
                row == table->rows() - 1
                    ? frame.bottom()
                    : cursorRect(table->cellAt(row + 1, 0)
                                     .firstCursorPosition())
                              .top() +
                          scrollY;
            dragStartRowHeights << qMax(1.0, bottom - top);
          }
          viewport()->setCursor(Qt::SplitVCursor);
        } else {
          dragColumn = index;
          dragStartWidths = tableColumnWidths(table);
          dragColumnMins = tableColumnMinimums(table);
          viewport()->setCursor(Qt::SplitHCursor);
        }
        event->accept();
        return;
      }
      if (selectedImage >= 0) {
        selectedImage = -1;
        viewport()->update();
      }
    }
    QTextEdit::mousePressEvent(event);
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
    int imagePos = -1, handle = 0;
    QRect imageBox;
    if (imageAt(pos, &imagePos, &imageBox) &&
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
    if (watched == viewport() && event->type() == QEvent::Paint)
      refreshFormulaResources();
    if (watched == viewport() && event->type() == QEvent::Resize &&
        !syncingLayout) {
      syncingLayout = true;
      reflowLayout();
      updateScrollPastEnd();
      syncingLayout = false;
    }
    if (watched == viewport() && event->type() == QEvent::Leave &&
        dragMode == None)
      viewport()->setCursor(Qt::IBeamCursor);
    if (watched == this) {
      const auto type = event->type();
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
    if (dragMode != None) {
      const bool wasImageResize = dragMode == ImageResize;
      const bool wasTableResize = dragMode == TableResize;
      dragMode = None;
      dragTable = nullptr;
      dragTableHorizontal = false;
      dragStartRowPaddings.clear();
      dragStartRowHeights.clear();
      dragImagePos = -1;
      viewport()->setCursor(Qt::IBeamCursor);
      if (wasImageResize || wasTableResize)
        reflowLayout();
      event->accept();
      return;
    }
    QTextEdit::mouseReleaseEvent(event);
  }
  void updateScrollPastEnd() {
    if (adjustingScrollMargin)
      return;
    auto format = document()->rootFrame()->frameFormat();
    const qreal extra = qMax(0, viewport()->height());
    if (qAbs(format.bottomMargin() - extra) <= 0.5)
      return;
    format.setBottomMargin(extra);
    adjustingScrollMargin = true;
    auto *priv = QTextDocumentPrivate::get(document());
    const bool undoWas = priv->undoEnabled;
    priv->undoEnabled = false;
    document()->rootFrame()->setFrameFormat(format);
    priv->undoEnabled = undoWas;
    adjustingScrollMargin = false;
  }
  void resizeEvent(QResizeEvent *event) override {
    QTextEdit::resizeEvent(event);
    if (!syncingLayout) {
      syncingLayout = true;
      reflowLayout();
      updateScrollPastEnd();
      syncingLayout = false;
    }
  }
};

class Editor : public QFrame {
  WritingPage *page = new WritingPage;
  Formatting formatting{page};
  Office *office = new Office(page, &formatting);
  QMarkdownTextEdit *source = new QMarkdownTextEdit;
  QStackedWidget *pages = new QStackedWidget;
  QToolBar *tools = new QToolBar;
  QToolBar *tableTools = new QToolBar;
  QToolBar *codeTools = new QToolBar;
  QToolBar *inlineTools = new QToolBar;
  QAction *language = nullptr;
  QTimer outlineTimer, codeHighlightTimer;
  QAction *bold, *italic, *strike;
  QActionGroup *tableAlignments = nullptr;
  bool loading = false;
  bool pureMarkdown = false;
  bool applyingCodeHighlight = false;
  QString markdown, html;
  QToolButton *scale = new QToolButton;
  QStringList appliedDefaultQueue;
  QString appliedEnglishOverride;
  bool applyingScriptFonts = false;
  qreal baseSize = QFontInfo(page->font()).pointSizeF();
  int zoomSteps = 0;
  int wheelDelta = 0;
  qreal pinchAccumulator = 0.0;
  QWidget *navPane = new QWidget;
  QSplitter *outlineSplit = nullptr;
  QString outlineWidthKey;
  int savedOutlineWidth = 180;
  QListWidget *outline = new QListWidget;

  static int &cursorFlashDefault() {
    static int value = QApplication::cursorFlashTime();
    return value;
  }
  void refreshSourceHighlightFormats() {
    if (!source || !source->highlighter())
      return;
    double size = source->font().pointSizeF();
    if (size <= 0)
      size = source->document()->defaultFont().pointSizeF();
    if (size <= 0)
      return;
    MarkdownHighlighter::refreshTextFormats(qMax(1.0, size));
    source->highlighter()->rehighlight();
  }
  void applyCursorOptions() {
    const bool block = preferences().value("blockCursor", false).toBool();
    int pageWidth = 1, sourceWidth = 1;
    if (block) {
      pageWidth = qMax(
          2, QFontMetrics(page->document()->defaultFont()).horizontalAdvance('M'));
      sourceWidth = qMax(
          2, QFontMetrics(source->document()->defaultFont()).horizontalAdvance('M'));
    }
    page->setCursorWidth(pageWidth);
    source->setCursorWidth(sourceWidth);
  }
  void setCursorBlink(bool on) {
    preferences().setValue("cursorBlink", on);
    int normal = cursorFlashDefault();
    if (normal <= 0)
      normal = 1000;
    QApplication::setCursorFlashTime(on ? normal : 0);
  }
  void trimUndoStacks() {
    const int undoLimit =
        qBound(1, preferences().value("undoLimit", 50).toInt(), 2000);
    const int redoLimit =
        qBound(1, preferences().value("redoLimit", 50).toInt(), 2000);
    trimUndoHistory(page->document(), undoLimit, redoLimit);
    trimUndoHistory(source->document(), undoLimit, redoLimit);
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
    trimUndoStacks();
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
    trimUndoStacks();
  }
  void applyMarginPreset() {
    QScopedValueRollback<bool> guard(loading, true);
    const int index =
        qBound(0, preferences().value("editorMarginPreset", 0).toInt(), 2);
    static const int defaultWidths[3] = {0, 860, 680};
    static const int defaultMargins[3] = {16, 30, 40};
    const int width = preferences()
                          .value(QString("marginPreset%1Width").arg(index),
                                 defaultWidths[index])
                          .toInt();
    const int margin = preferences()
                           .value(QString("marginPreset%1Margin").arg(index),
                                  defaultMargins[index])
                           .toInt();
    page->setSideLayout(width, margin);
  }
  void customizeMarginPresets() {
    QDialog dialog(this);
    dialog.setWindowTitle("左右留白档位");
    auto *grid = new QGridLayout(&dialog);
    grid->addWidget(new QLabel("档位"), 0, 0);
    grid->addWidget(new QLabel("最大内容宽度"), 0, 1);
    grid->addWidget(new QLabel("最小左右边距"), 0, 2);
    const QStringList labels = {"紧凑（铺满）", "适中", "宽松"};
    static const int defaultWidths[3] = {0, 860, 680};
    static const int defaultMargins[3] = {16, 30, 40};
    QList<QSpinBox *> widths, margins;
    for (int i = 0; i < 3; ++i) {
      grid->addWidget(new QLabel(labels[i]), i + 1, 0);
      auto *width = new QSpinBox;
      width->setRange(0, 4000);
      width->setSpecialValueText("铺满");
      width->setSuffix(" px");
      width->setValue(preferences()
                          .value(QString("marginPreset%1Width").arg(i),
                                 defaultWidths[i])
                          .toInt());
      widths << width;
      grid->addWidget(width, i + 1, 1);
      auto *margin = new QSpinBox;
      margin->setRange(0, 400);
      margin->setSuffix(" px");
      margin->setValue(preferences()
                           .value(QString("marginPreset%1Margin").arg(i),
                                  defaultMargins[i])
                           .toInt());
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
              for (int i = 0; i < 3; ++i) {
                widths[i]->setValue(defaultWidths[i]);
                margins[i]->setValue(defaultMargins[i]);
              }
            });
    grid->addWidget(buttons, 4, 0, 1, 3);
    if (dialog.exec() != QDialog::Accepted)
      return;
    for (int i = 0; i < 3; ++i) {
      preferences().setValue(QString("marginPreset%1Width").arg(i),
                             widths[i]->value());
      preferences().setValue(QString("marginPreset%1Margin").arg(i),
                             margins[i]->value());
    }
    preferences().sync();
    applyMarginPreset();
  }
  double currentZoomFactor() const {
    if (baseSize <= 0)
      return 1.0;
    return qMax(0.1, (baseSize + zoomSteps) / baseSize);
  }
  void applyDocumentZoom(double factor) {
    auto *doc = page->document();
    if (!doc)
      return;
    if (factor <= 0.01)
      factor = 1.0;
    doc->setProperty("guidanceZoomFactor", factor);
    const bool zoomed = qAbs(factor - 1.0) > 1e-6;
    struct Change {
      int from, to;
      QTextCharFormat format;
    };
    QList<Change> changes;
    QList<QPair<int, QTextCharFormat>> blockFormats;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto cf = frag.charFormat();
        bool changed = false;
        if (cf.isImageFormat() && FormulaMeta::isFormula(cf)) {
          auto img = cf.toImageFormat();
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
            if (hasZoomW && baseW > 0) {
              img.setWidth(baseW);
              changed = true;
            }
            if (hasZoomH && baseH > 0) {
              img.setHeight(baseH);
              changed = true;
            }
            img.clearProperty(ZoomMeta::ImageWidth);
            img.clearProperty(ZoomMeta::ImageHeight);
            changed = true;
          }
          if (changed)
            cf = img;
        }
        double basePoints = 0;
        if (cf.hasProperty(ZoomMeta::PointSize)) {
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
      if (bcf.hasProperty(ZoomMeta::PointSize)) {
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
    auto *priv = QTextDocumentPrivate::get(doc);
    const bool undoWas = priv->undoEnabled;
    priv->undoEnabled = false;
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.from);
      edit.setPosition(change.to, QTextCursor::KeepAnchor);
      edit.setCharFormat(change.format);
    }
    for (const auto &block : blockFormats) {
      edit.setPosition(block.first);
      edit.setBlockCharFormat(block.second);
    }
    edit.endEditBlock();
    priv->undoEnabled = undoWas;
  }
  void applyPinchDelta(qreal delta) {
    pinchAccumulator += delta;
    const qreal threshold = 0.08;
    const int steps = int(pinchAccumulator / threshold);
    if (steps != 0) {
      pinchAccumulator -= steps * threshold;
      zoom(zoomSteps + steps);
    }
  }
  void zoom(int steps) {
    int next = qBound(qMin(0, 6 - qRound(baseSize)), steps, 32);
    const int previous = zoomSteps;
    const bool sourceActive = pages->currentWidget() == source;
    int anchorPagePos = -1;
    int anchorSourceBlock = -1;
    int anchorSourceOffset = 0;
    QPoint zoomCenter;
    QPoint zoomDelta;
    QWidget *activeViewport =
        sourceActive ? static_cast<QWidget *>(source->viewport())
                     : static_cast<QWidget *>(page->viewport());
    if (activeViewport->width() > 8 && activeViewport->height() > 8) {
      zoomCenter = QPoint(activeViewport->width() / 2,
                          activeViewport->height() / 2);
      if (sourceActive) {
        QTextCursor cursor = source->cursorForPosition(zoomCenter);
        anchorSourceBlock = cursor.blockNumber();
        anchorSourceOffset = cursor.positionInBlock();
        zoomDelta = zoomCenter - source->cursorRect(cursor).topLeft();
      } else {
        QTextCursor cursor = page->cursorForPosition(zoomCenter);
        anchorPagePos = cursor.position();
        zoomDelta = zoomCenter - page->cursorRect(cursor).topLeft();
      }
    }
    QScopedValueRollback<bool> guard(loading, true);
    auto *doc = page->document();
    auto font = doc->defaultFont();
    font.setPointSizeF(baseSize + next);
    doc->setDefaultFont(font);
    zoomSteps = next;
    applyDocumentZoom(currentZoomFactor());
    page->updateChineseIndents();
    page->reflowLayout();
    source->QPlainTextEdit::zoomIn(next - previous);
    preferences().setValue("zoom", next);
    applyCursorOptions();
    refreshSourceHighlightFormats();
    page->viewport()->update();
    scale->setText(QString::number(qRound(100 * (baseSize + next) / baseSize)) +
                   "%");
    auto restoreZoomAnchor = [=]() {
      if (zoomCenter.isNull())
        return;
      const QPoint target = zoomCenter - zoomDelta;
      if (sourceActive) {
        QTextBlock block =
            source->document()->findBlockByNumber(anchorSourceBlock);
        if (!block.isValid())
          return;
        QTextCursor cursor(block);
        cursor.setPosition(block.position() +
                           qMin(anchorSourceOffset,
                                qMax(0, block.length() - 1)));
        const QRect rect = source->cursorRect(cursor);
        const int lineHeight = qMax(1, rect.height());
        const int lineDelta =
            qRound(double(rect.top() - target.y()) / lineHeight);
        if (auto *bar = source->verticalScrollBar())
          bar->setValue(bar->value() + lineDelta);
        if (auto *bar = source->horizontalScrollBar())
          bar->setValue(bar->value() + rect.left() - target.x());
      } else if (anchorPagePos >= 0) {
        QTextCursor cursor(page->document());
        cursor.setPosition(qBound(
            0, anchorPagePos,
            qMax(0, page->document()->characterCount() - 1)));
        const QPoint top = page->cursorRect(cursor).topLeft();
        if (auto *bar = page->verticalScrollBar())
          bar->setValue(bar->value() + top.y() - target.y());
        if (auto *bar = page->horizontalScrollBar())
          bar->setValue(bar->value() + top.x() - target.x());
      }
    };
    restoreZoomAnchor();
    QTimer::singleShot(0, this, restoreZoomAnchor);
  }
  void applyDefaultScriptFonts(bool clearUndo = true,
                               const QTextBlock &onlyBlock = QTextBlock()) {
    if (applyingScriptFonts)
      return;
    auto *doc = page->document();
    QStringList primary = preferences().value("fontQueue").toStringList();
    if (primary.isEmpty() && preferences().contains("font"))
      primary << preferences().value("font").toString();
    if (primary.isEmpty())
      primary = doc->defaultFont().families();
    const QString english =
        preferences().value("englishFontOverride").toString();
    if (primary.isEmpty() && english.isEmpty())
      return;
    auto matchesAuto = [&](const QTextCharFormat &f) {
      if (Markdown::special(f))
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
    struct Change {
      int from, to;
      QTextCharFormat format;
    };
    QList<Change> changes;
    for (auto b = onlyBlock.isValid() ? onlyBlock : doc->begin();
         b.isValid(); b = onlyBlock.isValid() ? QTextBlock() : b.next()) {
      if (Markdown::code(b))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto f = frag.charFormat();
        if (!matchesAuto(f))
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
          if (nf != f)
            changes.append({frag.position() + i, frag.position() + j, nf});
          i = j;
        }
      }
    }
    if (changes.isEmpty()) {
      appliedDefaultQueue = primary;
      appliedEnglishOverride = english;
      return;
    }
    applyingScriptFonts = true;
    QTextDocumentPrivate *priv = nullptr;
    bool undoWas = true;
    if (!clearUndo) {
      priv = QTextDocumentPrivate::get(doc);
      undoWas = priv->undoEnabled;
      priv->undoEnabled = false;
    }
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.from);
      edit.setPosition(change.to, QTextCursor::KeepAnchor);
      edit.setCharFormat(change.format);
    }
    edit.endEditBlock();
    if (priv)
      priv->undoEnabled = undoWas;
    if (clearUndo)
      doc->clearUndoRedoStacks();
    appliedDefaultQueue = primary;
    appliedEnglishOverride = english;
    applyingScriptFonts = false;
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
    source->setFont(mono);
    source->document()->setDefaultFont(mono);
    QMetaObject::invokeMethod(source, "updateLineNumberAreaWidth",
                              Qt::DirectConnection, Q_ARG(int, 0));
    refreshSourceHighlightFormats();
    auto *doc = page->document();
    if (!doc)
      return;
    struct Change {
      int from, to;
      QTextCharFormat format;
    };
    QList<Change> changes;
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
        nf.setFontFamilies({family});
        nf.setFontFixedPitch(true);
        if (nf != cf)
          changes.append({frag.position(), frag.position() + frag.length(), nf});
      }
      if (blockCode) {
        QTextCursor bc(b);
        auto bcf = bc.blockCharFormat();
        if (!bcf.fontFixedPitch() ||
            bcf.fontFamilies().toStringList() != QStringList{family}) {
          bcf.setFontFamilies({family});
          bcf.setFontFixedPitch(true);
          blockChanges.append({b.position(), bcf});
        }
      }
    }
    if (!changes.isEmpty() || !blockChanges.isEmpty()) {
      auto *priv = QTextDocumentPrivate::get(doc);
      const bool undoWas = priv->undoEnabled;
      priv->undoEnabled = false;
      QTextCursor edit(doc);
      edit.beginEditBlock();
      for (const auto &change : changes) {
        edit.setPosition(change.from);
        edit.setPosition(change.to, QTextCursor::KeepAnchor);
        edit.setCharFormat(change.format);
      }
      for (const auto &change : blockChanges) {
        edit.setPosition(change.first);
        edit.setBlockCharFormat(change.second);
      }
      edit.endEditBlock();
      priv->undoEnabled = undoWas;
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
    baseSize = preferences()
                   .value("fontSize", QFontInfo(font).pointSizeF())
                   .toDouble();
    page->document()->setDefaultFont(font);
    zoom(preferences().value("zoom", 0).toInt());
    applyDefaultScriptFonts();
  }

public:
  QIcon icon(const QString &path) const {
    QString svg =
        R"(<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24"><path fill="none" stroke="%1" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" d="%2"/></svg>)";
    QSvgRenderer renderer(
        svg.arg(palette().windowText().color().name(), path).toUtf8());
    QPixmap pixmap(48, 48);
    pixmap.fill(Qt::transparent);
    QPainter p(&pixmap);
    renderer.render(&p);
    p.end();
    pixmap.setDevicePixelRatio(2);
    return QIcon(pixmap);
  }

private:
  void spaceParagraphs() {
    QTextCursor edit(page->document());
    edit.beginEditBlock();
    const double bodyHeight =
        QFontMetricsF(page->document()->defaultFont()).height();
    const int paragraphGap = qMax(3, qRound(bodyHeight * 0.45));
    for (auto b = page->document()->begin(); b.isValid(); b = b.next()) {
      QTextCursor cursor(b);
      auto format = b.blockFormat();
      bool hasImage = false;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto cf = it.fragment().charFormat();
        if (!cf.isImageFormat())
          continue;
        if (FormulaMeta::isFormula(cf) &&
            !cf.property(FormulaMeta::Display).toBool())
          continue;
        hasImage = true;
        break;
      }
      const QTextBlock nextBlock = b.next();
      const bool sameList =
          b.textList() && nextBlock.isValid() &&
          nextBlock.textList() == b.textList();
      format.setTopMargin(0);
      format.setLineHeight(hasImage ? 100 : (format.headingLevel() ? 115 : 100),
                           QTextBlockFormat::ProportionalHeight);
      format.setBottomMargin(
          sameList ? 2
                   : (format.headingLevel() ? paragraphGap + 2
                                            : paragraphGap));
      if (Markdown::code(b))
        codeAppearance(format);
      cursor.setBlockFormat(format);
    }
    edit.endEditBlock();
    page->document()->clearUndoRedoStacks();
  }
  double headingSize(int level) const {
    static const double scale[] = {2.0, 1.6, 1.35, 1.2, 1.1, 1.0};
    double body = baseSize;
    if (body <= 0)
      body = page->document()->defaultFont().pointSizeF();
    if (body <= 0)
      body = QFontInfo(page->font()).pointSizeF();
    return level > 0 ? body * scale[qBound(1, level, 6) - 1] : body;
  }
  void normalizeHeadings() {
    bool changed = false;
    auto *doc = page->document();
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      int level = b.blockFormat().headingLevel();
      if (level <= 0)
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto f = frag.charFormat();
        if (!f.hasProperty(QTextFormat::FontSizeAdjustment))
          continue;
        f.clearProperty(QTextFormat::FontSizeAdjustment);
        if (f.fontPointSize() <= 0)
          f.setFontPointSize(headingSize(level));
        QTextCursor fc(doc);
        fc.setPosition(frag.position());
        fc.setPosition(frag.position() + frag.length(), QTextCursor::KeepAnchor);
        fc.setCharFormat(f);
        changed = true;
      }
    }
    edit.endEditBlock();
    if (changed)
      doc->clearUndoRedoStacks();
  }
  void updateOutline() {
    QSignalBlocker block(outline);
    outline->clear();
    auto *doc = page->document();
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      int level = b.blockFormat().headingLevel();
      if (level <= 0)
        continue;
      QString title = b.text().trimmed();
      if (title.isEmpty())
        title = "（空标题）";
      auto *item = new QListWidgetItem(
          QString((level - 1) * 2, QChar(0x3000)) + title);
      item->setData(Qt::UserRole, b.position());
      item->setData(Qt::UserRole + 1, level);
      item->setToolTip(title);
      outline->addItem(item);
    }
    if (outline->count() == 0) {
      auto *item = new QListWidgetItem("无标题书签");
      item->setFlags(Qt::NoItemFlags);
      outline->addItem(item);
    }
  }
  void goToHeading(QListWidgetItem *item) {
    if (!item || !(item->flags() & Qt::ItemIsEnabled))
      return;
    auto b = page->document()->findBlock(item->data(Qt::UserRole).toInt());
    if (!b.isValid())
      return;
    QTextCursor c(b);
    c.setPosition(b.position());
    c.setPosition(b.position() + b.length() - 1, QTextCursor::KeepAnchor);
    page->setTextCursor(c);
    page->ensureCursorVisible();
    page->setFocus();
  }
  struct MarkdownCursorMap {
    QString plain;
    QVector<int> sourceStart;
    QVector<int> sourceEnd;
  };
  MarkdownCursorMap buildMarkdownCursorMap(const QString &md) const {
    MarkdownCursorMap out;
    auto add = [&](QChar ch, int start, int end) {
      out.plain.append(ch);
      out.sourceStart.append(start);
      out.sourceEnd.append(end);
    };
    const int n = md.size();
    int i = 0;
    bool lineStart = true;
    bool inFence = false;
    QChar fenceChar;
    int fenceLen = 0;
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
            add(md[k], k, k + 1);
          if (lineEnd < n) {
            add('\n', lineEnd, lineEnd + 1);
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
        int j = i + 1;
        while (j < n && (md[j] == '\r' || md[j] == ' ' || md[j] == '\t'))
          ++j;
        const bool nextIsNewline = j < n && md[j] == '\n';
        if (!out.plain.isEmpty() && out.plain.back() != '\n')
          add('\n', i, i + 1);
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
            add(decoded, i, semi + 1);
            i = semi + 1;
            continue;
          }
        }
      }
      if (ch == '\\' && i + 1 < n && md[i + 1].isPunct()) {
        add(md[i + 1], i + 1, i + 2);
        i += 2;
        continue;
      }
      if (ch == '`') {
        int len = 0;
        while (i + len < n && md[i + len] == '`')
          ++len;
        i += len;
        continue;
      }
      if (ch == '*' || ch == '_') {
        ++i;
        continue;
      }
      if (ch == '!' && i + 1 < n && md[i + 1] == '[') {
        const int close = md.indexOf(']', i + 2);
        if (close > i && close + 1 < n && md[close + 1] == '(') {
          int k = close + 2, depth = 1;
          while (k < n && depth > 0) {
            if (md[k] == '(')
              ++depth;
            else if (md[k] == ')')
              --depth;
            ++k;
          }
          if (depth == 0) {
            add(QChar::ObjectReplacementCharacter, i, i + 1);
            i = k;
            continue;
          }
        }
      }
      if (ch == '[') {
        const int close = md.indexOf(']', i + 1);
        if (close > i && close + 1 < n && md[close + 1] == '(') {
          int k = close + 2, depth = 1;
          while (k < n && depth > 0) {
            if (md[k] == '(')
              ++depth;
            else if (md[k] == ')')
              --depth;
            ++k;
          }
          if (depth == 0) {
            ++i;
            continue;
          }
        }
      }
      if (ch == ']' && i + 1 < n && md[i + 1] == '(') {
        int k = i + 2, depth = 1;
        while (k < n && depth > 0) {
          if (md[k] == '(')
            ++depth;
          else if (md[k] == ')')
            --depth;
          ++k;
        }
        if (depth == 0) {
          i = k;
          continue;
        }
      }
      if (ch == '$') {
        if (i + 1 < n && md[i + 1] == '$') {
          const int end = md.indexOf("$$", i + 2);
          if (end > 0) {
            add(QChar::ObjectReplacementCharacter, i, i + 2);
            i = end + 2;
            continue;
          }
        } else {
          const int end = md.indexOf('$', i + 1);
          if (end > 0 && md.indexOf('\n', i) > end) {
            add(QChar::ObjectReplacementCharacter, i, i + 1);
            i = end + 1;
            continue;
          }
        }
      }
      add(ch, i, i + 1);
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

  void render() {
    if (RichDocument::read(page->document(), html)) {
      normalizeHeadings();
      applyDefaultScriptFonts();
      applyCodeFont();
      splitMixedImageBlocks();
      normalizeBlockBackgrounds();
      applyDocumentZoom(currentZoomFactor());
      page->updateChineseIndents();
      applyCodeHighlighting();
      page->reflowLayout();
      page->updateScrollPastEnd();
      page->document()->markContentsDirty(0,
                                          page->document()->characterCount());
      markdown = Markdown::write(page->document(), pureMarkdown);
      updateContext();
      updateOutline();
      return;
    }
    const bool hasFormulas = Formula::containsFormula(markdown);
    if (html.isEmpty() || hasFormulas || markdown.contains("```") ||
        markdown.contains('`') ||
        markdown.contains("<!--guidance-tables:") ||
        markdown.contains("<span ") || markdown.contains("![") ||
        markdown.contains("- [") || markdown.contains("> ")) {
      if (hasFormulas) {
        const double zoom = currentZoomFactor();
        const double baseFont = baseSize > 0.1 ? baseSize : 11.0;
        Formula::readMarkdown(
            page->document(), markdown,
            [baseFont, zoom](const QString &source, bool display,
                             double storedFont) {
              const double font =
                  storedFont > 0.1 ? storedFont : baseFont;
              return Formula::makeFormat(source, display, font, zoom);
            });
      } else {
        Markdown::read(page->document(), markdown);
      }
    } else {
      // Qt exports the view's zoom as a body font size. Inherit the current
      // view size instead, leaving explicit inline formatting intact.
      static const QRegularExpression bodySize("<body\\b[^>]*>");
      QString content = html;
      page->setHtml(content.replace(bodySize, "<body>"));
      for (auto *table : Markdown::tables(page->document()))
        Markdown::normalizeTable(table);
    }
    spaceParagraphs();
    normalizeHeadings();
    applyDefaultScriptFonts();
    applyCodeFont();
    splitMixedImageBlocks();
    normalizeBlockBackgrounds();
    applyDocumentZoom(currentZoomFactor());
    page->updateChineseIndents();
    applyCodeHighlighting();
    page->reflowLayout();
    page->updateScrollPastEnd();
    page->document()->markContentsDirty(0,
                                        page->document()->characterCount());
    updateContext();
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
        if (FormulaMeta::isFormula(cf) &&
            !cf.property(FormulaMeta::Display).toBool())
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
    auto *priv = QTextDocumentPrivate::get(doc);
    const bool undoWas = priv->undoEnabled;
    priv->undoEnabled = false;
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
        if (FormulaMeta::isFormula(cf) &&
            !cf.property(FormulaMeta::Display).toBool())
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
    priv->undoEnabled = undoWas;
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
      } else {
        bool hasImage = false;
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto cf = it.fragment().charFormat();
          if (!cf.isImageFormat())
            continue;
          if (FormulaMeta::isFormula(cf) &&
              !cf.property(FormulaMeta::Display).toBool())
            continue;
          hasImage = true;
          break;
        }
        if (hasImage &&
            (format.lineHeightType() != QTextBlockFormat::ProportionalHeight ||
             qAbs(format.lineHeight() - 100.0) > 0.5)) {
          format.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
          changed = true;
        }
      }
      if (changed) {
        QTextCursor c(b);
        c.setBlockFormat(format);
      }
    }
    edit.endEditBlock();
  }
  void codeAppearance(QTextBlockFormat &format) {
    format.setBackground(palette().base().color().lightness() > 128
                             ? QColor("#edf1f6")
                             : QColor("#353943"));
    format.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
    format.setLeftMargin(0);
    format.setRightMargin(0);
    format.setProperty(LayoutMeta::BaseLeft, 0.0);
    format.setProperty(LayoutMeta::BaseRight, 0.0);
    format.setBottomMargin(0);
    format.setTopMargin(0);
    format.setNonBreakableLines(!preferences().value("codeWrap", true).toBool());
  }
  void applyCodeHighlighting() {
    if (applyingCodeHighlight)
      return;
    auto *doc = page->document();
    if (!doc)
      return;
    QList<QList<QTextBlock>> runs;
    QList<QTextBlock> current;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      if (Markdown::code(b))
        current.append(b);
      else if (!current.isEmpty()) {
        runs.append(current);
        current.clear();
      }
    }
    if (!current.isEmpty())
      runs.append(current);
    if (runs.isEmpty())
      return;
    applyingCodeHighlight = true;
    QScopedValueRollback<bool> guard(loading, true);
    struct Apply {
      int from, to;
      QTextCharFormat format;
    };
    QList<Apply> changes;
    bool tempUsed = false;
    for (const auto &run : runs) {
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
      QTextDocument temp;
      QFont fixed = codeFont();
      temp.setDefaultFont(fixed);
      MarkdownHighlighter highlighter(&temp);
      tempUsed = true;
      if (!lang.isEmpty())
        temp.setPlainText(QString("```%1\n%2\n```").arg(lang, code));
      else
        temp.setPlainText(QString("```\n%1\n```").arg(code));
      highlighter.rehighlight();
      for (int i = 0; i < run.size(); ++i) {
        const QTextBlock b = run.at(i);
        const QTextBlock tb = temp.findBlockByNumber(i + 1);
        const QString text = b.text();
        if (!tb.isValid() || text.isEmpty())
          continue;
        QVector<QColor> colors(text.size());
        for (const auto &range : tb.layout()->formats()) {
          if (!range.format.hasProperty(QTextFormat::ForegroundBrush))
            continue;
          const QColor color = range.format.foreground().color();
          if (!color.isValid())
            continue;
          const int from = qMax(0, range.start);
          const int to = qMin(text.size(), range.start + range.length);
          for (int p = from; p < to; ++p)
            colors[p] = color;
        }
        const int base = b.position();
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const int fstart = frag.position() - base;
          if (fstart < 0 || fstart >= text.size())
            continue;
          const int fend = qMin(text.size(), fstart + frag.length());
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
    if (tempUsed)
      refreshSourceHighlightFormats();
    if (!changes.isEmpty()) {
      auto *priv = QTextDocumentPrivate::get(doc);
      const bool undoWas = priv->undoEnabled;
      priv->undoEnabled = false;
      QTextCursor edit(doc);
      edit.beginEditBlock();
      for (const auto &change : changes) {
        edit.setPosition(change.from);
        edit.setPosition(change.to, QTextCursor::KeepAnchor);
        edit.setCharFormat(change.format);
      }
      edit.endEditBlock();
      priv->undoEnabled = undoWas;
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
    bool inCode = visual && Markdown::code(c.block());
    bool inlineActive = visual && hasInlineCode();
    for (auto *a : codeTools->actions())
      a->setEnabled(inCode);
    for (auto *a : tableTools->actions())
      a->setEnabled(visual && c.currentTable());
    for (auto *a : inlineTools->actions())
      a->setEnabled(inlineActive);
    if (tableAlignments) {
      Qt::Alignment tableAlign = Qt::AlignLeft;
      if (auto *t = c.currentTable())
        tableAlign = t->format().alignment();
      for (auto *a : tableAlignments->actions())
        a->setChecked(tableAlign.testFlag(
            Qt::AlignmentFlag(a->data().toInt())));
    }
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
    while (Markdown::code(a.previous()))
      a = a.previous();
    while (Markdown::code(b.next()))
      b = b.next();
    c.setPosition(a.position());
    c.setPosition(b.position() + b.length() - 1, QTextCursor::KeepAnchor);
    return c;
  }
  void exitCode() {
    auto c = page->textCursor();
    if (!Markdown::code(c.block()))
      return;
    auto first = c.block(), last = first;
    while (Markdown::code(first.previous()))
      first = first.previous();
    while (Markdown::code(last.next()))
      last = last.next();
    if (last.next().isValid()) {
      page->setTextCursor(QTextCursor(last.next()));
    } else {
      QTextCursor append(page->document());
      append.movePosition(QTextCursor::End);
      append.insertBlock(QTextBlockFormat(), QTextCharFormat());
      page->setTextCursor(append);
    }
    page->reflowLayout();
    page->setFocus();
    updateContext();
  }
  void blockStyle(bool code, QString lang = {}) {
    auto c = page->textCursor();
    if (code && c.currentTable())
      return;
    if (code && Markdown::code(c.block()))
      c = codeRange();
    c.beginEditBlock();
    if (code && !c.hasSelection() && !Markdown::code(c.block()) &&
        !c.block().text().isEmpty()) {
      c.movePosition(QTextCursor::EndOfBlock);
      c.insertBlock(QTextBlockFormat(), QTextCharFormat());
    }
    int start = c.selectionStart(), end = c.selectionEnd();
    auto first = page->document()->findBlock(start);
    bool turnOn =
        code ? !Markdown::code(first)
             : !first.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
    for (auto b = first; b.isValid() && b.position() <= end; b = b.next()) {
      QTextCursor line(b);
      auto f = b.blockFormat();
      if (code) {
        f = QTextBlockFormat();
        if (turnOn) {
          codeAppearance(f);
          f.setProperty(QTextFormat::BlockCodeLanguage, lang);
          f.setProperty(QTextFormat::BlockCodeFence, QString("`"));
        }
        QTextCharFormat cf;
        if (turnOn) {
          cf.setFontFamilies(
              {codeFontFamily()});
          cf.setFontFixedPitch(true);
        }
        line.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
        line.setCharFormat(cf);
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
      QStringList list = {"纯文本",     "cpp",        "c",    "python", "java",
                          "javascript", "typescript", "rust", "go",     "sql",
                          "bash",       "json",       "html", "css"};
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
      auto c = codeRange();
      c.beginEditBlock();
      c.removeSelectedText();
      c.setBlockFormat(QTextBlockFormat());
      c.setBlockCharFormat(QTextCharFormat());
      if (c.block().next().isValid()) {
        auto next = c.block().next().blockFormat();
        c.deleteChar();
        c.setBlockFormat(next);
      }
      c.endEditBlock();
      page->setTextCursor(c);
      page->setFocus();
      updateContext();
    });
  }
  void task() {
    auto c = page->textCursor();
    if (Markdown::code(c.block()))
      return;
    c.beginEditBlock();
    if (!c.currentList())
      c.createList(QTextListFormat::ListDisc);
    auto f = c.blockFormat();
    using Mark = QTextBlockFormat::MarkerType;
    f.setMarker(f.marker() == Mark::Unchecked ? Mark::Checked
                : f.marker() == Mark::Checked ? Mark::NoMarker
                                              : Mark::Unchecked);
    c.setBlockFormat(f);
    c.endEditBlock();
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
  static bool restoreInlineBase(QTextCharFormat &f, double factor) {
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
    if (size > 0)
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
      auto b = original.block();
      bool found = false;
      auto tryPos = [&](int pos) {
        if (pos < b.position() || pos >= b.position() + b.length() - 1)
          return;
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          auto frag = it.fragment();
          if (frag.charFormat().fontFixedPitch() && pos >= frag.position() &&
              pos < frag.position() + frag.length()) {
            start = frag.position();
            end = frag.position() + frag.length();
            found = true;
            return;
          }
        }
      };
      tryPos(original.position());
      if (!found)
        tryPos(original.position() - 1);
      if (!found) {
        // Empty inline code carries formatting only; clear the insertion
        // format so typing no longer stays in code style.
        if (!original.charFormat().fontFixedPitch())
          return;
        auto f = original.charFormat();
        f.clearProperty(QTextFormat::FontFixedPitch);
        if (!restoreInlineBase(f, zoom)) {
          QTextCharFormat neighbor;
          if (nearestNeighbor(b, original.position(), original.position(),
                              neighbor)) {
            f = neighbor;
            f.clearProperty(QTextFormat::FontFixedPitch);
          } else {
            f.clearProperty(QTextFormat::FontFamilies);
            f.clearProperty(QTextFormat::FontPointSize);
          }
        }
        QTextCursor c = original;
        c.setCharFormat(f);
        c.setBlockCharFormat(f);
        page->setTextCursor(c);
        page->setCurrentCharFormat(f);
        updateContext();
        page->setFocus();
        return;
      }
    }
    struct Change {
      int from, to;
      QTextCharFormat format;
    };
    QList<Change> changes;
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
          if (f.fontFixedPitch())
            continue;
          rememberInlineBase(f);
          f.setFontFixedPitch(true);
          f.setFontFamilies({fixedFamily});
        } else {
          if (!f.fontFixedPitch())
            continue;
          f.clearProperty(QTextFormat::FontFixedPitch);
          if (!restoreInlineBase(f, zoom)) {
            QTextCharFormat neighbor;
            if (nearestNeighbor(b, from, to, neighbor)) {
              f = neighbor;
              f.clearProperty(QTextFormat::FontFixedPitch);
            } else {
              f.clearProperty(QTextFormat::FontFamilies);
              int level = b.blockFormat().headingLevel();
              if (level > 0) {
                ZoomMeta::setDisplayPointSize(f, headingSize(level) * zoom, zoom);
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
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.from);
      edit.setPosition(change.to, QTextCursor::KeepAnchor);
      edit.setCharFormat(change.format);
    }
    edit.endEditBlock();
    QTextCursor restored = page->textCursor();
    restored.setPosition(original.anchor());
    restored.setPosition(original.position(), QTextCursor::KeepAnchor);
    page->setTextCursor(restored);
    updateContext();
    page->setFocus();
  }
  void toggleInlineCode() {
    if (Markdown::code(page->textCursor().block()))
      return;
    setInlineCode(!hasInlineCode());
  }
  void insertFormula(bool display) {
    auto c = page->textCursor();
    if (Markdown::code(c.block()))
      return;
    const double zoom = currentZoomFactor();
    double baseFont = baseSize > 0.1 ? baseSize : 11.0;
    const auto cf = c.charFormat();
    if (!cf.isImageFormat() && cf.fontPointSize() > 0) {
      const double base = ZoomMeta::basePointSize(cf);
      if (base > 0.1)
        baseFont = base;
    }
    const auto format =
        Formula::makeFormat(QStringLiteral("latex"), display, baseFont, zoom);
    if (format.name().isEmpty()) {
      QMessageBox::warning(this, "公式", "无法渲染公式。");
      return;
    }
    c.beginEditBlock();
    if (display) {
      if (c.hasSelection())
        c.removeSelectedText();
      if (!c.block().text().isEmpty()) {
        c.movePosition(QTextCursor::EndOfBlock);
        c.insertBlock(QTextBlockFormat(), QTextCharFormat());
      }
      QTextBlockFormat bf;
      bf.setAlignment(c.blockFormat().alignment());
      c.setBlockFormat(bf);
      c.insertImage(format);
      c.insertBlock(QTextBlockFormat(), QTextCharFormat());
    } else {
      c.insertImage(format);
    }
    c.endEditBlock();
    page->setTextCursor(c);
    page->reflowLayout();
    page->ensureCursorVisible();
    page->setFocus();
  }
  void editFormula(QTextCursor target) {
    if (!target.hasSelection())
      return;
    const auto old = target.charFormat();
    if (!FormulaMeta::isFormula(old))
      return;
    const QString oldSource = old.property(FormulaMeta::Source).toString();
    const bool display = old.property(FormulaMeta::Display).toBool();
    const double zoom = currentZoomFactor();
    double baseFont = FormulaMeta::effectiveFontSize(old, zoom);
    if (baseFont <= 0.1)
      baseFont = baseSize > 0.1 ? baseSize : 11.0;
    QDialog dialog(this);
    dialog.setWindowTitle("编辑公式");
    auto *layout = new QVBoxLayout(&dialog);
    auto *modeRow = new QHBoxLayout;
    modeRow->addWidget(new QLabel("显示模式："));
    auto *mode = new QComboBox;
    mode->addItems({"行内", "行间"});
    mode->setCurrentIndex(display ? 1 : 0);
    modeRow->addWidget(mode);
    modeRow->addStretch();
    auto *download = new QPushButton("下载图片");
    modeRow->addWidget(download);
    layout->addLayout(modeRow);
    layout->addWidget(new QLabel("LaTeX 公式："));
    auto *editor = new QPlainTextEdit;
    QFont mono = codeFont();
    editor->setFont(mono);
    editor->setMinimumSize(480, 180);
    Formula::Highlighter highlighter(editor->document());
    editor->setPlainText(oldSource);
    layout->addWidget(editor);
    QObject::connect(download, &QPushButton::clicked, &dialog, [&] {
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
      const QColor ink = palette().color(QPalette::Text);
      if (suffix == "svg") {
        QString colored = svg;
        colored.replace(QLatin1String("currentColor"), ink.name());
        QSaveFile file(path);
        if (!file.open(QIODevice::WriteOnly) ||
            file.write(colored.toUtf8()) != colored.toUtf8().size() ||
            !file.commit())
          QMessageBox::warning(&dialog, "下载图片", "无法保存图片。");
        return;
      }
      QSvgRenderer renderer(svg.toUtf8());
      const QRectF box = renderer.viewBoxF();
      if (!renderer.isValid() || box.isEmpty()) {
        QMessageBox::warning(&dialog, "下载图片", "无法渲染公式。");
        return;
      }
      const double scale = 12.5;
      const QSize target(qMax(1, qRound(box.width() / 75.0 * scale)),
                         qMax(1, qRound(box.height() / 75.0 * scale)));
      const QImage image = Formula::renderSvgImage(svg, target, ink);
      if (suffix.isEmpty())
        path += ".png";
      if (image.isNull() || !image.save(path))
        QMessageBox::warning(&dialog, "下载图片", "无法保存图片。");
    });
    auto *buttons = new QDialogButtonBox(QDialogButtonBox::Ok |
                                         QDialogButtonBox::Cancel);
    layout->addWidget(buttons);
    connect(buttons, &QDialogButtonBox::accepted, &dialog, &QDialog::accept);
    connect(buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
    if (dialog.exec() != QDialog::Accepted)
      return;
    const QString newSource = editor->toPlainText().trimmed();
    if (newSource.isEmpty()) {
      QMessageBox::warning(this, "公式", "公式内容不能为空。");
      return;
    }
    const bool newDisplay = mode->currentIndex() == 1;
    if (newSource == oldSource && newDisplay == display)
      return;
    const auto next = Formula::makeFormat(newSource, newDisplay, baseFont, zoom);
    if (next.name().isEmpty()) {
      QMessageBox::warning(this, "公式", "无法渲染公式。");
      return;
    }
    bool movedToOwnBlock = false;
    if (newDisplay && !display) {
      bool hasOther = false;
      const int imagePos = target.selectionStart();
      const QTextBlock block = target.block();
      for (auto it = block.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        if (frag.position() == imagePos)
          continue;
        if (frag.charFormat().isImageFormat() ||
            !frag.text().trimmed().isEmpty()) {
          hasOther = true;
          break;
        }
      }
      if (hasOther) {
        target.removeSelectedText();
        const QTextBlock textBlock = page->document()->findBlock(imagePos);
        if (textBlock.isValid()) {
          QTextCursor ins(page->document());
          ins.setPosition(textBlock.position() + textBlock.length() - 1);
          ins.beginEditBlock();
          ins.insertBlock(QTextBlockFormat(), QTextCharFormat());
          ins.insertImage(next);
          ins.endEditBlock();
          page->setTextCursor(ins);
          movedToOwnBlock = true;
        }
      }
    }
    if (!movedToOwnBlock)
      target.setCharFormat(next);
    page->reflowLayout();
    page->setFocus();
  }
  void extraTools(QToolBar *bar) {
    bar->addAction(icon("M3 20L10 4h2l7 16M6 14h10M16 5h6M19 5v5"),
                   "字体和字号", this,
                   [this] { formatting.fonts([this] { applyGlobal(); },
                                             [this] { applyCodeFont(); }); });
    bar->addAction(icon("M5 4v7a7 7 0 0 0 14 0V4M4 22h16"), "下划线",
                   QKeySequence::Underline, this,
                   [this] { page->setFontUnderline(!page->fontUnderline()); });
    bar->addAction(icon("M5 15L17 3l4 4L9 19zM3 21h10"), "高亮", this, [this] {
      QColor color(preferences().value("highlightColor", "#ffff00").toString());
      if (!color.isValid())
        color = QColor("#ffff00");
      auto allHighlighted = [this] {
        auto c = page->textCursor();
        if (!c.hasSelection())
          return false;
        bool any = false;
        const int start = c.selectionStart(), end = c.selectionEnd();
        for (auto b = page->document()->findBlock(start);
             b.isValid() && b.position() < end; b = b.next()) {
          if (Markdown::code(b))
            continue;
          for (auto it = b.begin(); !it.atEnd(); ++it) {
            auto frag = it.fragment();
            auto f = frag.charFormat();
            if (Markdown::special(f) && !f.fontFixedPitch())
              continue;
            const int from = qMax(start, frag.position());
            const int to = qMin(end, frag.position() + frag.length());
            if (from >= to)
              continue;
            any = true;
            if (!f.hasProperty(QTextFormat::BackgroundBrush))
              return false;
          }
        }
        return any;
      };
      auto c = page->textCursor();
      if (!c.hasSelection()) {
        QTextCursor word = c;
        word.select(QTextCursor::WordUnderCursor);
        if (word.hasSelection()) {
          page->setTextCursor(word);
        } else if (!Markdown::code(c.block()) &&
                   (!Markdown::special(page->currentCharFormat()) ||
                    page->currentCharFormat().fontFixedPitch())) {
          QTextCharFormat f = page->currentCharFormat();
          if (f.hasProperty(QTextFormat::BackgroundBrush))
            f.clearBackground();
          else
            f.setBackground(color);
          page->setCurrentCharFormat(f);
          return;
        } else {
          return;
        }
      }
      const bool remove = allHighlighted();
      formatting.changeSelection([remove, color](QTextCharFormat &f) {
        if (remove)
          f.clearBackground();
        else
          f.setBackground(color);
      });
    });
    bar->addAction(
        icon("M4 19l6-15h2l6 15M6 14h10M3 22h18"), "文字颜色", this, [this] {
          QColor color(preferences().value("fontColor", "#ff0000").toString());
          if (!color.isValid())
            color = QColor("#ff0000");
          auto allColored = [this, color] {
            auto c = page->textCursor();
            if (!c.hasSelection())
              return false;
            bool any = false;
            const int start = c.selectionStart(), end = c.selectionEnd();
            for (auto b = page->document()->findBlock(start);
                 b.isValid() && b.position() < end; b = b.next()) {
              if (Markdown::code(b))
                continue;
              for (auto it = b.begin(); !it.atEnd(); ++it) {
                auto frag = it.fragment();
                auto f = frag.charFormat();
                if (Markdown::special(f) && !f.fontFixedPitch())
                  continue;
                const int from = qMax(start, frag.position());
                const int to = qMin(end, frag.position() + frag.length());
                if (from >= to)
                  continue;
                any = true;
                if (!f.hasProperty(QTextFormat::ForegroundBrush) ||
                    f.foreground().style() == Qt::NoBrush ||
                    f.foreground().color() != color)
                  return false;
              }
            }
            return any;
          };
          auto c = page->textCursor();
          if (!c.hasSelection()) {
            QTextCursor word = c;
            word.select(QTextCursor::WordUnderCursor);
            if (word.hasSelection()) {
              page->setTextCursor(word);
            } else if (!Markdown::code(c.block()) &&
                       (!Markdown::special(page->currentCharFormat()) ||
                        page->currentCharFormat().fontFixedPitch())) {
              QTextCharFormat f = page->currentCharFormat();
              const bool isColor =
                  f.hasProperty(QTextFormat::ForegroundBrush) &&
                  f.foreground().style() != Qt::NoBrush &&
                  f.foreground().color() == color;
              if (isColor)
                f.clearProperty(QTextFormat::ForegroundBrush);
              else
                f.setForeground(color);
              page->setCurrentCharFormat(f);
              return;
            } else {
              return;
            }
          }
          const bool remove = allColored();
          formatting.changeSelection([remove, color](QTextCharFormat &f) {
            if (remove)
              f.clearProperty(QTextFormat::ForegroundBrush);
            else
              f.setForeground(color);
          });
        });
    bar->addAction(icon("M3 4h14M10 4v14M4 19L20 3M16 17l5 5M21 17l-5 5"),
                   "清除选中格式", this, [this] {
                     formatting.changeSelection(
                         [](auto &f) { f = QTextCharFormat(); });
                   });
    bar->addSeparator();
    bar->addAction(icon("M4 6h6v8l-5 5m-1-7h6M14 6h6v8l-5 5m-1-7h6"), "引用",
                   this, [this] { blockStyle(false); });
    bar->addAction(icon("M4 4h16v16H4zM7 12l3 3 7-7"),
                   "任务列表：待办 / 完成 / 普通列表", this,
                   [this] { task(); });
    auto *inlineCode = bar->addAction(
        icon("M8 7l-5 5 5 5M16 7l5 5-5 5"), "行内代码", this,
        [this] { toggleInlineCode(); });
    inlineCode->setToolTip("行内代码（再次点击或使用“退出行内代码”取消）");
    auto *code = bar->addAction(icon("M2 4h20v16H2zM6 8l4 4-4 4M13 16h5"),
                                "代码块", QKeySequence("Ctrl+Alt+C"), this,
                                [this] { blockStyle(true); });
    bar->addAction(icon("M3 12h18"), "分隔线", this, [this] {
      auto c = page->textCursor();
      c.insertHtml("<hr>");
      c.insertBlock(QTextBlockFormat(), QTextCharFormat());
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
                       "表格", this, [this] { formatting.table(); page->reflowLayout(); });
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
      tableTools->addAction(actions[i], this, [this, i] {
        auto c = page->textCursor();
        auto *t = c.currentTable();
        if (!t)
          return;
        auto cell = t->cellAt(c);
        c.beginEditBlock();
        auto widths = Markdown::widths(t);
        auto padding = qRound(t->format().cellPadding());
        bool erased = i == 6 || (i == 4 && t->rows() == 1) ||
                      (i == 5 && t->columns() == 1);
        if (widths.size() == t->columns()) {
          if (i == 2 || i == 3)
            widths.insert(cell.column() + i - 2, widths.value(cell.column()));
          if (i == 5)
            widths.removeAt(cell.column());
        }
        if (i < 2)
          t->insertRows(cell.row() + i, 1);
        else if (i < 4)
          t->insertColumns(cell.column() + i - 2, 1);
        else if (i == 4)
          t->removeRows(cell.row(), 1);
        else if (i == 5)
          t->removeColumns(cell.column(), 1);
        else
          t->removeRows(0, t->rows());
        if (!erased)
          Markdown::layoutTable(t, widths, padding);
        c.endEditBlock();
        page->reflowLayout();
        page->setFocus();
        updateContext();
      });
    tableTools->addAction("尺寸", this, [this] {
      formatting.table();
      page->reflowLayout();
    });
    if (tableAlignments)
      delete tableAlignments;
    tableAlignments = new QActionGroup(this);
    tableAlignments->setExclusive(true);
    for (const auto &pair :
         QList<QPair<QString, Qt::AlignmentFlag>>{{"表格左对齐", Qt::AlignLeft},
                                                  {"表格居中", Qt::AlignHCenter},
                                                  {"表格右对齐", Qt::AlignRight}}) {
      auto *action = tableTools->addAction(pair.first, this, [this, pair] {
        auto c = page->textCursor();
        auto *table = c.currentTable();
        if (!table)
          return;
        auto f = table->format();
        f.setAlignment(pair.second);
        table->setFormat(f);
        page->reflowLayout();
        updateContext();
      });
      action->setCheckable(true);
      action->setData(int(pair.second));
      tableAlignments->addAction(action);
    }
    inlineTools->addAction("退出行内代码", this,
                           [this] { setInlineCode(false); });
    codeActions();
    connect(page, &QTextEdit::cursorPositionChanged, this,
            &Editor::updateContext);
    connect(page, &QTextEdit::selectionChanged, this, &Editor::updateContext);
  }
  void syncTools() {
    auto format = page->currentCharFormat();
    bold->setChecked(format.fontWeight() >= QFont::Bold);
    italic->setChecked(format.fontItalic());
    strike->setChecked(format.fontStrikeOut());
  }
  void heading(int level) {
    auto original = page->textCursor();
    auto c = original;
    c.beginEditBlock();
    QTextBlockFormat block;
    block.setHeadingLevel(level);
    c.mergeBlockFormat(block);
    if (!c.hasSelection())
      c.select(QTextCursor::BlockUnderCursor);
    const int start = c.selectionStart(), end = c.selectionEnd();
    const double zoom = ZoomMeta::factor(page->document());
    const double preset = headingSize(level) * zoom;
    auto presetFormat = [&] {
      QTextCharFormat f;
      ZoomMeta::setDisplayPointSize(f, preset, zoom);
      f.setFontWeight(level ? QFont::Bold : QFont::Normal);
      return f;
    };
    bool touched = false;
    auto *doc = page->document();
    for (auto b = doc->findBlock(start); b.isValid() && b.position() <= end;
         b = b.next()) {
      if (Markdown::code(b))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        const int from = qMax(start, frag.position());
        const int to = qMin(end, frag.position() + frag.length());
        if (from >= to)
          continue;
        auto f = frag.charFormat();
        f.clearProperty(QTextFormat::FontSizeAdjustment);
        ZoomMeta::setDisplayPointSize(f, preset, zoom);
        f.setFontWeight(level ? QFont::Bold : QFont::Normal);
        QTextCursor fc(doc);
        fc.setPosition(from);
        fc.setPosition(to, QTextCursor::KeepAnchor);
        fc.setCharFormat(f);
        touched = true;
      }
      if (b.text().isEmpty()) {
        QTextCursor fc(b);
        fc.setBlockCharFormat(presetFormat());
        touched = true;
      }
    }
    if (!touched) {
      QTextCursor fc(doc);
      fc.setPosition(original.position());
      fc.mergeCharFormat(presetFormat());
    }
    c.endEditBlock();
    QTextCursor restored = page->textCursor();
    restored.setPosition(original.anchor());
    restored.setPosition(original.position(), QTextCursor::KeepAnchor);
    page->setTextCursor(restored);
    updateOutline();
    page->setFocus();
  }
  void list(QTextListFormat::Style type) {
    auto c = page->textCursor();
    c.beginEditBlock();
    if (auto *old = c.currentList(); old && old->format().style() == type) {
      const int end = c.selectionEnd();
      for (auto b = page->document()->findBlock(c.selectionStart());
           b.isValid() && b.position() <= end; b = b.next()) {
        QTextCursor line(b);
        auto f = line.blockFormat();
        f.setObjectIndex(-1);
        f.setIndent(0);
        line.setBlockFormat(f);
      }
    } else
      c.createList(type);
    c.endEditBlock();
    page->setFocus();
  }
  QAction *toggle(const QString &name, QKeySequence key,
                  std::function<void(QTextCharFormat &, bool)> change) {
    auto *action = tools->addAction(name);
    action->setShortcut(key);
    action->setCheckable(true);
    connect(action, &QAction::triggered, this, [this, change](bool on) {
      QTextCharFormat format;
      change(format, on);
      page->mergeCurrentCharFormat(format);
      page->setFocus();
    });
    return action;
  }
  void insertLink() {
    auto c = page->textCursor();
    auto url = QInputDialog::getText(this, "插入链接", "网址").trimmed();
    if (url.isEmpty())
      return;
    auto old = page->currentCharFormat();
    QTextCharFormat f = old;
    f.setAnchor(true);
    f.setAnchorHref(url);
    f.setFontUnderline(true);
    f.setForeground(palette().link());
    c.insertText(c.hasSelection() ? c.selectedText() : url, f);
    page->setTextCursor(c);
    page->setCurrentCharFormat(old);
    page->setFocus();
  }
  bool eventFilter(QObject *object, QEvent *event) override {
    if (object == page->viewport() &&
        event->type() == QEvent::MouseButtonDblClick) {
      auto *doc = page->document();
      const auto guessed = page->cursorForPosition(
          static_cast<QMouseEvent *>(event)->position().toPoint());
      auto formatAt = [&](int pos) {
        QTextCursor t(doc);
        t.setPosition(pos);
        t.setPosition(qMin(doc->characterCount() - 1, pos + 1),
                      QTextCursor::KeepAnchor);
        return t.charFormat();
      };
      int imagePos = -1;
      if (guessed.position() > 0 &&
          formatAt(guessed.position() - 1).isImageFormat())
        imagePos = guessed.position() - 1;
      else if (guessed.position() < doc->characterCount() - 1 &&
               formatAt(guessed.position()).isImageFormat())
        imagePos = guessed.position();
      if (imagePos >= 0) {
        QTextCursor c(doc);
        c.setPosition(imagePos);
        c.setPosition(imagePos + 1, QTextCursor::KeepAnchor);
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
          zoom(zoomSteps + count);
          wheelDelta %= 120;
        }
        wheel->accept();
        return true;
      }
    }
    if (object == page->viewport() &&
        event->type() == QEvent::MouseButtonRelease) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      auto href = page->anchorAt(mouse->position().toPoint());
      if (mouse->modifiers() & Qt::ControlModifier && !href.isEmpty()) {
        QDesktopServices::openUrl(QUrl::fromUserInput(href));
        return true;
      }
    }
    if (object == source && event->type() == QEvent::KeyPress) {
      auto *key = static_cast<QKeyEvent *>(event);
      const auto mods = key->modifiers() & ~Qt::KeypadModifier;
      if ((key->key() == Qt::Key_Z || key->key() == Qt::Key_Y) &&
          (mods == Qt::ControlModifier ||
           (mods == (Qt::ControlModifier | Qt::ShiftModifier) &&
            key->key() == Qt::Key_Z))) {
        const bool redo =
            key->key() == Qt::Key_Y ||
            (mods & Qt::ShiftModifier);
        if (redo)
          source->redo();
        else
          source->undo();
        trimUndoStacks();
        return true;
      }
      if ((key->key() == Qt::Key_Up || key->key() == Qt::Key_Down) &&
          mods == (Qt::ControlModifier | Qt::AltModifier)) {
        auto *bar = source->verticalScrollBar();
        if (bar) {
          int step = source->cursorRect().height();
          if (step <= 0)
            step = QFontMetrics(source->document()->defaultFont()).lineSpacing();
          step = qBound(4, step, 200);
          bar->setValue(bar->value() +
                        (key->key() == Qt::Key_Up ? -step : step));
        }
        return true;
      }
    }
    if (object != page || event->type() != QEvent::KeyPress)
      return false;
    auto *key = static_cast<QKeyEvent *>(event);
    if (Markdown::code(page->textCursor().block())) {
      if ((key->key() == Qt::Key_Return || key->key() == Qt::Key_Enter) &&
          key->modifiers().testFlag(Qt::ControlModifier)) {
        exitCode();
        return true;
      }
      return false;
    }
    if (key->key() != Qt::Key_Space || key->modifiers() != Qt::NoModifier)
      return false;
    auto c = page->textCursor();
    if (c.hasSelection() || !c.atBlockEnd() || c.currentList())
      return false;
    QString prefix = c.block().text();
    static const QRegularExpression fence("^```([\\w+#.-]*)$");
    auto m = fence.match(prefix);
    if (m.hasMatch()) {
      c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
      c.removeSelectedText();
      page->setTextCursor(c);
      blockStyle(true, m.captured(1));
      return true;
    }
    if (prefix == "-" || prefix == "*" || prefix == "1." || prefix == "#" ||
        prefix == "##" || prefix == "###") {
      c.beginEditBlock();
      c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
      c.removeSelectedText();
      page->setTextCursor(c);
      if (prefix.startsWith('#'))
        heading(prefix.size());
      else
        list(prefix == "1." ? QTextListFormat::ListDecimal
                            : QTextListFormat::ListDisc);
      c.endEditBlock();
      return true;
    }
    return false;
  }

public:
  std::function<void(const QString &, const QString &)> edited;
  std::function<void()> openMarkdown;
  std::function<void()> newMarkdown;
  void setupFileActions(std::function<void()> create,
                        std::function<void()> save) {
    office->newEntry = create;
    office->save = save;
  }
  void setupOpenMarkdown(std::function<void()> open) {
    openMarkdown = std::move(open);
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
    if (office->navAction)
      office->navAction->setChecked(false);
    navPane->setVisible(false);
    if (outlineSplit)
      outlineSplit->setHandleWidth(0);
  }
  void applyOutlineWidth(int width) {
    if (!outlineSplit || !navPane || !navPane->isVisible())
      return;
    int total = outlineSplit->width();
    if (total <= 10)
      total = navPane->width() + pages->width();
    if (total <= 10)
      total = 1000;
    width = qBound(80, width, qMax(80, total - 160));
    outlineSplit->setSizes({width, qMax(100, total - width)});
  }
  int outlinePaneWidth() const {
    if (navPane && navPane->isVisible() && navPane->width() >= 80)
      return navPane->width();
    return savedOutlineWidth;
  }
  void restoreOutlineWidth(const QString &key) {
    outlineWidthKey = key;
    savedOutlineWidth =
        qBound(80, preferences().value(key, 180).toInt(), 1200);
    QTimer::singleShot(0, this, [this] {
      applyOutlineWidth(savedOutlineWidth);
    });
  }
  void setPureMarkdownMode(bool on) {
    if (office)
      office->setPureMarkdownMode(on);
  }
  void setOutlinePaneVisible(bool visible) {
    if (office->navAction) {
      QSignalBlocker block(office->navAction);
      office->navAction->setChecked(visible);
    }
    navPane->setVisible(visible);
    if (outlineSplit)
      outlineSplit->setHandleWidth(visible ? 4 : 0);
    if (visible)
      QTimer::singleShot(0, this, [this] {
        applyOutlineWidth(savedOutlineWidth);
      });
  }
  QList<QToolBar *> toolbars() const { return office->toolbars(); }
  QList<QToolBar *> contextToolbars() const {
    return office->contextToolbars();
  }
  void syncToolbarChecks() { office->syncToolbarChecks(); }
  void matchMenuBarStyle() { office->matchMenuBarStyle(); }
  void refreshContext() { updateContext(); }
  explicit Editor() {
    pureMarkdown = preferences().value("pureMarkdown", false).toBool();
    setFrameShape(QFrame::StyledPanel);
    setFrameShadow(QFrame::Sunken);
    if (qApp)
      qApp->setProperty("guidanceCodeFont", codeFontFamily());
    QFont codeFont = ::codeFont();
    codeFont.setFixedPitch(true);
    codeFont.setStyleHint(QFont::Monospace);
    source->setFont(codeFont);
    source->document()->setDefaultFont(codeFont);
    auto *layout = new QVBoxLayout(this);
    layout->setContentsMargins(0, 0, 0, 0);
    layout->setSpacing(0);
    tools->setIconSize({17, 17});
    tools->setToolButtonStyle(Qt::ToolButtonIconOnly);
    auto *bar = new QToolBar;
    auto *smaller = new QToolButton;
    auto *larger = new QToolButton;
    smaller->setIcon(icon("M5 12h14"));
    larger->setIcon(icon("M5 12h14M12 5v14"));
    smaller->setToolTip("缩小 (Ctrl+-)");
    larger->setToolTip("放大 (Ctrl++)");
    scale->setToolTip("恢复默认大小 (Ctrl+0)");
    scale->setText("100%");
    for (auto *button : {smaller, scale, larger}) {
      button->setAutoRaise(true);
      button->setFocusPolicy(Qt::NoFocus);
      button->setFixedHeight(22);
      bar->addWidget(button);
    }
    connect(smaller, &QToolButton::clicked, this,
            [this] { zoom(zoomSteps - 1); });
    connect(larger, &QToolButton::clicked, this,
            [this] { zoom(zoomSteps + 1); });
    connect(scale, &QToolButton::clicked, this, [this] { zoom(0); });
    addAction("放大", QKeySequence("Ctrl++"), larger, &QToolButton::click)
        ->setShortcuts({QKeySequence("Ctrl++"), QKeySequence("Ctrl+="),
                        QKeySequence("Ctrl+Shift+=")});
    addAction("缩小", QKeySequence("Ctrl+-"), smaller, &QToolButton::click)
        ->setShortcuts({QKeySequence("Ctrl+-"), QKeySequence("Ctrl+Shift+-")});
    addAction("恢复默认大小", QKeySequence("Ctrl+0"), scale,
              &QToolButton::click);
    auto *mode = new QToolButton;
    mode->setAutoRaise(true);
    mode->setIcon(icon("M7 6l-6 6 6 6M17 6l6 6-6 6M14 3l-4 18"));
    mode->setToolTip("源码");
    mode->setCheckable(true);
    bar->addWidget(mode);
    auto *extra = new QToolBar;
    extra->setIconSize(tools->iconSize());
    extraTools(extra);
    for (auto *context : {tableTools, codeTools, inlineTools}) {
      context->setToolButtonStyle(Qt::ToolButtonTextOnly);
      context->hide();
    }
    connect(mode, &QToolButton::toggled, extra, &QToolBar::setDisabled);
    page->insertPicture = [this](QImage image) {
      formatting.picture(image);
      page->reflowLayout();
    };
    page->afterPaste = [this] {
      applyDefaultScriptFonts(false);
      applyCodeFont();
      normalizeBlockBackgrounds();
      page->updateChineseIndents();
      applyCodeHighlighting();
    };
    page->afterUndoRedo = [this] { trimUndoStacks(); };
    applyGlobal();
    auto *line = new QFrame;
    line->setFrameShape(QFrame::HLine);
    line->setFrameShadow(QFrame::Sunken);
    layout->addWidget(line);
    auto *navLayout = new QVBoxLayout(navPane);
    navLayout->setContentsMargins(4, 4, 4, 4);
    auto *navTitle = new QLabel("大纲");
    QFont navFont = navTitle->font();
    navFont.setBold(true);
    navTitle->setFont(navFont);
    navLayout->addWidget(navTitle);
    navLayout->addWidget(outline, 1);
    navPane->setMinimumWidth(120);
    outlineSplit = new QSplitter(Qt::Horizontal);
    outlineSplit->setObjectName("outlineSplit");
    outlineSplit->setChildrenCollapsible(false);
    outlineSplit->setHandleWidth(4);
    outlineSplit->addWidget(navPane);
    outlineSplit->addWidget(pages);
    outlineSplit->setStretchFactor(1, 1);
    outlineSplit->setSizes({180, 820});
    connect(outlineSplit, &QSplitter::splitterMoved, this,
            [this](int, int) {
              if (navPane && navPane->isVisible() &&
                  navPane->width() >= 80) {
                savedOutlineWidth = navPane->width();
                if (!outlineWidthKey.isEmpty()) {
                  preferences().setValue(outlineWidthKey, savedOutlineWidth);
                  preferences().sync();
                }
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
    tools->addAction(icon("M9 5h12M9 12h12M9 19h12M3 5h1M3 12h1M3 19h1"),
                     "无序列表", this,
                     [this] { list(QTextListFormat::ListDisc); });
    tools->addAction(
        icon("M10 6h11M10 17h11M3 4l2-1v6M3 15c1-3 6-1 3 2l-3 3h4"), "有序列表",
        this, [this] { list(QTextListFormat::ListDecimal); });
    tools->addSeparator();
    auto *undo = tools->addAction(
        icon("M4 11l5-5M4 11l5 5M4 11h11q6 0 6 7"), "撤销", page,
        [page = page] { page->undoWithCursor(); });
    auto *redo = tools->addAction(
        icon("M20 11l-5-5M20 11l-5 5M20 11H9q-6 0-6 7"), "重做", page,
        [page = page] { page->redoWithCursor(); });
    undo->setEnabled(false);
    redo->setEnabled(false);
    connect(page, &QTextEdit::undoAvailable, undo, &QAction::setEnabled);
    connect(page, &QTextEdit::redoAvailable, redo, &QAction::setEnabled);
    connect(page, &QTextEdit::currentCharFormatChanged, this,
            &Editor::syncTools);
    connect(page, &QTextEdit::cursorPositionChanged, this, &Editor::syncTools);
    connect(page, &QTextEdit::textChanged, this, [this] {
      if (loading || pages->currentWidget() != page)
        return;
      if (!QTextDocumentPrivate::get(page->document())->undoEnabled)
        return;
      markdown = Markdown::write(page->document(), pureMarkdown);
      html = RichDocument::write(page->document());
      if (edited)
        edited(markdown, html);
      if (!applyingCodeHighlight)
        codeHighlightTimer.start(10);
    });
    connect(source, &QMarkdownTextEdit::textChanged, this, [this] {
      if (loading || pages->currentWidget() != source)
        return;
      markdown = source->toPlainText();
      html.clear();
      if (edited)
        edited(markdown, html);
    });
    connect(mode, &QToolButton::toggled, this, [this, mode](bool raw) {
      loading = true;
      tools->setEnabled(!raw);
      mode->setToolTip(raw ? "返回排版" : "源码");
      if (raw) {
        const QString richPlain = page->document()->toPlainText();
        const int richPos = page->textCursor().position();
        const QString sourceText = markdown;
        source->setPlainText(sourceText);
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
      } else {
        const QString sourceText = source->toPlainText();
        const int sourcePos = source->textCursor().position();
        render();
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
      updateContext();
      setFocusProxy(pages->currentWidget());
      pages->currentWidget()->setFocus();
      loading = false;
    });
    outlineTimer.setSingleShot(true);
    connect(&outlineTimer, &QTimer::timeout, this, &Editor::updateOutline);
    codeHighlightTimer.setSingleShot(true);
    connect(&codeHighlightTimer, &QTimer::timeout, this, [this] {
      if (!loading && pages->currentWidget() == page)
        applyCodeHighlighting();
    });
    connect(page->document(), &QTextDocument::contentsChanged, this, [this] {
      if (!loading)
        outlineTimer.start(120);
    });
    connect(outline, &QListWidget::itemClicked, this,
            [this](QListWidgetItem *item) { goToHeading(item); });
    connect(outline, &QListWidget::itemActivated, this,
            [this](QListWidgetItem *item) { goToHeading(item); });
    office->navigation = [this](bool on) {
      navPane->setVisible(on);
      if (outlineSplit)
        outlineSplit->setHandleWidth(on ? 4 : 0);
      if (on)
        QTimer::singleShot(0, this, [this] {
          applyOutlineWidth(savedOutlineWidth);
        });
    };
    office->openFontOptions = [this] {
      formatting.fonts([this] { applyGlobal(); },
                       [this] { applyCodeFont(); });
    };
    office->setMarginPreset = [this](int index) {
      preferences().setValue("editorMarginPreset", index);
      preferences().sync();
      applyMarginPreset();
    };
    office->editMarginPresets = [this] { customizeMarginPresets(); };
    office->setFitLargeImages = [this](bool on) { page->setFitLargeImages(on); };
    office->reflowPage = [this] { page->reflowLayout(); };
    office->setFitLargeTables = [this](bool on) { page->setFitLargeTables(on); };
    office->setCodeWrap = [this](bool on) { page->setCodeWrap(on); };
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
    office->copyRich = [this] { page->copyRich(); };
    office->copyPlain = [this] { page->copyPlain(); };
    office->pasteRich = [this] { page->pasteRich(); };
    office->pastePlain = [this] { page->pastePlain(); };
    office->cursorBlink = [this](bool on) { setCursorBlink(on); };
    office->blockCursor = [this](bool on) {
      preferences().setValue("blockCursor", on);
      applyCursorOptions();
    };
    office->setPureMarkdown = [this](bool on) {
      pureMarkdown = on;
      if (pages->currentWidget() == source) {
        const QString oldText = source->toPlainText();
        const int oldPos = source->textCursor().position();
        const MarkdownCursorMap oldMap = buildMarkdownCursorMap(oldText);
        const int plainPos = plainOffsetForSource(oldMap, oldPos);
        const QString newText =
            Markdown::write(page->document(), pureMarkdown);
        const MarkdownCursorMap newMap = buildMarkdownCursorMap(newText);
        const int newPlain =
            mapPlainOffsetBetween(oldMap.plain, plainPos, newMap.plain);
        const int newPos =
            sourcePositionForPlain(newMap, newPlain, newText.size());
        loading = true;
        source->setPlainText(newText);
        markdown = newText;
        QTextCursor cursor(source->document());
        cursor.setPosition(qBound(
            0, newPos, qMax(0, source->document()->characterCount() - 1)));
        source->setTextCursor(cursor);
        source->ensureCursorVisible();
        loading = false;
      } else {
        markdown = Markdown::write(page->document(), pureMarkdown);
      }
    };
    office->build(layout, tools, extra, tableTools, codeTools, inlineTools,
                  mode, bar, [this](int level) { heading(level); });
    navPane->setVisible(office->navAction && office->navAction->isChecked());
    if (outlineSplit)
      outlineSplit->setHandleWidth(navPane->isVisible() ? 4 : 0);
    if (!preferences().value("cursorBlink", true).toBool())
      QApplication::setCursorFlashTime(0);
    applyCursorOptions();
    applyMarginPreset();
    connect(page->document(), &QTextDocument::undoCommandAdded, this,
            [this] { trimUndoStacks(); });
    connect(source->document(), &QTextDocument::undoCommandAdded, this,
            [this] { trimUndoStacks(); });
    applyCodeFont();
    trimUndoStacks();
    updateOutline();
  }
  QString currentMarkdown() const { return markdown; }
  void load(const QString &body, const QString &rich) {
    page->clearImageSelection();
    loading = true;
    markdown = body;
    html = rich;
    if (pages->currentWidget() == page)
      render();
    else {
      source->setPlainText(body);
      outline->clear();
      outline->addItem("无标题书签");
    }
    syncTools();
    loading = false;
  }
};
