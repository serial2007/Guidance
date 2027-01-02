#pragma once
#include "editor/monowarmup.h"
#include "app/desktoplaunch.h"
#include "document/document.h"
#include "document/render.h"
#include "document/edit.h"
#include "document/typingkernel.h"
#include "document/rulekernel.h"
#include "document/markdownblocks.h"
#include "editor/monopaint.h"
#include "editor/batchprogress.h"
#include "editor/dropinput.h"
#include "editor/webformula.h"
#include "editor/webcode.h"
#include "editor/selectionmime.h"
#include "editor/inputmethod.h"
#include "editor/codescroll.h"
#include "editor/justify.h"
#include "editor/viewpoint.h"
#include "editor/formulalayout.h"
#include "editor/office.h"
#include "editor/undohistory.h"
#include <cmath>
#include "document/formula.h"
#include "document/sourcestyles.h"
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
#include "editor/codesyntax.h"
#include "storage/filelink.h"

// Leading tabs are literal Markdown text. Ignore alignment tabs inside a
// sentence, and never duplicate whitespace to the right of a split.
inline QString paragraphTabIndent(const QTextCursor &cursor) {
  if (cursor.hasSelection() || cursor.atBlockStart())
    return {};
  const auto text = cursor.block().text();
  int length = 0;
  while (length < cursor.positionInBlock() && (text.at(length) == '\t' || text.at(length) == ' '))
    ++length;
  const auto prefix = text.left(length);
  return prefix.contains('\t') ? prefix : QString();
}

inline bool exitEmptyTabLine(QTextCursor &cursor, const QString &indent) {
  if (indent.isEmpty() || !cursor.atBlockEnd() || cursor.positionInBlock() != indent.size())
    return false;
  cursor.beginEditBlock();
  cursor.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
  cursor.removeSelectedText();
  cursor.endEditBlock();
  return true;
}

template<class Edit> auto keepTextView(Edit *edit) {
  return edit->viewpoint().keepTrack();
}

namespace EditorInput {
// Source has no authored display style. A partial line is still the exact
// selected spelling, even when its preview uses a monospace fallback.
inline QMimeData *sourceMime(const QString &text, bool markdown) {
  auto *mime = new QMimeData;
  mime->setText(text);
  if (markdown) mime->setData("text/markdown", text.toUtf8());
  return mime;
}

// Scrolling can leave the caret outside the resident layout. Only a text
// edit needs to bring it back. Navigation prepares its own destination.
inline constexpr bool editsAtCaret(int key, bool hasText) {
  return hasText || key == Qt::Key_Backspace || key == Qt::Key_Delete ||
         key == Qt::Key_Return || key == Qt::Key_Enter ||
         key == Qt::Key_Tab || key == Qt::Key_Backtab;
}
static_assert(editsAtCaret(Qt::Key_unknown, true) && editsAtCaret(Qt::Key_Delete, false) &&
              !editsAtCaret(Qt::Key_VolumeUp, false) && !editsAtCaret(Qt::Key_VolumeDown, false) &&
              !editsAtCaret(Qt::Key_F13, false));

// Qt's empty document can still hold a rule, list marker, heading,
// explicit paragraph break or target anchor. Only reject a bare sentinel.
inline bool emptyPaste(const QTextDocument &fragment) {
  if (!fragment.isEmpty())
    return false;
  const auto first = fragment.begin();
  if (!Markdown::bodyLine(first))
    return false;
  const auto block = first.blockFormat();
  const auto initial = QTextCursor(first).blockCharFormat();
  return block.marker() == QTextBlockFormat::MarkerType::NoMarker &&
         !block.hasProperty(BlockMeta::Anchors) && !block.boolProperty(BlockMeta::EmptyParagraph) &&
         !block.boolProperty(BlockMeta::LegacyEmpty) && !block.boolProperty(BlockMeta::CollapsedEmpty) &&
         !block.boolProperty(BlockMeta::HardBreak) && !initial.isAnchor() && initial.anchorNames().isEmpty();
}
// QTextDocumentLayout interprets positions below -1 relative to the
// preedit area. This also survives the rebase into a private flow leaf.
inline constexpr int compositionCursor(int offset, bool visible) {
  return visible && offset >= 0 && offset <= INT_MAX - 2 ? -2 - offset : -1;
}
static_assert(compositionCursor(0, true) == -2 && compositionCursor(3, true) == -5 &&
              compositionCursor(1, false) == -1 && compositionCursor(-1, true) == -1);
inline int compositionCursor(const QInputMethodEvent &event) {
  const int size = event.preeditString().size();
  int result = compositionCursor(size, size > 0);
  for (const auto &a : event.attributes())
    if (a.type == QInputMethodEvent::Cursor)
      result = compositionCursor(qBound(0, a.start, size), size > 0 && a.length != 0);
  return result;
}

// ICU borrows the paragraph's UTF-16 buffer for the iterator's lifetime.
// Both keyboard movement and mouse selection use these same boundaries.
inline icu::LocalUBreakIteratorPointer wordBreaks(const QString &text) {
  UErrorCode status = U_ZERO_ERROR;
  icu::LocalUBreakIteratorPointer words(
      ubrk_open(UBRK_WORD, "root", QStringView(text).utf16(), text.size(), &status));
  if (U_FAILURE(status)) return icu::LocalUBreakIteratorPointer();
  return words;
}
inline QTextCursor wordAt(const QTextBlock &block, int position) {
  if (!block.isValid()) return {};
  const auto text = block.text();
  const int at = position - block.position();
  if (at < 0 || at >= text.size() || text.at(at).isSpace() || text.at(at) == QChar::ObjectReplacementCharacter)
    return {};
  auto words = wordBreaks(text);
  if (words.isNull()) return {};
  const int end = ubrk_following(words.getAlias(), at);
  if (end == UBRK_DONE) return {};
  const int start = ubrk_previous(words.getAlias());
  if (start == UBRK_DONE) return {};
  QTextCursor range(block);
  range.setPosition(block.position() + start);
  range.setPosition(block.position() + end, QTextCursor::KeepAnchor);
  return range;
}
constexpr bool clickDistance(qreal distance) { return distance >= 0 && distance < 3; }
static_assert(clickDistance(0) && clickDistance(2.99) && !clickDistance(3) && !clickDistance(30));
}

template <typename Edit>
void restartTextSelection(Edit *edit, const QMouseEvent *event) {
  if (event->button() != Qt::LeftButton)
    return;
  EditorInput::textPointer(edit->viewport());
  if (event->modifiers().testFlag(Qt::ShiftModifier) || !edit->textCursor().hasSelection())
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
        const auto size = DocumentImages::size(doc, img, {});
        extent = qMax(size.width(), size.height());
      }
      if (extent < 64)
        break;
      large = true;
      start = frag.position() - b.position();
    }
    if (!large || text.left(start).trimmed().isEmpty())
      continue;
    // Splitting a heading consumes one paragraph for the illustration.
    // Use the adjoining empty body slot when present. Do not consume
    // authored placeholders, a table boundary or the terminal paragraph.
    const auto slot = b.next();
    if (Markdown::bodyLine(slot) && slot.length()==1 && slot.next().isValid() &&
        !slot.blockFormat().boolProperty(BlockMeta::LegacyEmpty) &&
        !slot.blockFormat().hasProperty(BlockMeta::Anchors) &&
        !QTextCursor(slot).currentTable() && !QTextCursor(slot.next()).currentTable())
      QTextCursor(slot).deletePreviousChar();
    QTextCursor split(b);
    split.setPosition(b.position() + start);
    split.insertBlock(Markdown::standardParagraphFormat(doc), QTextCharFormat());
  }
}

// Resolve the paragraph and its insertion format together. Qt retains the
// latter on the separator even when every visible character was replaced.
inline void resolveParagraphLevel(const QTextBlock &b, int level, double body, double zoom,
                                  bool replace, bool pure = false) {
  QTextCursor edit(b);
  auto *doc = edit.document();
  auto bf = b.blockFormat();
  if (replace) {
    bf = Markdown::withoutParagraphDefault(bf, doc);
    bf.setHeadingLevel(level);
  }
  if (level) {
    guidanceApplyHeadingSpacing(bf, level, doc);
  } else if (replace) {
    const auto standard = Markdown::standardParagraphFormat(doc);
    bf.setTopMargin(standard.topMargin());
    bf.setBottomMargin(standard.bottomMargin());
    bf.setLineHeight(standard.lineHeight(), standard.lineHeightType());
  }
  if (bf != b.blockFormat()) edit.setBlockFormat(bf);
  const double points = body * guidanceHeadingScale(level);
  auto resolve = [&](QTextCharFormat f) {
    f.clearProperty(QTextFormat::FontSizeAdjustment);
    if (replace || (f.fontPointSize() <= 0 && !f.hasProperty(QTextFormat::FontPixelSize)))
      ZoomMeta::setDisplayPointSize(f, points * zoom, zoom, true);
    if (replace || !f.hasProperty(QTextFormat::FontWeight))
      f.setFontWeight(level ? QFont::Bold : QFont::Normal);
    return f;
  };
  const auto initial = edit.blockCharFormat();
  if (initial.objectType() == QTextFormat::NoObject) {
    const auto resolved = resolve(initial);
    if (resolved != initial) edit.setBlockCharFormat(resolved);
  }
  // Applying one change can coalesce neighbouring runs. Read them first.
  QList<Markdown::FormatChange> changes;
  for (auto it = b.begin(); !it.atEnd(); ++it) {
    const auto frag = it.fragment();
    auto f = frag.charFormat();
    if (FormulaMeta::isFormula(f)) {
      if (!replace && !pure && !f.boolProperty(FontMeta::AutoSize)) continue;
      FormulaMeta::setBaseFontSize(f, points, zoom, true);
    } else if (Markdown::supportsScriptFont(f) || (!replace && f.fontFixedPitch() && !f.isImageFormat())) {
      f = resolve(f);
    }
    if (f != frag.charFormat())
      changes.append({frag.position(), frag.position()+frag.length(), f});
  }
  Markdown::setFormats(edit, changes);
}

inline void normalizeHeadings(QTextDocument *doc, double body, double zoom, bool pure,
                              const QString &companionSource = {}) {
  const auto changes = Markdown::companionHeadingChanges(doc, companionSource);
  QTextCursor edit(doc);
  edit.beginEditBlock();
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    const int level = b.blockFormat().headingLevel();
    if (level <= 0) continue;
    const auto next = changes.constFind(b.blockNumber());
    const bool replace = next != changes.cend();
    resolveParagraphLevel(b, replace ? next.value() : level, body, zoom, replace, pure);
  }
  edit.endEditBlock();
  doc->clearUndoRedoStacks();
}

inline int guidanceBlockSpacingGap(const QTextDocument *doc) {
  const double bodyHeight =
      doc ? QFontMetricsF(doc->defaultFont()).height() : 15.0;
  return qMax(Markdown::paragraphGap(doc) + 2, qRound(bodyHeight * 0.65));
}

// Reuse one character during a drag. Taking the new line start on every
// resize would drift backwards whenever the paragraph wraps differently.
struct ResizeAnchor {
  QTextCursor cursor;
  qreal y = 0;
  QElapsedTimer lastResize;

  template <class View>
  void capture(View *view, QPoint origin) {
    // Wrapped source rows can differ by a pixel or two in font leading.
    if (!view->verticalScrollBar()->value()) {
      cursor = {};
    } else if (cursor.isNull() || cursor.document() != view->document() ||
               lastResize.hasExpired(400) || view->cursorRect(cursor).isEmpty() ||
               qAbs(view->cursorRect(cursor).top() - y) > 2) {
      cursor = view->cursorForPosition(origin);
      const auto top = view->viewpoint().lineTop(cursor);
      if (top) y = *top;
      else cursor = {};
    }
    lastResize.start();
  }
};

class WritingPage : public Rendering::ViewportControl<QTextEdit> {
  std::unique_ptr<MonoMetrics::Warmup> monoWarmup;
  bool changingWindow = false;
  bool windowCheckPending = false;
  double windowFactor = 0;
  QFont windowFont;
  bool resolveWindowSizes = false;
  void scheduleReadWindow() {
    if (windowCheckPending || !wantsWindow())
      return;
    windowCheckPending = true;
    QTimer::singleShot(0, this, [this] {
      windowCheckPending = false;
      if (isVisible() && wantsWindow() && !surface.windowed())
        enterReadWindow();
    });
  }
  enum DragMode { None, ImageResize, TableResize };
  DragMode dragMode = None;
  QTextBlock pressedTask;
  QTextCursor pressedWord;
  QPoint wordPressPoint;
  bool paragraphPress = false;
  QTextCursor pressedObject;
  bool movingBackward = false;
  int selectedImage = -1;
  bool forceFullRelayout = true;
  bool mayHaveObjects = false;
  bool hasRuby = false;
  bool centerObjects = true;
  int dragImagePos = -1;
  int dragHandle = 0;
  QPoint dragStartPos;
  QRect dragStartRect;
  QPointer<QTextTable> dragTable;
  int dragColumn = 0;
  bool dragTableHorizontal = false;
  int dragRow = 0;
  QList<int> dragStartWidths;
  double dragStartExtra = 0;
  int maxContentWidth = 0;
  int minSideMargin = 16;
  bool fittingImages = false;
  bool resizing = false;
  ResizeAnchor resizeAnchor;
  bool widthDependentBlocks = false;
  int minObjectWidth = 0;
  int scrollHeight = 0;
  int spacedAt = -1;
  bool reflowing = false;
  bool applyingMonoMetrics = false;
  int codeGutter = 0, longestFence = 0;
  QTimer layoutTimer, codeCheckTimer;
  QTextBlock dirtyFirst, dirtyLast;
  int baselineStart = -1, baselineEnd = 0;
  QTimer caretTimer;
  QRect caretBounds;
  int preeditCaret = -1;
  int lookupStart = -1, lookupLength = 0;
  QList<QRectF> lookupInk;
  int upstreamCursorPosition = -1;
  bool caretOn = true;
  QTextBlock changedCodeLine, changedCodeEnd;
  bool renumberCode = false;
  int currentSide = -1;
  int importedCanvasLeft = 0;
  bool tableCanvas = false;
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
    const int textLeft = area.left() + textColumn().left();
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
    QTextCursor image(document());
    image.setPosition(imagePos + 1);
    if (!image.charFormat().isImageFormat()) return false;
    image.setPosition(imagePos);
    const auto box = Rendering::LineBox::pixels(surface.lineBox(image, 1).bounds);
    if (box.isEmpty()) return false;
    if (rect) *rect = box;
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
    if (isReadOnly() || pos < 0 || pos >= document()->characterCount() - 1 ||
        document()->characterAt(pos) != QChar::ObjectReplacementCharacter)
      return false;
    QTextCursor c(document());
    c.setPosition(pos + 1);
    // Formula objects share the image carrier, but their size belongs to typography.
    const auto format = c.charFormat();
    return format.isImageFormat() && !FormulaMeta::isFormula(format);
  }
  bool selectedHandleAt(const QPoint &pos, QRect &rect, int &handle) const {
    if (!canResizeImage(selectedImage) || !imageRectFor(selectedImage, &rect) ||
        !nearImageHandle(rect, pos, handle))
      return false;
    // The outer half of a grip must not steal a press on an adjacent object.
    return rect.contains(pos) || objectAt(pos).isNull();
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
                       bool *horizontalOut = nullptr, QList<int> *startWidths = nullptr) const {
    if (pureMarkdown || isReadOnly() || linkPage)
      return false;
    struct Candidate {
      QTextTable *table = nullptr;
      int index = 0;
      bool horizontal = false;
      double distance = 1e9;
      QList<int> widths;
    } bestVertical, bestHorizontal;
    auto *layout = document()->documentLayout();
    if (!layout)
      return false;
    const double scrollY = surface.offset().y();
    const int tolerance = 4;
    const auto resident = surface.visibleBlocks();
    for (auto *table : surface.visibleTables()) {
      if (!table || table->columns() < 1 || table->rows() < 1)
        continue;
      const auto geometry = surface.tableGeometry(table);
      const auto &frame = geometry.frame;
      if (frame.isEmpty())
        continue;
      const auto &widths = geometry.columns;
      const auto &format=geometry.format;
      const auto grid=geometry.gridRect();
      const auto left=grid.left(), top=grid.top(), bottom=grid.bottom();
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
          bestVertical.widths = widths;
        }
      }
      if (pos.x() > right + tolerance)
        continue;
      col = qMin(col, table->columns() - 1);
      const int start = qMax(resident.first,table->firstCursorPosition().blockNumber());
      const int past = qMin(resident.end,table->lastCursorPosition().blockNumber()+1);
      if (start >= past) continue;
      const auto firstRow = table->cellAt(document()->findBlockByNumber(start).position()).row();
      const auto lastRow = table->cellAt(document()->findBlockByNumber(past-1).position()).row();
      const int stop = lastRow+1 == table->rows() ? table->rows() : lastRow;
      for (int row = qMax(1,firstRow); row <= stop; ++row) {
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
    if (startWidths) *startWidths = best.widths;
    if (tableOut)
      *tableOut = best.table;
    if (indexOut)
      *indexOut = best.index;
    if (horizontalOut)
      *horizontalOut = best.horizontal;
    return true;
  }
  void resizeTableTo(const QPoint &pos) {
    if (!dragTable || pureMarkdown || isReadOnly())
      return;
    auto geometry = history.expectGrid(dragTable, dragTableHorizontal ? dragRow : -1);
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
    const int available = qMax(columns, textColumn().width() - 4);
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
    if ((!delta && widths == surface.tableGeometry(dragTable).columns) || widths == Markdown::widths(dragTable))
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
    // The grip moves in viewport pixels. A projected zoom can differ
    // from the live document's scale until the next native layout.
    const double scale = ZoomMeta::usableFactor(surface.displayZoom());
    ImageMeta::Placement::setSize(format,newW/scale,newH/scale,ZoomMeta::factor(document()));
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
  QTextBlockFormat importedParagraphDefault;
  bool importedJustify = true, resolveWindowDefaults = false;
  // A reading changes the ascent above the base glyph. The scrollbar alone
  // cannot keep the glyph still, and history can replace the entire block.
  // Store only a logical offset. Sample its screen coordinate on each edit.
  struct ReadingAnchor {
    int position = -1;
    qreal y = 0;
    int track = -1;
  };
  ReadingAnchor readingAnchor(int position) const {
    if (position < 0 || position >= document()->characterCount())
      return {};
    const int track = verticalScrollBar()->value();
    if (!track)
      return {position};
    QTextCursor base(document());
    base.setPosition(position);
    const auto box = surface.lineBox(base, 1).bounds;
    return QRectF(viewport()->rect()).intersects(box) ? ReadingAnchor{position, box.top(), track}
                                                     : ReadingAnchor{position};
  }
  ReadingAnchor readingAnchor(const QTextCursor &range) const {
    const auto first = readingAnchor(range.selectionStart());
    if (first.track >= 0 || !range.hasSelection() || !verticalScrollBar()->value())
      return first;
    // A multi-page selection may start outside the resident bands.
    const int middle = surface.hit(viewport()->rect().center()).position();
    return readingAnchor(qBound(range.selectionStart(), middle, range.selectionEnd() - 1));
  }
  void restoreReading(const ReadingAnchor &at) {
    if (at.track < 0 || at.position >= document()->characterCount())
      return;
    QTextCursor base(document());
    base.setPosition(at.position);
    alignToViewportTop(base, at.y, at.track);
  }
  bool stepWithCursor(bool redo) {
    // A delayed structural change belongs to the input that caused it.
    // Finish its inverse before capturing the opposite stack endpoint.
    if (beforeUndoRedo && !beforeUndoRedo(redo)) return false;
    const auto at = readingAnchor(history.readingBase(redo));
    if (!history.step(this, redo))
      return false;
    if (afterUndoRedo)
      afterUndoRedo();
    restoreReading(at);
    return true;
  }
  void undoWithCursor() { stepWithCursor(false); }
  void redoWithCursor() { stepWithCursor(true); }
  std::function<void(QImage)> insertPicture;
  std::function<void(const QTextCursor &)> editPicture;
  std::function<void(QTextDocument *)> zoomFragment;
  std::function<void(Rendering::BlockRange)> afterPaste;
  std::function<void()> formatAsMarkdown;
  using PasteTarget = ClipboardInput::Target<WritingPage>;
  std::function<bool(const PasteTarget &,const QString &,const QTextDocument *)> pasteSourceRows;
  std::function<void(QTextTable *,bool,int,int)> beforeTableResize;
  std::function<void(QMenu &, int, const QString &)> linkMenu;
  std::function<void(QMenu &, const QPoint &)> readingMenu;
  SourceEdit::InputRange inputRange;
  bool automaticReading = false;
  static int readingCategories() {
    return preferences().value("ruby/categories", int(Readings::Han)).toInt();
  }
  static Readings::Language readingLanguage() {
    const auto language = preferences().value("ruby/language").toString();
    return language == "ja" ? Readings::Language::Japanese :
           language == "zh" ? Readings::Language::Chinese : Readings::Language::Auto;
  }
  void annotateCommit(const QString &text, qsizetype start) {
    auto inserted = textCursor();
    if (start < 0 || text.size() > document()->characterCount()-1-start || inserted.hasSelection())
      return;
    inserted.setPosition(int(start+text.size()));
    inserted.setPosition(start, QTextCursor::KeepAnchor);
    if (inserted.selectedText() == text)
      Readings::annotate(inserted, readingLanguage(), Readings::Action::Typed, readingCategories());
  }
  std::function<void(const QTextBlock &)> afterInput;
  std::function<void(QTextBlock)> enforceListMarkerFonts;
  std::function<bool(bool)> beforeUndoRedo;
  std::function<void()> afterUndoRedo;
  std::function<void()> leaveInline;
  std::function<void(const QTextBlock &)> openCodeStop;
  // 逻辑位置可先提交，只有本帧有效的几何才能驱动滚动。
  bool canMoveCaret() const override { return !changingWindow && !resizing && !reflowing && !history.automatic; }
  WritingPage() {
    codeScroll.refreshWindow = [this] { recoverWindow(); };
    setPaperPalette(this);
    setFrameShape(QFrame::NoFrame);
    setBackgroundRole(QPalette::Base);
    setAutoFillBackground(true);
    setHorizontalScrollBarPolicy(Qt::ScrollBarAsNeeded);
    setVerticalScrollBarPolicy(Qt::ScrollBarAlwaysOn);
    setMouseTracking(true);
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
    // Mouse, keyboard and IME movements inside QTextControl bypass the
    // public cursor setter. Resolve the same insertion stop synchronously.
    const auto settleCaret = [this] {
      const auto c = textCursor();
      const auto stop = surface.insertionStop(c, movingBackward);
      if (stop.position() != c.position()) setTextCursor(stop);
    };
    connect(this, &QTextEdit::cursorPositionChanged, this, settleCaret);
    connect(this, &QTextEdit::selectionChanged, this, settleCaret);
    connect(this, &QTextEdit::cursorPositionChanged, this, updateInputFont);
    connect(this, &QTextEdit::cursorPositionChanged, this, &WritingPage::updateRubyBoundary);
    connect(this, &QTextEdit::selectionChanged, this, &WritingPage::updateRubyBoundary);
    connect(this, &QTextEdit::selectionChanged, this, &WritingPage::clearImageSelection);
    connect(this, &QTextEdit::cursorPositionChanged, this, [this] {
      if (!caretBounds.isEmpty())
        viewport()->update(Rendering::canvasDamage(caretBounds));
      // A programmatic jump can arrive through a QTextEdit pointer.
      // Resolve only a collapsed caret, never either end of a selection.
      surface.prepareCaret(textCursor(), canMoveCaret());
      upstreamCursorPosition = -1;
      caretTimer.stop();
      caretOn = true;
    });
    connect(&caretTimer, &QTimer::timeout, this, [this] {
      caretOn = !caretOn;
      viewport()->update(Rendering::canvasDamage(caretBounds));
    });
    document()->setBaseUrl(QUrl::fromLocalFile(dataDirectory() + "/"));
    document()->setDocumentMargin(0);
    bindDocumentSignals();
    connect(&imageFiles, &ImageFiles::reloaded, this, &WritingPage::reloadImage);
  }
  void syncTextWidth() { reflowLayout(); }
  QRect textColumn() const {
    // Side margins live in document coordinates, including left overflow.
    const int side = surface.windowed() ? desiredSideMargin(viewport()->width()) : qMax(0, currentSide);
    const auto bounds = viewport()->rect();
    return bounds.adjusted(side, 0, -side, 0).translated(surface.canvasInset() - surface.offset().x(), 0);
  }
  QPoint contentOrigin() const {
    return {qBound(0, textColumn().left(), qMax(0, viewport()->width() - 1)), 0};
  }
  void alignToViewportTop(const QTextCursor &cursor, qreal y, int track = -1) {
    auto *bar = verticalScrollBar();
    if (surface.windowed()) {
      if (((track < 0 || track == bar->value()) && surface.lineTop(cursor) == y) ||
          (track < 0 && surface.alreadyPlaced(cursor, y)))
        return;
      QScopedValueRollback<bool> moving(changingWindow, true);
      if (track >= 0 ? surface.pin(cursor.position(), y, track)
                     : surface.scrollLineTo(cursor.position(), y)) {
        viewport()->update();
        return;
      }
      recoverWindow();
      return;
    }
    // A restored anchor can be outside the rows wrapped for the viewport.
    document()->documentLayout()->blockBoundingRect(cursor.block());
    alignBodyBaselines(cursor.block());
    const auto top = surface.lineTop(cursor);
    if (!top) return;
    const int target = qRound(Rendering::anchored(bar->value(), *top, y));
    if (target > bar->maximum())
      surface.setTrackLimit(target);
    surface.scrollTo(target);
  }
  void alignToViewportCenter(const QTextCursor &cursor) {
    if (cursor.isNull())
      return;
    const QRect rect = cursorRect(cursor);
    const int y = qMax(0, (viewport()->height() - rect.height()) / 2);
    alignToViewportTop(cursor, y);
    auto *bar = horizontalScrollBar();
    if (bar->maximum() > bar->minimum()) {
      const int x = cursorRect(cursor).center().x();
      surface.scrollAcross(bar->value() + x - viewport()->width() / 2);
    }
  }
  void updateChineseIndents(Rendering::BlockRange rows = {}) {
    auto *doc = document();
    if (!doc)
      return;
    QList<QPair<int, QTextBlockFormat>> changes;
    for (auto b = doc->findBlockByNumber(rows.first);
         b.isValid() && (!rows.end || b.blockNumber() < rows.end); b = b.next()) {
      auto f = b.blockFormat();
      if (!f.intProperty(BlockMeta::ChineseIndent))
        continue;
      const qreal want = Formatting::chineseIndentWidth(this, b);
      if (f.textIndent() != want) {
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
    reflowLayout();
  }
  void setFitLargeImages(bool on) {
    preferences().setValue("fitLargeImages", on);
    reflowLayout();
  }
  QFont codeNumberFont() const {
    auto font = codeFont();
    const auto base = surface.windowed() ? windowFont : document()->defaultFont();
    font.setPointSizeF(qMax(6.0, base.pointSizeF() * 0.85));
    return font;
  }
  // Resolve the author's dimensions (or the image resource) at this zoom.
  // A previous viewport fit must never become the next measurement's input.
  QTextCharFormat fittedImage(const QTextCharFormat &cf, double factor, qreal available = 0) const {
    auto img = cf.toImageFormat();
    double wantedW = img.doubleProperty(ImageMeta::WantedWidth);
    double wantedH = img.doubleProperty(ImageMeta::WantedHeight);
    const bool hasWanted = wantedW > 0 && wantedH > 0;
    if (!hasWanted) {
      wantedW = ZoomMeta::baseImageWidth(cf);
      wantedH = ZoomMeta::baseImageHeight(cf);
    }
    if (wantedW <= 0 || wantedH <= 0) {
      const auto extent = DocumentImages::size(document(), img, {wantedW, wantedH});
      wantedW = extent.width();
      wantedH = extent.height();
    }
    if (wantedW <= 0 || wantedH <= 0)
      return cf;
    const double displayW = wantedW * factor;
    const bool shrink = available > 0 && displayW > available;
    const double targetW = shrink ? available : displayW;
    const double targetH = shrink ? qMax(1., available * wantedH / wantedW) : wantedH * factor;
    if (shrink == hasWanted && qAbs(img.width() - targetW) <= 0.01 &&
        qAbs(img.height() - targetH) <= 0.01)
      return cf;
    ZoomMeta::setDisplayImageSize(img, targetW, targetH, factor);
    if (shrink) {
      img.setProperty(ImageMeta::WantedWidth, wantedW);
      img.setProperty(ImageMeta::WantedHeight, wantedH);
      img.setProperty(ZoomMeta::ImageWidth, wantedW);
      img.setProperty(ZoomMeta::ImageHeight, wantedH);
    } else {
      img.clearProperty(ImageMeta::WantedWidth);
      img.clearProperty(ImageMeta::WantedHeight);
    }
    return img;
  }
  void fitLargeImages(QTextDocument *projection = nullptr, Rendering::BlockRange range = {}) {
    if (fittingImages)
      return;
    auto *doc = projection ? projection : document();
    if (!doc || doc->textWidth() <= 1)
      return;
    const bool fit = preferences().value("fitLargeImages", true).toBool();
    // A leaf copied at the existing display scale does not need a font
    // rescale, so its temporary document may have no zoom property.
    const double factor = projection ? windowFactor : ZoomMeta::factor(doc);
    const int vpW = qMax(1, viewport()->width());
    const int side = desiredSideMargin(vpW);
    QList<Markdown::FormatChange> changes;
    for (auto b = doc->findBlockByNumber(range.first);
         b.isValid() && (!range.end || b.blockNumber()<range.end); b = b.next()) {
      const auto bf = b.blockFormat();
      const qreal baseL = LayoutMeta::baseLeft(bf);
      const qreal baseR = LayoutMeta::baseRight(bf);
      qreal available = qMax(40., vpW - 2.0 * side - baseL - baseR - qMax(0.0, bf.textIndent()));
      if (auto *table = QTextCursor(b).currentTable())
        available = Rendering::TableGeometry::cellWidth(table, b.position(), available);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto cf = frag.charFormat();
        if (!cf.isImageFormat())
          continue;
        // Formulas keep their requested (body-text) font size even when
        // wider than the page; they must not be scaled to fill the width.
        if (FormulaMeta::isFormula(cf))
          continue;
        const auto img = fittedImage(cf, factor, fit ? available : 0);
        if (img == cf)
          continue;
        changes.append({frag.position(), frag.position() + frag.length(), img});
      }
    }
    if (changes.isEmpty())
      return;
    fittingImages = true;
    Markdown::applyFormats(QTextCursor(doc), changes);
    fittingImages = false;
    if (!projection)
      viewport()->update();
  }
  void applyMonoMetrics(const QTextBlock &onlyBlock = QTextBlock(), QTextDocument *projection = nullptr,
                        const QVector<int> *importRows = nullptr, int firstRow = -1) {
    if (applyingMonoMetrics && !projection)
      return;
    auto *doc = projection ? projection : document();
    if (!doc)
      return;
    const double zoom = qMax(0.01, ZoomMeta::factor(doc));
    const bool zoomed = qAbs(zoom - 1.0) > 1e-6;
    bool offered = false;
    const QString codeFamily = codeFontFamily();
    const bool shading = preferences().value("codeShading", true).toBool();
    const double defaultBase = Prose::Style::defaultPoints(doc);
    auto baseFromFormat = [](const QTextCharFormat &f, double fallback) {
      return Prose::Style(f).points(fallback);
    };
    auto monoBaseFormat = [&](const QTextCharFormat &in,
                              double base) -> QTextCharFormat {
      QTextCharFormat out = in;
      out.clearProperty(MonoMeta::Cjk);
      out.clearProperty(MonoMeta::BasePointSize);
      out.clearProperty(QTextFormat::FontLetterSpacing);
      out.clearProperty(QTextFormat::FontLetterSpacingType);
      out.clearProperty(QTextFormat::FontStretch);
      out = Rendering::Render::codeFormat(out, codeFamily);
      // A fitted run may need a concrete display size even though the
      // original character carried no size. Keep this distinction on export.
      const bool inherited = in.boolProperty(FontMeta::AutoSize) ||
          (!in.hasProperty(QTextFormat::FontPointSize) && !in.hasProperty(QTextFormat::FontPixelSize) &&
           !in.hasProperty(ZoomMeta::PointSize) && !in.hasProperty(MonoMeta::BasePointSize));
      ZoomMeta::setDisplayPointSize(out, base * zoom, zoom, inherited);
      return out;
    };
    QList<Markdown::FormatChange> changes;
    QList<QPair<int, QTextCharFormat>> blockChanges;
    int index = 0;
    auto next = [&](const QTextBlock &previous) {
      if (onlyBlock.isValid()) return previous.isValid() ? QTextBlock() : onlyBlock;
      if (!importRows) return previous.isValid() ? previous.next() : doc->begin();
      if (index == importRows->size()) return QTextBlock();
      const int row = importRows->at(index++);
      return previous.isValid() && previous.blockNumber()+1 == row
          ? previous.next() : doc->findBlockByNumber(row);
    };
    for (auto b = next({}); b.isValid(); b = next(b)) {
      if (importRows && LayoutTrace::current) ++LayoutTrace::current->importMonoRows;
      const bool blockCode = Markdown::verbatim(b);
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
            QTextCursor start(b);
            start.setPosition(range.first + 1);
            if (start.charFormat().background().style() != Qt::NoBrush) continue;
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
          if (!cf.fontFixedPitch() || cf.isImageFormat() || FormulaMeta::isFormula(cf) ||
              cf.property(MonoMeta::Cjk).toBool() ||
              cf.hasProperty(MonoMeta::BasePointSize))
            continue;
          if (cf.fontPointSize() > 0.1) {
            blockBase = baseFromFormat(cf, styleBase);
            break;
          }
        }
      }
      if (blockCode || bcf.hasProperty(MonoMeta::Cjk) || bcf.hasProperty(MonoMeta::BasePointSize)) {
        const auto nf = blockCode && !bcf.hasProperty(MonoMeta::BasePointSize) &&
                        !bcf.hasProperty(MonoMeta::Cjk) && bcf.fontFixedPitch()
            ? Rendering::Render::codeFormat(bcf, codeFamily) : monoBaseFormat(bcf, blockBase);
        if (nf != bcf)
          blockChanges.append({b.position(), nf});
      }
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        auto cf = frag.charFormat();
        if (Prose::Style::face(cf, blockCode) != TypographyKernel::Face::Code)
          continue;
        const bool restoreGrid = blockCode && !cf.fontFixedPitch();
        const double base = blockCode ? blockBase :
            baseFromFormat(cf, cf.boolProperty(FontMeta::AutoSize) ? styleBase : blockBase);
        if (restoreGrid) {
          cf = monoBaseFormat(bcf, blockBase);
          if (frag.charFormat().hasProperty(QTextFormat::ForegroundBrush))
            cf.setForeground(frag.charFormat().foreground());
        } else {
          cf = Rendering::Render::codeFormat(cf, codeFamily);
        }
        const QString text = frag.text();
        const bool hadMeta =
            cf.hasProperty(MonoMeta::Cjk) ||
            cf.hasProperty(MonoMeta::BasePointSize);
        // Measure and paint code with the same hinting. Rich text does not
        // carry Qt's hinting property and would otherwise inherit the body's
        // fractional advances while the CJK grid uses the fixed font's metrics.
        const bool syncHinting = !cf.hasProperty(QTextFormat::FontHintingPreference) &&
                                 doc->defaultFont().hintingPreference() != QFont::PreferDefaultHinting;
        const bool resolved = !syncHinting && cf == frag.charFormat();
        if (TypographyKernel::reuseAscii(resolved, hadMeta, MonoMetrics::styled(cf),
                                          MonoMetrics::plainAscii(text)))
          continue;
        const auto runList = MonoMetrics::runs(text);
        const double display = base * zoom;
        const MonoMetrics::Metrics metrics =
            MonoMetrics::get(MonoMeta::family(cf, codeFamily), display);
        if (projection && !offered && firstRow >= 0 && metrics.valid && isVisible() && bodyPoints) {
          offered = true;
          if (!monoWarmup) monoWarmup = std::make_unique<MonoMetrics::Warmup>();
          const int row = firstRow + b.blockNumber();
          const QPointer<QTextDocument> owner = document();
          monoWarmup->offer(metrics, base / bodyPoints(), [this, owner, row, revision = owner->revision()] {
            return owner && isVisible() && document() == owner && owner->revision() == revision &&
                   surface.windowed() && surface.visibleBlocks().contains(row);
          });
        }
        for (const auto &run : runList) {
          QTextCharFormat nf = hadMeta ? monoBaseFormat(cf, base) : cf;
          if (syncHinting)
            nf.setFontHintingPreference(QFont::PreferDefaultHinting);
          if (MonoMetrics::fitCells(nf, metrics, run, text)) {
            if (!hadMeta && !cf.hasProperty(QTextFormat::FontPointSize) &&
                !cf.hasProperty(QTextFormat::FontPixelSize) && !cf.hasProperty(ZoomMeta::PointSize))
              nf.setProperty(FontMeta::AutoSize, true);
            nf.setFontFixedPitch(true);
            if (!run.ascii && run.cells==2)
              nf.setProperty(MonoMeta::Cjk, true);
            nf.setProperty(MonoMeta::BasePointSize, base);
            if (zoomed)
              nf.setProperty(ZoomMeta::PointSize, base);
            else
              nf.clearProperty(ZoomMeta::PointSize);
          }
          if (nf != frag.charFormat()) {
            const int from=frag.position()+run.start;
            if (!changes.isEmpty() && changes.last().to==from && changes.last().format==nf)
              changes.last().to+=run.length;
            else
              changes.append({from,from+run.length,nf});
          }
        }
      }
    }
    if (changes.isEmpty() && blockChanges.isEmpty())
      return;
    if (projection) {
      Markdown::applyFormats(QTextCursor(doc), changes, blockChanges);
      return;
    }
    applyingMonoMetrics = true;
    QScopedValueRollback<bool> layout(history.automatic, true);
    Markdown::applyFormats(QTextCursor(doc), changes, blockChanges);
    applyingMonoMetrics = false;
  }

  auto deferReflow() { return QScopedValueRollback<bool>(reflowing, true); }
  void finishDeferredLayout() {
    auto *doc = document();
    if (doc->isLayoutEnabled())
      return;
    doc->setLayoutEnabled(true);
    // Qt lays out long documents in chunks. A subsequent format change can
    // leave the unprocessed tail with zero lines, even after scrolling to it.
    doc->documentLayout()->documentSize();
  }
  // The same row bounds drive block inversion, damage and panel placement.
  // A selection can give the native caret zero width but not zero height.
  QRect bodyRowRect(const QTextCursor &c, QRect rect) const {
    const int step = surface.rowStep(c.block());
    if (step > 0) {
      const auto line = surface.lineBox(c);
      if (line.number >= 0) {
        const auto rows = surface.readingRows(c.block());
        const auto row = rows.value(line.number, {line.number * step, step});
        rect.moveTop(qRound(surface.blockOrigin(c.block()).y() + row.top));
        rect.setHeight(row.height);
      }
    }
    return rect;
  }
  QRect blockCaretRect() const {
    return bodyRowRect(textCursor(), cursorRect());
  }
  // A soft-wrapped line boundary has two visual caret positions. When the
  // cursor arrived from the previous line (clicking right margin, moving
  // right), show it after the previous line's last glyph; typing still
  // inserts at the logical boundary and wraps to the next line when full.
  QRect wrapEndCaretRect(const QTextCursor &cursor) const {
    return surface.wrapEndCaretRect(cursor,cursorWidth());
  }
  QRect activeWrapCaretRect(const QTextCursor &cursor) const {
    if (upstreamCursorPosition < 0 || cursor.position() != upstreamCursorPosition ||
        cursor.hasSelection() || cursorWidth() != 1 || !hasFocus())
      return {};
    if (!cursor.block().layout() || !cursor.block().layout()->preeditAreaText().isEmpty())
      return {};
    return wrapEndCaretRect(cursor);
  }
  QRect cursorRect(const QTextCursor &cursor) const override {
    const QRect wrapped = activeWrapCaretRect(cursor);
    return wrapped.isEmpty() ? surface.caret(cursor) : wrapped;
  }
  QRect cursorRect() const override {
    const QRect wrapped = activeWrapCaretRect(textCursor());
    return wrapped.isEmpty() ? surface.caret(textCursor()) : wrapped;
  }
  void setUpstreamCursor(int position) {
    if (upstreamCursorPosition == position)
      return;
    if (upstreamCursorPosition >= 0 && document()) {
      QTextCursor old(document());
      old.setPosition(qBound(0, upstreamCursorPosition, document()->characterCount() - 1));
      const QRect rect = wrapEndCaretRect(old);
      if (!rect.isEmpty())
        viewport()->update(rect.adjusted(-2, -2, 2, 2));
    }
    upstreamCursorPosition = position;
    if (position >= 0 && document()) {
      QTextCursor current(document());
      current.setPosition(qBound(0, position, document()->characterCount() - 1));
      const QRect rect = wrapEndCaretRect(current);
      if (!rect.isEmpty())
        viewport()->update(rect.adjusted(-2, -2, 2, 2));
    }
  }
  // Justification changes glyph positions across the entire visual line.
  // Qt's native caret/selection damage only covers its own rounded advances.
  QRect justifiedRow(const QTextCursor &cursor) const {
    if (!cursor.blockFormat().alignment().testFlag(Qt::AlignJustify))
      return {};
    auto rect = cursorRect(cursor);
    const auto b = cursor.block();
    const auto *lines = Rendering::ViewportLayout::visualLines(b);
    if (!lines || lines->lineCount() < 2 || surface.lineBox(cursor).number < 0)
      return {};
    const auto row = bodyRowRect(cursor, rect);
    rect.setTop(qMin(rect.top(), row.top()));
    rect.setBottom(qMax(rect.bottom(), row.bottom()));
    rect.setLeft(0);
    rect.setRight(viewport()->width() - 1);
    return rect.adjusted(0, -2, 0, 2).intersected(viewport()->rect());
  }
  QRegion selectionEdges() const {
    const auto c = textCursor();
    QRegion area;
    if (!c.hasSelection()) {
      area = justifiedRow(c);
      // The next logical selection may have no visible endpoints. Qt then
      // skips invalidating the old native thin caret, even at 100% DPI.
      if (surface.windowed() && surface.visibleBlocks().contains(c.blockNumber())) {
        const auto caret = surface.caret(c);
        if (!caret.isEmpty()) area += caret.adjusted(-2, -2, 2, 2).intersected(viewport()->rect());
      }
      return area;
    }
    const auto selection = surface.selection();
    const auto span = selection.endpoints().ordered();
    if (surface.windowed()) {
      const auto rows = surface.visibleBlocks();
      // 矩形选区按单元格投影。首末格都可能只选中了一个逻辑端点，
      // 不能把它当成线性文字区间，也不能为擦除残影遍历整张表。
      const bool rectangle = selection.rectangular();
      const int first = rectangle ? rows.first : document()->findBlock(span.first).blockNumber();
      // 下一选区可能完全离屏。即使上一次两个端点均可见，Qt 也未必
      // 还会通知旧选区中间的行。只记录当前窗口内真正涂过的部分。
      for (auto b = document()->findBlockByNumber(qMax(first, rows.first));
           b.isValid() && b.blockNumber() < rows.end && (rectangle || b.position() < span.end); b = b.next())
        MonoMetrics::addSelection(area, b, surface.blockOrigin(b), selection);
      if (rectangle) return area.intersected(viewport()->rect());
      // Justified glyphs can extend fractionally outside the highlight.
      // Include both full edge lines when resident, never query a remote row.
      for (int at : {span.first, span.end-1}) {
        const auto block = document()->findBlock(at);
        if (!rows.contains(block.blockNumber())) continue;
        QTextCursor cursor(block);
        cursor.setPosition(at);
        area += justifiedRow(cursor);
      }
      return area.intersected(viewport()->rect());
    }
    if (selection.rectangular()) return area;
    // Qt repaints the intervening rows, but the two ends only extend to
    // the glyphs' natural line boxes. Both the tint and the inverted
    // selection cover the full row, including any extra line spacing.
    auto add = [&](int pos) {
      QTextCursor edge(document());
      edge.setPosition(pos);
      const auto row = justifiedRow(edge);
      if (!row.isEmpty()) {
        area += row;
        return;
      }
      const auto b = edge.block();
      const auto start = surface.blockOrigin(b);
      const auto line = surface.lineBox(edge);
      if (line.number >= 0)
        MonoMetrics::addSelection(area, b, start, selection, line.number);
    };
    add(span.first);
    add(span.end - 1);
    return area.intersected(viewport()->rect());
  }
  bool centerImage(const QTextBlock &b) const {
    if (!mayHaveObjects || b.length() < 2 || Markdown::verbatim(b) ||
        !b.text().contains(QChar::ObjectReplacementCharacter) || QTextCursor(b).currentTable() ||
        !Markdown::autoCenter(centerObjects, pureMarkdown,
                              LayoutMeta::logicalAlignment(b.blockFormat()).hasProperty(QTextFormat::BlockAlignment)))
      return false;
    bool image = false;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto f = frag.charFormat();
      if (f.isImageFormat()) {
        if (image || frag.length() != 1 || FormulaMeta::isFormula(f))
          return false;
        image = true;
      } else if (!frag.text().trimmed().isEmpty()) {
        return false;
      }
    }
    return image;
  }
  // Qt attaches the previous paragraph to the opening frame marker
  // when importing a Markdown table. A new inline insertion, in contrast,
  // can share its logical line with content on either side.
  bool centerTable(QTextTable *table) const {
    const auto f=table->format();
    return RenderPolicy::tableCenter(f.position()==QTextFrameFormat::InFlow,
        Markdown::autoCenter(centerObjects,pureMarkdown,f.hasProperty(QTextFormat::BlockAlignment)),
        Rendering::TablePlacement::resolve(table));
  }
  void alignBodyBaselines(const QTextBlock &block) const {
    if (centerImage(block)) {
      // Like justification, this affects only glyph positions and hit tests.
      // Never put a display alignment on the block or the following paragraph.
      auto *layout = block.layout();
      auto option = layout->textOption();
      option.setAlignment(Qt::AlignHCenter);
      layout->setTextOption(option);
    }
    Rendering::alignGrid(block);
  }
  void alignEditedLines(int start, int end) {
    if (surface.windowed())
      return;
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
    for (auto b = first; b.isValid() && b != stop; b = b.next()) {
      // Qt restores native justification when it reshapes a paragraph.
      // Finish the same display layout used by reflow before the first paint,
      // including cursor hit testing in earlier rows of the edited block.
      auto *layout = b.layout();
      if (TextDecoration::prepare(b)) {
        doc->markContentsDirty(b.position(), b.length());
        doc->documentLayout()->blockBoundingRect(b);
        // setFormats also invalidates the separator. The successor may be
        // outside the edit even though Qt reset its baseline.
        if (b == last && stop.isValid()) {
          doc->documentLayout()->blockBoundingRect(stop);
          alignBodyBaselines(stop);
        }
      }
      if (layout->lineCount() > 1 && layout->textOption().alignment().testFlag(Qt::AlignJustify)) {
        spaceBodyLines(b, b.next());
        doc->documentLayout()->blockBoundingRect(b);
        Justify::finish(b);
      }
      alignBodyBaselines(b);
    }
    alignTabGroups(first, stop);
  }
  struct TabPitch { qreal advance; bool fixed; };
  TabPitch tabGrid(const QTextCharFormat &format, bool code, const QTextDocument *doc) const {
    auto font = format.font().resolve(doc->defaultFont());
    if (code || format.fontFixedPitch()) {
      const auto family = MonoMeta::family(format, codeFontFamily());
      const auto base = format.doubleProperty(MonoMeta::BasePointSize);
      if (base > 0)
        font.setPointSizeF(base * ZoomMeta::factor(doc));
      font.setFamilies({family});
      font.setLetterSpacing(QFont::AbsoluteSpacing, 0);
      return {MonoMetrics::tabWidth(font,viewport()),true};
    }
    // Automatic Latin/CJK runs share a grid, even when the preceding
    // character switches script. A Song full-width glyph occupies one em.
    if (format.hasProperty(FontMeta::Queue))
      font.setFamilies(format.property(FontMeta::Queue).toStringList());
    else if (format.boolProperty(FontMeta::AutoFamily))
      font.setFamilies(doc->defaultFont().families());
    if (isMonospaceFamily(font.family()))
      return {MonoMetrics::tabWidth(font,viewport()),true};
    const int em = font.pixelSize() > 0 ? font.pixelSize()
                                        : qRound(font.pointSizeF() * viewport()->logicalDpiY() / 72.0);
    return {2.0*qMax(1,em),false};
  }
  void setTabGrid(const QTextBlock &b, QTextBlockFormat &f, int side = -1, bool metadataOnly = false) const {
    const auto text = b.text();
    const int tab = text.indexOf('\t');
    if (tab < 0)
      return;
    const auto *doc = b.document();
    auto *table = QTextCursor(b).currentTable();
    const bool code = Markdown::verbatim(b);
    // Coalesce adjacent tabs using the same grid, even across script runs.
    struct TabRun { int first; qreal step; int origin; };
    QList<TabRun> grids;
    int monoStart=-1;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      const int start = fragment.position() - b.position();
      const auto face=fragment.charFormat();
      if (code) monoStart=0;
      else if (!face.fontFixedPitch() || face.isImageFormat()) monoStart=-1;
      else if (monoStart<0) monoStart=start;
      const int at = QStringView(text).mid(start, fragment.length()).indexOf(u'\t');
      if (at < 0)
        continue;
      const auto pitch=tabGrid(face,code,doc);
      // A fixed-pitch body family also uses the column origin, even
      // when there is no explicit inline-code span.
      const int anchor=pitch.fixed ? qMax(0,monoStart) : -1;
      if (grids.isEmpty() || grids.last().step!=pitch.advance || grids.last().origin!=anchor)
        grids.append({start+at,pitch.advance,anchor});
      if (metadataOnly || code || text.indexOf('\t', start + fragment.length()) < 0)
        break;
    }
    if (grids.isEmpty()) return;
    const auto grid=grids.first().step;
    if (code && qFuzzyCompare(grid,doc->defaultTextOption().tabStopDistance())) {
      f.clearProperty(LayoutMeta::TabGrid);
      if (!f.boolProperty(LayoutMeta::ScrollTabs)) f.clearProperty(QTextFormat::TabPositions);
      return;
    }
    f.setProperty(LayoutMeta::TabGrid, grid);
    if (metadataOnly || f.boolProperty(LayoutMeta::ScrollTabs))
      return; // CodeScroll owns the translated stops while clipped.
    const int depth = f.indent() + (b.textList() ? b.textList()->format().indent() : 0);
    const qreal indent = depth * doc->indentWidth() + f.textIndent();
    const qreal available = table ? Rendering::TableGeometry::cellWidth(table, b.position(), doc->textWidth()) : doc->textWidth();
    const qreal width = qMax(1.0, available - f.leftMargin() - f.rightMargin() - indent - 1);
    const qreal margin=code || table ? 0 : f.leftMargin()+indent-surface.canvasInset()-(side<0 ? currentSide : side);
    qreal offset=grids.first().origin<0 ? margin : 0;
    QList<QTextOption::Tab> stops;
    auto next = [&offset](qreal x, qreal step) {
      return (qFloor((x + offset) / step) + 1) * step - offset;
    };
    qreal x = 0;
    if (grids.size()>1 || grids.first().origin>0) {
      // Qt accepts one stop list per paragraph. Shape the fields once to
      // find the next multiple of each tab's own grid, excluding earlier tabs.
      QTextLayout measure(b);
      auto option = doc->defaultTextOption();
      option.setWrapMode(QTextOption::NoWrap);
      option.setAlignment(Qt::AlignLeft);
      measure.setTextOption(option);
      measure.beginLayout();
      auto line = measure.createLine();
      if (line.isValid()) line.setNumColumns(b.length());
      measure.endLayout();
      if (!line.isValid()) return;
      int field = 0, run = 0;
      for (int i = tab; i >= 0; i = text.indexOf('\t', i + 1)) {
        if (run + 1 < grids.size() && i >= grids[run + 1].first)
          ++run;
        const auto &lane=grids.at(run);
        if (lane.origin<0) offset=margin;
        else if (lane.origin>=field)
          offset=-(x+qMax(0.,line.cursorToX(lane.origin)-line.cursorToX(field)));
        x=next(x+qMax(0.,line.cursorToX(i)-line.cursorToX(field)),lane.step);
        if (x >= width)
          break;
        stops.append(QTextOption::Tab(x, QTextOption::LeftTab));
        field = i + 1;
      }
    }
    const auto step=grids.last().origin>=0 ? grids.last().step : grid;
    if (x<width) x=next(x,step);
    for (;x<width;x+=step)
      stops.append(QTextOption::Tab(x,QTextOption::LeftTab));
    // Keep the last code stop on its grid. Inventing a margin stop
    // makes the final tab narrower than the other columns.
    stops.append(QTextOption::Tab(grids.last().origin>=0 ? x : width,QTextOption::LeftTab));
    f.setTabPositions(stops);
  }
  void alignTabGroups(QTextBlock first, QTextBlock stop) const {
    if (!first.isValid()) return;
    const auto *doc = first.document();
    auto gridOf = [](const QTextBlock &b) {
      if (!b.isValid())
        return 0.0;
      const auto f = b.blockFormat();
      return (f.alignment() & (Qt::AlignHCenter | Qt::AlignRight)) &&
                     !Markdown::verbatim(b) && !QTextCursor(b).currentTable()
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
      qreal room = doc->textWidth();
      do {
        doc->documentLayout()->blockBoundingRect(b);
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
        const auto left = doc->textWidth() - format.rightMargin() - line.width();
        const auto offset = line.cursorToX(line.textStart()) - line.x();
        line.setPosition({left + shift - offset, line.y()});
      }
    }
  }
  void spaceBodyLines(QTextBlock first, QTextBlock stop, bool reset = true) {
    auto *doc = document();
    // Invalidate a single span, not the whole tail once per paragraph.
    for (auto adjust : {Justify::clear, Justify::distribute}) {
      if (!reset && adjust == Justify::clear)
        continue;
      int start = -1, end = 0;
      for (auto b = first; b.isValid() && b != stop; b = b.next()) {
        if (LayoutTrace::current && adjust == Justify::distribute)
          ++LayoutTrace::current->fine;
        if (adjust == Justify::distribute && !Markdown::verbatim(b)) {
          doc->documentLayout()->blockBoundingRect(b);
          surface.trackSpacing(b.blockNumber());
          Justify::keepPunctuation(doc, b);
        }
        const bool changed = adjust(b);
        if ((adjust == Justify::distribute && TextDecoration::prepare(b)) || changed) {
          if (start < 0)
            start = b.position();
          end = b.position() + b.length();
        }
      }
      if (start >= 0) {
        // Qt wraps long documents in chunks. Invalidating just the visible
        // rows during a width change can leave the remaining blocks with
        // zero lines. Keep the tail pending for incremental layout.
        if (!reset && (resizing || !doc->lastBlock().layout()->lineCount()))
          end = doc->characterCount();
        doc->markContentsDirty(start, end - start);
      }
    }
  }
  void layoutVisibleLines() {
    // Leave the offscreen tail to QTextDocument's incremental layout.
    const auto visible = surface.visibleBlocks();
    const auto first = document()->findBlockByNumber(visible.first);
    const auto last = document()->findBlockByNumber(visible.end-1);
    if (!first.isValid() || !last.isValid())
      return;
    spacedAt = verticalScrollBar()->value();
    const auto stop = last.next();
    spaceBodyLines(first, stop, false);
    for (auto b = first; b.isValid() && b != stop; b = b.next()) {
      document()->documentLayout()->blockBoundingRect(b);
      Justify::finish(b);
      alignBodyBaselines(b);
    }
  }
  // Every visual line of a verbatim block belongs to its marker's mono
  // grid. A fitted fallback run can occupy less ink but cannot shrink the
  // next baseline. Use the same cached measurements on projected leaves.
  static void codeGrid(QTextBlockFormat &format, const QTextBlock &block, FontGrid &metrics,
                       double percent) {
    const auto marker = block.charFormat();
    const auto font = marker.font().resolve(block.document()->defaultFont());
    const auto box = metrics.measure(font, font.families().mid(0,1));
    format = Rendering::Render::lineGrid(format, box.height, percent);
    format.setProperty(LayoutMeta::CodeAscent, box.ascent);
  }
  // Native rows and projected leaves must use the same queue and the same
  // intrinsic-object exclusion. Format indices belong to one document only.
  static int textHeight(const QTextBlock &b, const QFont &base, const ScriptFonts &fonts,
                        FontGrid &metrics, QHash<int,int> &heights) {
    auto measure = [&](const QTextCharFormat &cf) {
      return metrics.measure(cf.font().resolve(base), fonts.measurement(cf)).height;
    };
    if (b.begin().atEnd()) return measure(b.charFormat());
    int height = 0;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const int index = frag.charFormatIndex();
      auto found = heights.constFind(index);
      if (found == heights.cend()) {
        const auto cf = frag.charFormat();
        const bool text = Markdown::textFormat(cf).objectType() == QTextFormat::NoObject;
        found = heights.insert(index, text ? measure(cf) : -1);
      }
      if (found.value() < 0) return 0;
      height = qMax(height, found.value());
    }
    return height;
  }
  void stabilizeBodyLines(QTextBlock first = {}, QTextBlock stop = {},
                          const std::function<void()> &afterWrap = {}, QTextDocument *projection = nullptr,
                          bool importing = false, const std::function<void(int)> &advance = {},
                          int sourceFirst = 0) {
    auto *doc = projection ? projection : document();
    const bool justify = preferences().value("paragraph/justify", true).toBool();
    const bool local = first.isValid();
    if (!local) {
      first = doc->begin();
      widthDependentBlocks = false;
      hasRuby = false;
    }
    const auto base = doc->defaultFont();
    const auto defaults = ScriptFonts::defaults(base);
    FontGrid metrics{viewport()};
    QHash<int, int> formatHeights;
    QList<QPair<int, QTextBlockFormat>> changes;
    const int gap = Markdown::paragraphGap(doc);
    const QTextBlockFormat standard;
    const Rendering::PageColumn column{qMax(0, currentSide),
        surface.windowed() ? importedCanvasLeft : surface.canvasInset()};
    const qreal defaultHeight = Markdown::lineHeightOrDefault(paragraphDefault.lineHeight());
    for (auto b = first; b.isValid() && b != stop; b = b.next()) {
      if (advance && !(b.blockNumber() % 4096))
        advance(int(75LL*b.blockNumber()/doc->blockCount()));
      const auto stored = b.blockFormat();
      auto f = stored;
      if (LayoutTrace::current)
        ++LayoutTrace::current->grids;
      const bool inTable = QTextCursor(b).currentTable() != nullptr;
      if (importing && Markdown::verbatim(b) && !inTable) {
        const auto outer = guidanceBlockSpacingGap(doc);
        f.setTopMargin(Markdown::sameVerbatim(b, b.previous()) ? 0 : outer);
        f.setBottomMargin(Markdown::sameVerbatim(b, b.next()) ? 0 : outer);
      }
      auto logical = LayoutMeta::storedSpacing(f);
      // Qt collapses an empty paragraph onto the following table and
      // excludes it from hit testing unless it has a block background.
      // An explicit NoBrush keeps the editable line without painting it
      // or inserting a character. Two tables share a frame separator;
      // Qt would hide it at the right edge of the first table instead.
      // At document start this block is only Qt's opening frame boundary.
      // The first block in a viewport projection may be a real blank paragraph.
      const bool beforeTable = (sourceFirst || b != doc->begin()) && b.length() == 1 && b.next().isValid() &&
          !inTable && QTextCursor(b.next()).currentTable() &&
          !(b.previous().isValid() && QTextCursor(b.previous()).currentTable());
      if (beforeTable && !f.hasProperty(QTextFormat::BackgroundBrush))
        logical.setProperty(QTextFormat::BackgroundBrush, QBrush(Qt::NoBrush));
      else if (!beforeTable && f.hasProperty(QTextFormat::BackgroundBrush) &&
               f.background().style() == Qt::NoBrush)
        logical.clearBackground();
      const bool prose = !Markdown::verbatim(b) && Markdown::proseBlock(b);
      const bool objectOnly = b.length() == 2 && b.begin().fragment().charFormat().isImageFormat();
      const bool body = !Markdown::verbatim(b) && Markdown::bodyLine(b);
      if (body) {
        // Screen padding is computed separately, including overflow for wide objects.
        // Only authored fields survive a change of the paragraph preset or zoom.
        // In windowed mode the temporary overflow inset belongs to the
        // projected copy, never to a paragraph that can outlive that copy.
        const bool preset = !objectOnly && !paragraphDefault.isEmpty();
        if (!LayoutMeta::paragraphFields(logical)) {
          if (preset)
            logical.setProperty(LayoutMeta::ParagraphDefault, true);
          else
            logical.clearProperty(LayoutMeta::ParagraphDefault);
        }
        Markdown::inheritMargins(logical, preset ? paragraphDefault : standard, gap);
      } else if (projection && b.textList() && prose) {
        // A run can continue outside this fragment. Its outer margins
        // depend on the logical neighbours, not the fragment boundary.
        logical.setTopMargin(f.topMargin());
        logical.setBottomMargin(f.bottomMargin());
        logical.setProperty(LayoutMeta::ListMargins, f.property(LayoutMeta::ListMargins));
      } else if (b.textList() && prose) {
        const auto previous = b.previous(), next = b.next();
        const int outer = guidanceBlockSpacingGap(doc);
        logical.setProperty(LayoutMeta::ListMargins, QVariantList{
            logical.property(QTextFormat::BlockTopMargin), logical.property(QTextFormat::BlockBottomMargin)});
        logical.setTopMargin(previous.isValid() && !previous.textList() ? outer : 0);
        logical.setBottomMargin(next.isValid() && !next.textList() ? outer : 2);
      }
      // The full native pass already positioned oversized objects on its
      // overflow canvas. Local edits and cold imports start from base values.
      if (local || importing || (body && (!mayHaveObjects || !b.text().contains(QChar::ObjectReplacementCharacter)))) {
        column.apply(logical, inTable, Markdown::verbatim(b) ? codeGutter : 0);
      } else if (body) {
        logical.setLeftMargin(f.leftMargin());
        logical.setRightMargin(f.rightMargin());
      }
      // The layout's proportional or fixed height is an output. Only the
      // authored line-spacing property can override the current default.
      const double spacing = LayoutMeta::localLineSpacing(logical);
      if (objectOnly && Markdown::standaloneFormula(b)) {
        if (!inTable)
          logical.setAlignment(Markdown::displayAlignment(logical));
        // The equation supplies the complete natural line box. Never
        // retain the empty paragraph's previous text leading on insertion.
        if (!spacing)
          logical.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
      }
      if (spacing || (!objectOnly && !Markdown::horizontalRule(b) && !Markdown::standaloneFormula(b))) {
        if (!spacing && !body && logical.lineHeightType() == QTextBlockFormat::ProportionalHeight)
          logical.setProperty(LayoutMeta::BaseLineHeight, logical.lineHeight());
        logical.setLineHeight(Prose::Style::spacing(spacing, defaultHeight), QTextBlockFormat::ProportionalHeight);
      }
      // A line consisting entirely of inline code has the same fixed
      // columns as a fenced block. Mixed prose still follows the body setting.
      bool monoLine = false, hasProse = false;
      bool reading = false;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto fragment = it.fragment();
        const auto cf = fragment.charFormat();
        reading |= cf.hasProperty(Ruby::Reading) && !Markdown::verbatim(b);
        if (cf.fontFixedPitch())
          monoLine = true;
        else if (!hasProse && !fragment.text().trimmed().isEmpty())
          hasProse = true;
      }
      monoLine &= !hasProse;
      // Undo restores the document format, but Qt keeps display ranges on
      // the layout. Clear obsolete tracking even after the last ruby is gone.
      if (!importing && (reading || !b.layout()->formats().isEmpty()) && surface.spaceReadings(b))
        doc->markContentsDirty(b.position(), b.length());
      if (reading) {
        hasRuby = true;
        widthDependentBlocks = true;
        logical.setProperty(Ruby::Rows, QVariant::fromValue(QList<Ruby::Row>()));
      }
      logical = Rendering::Render::aligned(logical, Prose::Style::alignment(
          Markdown::verbatim(b) || monoLine, prose, objectOnly,
          logical.hasProperty(QTextFormat::BlockAlignment), justify));
      setTabGrid(b, logical, -1, importing);
      widthDependentBlocks |= Markdown::verbatim(b) || logical.hasProperty(LayoutMeta::TabGrid);
      // Scale every dialog percentage from the same font queue height.
      // Qt's proportional height alone measures only glyphs on each line.
      const auto percent = logical.lineHeight();
      if (Markdown::verbatim(b)) {
        codeGrid(logical, b, metrics, percent);
      } else if (TypographyKernel::textGrid(false, Markdown::horizontalRule(b),
                   logical.lineHeightType() == QTextBlockFormat::ProportionalHeight,
                   Markdown::validLineHeight(percent))) {
        const int height = textHeight(b, base, defaults, metrics, formatHeights);
        logical = Rendering::Render::lineGrid(logical, height, percent);
      }
      if (logical != stored)
        changes.append({b.position(), logical});
    }
    if (!changes.isEmpty()) {
      QTextCursor cursor(doc);
      cursor.beginEditBlock();
      qsizetype done = 0;
      for (const auto &change : changes) {
        if (advance && !(++done % 4096)) advance(75 + int(20LL*done/changes.size()));
        cursor.setPosition(change.first);
        cursor.setBlockFormat(change.second);
      }
      cursor.endEditBlock();
    }
    if (projection || importing) return;
    // A width change invalidates old line-local spacing. Drop it before
    // shaping at the new font size to avoid wrapping the whole document twice.
    // The window layout publishes the affected band with the new lines.
    // A second unconditional update would repaint all the other paragraphs.
    if (local && surface.windowed())
      return;
    const bool visibleOnly = !local && (!mayHaveObjects || history.zooming()) && !widthDependentBlocks &&
        doc->rootFrame()->childFrames().isEmpty() &&
        qint64(doc->blockCount()) * QFontMetrics(base).height() > 2 * viewport()->height();
    // Drop old justification before enabling Qt layout. Font changes,
    // margins and the logical line grid now share a single wrapping pass.
    const bool deferred = !local && !doc->isLayoutEnabled();
    if (visibleOnly || deferred) {
      const bool cleared = surface.clearSpacing(Justify::clear);
      if (!doc->isLayoutEnabled()) {
        finishDeferredLayout();
      } else {
        if (cleared)
          doc->markContentsDirty(0, doc->characterCount());
        doc->documentLayout()->documentSize();
      }
    }
    if (afterWrap)
      afterWrap();
    if (visibleOnly) {
      // Keep the entire line grid ready for caret and navigation queries.
      // Scrolling already calls layoutVisibleLines before each new view.
      for (auto b = first; b.isValid(); b = b.next())
        alignBodyBaselines(b);
      layoutVisibleLines();
      return;
    }
    spaceBodyLines(first, stop, !deferred);
    if (hasRuby || mayHaveObjects)
      Ruby::arrange(doc, first, stop);
    for (auto b = first; b.isValid() && b != stop; b = b.next()) {
      const auto format = b.blockFormat();
      if (!format.hasProperty(LayoutMeta::BodyLeading) && !format.alignment().testFlag(Qt::AlignJustify) &&
          !centerImage(b))
        continue;
      doc->documentLayout()->blockBoundingRect(b);
      Justify::finish(b);
      alignBodyBaselines(b);
    }
    if (stop.isValid())
      alignBodyBaselines(stop);
    alignTabGroups(first, stop);
  }
  bool ordinaryRange(QTextBlock first, int end) const {
    for (auto b = first; b.isValid(); b = b.next()) {
      // In the viewport layout a text-only root heading is a self-contained
      // row too. Its saved level and spacing travel with the history fragment.
      const bool heading = surface.windowed() && b.blockFormat().headingLevel() &&
          !b.textList() && !Markdown::verbatim(b) && !Markdown::horizontalRule(b) &&
          QTextCursor(b).currentFrame() == b.document()->rootFrame();
      if ((!heading && !Markdown::bodyLine(b) && !(b.textList() && Markdown::proseBlock(b))) ||
          b.blockFormat().intProperty(BlockMeta::ChineseIndent))
        return false;
      for (auto it = b.begin(); !it.atEnd(); ++it)
        if (!Markdown::supportsScriptFont(it.fragment().charFormat()))
          return false;
      if (end < b.position() + b.length())
        return true;
    }
    return false;
  }
  bool finishLocalRestore() {
    const auto &ranges = history.restoredBlocks;
    // A divider replay leaves all text and paragraph formats intact.
    // Refit the projected table just as on release, without restyling
    // other frames and reporting their layout damage as a new edit.
    if (surface.windowed() && ranges.size() == 1 && ranges.first().geometry) {
      surface.reproject();
      viewport()->update();
      return true;
    }
    if (!surface.windowed() || ranges.isEmpty() || forceFullRelayout ||
        codeCheckTimer.isActive() || surface.visibleBlocks().end == 0)
      return false;
    for (const auto &range : ranges) {
      const auto first = document()->findBlockByNumber(range.first);
      const auto last = document()->findBlockByNumber(range.first+range.count-1);
      if (!first.isValid() || !last.isValid() || !ordinaryRange(first, last.position()+last.length()-1))
        return false;
    }
    for (const auto &range : ranges) {
      dirtyFirst = document()->findBlockByNumber(range.first);
      dirtyLast = document()->findBlockByNumber(range.first+range.count-1);
      if (afterInput) {
        const auto stop = dirtyLast.next();
        for (auto b = dirtyFirst; b.isValid() && b != stop; b = b.next())
          afterInput(b);
      }
      finishLayout();
    }
    viewport()->update();
    return true;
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
    // A formatting command can change the leading run without inserting a
    // character. Keep the marker in sync on the same range as the line grid.
    if (enforceListMarkerFonts && first.textList())
      for (auto b = first; b.isValid() && b != last.next(); b = b.next())
        enforceListMarkerFonts(b);
    stabilizeBodyLines(first, last.next());
  }
  struct GutterWidths {
    quint64 revision = 0;
    int number = 0;
    qreal dpi = 0, ratio = 0;
    bool errors = false;
    QHash<QFont, int> widths;
  };
  // Row layout, replay validation and painting request the same gutter.
  // Retain exact widths for a bounded set of fonts on this page only.
  mutable GutterWidths gutterWidths;
  int displayGutter() const {
    if (!longestFence) return 0;
    const int number = preferences().value("codeLineNumbers", false).toBool() ? longestFence : 0;
    const bool errors = codeScroll.fences.hasSourceLines();
    if (!number && !errors) return 0;
    const auto font = codeNumberFont();
    const QFontMetrics metrics(font);
    auto &cache = gutterWidths;
    const auto revision = MonoMetrics::fontRevision();
    const auto dpi = metrics.fontDpi();
    const auto ratio = viewport()->devicePixelRatioF();
    if (cache.revision != revision || cache.number != number || cache.errors != errors ||
        cache.dpi != dpi || cache.ratio != ratio)
      cache = {revision, number, dpi, ratio, errors, {}};
    const auto it = cache.widths.constFind(font);
    if (it != cache.widths.cend()) return *it;
    const int digits = number ? metrics.horizontalAdvance(QString::number(number)) : 0;
    const int width = errors ? qMax(digits, metrics.horizontalAdvance(u'E')) : digits;
    const int pixels = width ? width + 14 : 0;
    if (cache.widths.size() >= 32) cache.widths.clear();
    cache.widths.insert(font, pixels);
    return pixels;
  }
  void updateCodeGutter() {
    longestFence = codeScroll.fences.longest();
    codeGutter = displayGutter();
  }
  void updateCodeNumbers() {
    codeScroll.fences.reset(document());
    updateCodeGutter();
  }
  void arrangeTableMargins(QTextDocument *doc, const QList<QTextTable *> &tables,
                           const QHash<QTextTable *, int> &tableOrigins, int vpW, int side, int L,
                           int sourceFirst = 0) {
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
      const int top = !sourceFirst && before == doc->begin() && before.length() == 1 ? 0 :
                      shared ? qMax(gap, QFontMetrics(doc->defaultFont()).height() + 3) : gap;
      const bool sharedBelow = after.length() == 1 && after.next().isValid() &&
                               QTextCursor(after.next()).currentTable();
      // An empty frame separator has no Qt line below the table. Keep
      // the same gap as a populated paragraph and reserve its line box.
      const int bottom = sharedBelow ? 3 : gap +
          (after.length()==1 ? Rendering::TableGeometry::tailHeight(doc) : 0);
      // Qt stops aligning a frame wider than its parent. Position its grid
      // explicitly on the same overflow canvas used by images and code.
      // A local projection cannot scroll into negative document space.
      // Keep both ends accessible even when this grid first appears on a jump.
      const int left = qMax(0, L + tableOrigins.value(table, side));
      const int right = tableOrigins.contains(table)
          ? qMax(0, L + vpW - left - qRound(tf.width().rawValue()) - Rendering::TableGeometry::rim) : side;
      if (tf.leftMargin() != left || tf.rightMargin() != right ||
          tf.topMargin() != top || tf.bottomMargin() != bottom) {
        if (!tf.hasProperty(TableMeta::BaseMargins))
          tf.setProperty(TableMeta::BaseMargins, QVariant::fromValue(
              QMarginsF(tf.leftMargin(), tf.topMargin(), tf.rightMargin(), tf.bottomMargin())));
        tf.setLeftMargin(left);
        tf.setRightMargin(right);
        tf.setTopMargin(top);
        tf.setBottomMargin(bottom);
        auto geometry = history.expectGrid(table, -1);
        table->setFormat(tf);
      }
    }
  }
  // Only inspect the supplied grid (a bounded slice in the windowed view).
  // Measure natural lines with unfitted objects. Even when text may wrap,
  // an indivisible formula or an unscaled image must fit between cell edges.
  QSet<int> prepareTableObjects(QTextTable *table, bool natural, bool fitImages, QList<int> &minima) {
    auto *doc = table->document();
    const double zoom = doc == document() ? ZoomMeta::factor(doc) : windowFactor;
    const int padding = qCeil(2 * table->format().cellPadding()) + 3;
    QSet<int> pending;
    QList<Markdown::FormatChange> changes;
    const int end = table->lastPosition();
    for (auto b = table->firstCursorPosition().block(); b.isValid() && b.position() <= end; b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (!cf.isImageFormat()) continue;
        const bool formula = FormulaMeta::isFormula(cf);
        auto resolved = cf;
        if (formula) {
          if (Formula::pending(document(), FormulaMeta::typeset(cf), cf.boolProperty(FormulaMeta::Display))) {
            pending.insert(b.blockNumber());
            continue;
          }
          resolved = FormulaLayout::intrinsicFormat(doc, cf, zoom);
          FormulaMeta::applyGeometry(resolved, zoom);
          // Preserve vertical padding until the final line breaks are known.
          if (resolved.toImageFormat().width() == cf.toImageFormat().width())
            resolved = cf;
        } else if (natural || !fitImages) {
          resolved = fittedImage(cf, zoom);
        }
        if (resolved != cf)
          changes.append({frag.position(), frag.position() + frag.length(), resolved});
        if (!formula && fitImages) continue;
        const auto cell = table->cellAt(frag.position());
        const int span = cell.columnSpan();
        const int share = qCeil((resolved.toImageFormat().width() + padding) / span);
        for (int i = cell.column(); i < cell.column() + span; ++i)
          minima[i] = qMax(minima[i], share);
      }
    }
    Markdown::applyFormats(QTextCursor(doc), changes);
    return pending;
  }
  // Before the insertion transaction is published, the new frame
  // has no resident geometry. Resolve its auto tracks against the same
  // column as a later layout. Never turn these pixels into authored CSS.
  void placeNewTable(QTextTable *table) const {
    const int count=table->columns();
    const int width=viewport()->width();
    const int side=desiredSideMargin(width);
    const int available=Rendering::TableGeometry::trackBudget(width,side,count);
    QList<int> weights(count,1);
    Rendering::TableGeometry::distribute(weights,count,available,qMin(20,available/count));
    auto f=table->format();
    QStringList ratios{QStringLiteral("100")};
    for (const auto &track : f.columnWidthConstraints())
      ratios.append(QString::number(track.rawValue()));
    f.setProperty(TableMeta::PercentInfo,ratios);
    f.setProperty(TableMeta::BaseMargins,QVariant::fromValue(
        QMarginsF(f.leftMargin(),f.topMargin(),f.rightMargin(),f.bottomMargin())));
    f.setLeftMargin(side+surface.canvasInset());
    f.setRightMargin(side);
    Markdown::setColumnSizes(f,weights);
    table->setFormat(f);
  }
  void fitColumnWidths(QTextDocument *doc, const QList<QTextTable *> &tables, int vpW, int side,
                       QHash<QTextTable *, int> &tableOrigins, double &leftOverflow, int sourceFirst = -1) {
    // Derive display widths from the logical columns, never from a previous fit.
    const bool fitImages = preferences().value("fitLargeImages", true).toBool();
    const bool fitTables = preferences().value("fitLargeTables", true).toBool();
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
      const int available = Rendering::TableGeometry::trackBudget(vpW,side,cols);
      const int minimum = qMin(20, available / cols);
      const bool fitContent = old.boolProperty(TableMeta::ContentFit);
      const bool measure = fitContent || !fitTables;
      QList<int> minima(cols, 0);
      QSet<int> pending;
      if (mayHaveObjects && (doc != document() || !surface.windowed())) {
        pending = prepareTableObjects(table, measure, fitImages, minima);
        // QTextLayout rounds object advances to pixels. Preserve the
        // unrounded object's ceiling when its slice leaves the viewport.
        minima = surface.objectColumns(table, sourceFirst, std::move(minima));
      }
      QList<int> natural;
      if (measure) {
        if (doc == document()) finishDeferredLayout();
        natural = surface.naturalColumns(table, sourceFirst, pending);
        if (natural.size() != cols) continue;
        if (!fitTables)
          for (int i = 0; i < cols; ++i)
            minima[i] = qMax(minima[i], natural[i]);
      }
      QList<int> widths = fitContent ? natural : Markdown::baseWidths(table);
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
        const double target = fixed ? width.rawValue() : qMax(1.0, available * percent / 100);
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
        qint64 total = 0;
        for (int w : widths)
          total += w;
        int target = relative ? qRound(available * pct.first().toDouble() / 100)
                              : int(qMin<qint64>(total, QWIDGETSIZE_MAX));
        if (fitTables)
          target = qMin(target, available);
        if (target != total) {
          if (!relative && !fitContent) {
            QStringList base;
            for (int w : widths)
              base << QString::number(w);
            nf.setProperty(TableMeta::BaseWidths, base);
          }
          Rendering::TableGeometry::distribute(widths,total,target,minimum);
        } else {
          nf.clearProperty(TableMeta::BaseWidths);
        }
        const auto requested = widths;
        if (relative || fitTables) {
          // Borrow spare space first. If the objects alone exceed the page,
          // allow horizontal overflow rather than drawing through a border.
          const int readable = fitTables ? QFontMetrics(doc->defaultFont()).height() +
              qCeil(2 * old.cellPadding()) + 3 : minimum;
          auto roomIn = [&](int i) { return qMax(0, widths[i] - qMax(readable, minima[i])); };
          int deficit = 0, spare = 0;
          for (int i = 0; i < cols; ++i) {
            deficit += qMax(0, minima[i] - widths[i]);
            spare += roomIn(i);
          }
          for (int i = 0; i < cols && deficit && spare; ++i) {
            const int room = roomIn(i);
            const int take = qMin(room, qRound(double(deficit) * room / spare));
            widths[i] -= take;
            deficit -= take;
            spare -= room;
          }
        }
        for (int i = 0; i < cols; ++i)
          widths[i] = qMax(widths[i], minima[i]);
        if (!relative && !fitContent && requested != widths && !nf.hasProperty(TableMeta::BaseWidths)) {
          QStringList base;
          for (int w : requested)
            base << QString::number(w);
          nf.setProperty(TableMeta::BaseWidths, base);
        }
        Markdown::setColumnSizes(nf, widths);
        const int grid = std::accumulate(widths.cbegin(), widths.cend(), Rendering::TableGeometry::rim);
        // Move the grid with viewport margins, never by assigning a table
        // alignment or changing the formats of its cells.
        const bool centered = centerTable(table);
        if (centered || grid > vpW - 2 * side) {
          // Automatic centering must keep the first column in view, even
          // when a single inline object cannot fit. Explicit alignment may
          // still require an overflow canvas on the left.
          const int middle = qFloor((vpW - grid) / 2.0);
          const int x = centered ? qMax(0, middle)
                      : nf.alignment().testFlag(Qt::AlignHCenter) ? middle
                      : nf.alignment().testFlag(Qt::AlignRight) ? vpW - side - grid : side;
          tableOrigins.insert(table, x);
          leftOverflow = qMax(leftOverflow, double(-x));
        }
      }
      if (nf != old) {
        auto geometry = history.expectGrid(table, -1);
        table->setFormat(nf);
      }
    }
  }
  void reflowLayout() {
    LayoutTrace::Timer layoutTime(&LayoutTrace::Sample::layout);
    if (reflowing)
      return;
    auto *doc = document();
    if (!doc)
      return;
    const bool full = preferences().value("fullHeightInlineFormulas", false).toBool();
    if (Formula::fullHeightInline(doc) != full) {
      doc->setProperty(Formula::FullHeightInline, full);
      forceFullRelayout = true;
    }
    if (surface.windowed()) {
      // A request to reflow is not permission to replace the document layout.
      // Recompute the resident metrics and invalidate distant heights by epoch.
      QScopedValueRollback<bool> guard(reflowing, true);
      QScopedValueRollback<bool> moving(changingWindow, true);
      QScopedValueRollback<bool> automatic(history.automatic, true);
      layoutTimer.stop();
      codeCheckTimer.stop();
      dirtyFirst = dirtyLast = changedCodeLine = changedCodeEnd = {};
      renumberCode = false;
      centerObjects = !linkPage && preferences().value("centerStandaloneObjects", true).toBool();
      resolveWindowDefaults |= paragraphDefault != importedParagraphDefault ||
          preferences().value("paragraph/justify", true).toBool() != importedJustify;
      const int oldCanvasLeft = surface.canvasInset();
      const auto rows = surface.visibleBlocks();
      if (rows.first < rows.end) {
        const auto first = doc->findBlockByNumber(rows.first);
        const auto stop = doc->findBlockByNumber(rows.end);
        for (auto b = first; b.isValid() && b != stop; b = b.next()) {
          if (enforceListMarkerFonts && b.textList()) enforceListMarkerFonts(b);
          applyMonoMetrics(b);
        }
        surface.setCanvasInset(0);
        if (!doc->rootFrame()->childFrames().isEmpty()) {
          auto tables = surface.visibleTables();
          // The logical table may be larger than the projected subset.
          // Never measure offscreen rows when resolving a viewport request.
          tables.removeIf([&](QTextTable *t) {
            return !rows.contains(t->firstCursorPosition().blockNumber()) ||
                   !rows.contains(t->lastCursorPosition().blockNumber());
          });
          QHash<QTextTable *,int> origins;
          double overflow = 0;
          const int width = viewport()->width(), side = desiredSideMargin(width);
          fitColumnWidths(doc, tables, width, side, origins, overflow);
          surface.setCanvasInset(qCeil(overflow));
          arrangeTableMargins(doc, tables, origins, width, side, surface.canvasInset());
        }
        if (mayHaveObjects) fitLargeImages(nullptr, rows);
        stabilizeBodyLines(first, stop);
      }
      forceFullRelayout = false;
      configureWindow();
      surface.reproject();
      surface.settleCanvas(oldCanvasLeft);
      viewport()->update();
      return;
    }
    reflowing = true;
    const bool center = !linkPage && preferences().value("centerStandaloneObjects", true).toBool();
    if (center != centerObjects) {
      centerObjects = center;
      forceFullRelayout = true;
    }
    layoutTimer.stop();
    dirtyFirst = dirtyLast = {};
    codeCheckTimer.stop();
    changedCodeLine = changedCodeEnd = {};
    renumberCode = false;
    QScopedValueRollback<bool> layoutGuard(history.automatic, true);
    if (enforceListMarkerFonts)
      enforceListMarkerFonts({});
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
    auto alignFormulas = [&] { FormulaLayout::align(doc, viewport()); };
    const auto wrapMode = codeWrapMode();
    const bool shading = preferences().value("codeBlockShading", false).toBool();
    if (wrapMode != CodeWrap::Scroll)
      codeScroll.rebuild(false);
    const bool codeWrap = wrapMode != CodeWrap::Overflow;
    updateCodeNumbers();
    {
      QList<QPair<int, QTextBlockFormat>> nonBreakChanges;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        if (!Markdown::verbatim(b))
          continue;
        auto f = b.blockFormat();
        const bool want = !codeWrap;
        const auto fill = (shading || Markdown::sourceLine(b)) ? QBrush(QColor("#edf1f6")) : QBrush();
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
      finishDeferredLayout();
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
        if (!Markdown::verbatim(b) || QTextCursor(b).currentTable()) {
          flushCodeRun();
          continue;
        }
        if (!Markdown::sameVerbatim(b, b.previous()))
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
    const auto tables = Markdown::tables(doc);
    minObjectWidth = 0;
    QHash<QTextTable *, int> tableOrigins;
    double leftOverflow = 0.0;
    fitColumnWidths(doc, tables, vpW, side, tableOrigins, leftOverflow);
    const int tableInset = qCeil(leftOverflow);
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
      if (!info.inTable && Markdown::verbatim(b) && !codeWrap) {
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
        int inlineCount = 0;
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const auto cf = frag.charFormat();
          if (!cf.isImageFormat()) {
            if (!frag.text().trimmed().isEmpty())
              hasText = true;
            continue;
          }
          const auto img = cf.toImageFormat();
          // Once an image is scaled down, widening must also recompute it.
          if (img.hasProperty(ImageMeta::WantedWidth))
            minObjectWidth = INT_MAX;
          const double w = img.width() > 0 ? img.width()
                                           : ZoomMeta::baseImageWidth(cf);
          if (FormulaMeta::isFormula(cf)) {
            if (cf.boolProperty(FormulaMeta::Display) && Markdown::standaloneFormula(b)) {
              hasDisplayFormula = true;
              maxDisplayFormulaW = qMax(maxDisplayFormulaW, w);
            } else {
              hasInlineFormula = true;
              ++inlineCount;
              maxInlineFormulaW = qMax(maxInlineFormulaW, w);
            }
          } else {
            hasImage = true;
            maxImageW = qMax(maxImageW, w);
          }
        }
        const qreal baseL = LayoutMeta::baseLeft(bf);
        const qreal baseR = LayoutMeta::baseRight(bf);
        if (inlineCount > 1)
          minObjectWidth = INT_MAX; // formula baselines depend on visual line groups
        const qreal widest = qMax(maxImageW, qMax(maxDisplayFormulaW, maxInlineFormulaW));
        if (widest > 0)
          minObjectWidth = qMax(minObjectWidth, qCeil(widest + baseL + baseR + qMax(0.0, bf.textIndent())));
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
        info.align = centerImage(b) ? Qt::Alignment(Qt::AlignHCenter) :
                     Markdown::verbatim(b) ? Qt::Alignment(Qt::AlignLeft) :
                     Markdown::standaloneFormula(b) ? Markdown::displayAlignment(bf) : alignmentOf(bf.alignment());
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
      auto [newL, newR] = Rendering::PageColumn{side, L}.margins(f, info.inTable, Markdown::verbatim(b) ? codeGutter : 0);
      if (!info.inTable && info.padded) {
        // Only release the edge needed for a measured wide object.
        if (info.align.testFlag(Qt::AlignRight)) {
          newL = 0;
        } else {
          if (info.align.testFlag(Qt::AlignHCenter))
            newL = qMax(0.0, L + (info.width > vpW ? info.xw : info.baseL - info.baseR));
          newR = 0;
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
      if (Markdown::verbatim(b)) {
        if (!info.inTable) {
          const int gap = guidanceBlockSpacingGap(doc);
          const bool prevCode = Markdown::sameVerbatim(b, b.previous());
          const bool nextCode = Markdown::sameVerbatim(b, b.next());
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
      } else if (!Markdown::verbatim(b) && qAbs(f.lineHeight()) < 0.01) {
        const int fields = LayoutMeta::paragraphFields(f);
        if (!(fields & LayoutMeta::Before))
          f.setTopMargin(0);
        if (!(fields & LayoutMeta::After))
          f.setBottomMargin(Markdown::paragraphGap(doc));
        f.setLineHeight(Markdown::bodyLine(b) ? Markdown::DefaultLineHeight : 100,
                        QTextBlockFormat::ProportionalHeight);
        spacingChanged = true;
      }
      if (mayHaveObjects && !Markdown::verbatim(b) && !info.inTable) {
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
    arrangeTableMargins(doc, tables, tableOrigins, vpW, side, L);
    const int oldCanvasLeft = surface.canvasInset();
    surface.setCanvasInset(L);
    tableCanvas = L > 0 && L == tableInset;
    // On resize QTextEdit may already have set the new width, but only
    // wrapped its first chunk. Finish it before adjusting line spacing.
    if (doc->isLayoutEnabled() && (layoutWidthChanged || forceFullRelayout || resizing)) {
      doc->markContentsDirty(0, doc->characterCount());
      doc->documentLayout()->documentSize();
    }
    // Visual line groups depend on the final margins and column widths.
    const bool deferFormulas = mayHaveObjects && !doc->isLayoutEnabled();
    if (mayHaveObjects && !deferFormulas)
      alignFormulas();
    stabilizeBodyLines({}, {}, [&] {
      if (deferFormulas)
        alignFormulas();
      // The scrollbar margin invalidates Qt's following line. Reserve it
      // after wrapping, before aligning the final text and ruby baselines.
      if (wrapMode == CodeWrap::Scroll && !(isVisible() && wantsWindow() && !linkPage &&
          (!surface.canvasInset() || tableCanvas) && supportsWindow && supportsWindow()))
        codeScroll.rebuild(true);
    });
    spacedAt = verticalScrollBar()->value();
    // Qt queues the final size notification after a long reflow. Publish
    // the complete range before zoom or navigation restores its anchor.
    if (!resizing) {
      scrollHeight = qRound(doc->documentLayout()->documentSize().height());
      updateScrollRange();
    }
    // Recompute clipping if the viewport was resized during guarded reflow.
    forceFullRelayout = vpW != qMax(1, viewport()->width());
    if (forceFullRelayout)
      layoutTimer.start(0);
    surface.settleCanvas(oldCanvasLeft);
    reflowing = false;
    viewport()->update();
    scheduleReadWindow();
  }
  std::function<double()> bodyPoints;
  std::function<void()> restoreNativeZoom;
  const Logical::BlockSummary *selectionIndex = nullptr;
  bool textOnly() const {
    const auto c=textCursor();
    if (selectionIndex) return selectionIndex->textOnly(c);
    const int a=c.selectionStart(),z=qMax(a,c.selectionEnd()-1);
    for (auto b=document()->findBlock(a);b.isValid() && b.position()<=z;b=b.next())
      if (Markdown::sourceLine(b)) return true;
    return false;
  }
  std::function<bool()> supportsWindow;

  // An inherited size can change independently of zoom. Resolve it on
  // each newly resident leaf, leaving distant formats and origins alone.
  void refreshWindowFonts() { resolveWindowSizes = true; }
  void configureWindow() {
    const bool scrollCode = codeWrapMode() == CodeWrap::Scroll;
    codeScroll.beginWindow(scrollCode);
    const int line = QFontMetrics(windowFont).lineSpacing();
    const int side = desiredSideMargin(viewport()->width());
    const bool scaled = resolveWindowSizes || !qFuzzyCompare(windowFactor, ZoomMeta::factor(document()));
    const int top = scaled ? qBound(4, qRound(line * 0.5), 20)
                           : qRound(document()->rootFrame()->frameFormat().topMargin());
    // 文档根边距保持稳定。滚动留白随当前视口变化，由 Viewpoint 管理，
    // 不得因公式工具栏显隐而改变正文尺寸或重排最后一块。
    const int bottom = qRound(document()->rootFrame()->frameFormat().bottomMargin());
    Rendering::FlowStyle style{windowFactor, side, top, bottom};
    style.scrollLine = line;
    if (scaled) style.basePoints = bodyPoints ? bodyPoints() : Prose::Style::defaultPoints(document());
    if (scrollCode) {
      style.retainRows = [this](Rendering::BlockRange rows) {
        codeScroll.retainWindow(rows.first, rows.end);
      };
      style.recall = [this](Rendering::BlockRange run) {
        if (textCursor().hasSelection()) return Rendering::FlowStyle::Replay{};
        auto old = codeScroll.reusable(run.first, run.end, windowFactor);
        if (!old) return old;
        const auto family = codeFontFamily();
        const int gutter = displayGutter();
        const auto fill = preferences().value("codeBlockShading", false).toBool();
        const auto revision = MonoMetrics::fontRevision();
        const auto paletteKey = palette().cacheKey();
        const auto previous = windowFont;
        const auto paragraph = paragraphDefault;
        const auto inset = surface.canvasInset();
        const bool defaults = resolveWindowDefaults;
        return std::function<bool()>([this, life = QPointer<WritingPage>(this), old, family, gutter, fill,
                                      revision, paletteKey, previous, paragraph, inset, defaults]() {
          return life && defaults == resolveWindowDefaults && inset == surface.canvasInset() &&
                 paragraph == paragraphDefault && !textCursor().hasSelection() &&
                 codeWrapMode() == CodeWrap::Scroll && family == codeFontFamily() &&
                 gutter == displayGutter() && previous == windowFont &&
                 revision == MonoMetrics::fontRevision() && paletteKey == palette().cacheKey() &&
                 fill == preferences().value("codeBlockShading", false).toBool() && old();
        });
      };
    }
    style.resolveSizes = resolveWindowSizes;
    style.deviceRatio = viewport()->devicePixelRatioF();
    style.align = [this](const QTextBlock &b) { alignBodyBaselines(b); };
    style.alignTabs = [this](QTextDocument &copy) { alignTabGroups(copy.begin(), {}); };
    style.logicalDpi = viewport()->logicalDpiY();
    style.alignFormulas = [this](QTextDocument &copy) {
      copy.setProperty("guidanceZoomFactor", windowFactor);
      copy.setProperty("guidancePendingFormulas", document()->property("guidancePendingFormulas"));
      FormulaLayout::align(&copy, viewport());
      copy.setProperty("guidancePendingFormulas", {});
    };
    const auto fonts = ScriptFonts::defaults(windowFont);
    style.prepare = [this, side, top, bottom, scaled, base = style.basePoints, fonts, metrics = FontGrid{viewport()}]
        (QTextDocument &copy, Rendering::BlockRange blocks, bool hasCode, bool tabs) mutable {
      copy.setProperty(Formula::FullHeightInline, Formula::fullHeightInline(document()));
      auto root = copy.rootFrame()->frameFormat();
      root.setTopMargin(top);
      root.setBottomMargin(bottom);
      copy.rootFrame()->setFrameFormat(root);
      if (scaled) {
        copy.setDefaultFont(windowFont);
        copy.setProperty("guidanceBasePoints", base);
        copy.setProperty("guidanceZoomFactor", windowFactor);
      } else if (hasCode) {
        copy.setProperty("guidanceZoomFactor", windowFactor);
        copy.setProperty("guidanceBasePoints", document()->property("guidanceBasePoints"));
      }
      // Inline code shading is a layout decoration. Rebuild it only on
      // this leaf, including the CJK cell advances at the displayed size.
      if (hasCode) {
        // A leaf without tabs cannot consume a tab advance. Constructing
        // this otherwise unused font also opens a new engine at each size.
        if (tabs) {
          auto mono = codeFont();
          mono.setPointSizeF(copy.defaultFont().pointSizeF());
          auto option = copy.defaultTextOption();
          option.setTabStopDistance(MonoMetrics::tabWidth(mono, viewport()));
          copy.setDefaultTextOption(option);
        }
        applyMonoMetrics({}, &copy, nullptr, blocks.first);
      }
      const bool tablesPresent = !copy.rootFrame()->childFrames().isEmpty();
      if (tablesPresent) {
        const auto tables = Markdown::tables(&copy);
        QHash<QTextTable *,int> origins;
        double overflow = 0;
        const int width = viewport()->width();
        fitColumnWidths(&copy, tables, width, side, origins, overflow, blocks.first);
        arrangeTableMargins(&copy, tables, origins, width, side, surface.canvasInset(), blocks.first);
      }
      if (mayHaveObjects)
        fitLargeImages(&copy);
      if (resolveWindowDefaults)
        stabilizeBodyLines(copy.begin(), copy.findBlockByNumber(blocks.end-blocks.first), {}, &copy,
                           false, {}, blocks.first);
      if (surface.canvasInset())
        copy.setTextWidth(copy.textWidth() + surface.canvasInset());
      const Rendering::PageColumn column{side, surface.canvasInset()};
      const int gutter = hasCode ? displayGutter() : 0;
      // Share identical measurements across visible leaves, without
      // retaining an unbounded set of fonts while scrolling.
      if (metrics.cache.size() > 128)
        metrics.cache.clear();
      QHash<int,int> formatHeights;
      auto source = document()->findBlockByNumber(blocks.first);
      const auto first = copy.begin();
      const int gap = Markdown::paragraphGap(&copy);
      const int outer = guidanceBlockSpacingGap(&copy);
      for (auto b = first; b.isValid(); b = b.next(), source = source.next()) {
        const bool boundary = b.blockNumber()-first.blockNumber() == blocks.end - blocks.first;
        const bool inTable = tablesPresent && QTextCursor(b).currentTable() != nullptr;
        auto f = b.blockFormat();
        if (!boundary) {
          column.apply(f, inTable, hasCode && Markdown::verbatim(b) ? gutter : 0);
          if (!inTable && b.length() == 2 && b.begin().fragment().charFormat().isImageFormat() &&
              Markdown::standaloneFormula(b))
            f.setAlignment(Markdown::displayAlignment(f));
        }
        if (scaled) {
          if (Markdown::verbatim(source)) {
            f.setTopMargin(Markdown::sameVerbatim(source, source.previous()) ? 0 : outer);
            f.setBottomMargin((Markdown::sameVerbatim(source, source.next()) ? 0 : outer) +
                              f.intProperty(LayoutMeta::ScrollGap));
          } else if (source.textList()) {
            f.setTopMargin(source.previous().isValid() && !source.previous().textList() ? outer : 0);
            f.setBottomMargin(source.next().isValid() && !source.next().textList() ? outer : 2);
          } else if (const int level = source.blockFormat().headingLevel()) {
            guidanceApplyHeadingSpacing(f, level, &copy);
          } else if (!boundary && Markdown::bodyLine(source) &&
                     !(LayoutMeta::paragraphFields(f) & LayoutMeta::After)) {
            f.setBottomMargin(paragraphDefault.hasProperty(QTextFormat::BlockBottomMargin)
                              ? paragraphDefault.bottomMargin() : gap);
          }
          if (!boundary && f.intProperty(BlockMeta::ChineseIndent))
            f.setTextIndent(Formatting::chineseIndentWidth(this, b));
        }
        if (!boundary && (scaled || hasCode) && !resolveWindowDefaults &&
            f.hasProperty(LayoutMeta::BodyLeading)) {
          const auto percent = f.doubleProperty(LayoutMeta::BodyLeading);
          if (TypographyKernel::textGrid(Markdown::verbatim(b), Markdown::horizontalRule(b),
                    f.lineHeightType() == QTextBlockFormat::FixedHeight, Markdown::validLineHeight(percent))) {
            const int height = textHeight(b, copy.defaultFont(), fonts, metrics, formatHeights);
            if (height > 0)
              f = Rendering::Render::lineGrid(f, height, percent);
            else {
              f.clearProperty(LayoutMeta::BodyLeading);
              f.setLineHeight(percent, QTextBlockFormat::ProportionalHeight);
            }
          }
        }
        if (!boundary && hasCode && Markdown::verbatim(b))
          codeGrid(f,b,metrics,Prose::Style::spacing(LayoutMeta::localLineSpacing(f),
                   Markdown::lineHeightOrDefault(paragraphDefault.lineHeight())));
        if (tabs && !boundary) setTabGrid(b, f, side);
        if (f != b.blockFormat())
          QTextCursor(b).setBlockFormat(f);
      }
      if (hasCode)
        codeScroll.project(copy, blocks.first, blocks.end, side, gutter,
                           codeWrapMode() == CodeWrap::Overflow,
                           preferences().value("codeBlockShading", false).toBool(), outer);
    };
    style.fullHeightInline = Formula::fullHeightInline(document());
    style.fitImages = preferences().value("fitLargeImages", true).toBool();
    style.fitTables = preferences().value("fitLargeTables", true).toBool();
    style.centerObjects = centerObjects;
    style.pureMarkdown = pureMarkdown;
    surface.styleWindow(std::move(style));
  }
  bool zoomReadWindow(const QFont &font, double factor) {
    if (!surface.windowed() || !bodyPoints)
      return false;
    // Changing the document default can invalidate the old anchor. Both
    // anchored positioning and recovery must project the new font and zoom.
    windowFont = font;
    windowFactor = factor;
    return surface.zoomWindow(contentOrigin(), [&](const QTextCursor &anchor, qreal y, bool atTop, qreal height) {
      QScopedValueRollback<bool> guard(changingWindow, true);
      configureWindow();
      if (!(atTop ? surface.seek(0) : surface.pin(anchor.position(), y, -1, height)))
        return false;
      viewport()->update();
      return true;
    });
  }
  // Start before a thousand rendered characters (markup is already
  // stripped here). Shrinking the document must never switch layouts.
  static constexpr int windowThreshold = 768;
  bool wantsEditWindow(qsizetype incoming = -1) const {
    if (qEnvironmentVariableIsSet("GUIDANCE_WINDOWED_EDIT"))
      return qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1;
    if (incoming >= 0) return incoming >= windowThreshold;
    return surface.windowed() || document()->characterCount() > windowThreshold;
  }
  bool wantsWindow(qsizetype incoming = -1) const {
    return (isReadOnly() && qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_READ") == 1) ||
           wantsEditWindow(incoming);
  }
  void restoreColumns(const QJsonArray &grids) { surface.restoreColumns(grids); }
  // Unsupported input and geometry retain native layout.
  QString readWindowStatus() const {
    if (surface.windowed()) return "active";
    if (!isVisible() || !wantsWindow()) return "inactive";
    if (changingWindow || reflowing || layoutTimer.isActive() || codeCheckTimer.isActive()) return "pending";
    if ((surface.canvasInset() && !tableCanvas) || linkPage) return "complex";
    return "native";
  }
  // Freshly imported text has no previous frame or scroll anchor. Complete
  // the logical block metadata with layout disabled, then let the viewport
  // authorize the first exact lines. Never ask the native layout for a hit.
  bool startImportWindow(qsizetype inputSize, const Logical::ImportLayout &features,
                         const std::function<void(int)> &advance = {}) {
    auto *doc = document();
    if ((!wantsWindow(inputSize) && !wantsWindow()) || linkPage || !doc || doc->isEmpty() ||
        !features.supportsWindow(doc))
      return false;
    LayoutTrace::Timer layoutTime(&LayoutTrace::Sample::layout);
    QScopedValueRollback<bool> switching(changingWindow, true);
    QScopedValueRollback<bool> automatic(history.automatic, true);
    auto guard = history.layoutSwap();
    auto defer = deferReflow();
    layoutTimer.stop();
    codeCheckTimer.stop();
    dirtyFirst = dirtyLast = changedCodeLine = changedCodeEnd = {};
    forceFullRelayout = renumberCode = false;
    surface.setCanvasInset(0);
    importedCanvasLeft = 0;
    tableCanvas = false;
    centerObjects = preferences().value("centerStandaloneObjects", true).toBool();
    importedParagraphDefault = paragraphDefault;
    importedJustify = preferences().value("paragraph/justify", true).toBool();
    windowFont = doc->defaultFont();
    windowFactor = ZoomMeta::factor(doc);
    // List markers were resolved with the script fonts. Only cold rows
    // which actually contain code need a native layout for mono metrics.
    if (!features.monoRows().isEmpty()) applyMonoMetrics({}, nullptr, &features.monoRows());
    if (features.fences()) updateCodeNumbers();
    currentSide = desiredSideMargin(viewport()->width());
    stabilizeBodyLines({}, {}, {}, nullptr, true, advance);
    if (advance) advance(96);
    resolveWindowDefaults = false;
    // The source may contain placeholder metrics for inline objects. Qt's
    // input lines must use the same projected geometry as the painter.
    resolveWindowSizes = mayHaveObjects;
    surface.invalidate(true);
    doc->setDocumentLayout(new Rendering::ViewportLayout(doc));
    doc->setLayoutEnabled(true);
    configureWindow();
    // The layout choice is final. A zero-sized viewport or an incomplete
    // first frame can retry on reflow/show, never by asking Qt to wrap it all.
    if (!surface.seek(0)) return false;
    viewport()->update();
    return true;
  }
  bool enterReadWindow() {
    if (surface.windowed())
      return true;
    auto *doc = document();
    if (doc->isEmpty() || !isVisible() || (!isReadOnly() && !wantsWindow()) || changingWindow || reflowing ||
        (surface.canvasInset() && !tableCanvas) || linkPage ||
        layoutTimer.isActive() || codeCheckTimer.isActive() || viewport()->size().isEmpty())
      return false;
    // The editor aggregates unsupported structural features with the
    // toolbar facts. Re-entering after a change needs no paragraph walk.
    if (supportsWindow) {
      if (!supportsWindow())
        return false;
    } else {
      for (auto b = doc->begin(); b.isValid(); b = b.next())
        if (!b.isVisible())
          return false;
    }
    const int scroll = verticalScrollBar()->value();
    const auto cursor = surface.hit(contentOrigin());
    const auto y = surface.lineTop(cursor).value_or(0);
    bool ok = false;
    {
      QScopedValueRollback<bool> switching(changingWindow, true);
      QScopedValueRollback<bool> automatic(history.automatic, true);
      auto guard = history.layoutSwap();
      auto defer = deferReflow();
      surface.invalidate(true);
      doc->setDocumentLayout(new Rendering::ViewportLayout(doc));
      importedCanvasLeft = surface.canvasInset();
      importedParagraphDefault = paragraphDefault;
      importedJustify = preferences().value("paragraph/justify", true).toBool();
      resolveWindowDefaults = resolveWindowSizes = false;
      windowFont = doc->defaultFont();
      windowFactor = ZoomMeta::factor(doc);
      configureWindow();
      ok = scroll ? surface.pin(cursor.position(), y, scroll) : surface.seek(0);
    }
    if (!ok)
      ok = recoverWindow();
    viewport()->update();
    return ok;
  }
  // Recover only within this viewport. Replacing the layout in response
  // to paint, input, zoom or resize would wrap the entire document.
  bool recoverWindow() {
    if (!surface.windowed() || surface.publishing() || viewport()->size().isEmpty()) return false;
    QScopedValueRollback<bool> moving(changingWindow, true);
    configureWindow();
    const bool ok = surface.reproject();
    if (ok) viewport()->update();
    return ok;
  }
  // Only a caller explicitly opting out of windowed editing may use
  // the native comparison path. Layout failures cannot grant this opt-out.
  void leaveReadWindow() {
    if (!surface.windowed() || wantsEditWindow())
      return;
    const auto anchor = surface.hit(contentOrigin());
    const auto y = surface.lineTop(anchor).value_or(0);
    const bool atTop = !verticalScrollBar()->value();
    {
      QScopedValueRollback<bool> switching(changingWindow, true);
      QScopedValueRollback<bool> automatic(history.automatic, true);
      auto guard = history.layoutSwap();
      auto defer = deferReflow();
      surface.invalidate(true);
      document()->setDocumentLayout(nullptr);
      bindNativeLayout();
      forceFullRelayout = true;
    }
    const bool restore = !qFuzzyCompare(windowFactor, ZoomMeta::factor(document())) && restoreNativeZoom;
    windowFactor = 0;
    const bool hadOverflow = surface.canvasInset() || importedCanvasLeft;
    surface.setCanvasInset(0);
    importedCanvasLeft = 0;
    tableCanvas = false;
    if (restore)
      restoreNativeZoom();
    if (!restore && (hadOverflow || desiredSideMargin(viewport()->width()) != currentSide)) {
      reflowLayout();
    } else if (!restore) {
      // Swapping the layout frees Qt's line objects, not the document's
      // existing margins or font grid. Rebuilding its paragraph formats
      // here would create a spurious document revision.
      forceFullRelayout = false;
      auto *doc = document();
      doc->setTextWidth(viewport()->width());
      scrollHeight = qRound(doc->documentLayout()->documentSize().height());
      updateScrollRange();
      for (auto b = doc->begin(); b.isValid(); b = b.next())
        alignBodyBaselines(b);
      layoutVisibleLines();
    }
    if (!atTop && !anchor.isNull())
      alignToViewportTop(anchor, y);
    viewport()->update();
  }
  void noteDocumentReloaded() { forceFullRelayout = true; }
  void bindNativeLayout() {
    new DocumentImages(document()->documentLayout());
    scrollHeight = 0;
    connect(document()->documentLayout(), &QAbstractTextDocumentLayout::documentSizeChanged,
            this, [this, doc = document()](QSizeF size) {
      if (doc != document())
        return;
      scrollHeight = qRound(size.height());
      updateScrollRange();
    });
  }
  void bindDocumentSignals() {
    surface.invalidate(true);
    mayHaveObjects = document()->toRawText().contains(QChar::ObjectReplacementCharacter);
    bindNativeLayout();
    // A split or join can copy an oversized block's display margins to a
    // normal paragraph. Recompute from the logical margins once per edit.
    connect(document(), &QTextDocument::blockCountChanged, this, [this] {
      surface.blocksChanged();
      if (!reflowing && !history.automatic && !layoutTimer.isActive() && !codeCheckTimer.isActive())
        layoutTimer.start(0);
    });
    connect(document(), &QTextDocument::contentsChange, this, [this](int pos, int removed, int added) {
      // Starting composition after a cross-screen selection can coalesce
      // old highlighting damage into a document-wide contentsChange.
      // The preedit scope excludes commits, replacements and live selections.
      // Only the composing row owns new geometry. Do not splice the old
      // selection into the flow tree or rescan it for embedded objects.
      if (surface.windowed() && !history.zooming() && history.displayChange(removed, added)) {
        surface.noteChange(textCursor().position(), 0, true);
        viewport()->update();
        return;
      }
      history.narrowSection(pos, removed, added);
      history.narrowFormat(pos, removed, added);
      history.narrowTyping(pos, removed, added);
      const bool grid = history.gridChange(removed, added);
      surface.noteChange(pos, added, grid);
      if (surface.windowed() && !grid) codeScroll.changedWindow(pos, added);
      if (grid && surface.windowed()) {
        viewport()->update();
        return;
      }
      if (!surface.windowed() && document()->characterCount() > windowThreshold &&
          document()->characterCount()-added+removed <= windowThreshold)
        scheduleReadWindow();
      // Both layouts can update a code run without a full reflow. Publish
      // the edited ranks before the first paint, even at unchanged width.
      if (!history.automatic && !reflowing &&
          !(pos == 0 && !removed && added == document()->characterCount())) {
        const bool hadErrors = codeScroll.fences.hasSourceLines();
        codeScroll.fences.change(document(), pos, added);
        const int longest = codeScroll.fences.longest();
        if (longest != longestFence || hadErrors != codeScroll.fences.hasSourceLines()) {
          const int before = displayGutter();
          longestFence = longest;
          if (hadErrors != codeScroll.fences.hasSourceLines() || before != displayGutter()) {
            dirtyFirst = dirtyLast = {};
            layoutTimer.start(0);
          }
        }
      }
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
      int oldEnd = pos + removed, newEnd = pos + added;
      EditHistory::normalizeExtent(old, oldEnd, b, newEnd);
      const auto last = document()->findBlock(newEnd);
      if ((mayHaveObjects && (b.text().contains(QChar::ObjectReplacementCharacter) ||
                              (old.isValid() && old.text().contains(QChar::ObjectReplacementCharacter)))) ||
          (b.previous().isValid() && QTextCursor(b.previous()).currentTable()) ||
          (last.next().isValid() && QTextCursor(last.next()).currentTable())) {
        dirtyFirst = dirtyLast = {};
        layoutTimer.start(0);
        return;
      }
      // Headings, quotes and styled inline runs also have local metrics.
      // Qt can report multiple overlapping changes for a single IME commit.
      if (surface.windowed() && b.isValid() && last.isValid() && !Markdown::verbatim(b) &&
          !Markdown::verbatim(last) && !codeCheckTimer.isActive() &&
          (!layoutTimer.isActive() || (dirtyFirst.isValid() && dirtyLast.isValid() &&
           b.blockNumber() <= dirtyLast.blockNumber()+1 && last.blockNumber()+1 >= dirtyFirst.blockNumber()))) {
        if (!layoutTimer.isActive() || b.blockNumber() < dirtyFirst.blockNumber()) dirtyFirst = b;
        if (!layoutTimer.isActive() || last.blockNumber() > dirtyLast.blockNumber()) dirtyLast = last;
        layoutTimer.start(0);
        return;
      }
      // Restrict ordinary edits to the touched paragraphs. Deleting a
      // table, image, list or fence can change the layout outside the edit.
      if (!forceFullRelayout && currentSide >= 0 && !codeCheckTimer.isActive() &&
          (!layoutTimer.isActive() || (dirtyFirst == b && dirtyLast == last) ||
           (b.textList() && dirtyFirst == b && dirtyLast.isValid() &&
            dirtyLast.blockNumber() <= last.blockNumber())) &&
          old.isValid() && last.isValid() &&
          (old.document()->blockCount() == document()->blockCount() || codeScroll.fences.isEmpty()) &&
          ordinaryRange(old, oldEnd) && ordinaryRange(b, newEnd) &&
          ((!old.textList() && !b.textList()) ||
           EditHistory::sameGroup(old, EditHistory::extent(old, oldEnd),
                                  b, EditHistory::extent(b, newEnd)))) {
        dirtyFirst = b;
        dirtyLast = last;
        layoutTimer.start(0);
        return;
      }
      dirtyFirst = dirtyLast = {};
      auto insideFence = [](QTextBlock line, int end) {
        if (!Markdown::sameVerbatim(line.previous(), line))
          return false;
        for (; line.isValid(); line = line.next()) {
          if (!Markdown::sameVerbatim(line, line.next()) ||
              line.blockFormat().topMargin() || line.blockFormat().bottomMargin())
            return false;
          if (end < line.position() + line.length())
            return true;
        }
        return false;
      };
      if (Markdown::verbatim(b) && codeWrapMode() == CodeWrap::Scroll &&
          b.blockFormat().hasProperty(LayoutMeta::BaseLeft) &&
          old.isValid() && Markdown::verbatim(old) && last.isValid() &&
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
          (Markdown::verbatim(b) && codeWrapMode() != CodeWrap::Wrap) ||
          !b.blockFormat().hasProperty(LayoutMeta::BaseLeft))
        layoutTimer.start(0);
    });
    connect(document(), &QTextDocument::contentsChanged, this, [this] {
      // Even color-only changes reset line positions. Restore the grid
      // before the first paint, including the block at a separator boundary.
      const int start = std::exchange(baselineStart, -1);
      if (start >= 0 && !reflowing)
        alignEditedLines(start, baselineEnd);
      if (selectedImage >= 0 && !canResizeImage(selectedImage)) {
        selectedImage = -1;
        viewport()->update();
      }
    });
  }
  void adoptDocument(QTextDocument *newDocument) {
    newDocument->setProperty(Formula::FullHeightInline, preferences().value("fullHeightInlineFormulas", false).toBool());
    monoWarmup.reset();
    layoutTimer.stop();
    dirtyFirst = dirtyLast = {};
    baselineStart = -1;
    codeCheckTimer.stop();
    changedCodeLine = changedCodeEnd = {};
    renumberCode = false;
    codeScroll.reset();
    codeScroll.fences.clear();
    codeGutter = longestFence = 0;
    imageFiles.reset();
    dragMode = None;
    EditorInput::textPointer(viewport());
    clearImageSelection();
    pressedTask = {};
    pressedWord = {};
    paragraphPress = false;
    dragTable = nullptr;
    auto *old = document();
    if (old->parent() == this)
      old->deleteLater();
    newDocument->setParent(this);
    newDocument->setDocumentMargin(0);
    for (auto *table : Markdown::tables(newDocument)) {
      const auto before = newDocument->findBlock(table->firstPosition() - 1);
      if (before.length() > 1)
        table->setProperty("guidanceParagraphBefore", true);
    }
    setDocument(newDocument);
    // QTextEdit keeps the previous insertion format when the next document
    // is empty. Start from this document's own block/character properties.
    setTextCursor(QTextCursor(newDocument));
    if (newDocument->isEmpty())
      setCurrentCharFormat(QTextCharFormat());
    bindDocumentSignals();
    loadLinkedImages();
  }
  void clearImageSelection() {
    pressedObject = {};
    if (selectedImage >= 0) {
      selectedImage = -1;
      if (dragMode == None)
        EditorInput::textPointer(viewport());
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
        // External editors can replace a file already fetched by an
        // independent Qt consumer. Invalidate both aliases for that consumer
        // too. Ordinary screen painting never adds resources here.
        doc->addResource(QTextDocument::ImageResource, name, display);
        doc->addResource(QTextDocument::ImageResource, base.resolved(name), display);
        if (format != cf)
          changes.append({frag.position(), frag.length(), format});
      }
    }
    if (!found)
      return;
    surface.releasePixels();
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
  template<class Edit>
  [[nodiscard]] bool preparePastedImages(const ClipboardInput::Target<Edit> &target,
                                        QTextDocument &fragment, const QImage &pixels = {},
                                        const QMimeData *native = nullptr) {
    if (!target.current()) return false;
    struct Run { int pos, length; QTextImageFormat format; };
    QList<Run> runs;
    // Only pictures consume an HTML image slot. Formulas are LaTeX in
    // external formats and live objects in the native fragment.
    QStringList embedded;
    bool readEmbedded = false;
    int object = 0;
    for (auto b = fragment.begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment();
        if (!f.charFormat().isImageFormat() || FormulaMeta::isFormula(f.charFormat()))
          continue;
        const int index = object;
        object += f.length();
        auto format = f.charFormat().toImageFormat();
        const auto path = ImageFiles::localPath(fragment.baseUrl(), format.name());
        if (native && !path.isEmpty() && !QFileInfo::exists(path)) {
          if (!readEmbedded) {
            readEmbedded = true;
            QTextDocument html;
            Markdown::readHtml(html,native->html());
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
    if (runs.isEmpty()) return true;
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
      if (object == 1 && (!remote || pixels.width() > 1 || pixels.height() > 1))
        image = pixels;
      if (image.isNull() && url.isLocalFile())
        image.load(url.toLocalFile());
      if (image.isNull() && native && object == 1 && native->hasImage())
        image = clipboardImageFromMime(native);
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
      const QPointer<WritingPage> self(this);
      QTimer::singleShot(8000, &loop, &QEventLoop::quit);
      loop.exec(QEventLoop::ExcludeUserInputEvents);
      // The page may have been closed or retargeted. In particular,
      // never write the pending images into a different entry's assets.
      if (!self || !target.current()) return false;
    }
    for (auto &run : runs) {
      const auto url = imageUrl(run.format);
      const auto image = images.value(url);
      const auto name = imageReference(url, image);
      const auto ref = name.isEmpty() ? url.toString(QUrl::FullyEncoded) : name;
      if (!image.isNull() && Rendering::Render::Images::localFile(document()->baseUrl(), QUrl(ref)).isEmpty()) {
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
    return true;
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
  bool readClipboardHtml(QTextDocument &fragment,const QString &html,const QString &plain) const {
    if (Markdown::WebCode::read(fragment,html)) return true;
    // A failed code-location receipt invalidates the masked import, not
    // the structural HTML. Reparse the original markup without any opaque
    // tokens before considering its plain-text alternative.
    Markdown::readHtml(fragment,html);
    if (!Markdown::tables(&fragment).isEmpty()) {
      QToolTip::showText(mapToGlobal(rect().center()),
          QStringLiteral("已保留原表格，部分代码格式无法确认。"));
      return true;
    }
    fragment.clear();
    QToolTip::showText(mapToGlobal(rect().center()),plain.isEmpty()
        ? QStringLiteral("无法确认剪贴板代码的位置，已保留原选区。")
        : QStringLiteral("无法确认剪贴板代码的位置，改用纯文本粘贴。"));
    return false;
  }
  static QString clipboardText(const QString &html) {
    QTextDocument fragment;
    fragment.setLayoutEnabled(false);
    fragment.setUndoRedoEnabled(false);
    if (!Markdown::WebCode::read(fragment,html)) Markdown::readHtml(fragment,html);
    return EditHistory::captureUnits(&fragment,EditHistory::TextSpace::PlainClipboard);
  }
  QString htmlVisibleText(const QString &html, bool *grid=nullptr) const {
    if (html.isEmpty())
      return {};
    QTextDocument parsed;
    parsed.setLayoutEnabled(false);
    parsed.setUndoRedoEnabled(false);
    Markdown::readHtml(parsed,html);
    if (grid) *grid=!Markdown::tables(&parsed).isEmpty();
    QString text = EditHistory::captureUnits(&parsed, EditHistory::TextSpace::PlainClipboard);
    text.remove(QChar::ObjectReplacementCharacter);
    text.remove(QChar(0x200b));
    text.remove(QChar(0xfeff));
    return text.simplified();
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
      const auto marker = clipboardText(match.captured(2)).trimmed();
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
        // Whitespace between complete block elements is HTML indentation.
        // Feeding it through as list text would create a trailing glyph.
        result += gap.trimmed();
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
    const auto file = Rendering::Render::Images::localFile(doc->baseUrl(), url);
    if (!file.isEmpty()) return ImageFiles::read(file);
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
  struct SelectedText {
    QString text;
    bool onlySource = true;
    bool hasSource = false;
  };
  SelectedText selectionPlainText(const Logical::Selection &selection) const {
    auto *doc = document();
    if (!doc || !selection.current(doc))
      return {};
    SelectedText value;
    auto &result = value.text;
    selection.visit([&](const QTextBlock &b, Logical::BlockSlice slice) {
      const auto [start, end] = slice.text;
      const bool source = Markdown::sourceLine(b);
      value.onlySource &= source;
      value.hasSource |= source;
      if (source || Markdown::code(b)) {
        // Literal rows own their selected units even if Qt retained a previous
        // object's presentation. The block separator is emitted below.
        if (start < end) result += EditHistory::captureUnits(doc, start, end-start);
      } else {
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const int from = qMax(start, frag.position());
          const int to = qMin(end, frag.position() + frag.length());
          if (from >= to)
            continue;
          const auto cf = frag.charFormat();
          if (FormulaMeta::isFormula(cf)) {
            result += ClipboardOutput::PublicText::formula(cf).repeated(to - from);
          } else if (cf.isImageFormat()) {
            result += cf.toImageFormat().stringProperty(QTextFormat::ImageAltText).repeated(to-from);
          } else {
            result += frag.text().mid(from - frag.position(), to - from);
          }
        }
      }
      if (slice.separator)
        result += selection.columnBreak(b) ? u'\t' : u'\n';
    });
    if (selection.rectangular() && result.endsWith('\n'))
      result.chop(1);
    result.replace(QChar::LineSeparator,u'\n');
    return value;
  }
  static QTextCharFormat selectedObjectFormat(QTextCursor cursor) {
    cursor.setPosition(cursor.selectionEnd());
    return cursor.charFormat();
  }
  enum class CopyTarget { Formatted, Default, Picture };
  QMimeData *selectionMime(bool rich, CopyTarget target = CopyTarget::Formatted) const {
    const auto c = textCursor();
    auto *doc = document();
    const Logical::Selection range(c);
    const auto selection = selectionPlainText(range);
    if (EditKernel::copySource(selection.hasSource,selection.onlySource))
      return EditorInput::sourceMime(selection.text, rich);
    const auto &plain = selection.text;
    auto *mime = new ClipboardOutput::Selection;
    const bool oneImage = !c.hasComplexSelection() && c.selectionEnd()-c.selectionStart()==1 &&
                          doc->characterAt(c.selectionStart())==QChar::ObjectReplacementCharacter;
    // Recent items are UI actions. Export their visible labels only.
    if (linkPage || (!rich && (!oneImage || FormulaMeta::isFormula(selectedObjectFormat(c))))) {
      mime->setText(plain);
      return mime;
    }
    QTextDocument fragmentDoc;
    fragmentDoc.setBaseUrl(doc->baseUrl());
    fragmentDoc.setDefaultFont(doc->defaultFont());
    fragmentDoc.setProperty("guidanceZoomFactor", ZoomMeta::factor(doc));
    QTextCursor fc(&fragmentDoc);
    Markdown::copySelection(fc,range);
    if (!range.current(doc)) return mime;
    // Mixed selections keep surrounding objects and rich runs. Strip the
    // error row's grid, shading and syntax ink on the detached copy only.
    if (selection.hasSource) {
      for (auto b = fragmentDoc.begin(); b.isValid(); b = b.next()) {
        if (!Markdown::sourceLine(b)) continue;
        QTextBlockFormat raw;
        raw.setProperty(BlockMeta::SourceLine, true);
        if (b.blockFormat().boolProperty(BlockMeta::HardBreak))
          raw.setProperty(BlockMeta::HardBreak, true);
        QTextCursor row(b);
        row.setBlockFormat(raw);
        row.setBlockCharFormat({});
        row.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
        row.setCharFormat({});
      }
    }
    // Keep editable objects and relative asset references for Guidance.
    // External applications receive a self-contained HTML fragment below.
    const auto internal = rich ? RichDocument::write(&fragmentDoc).toUtf8() : QByteArray();
    const auto original = rich ? Markdown::write(&fragmentDoc,true).toUtf8() : QByteArray();
    auto addNative = [&] {
      if (rich) {
        mime->setData("application/x-guidance-base", doc->baseUrl().toEncoded());
        mime->setData("application/x-guidance-rich", internal);
        mime->setData("application/x-guidance-markdown", original);
      }
    };
    const auto markdown = rich ? ClipboardOutput::PublicText::write(fragmentDoc).toUtf8() : QByteArray();
    const auto zoom = qMax(0.01, ZoomMeta::factor(doc));
    auto baseFont = fragmentDoc.defaultFont();
    if (baseFont.pointSizeF() > 0)
      baseFont.setPointSizeF(Prose::Style::defaultPoints(doc));
    fragmentDoc.setDefaultFont(baseFont);
    struct Replacement { int position, length; QTextCharFormat format; QString text; };
    QList<Replacement> replacements;
    QList<ClipboardOutput::Image> images;
    QImage firstImage;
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
          if (zoom != 1.0 && cf.hasProperty(QTextFormat::FontPointSize)) {
            const auto points = Prose::Style(cf).points(0);
            if (points > 0)
              logical.setFontPointSize(points);
            else
              logical.clearProperty(QTextFormat::FontPointSize);
          }
          if (logical != cf)
            replacements.append({frag.position(), frag.length(), logical});
          continue;
        }
        const bool formula = FormulaMeta::isFormula(cf);
        if (formula && target != CopyTarget::Picture) {
          QTextCharFormat text;
          if (cf.hasProperty(QTextFormat::ForegroundBrush))
            text.setForeground(cf.foreground());
          if (cf.hasProperty(QTextFormat::BackgroundBrush))
            text.setBackground(cf.background());
          if (const auto points = Markdown::authoredPointSize(cf); points > 0)
            text.setFontPointSize(points);
          const auto latex = ClipboardOutput::PublicText::formula(cf).repeated(frag.length());
          replacements.append({frag.position(), frag.length(), text, latex});
          continue;
        }
        QImage image;
        if (formula) {
          const auto img = cf.toImageFormat();
          const QSize pixels(qMax(1, qRound(img.width() * 4 / zoom)),
                             qMax(1, qRound(img.height() * 4 / zoom)));
          const QImage rendered = Formula::displayImage(doc, cf, pixels);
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
        if (image.isNull()) {
          if (formula) replacements.append({frag.position(),frag.length(),{},
              ClipboardOutput::PublicText::formula(cf).repeated(frag.length())});
          continue;
        }
        QByteArray bytes;
        QBuffer buffer(&bytes);
        buffer.open(QIODevice::WriteOnly);
        if (!image.save(&buffer, "PNG")) {
          if (formula) replacements.append({frag.position(),frag.length(),{},
              ClipboardOutput::PublicText::formula(cf).repeated(frag.length())});
          continue;
        }
        if (oneImage && target != CopyTarget::Formatted) {
          mime->setData("image/png", bytes);
          mime->setImageData(image);
          addNative();
          return mime;
        }
        if (images.isEmpty())
          firstImage = image;
        for (int i = 0; i < frag.length(); ++i)
          images.append({frag.position() + i, bytes, image.size()});
        auto nf = cf.toImageFormat();
        if (nf.width() > 0)
          nf.setWidth(ZoomMeta::baseImageWidth(cf));
        if (nf.height() > 0)
          nf.setHeight(ZoomMeta::baseImageHeight(cf));
        nf.setProperty(QTextFormat::ImageName,
                       QStringLiteral("data:image/png;base64,") +
                           QString::fromLatin1(bytes.toBase64()));
        replacements.append({frag.position(), frag.length(), nf});
      }
    }
    mime->publish(images,firstImage,fragmentDoc,!oneImage && !plain.trimmed().isEmpty());
    // Work backwards so a longer LaTeX replacement cannot shift another run.
    fc.beginEditBlock();
    for (auto it = replacements.crbegin(); it != replacements.crend(); ++it) {
      fc.setPosition(it->position);
      fc.setPosition(it->position + it->length, QTextCursor::KeepAnchor);
      if (it->text.isNull())
        fc.setCharFormat(it->format);
      else
        fc.insertText(QString(it->text).replace('\n', QChar::LineSeparator), it->format);
    }
    fc.endEditBlock();
    mime->setText(plain);
    const auto html=Ruby::toHtml(&fragmentDoc,true);
    mime->setHtml(html);
    if (rich)
      mime->setData("text/markdown",markdown);
    addNative();
    return mime;
  }
  QMimeData *createMimeDataFromSelection() const override {
    return selectionMime(preferences().value("copyRichByDefault", true).toBool(), CopyTarget::Default);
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
    if (inlineSyntax.match(text).hasMatch())
      return true;
    // A single italic or strike span can occupy the entire line.
    static const QRegularExpression single(R"(([~*_])(?=\S)[^\r\n]+(?<!\s)\1)");
    return single.match(text).hasMatch() || !Markdown::SourceLines::damaged(text).isEmpty();
  }
  // Once HTML supplied the structure, the plain alternative has no
  // authority to delete its leading lines. Even identical suffix text
  // can follow an empty heading, a code row, or a table boundary.
  static void normalizeWebBody(QTextDocument &fragment) {
    // Markdown table fields have inline grammar. Materialize list labels
    // before inserting the fragment so that the live and reloaded cell
    // have the same text. Work backwards to preserve earlier item numbers.
    for (auto b = fragment.lastBlock(); b.isValid(); b = b.previous()) {
      if (!b.textList() || !QTextCursor(b).currentTable()) continue;
      const auto prefix = Markdown::BlockWriter::listPrefix(b);
      auto f = b.blockFormat();
      f.setObjectIndex(-1);
      f.setIndent(0);
      f.clearProperty(QTextFormat::BlockMarker);
      QTextCursor item(b);
      item.setBlockFormat(f);
      item.insertText(prefix, QTextCharFormat());
    }
    // Browser defaults such as text-align:left should not override the
    // notebook's paragraph preference. Keep deliberate right/center alignment.
    for (auto b = fragment.begin(); b.isValid(); b = b.next()) {
      auto f = b.blockFormat();
      if (f.hasProperty(QTextFormat::BlockAlignment) && f.alignment().testFlag(Qt::AlignLeft) &&
          Markdown::proseBlock(b))
        f.clearProperty(QTextFormat::BlockAlignment);
      // The HTML importer supplies a proportional height for an authored
      // percentage. Record it before the editor installs a fixed line grid.
      if (f.lineHeightType() == QTextBlockFormat::ProportionalHeight)
        LayoutMeta::setLineSpacing(f, f.lineHeight());
      if (f != b.blockFormat())
        QTextCursor(b).setBlockFormat(f);
    }
  }
  void finishPaste(int start) {
    // Dirty regions constrain layout, not style semantics. Always resolve
    // both joins and every inserted row, including embedded table cells.
    const auto first = document()->findBlock(qBound(0, start, document()->characterCount()-1));
    const int last = textCursor().blockNumber();
    Rendering::BlockRange rows{qMin(first.blockNumber(), last), qMax(first.blockNumber(), last)+1};
    const bool local = dirtyFirst.isValid() && dirtyLast.isValid();
    if (local) {
      rows.first = int(TypographyKernel::earlier(rows.first, dirtyFirst.blockNumber()));
      rows.end = int(TypographyKernel::later(rows.end, dirtyLast.blockNumber()+1));
    }
    if (afterPaste)
      afterPaste(rows);
    else if (afterInput)
      for (auto b = document()->findBlockByNumber(rows.first);
           b.isValid() && b.blockNumber() < rows.end; b = b.next())
        afterInput(b);
    if (local) {
      dirtyFirst = document()->findBlockByNumber(rows.first);
      dirtyLast = document()->findBlockByNumber(rows.end-1);
      finishLayout();
    } else {
      reflowLayout();
    }
  }
  // Plain-text actions also enter through this API without a key event.
  // Supply the same insertion intent before Qt can combine the insertion
  // with earlier layout damage from zoom, links or inline objects.
  void insertPlainText(const QString &text) override {
    const auto range = textCursor();
    if (text.isEmpty() && !isReadOnly() && (clearsOwner(range) || automaticDeletion(range))) return eraseText(range);
    const UndoHistory::SelectionScope selectionScope(&history,range);
    if (range.hasComplexSelection() || text.isEmpty())
      return ViewportControl::insertPlainText(text);
    const auto typing = history.expectTyping(surface.windowed() ? range.selectionStart() : -1,
                                             range.selectionEnd()-range.selectionStart());
    const auto intent = inputRange.bind(range);
    if (!insertTextWithScriptFonts(text))
      history.applyText(range,text,[&]{ ViewportControl::insertPlainText(text); });
  }
  bool insertTextAsMarkdown(const QString &pasted, bool forceMarkdown,
                            bool imagesPrepared = false) {
    return pasteText(ClipboardInput::Target(this), pasted, forceMarkdown, imagesPrepared);
  }
  // Literal insertion is a property of the entire replacement, never
  // of whichever endpoint happens to be the focus. A partial overlap
  // with a code span cannot turn a mixed selection into one program.
  bool literalTarget(const QTextCursor &c) const {
    if (c.hasComplexSelection()) return false;
    if (textOnly()) return true;
    if (!c.hasSelection())
      return Markdown::verbatim(c.block()) ||
             (!currentCharFormat().isImageFormat() && currentCharFormat().fontFixedPitch());
    const int a=c.selectionStart(),z=c.selectionEnd();
    auto b=document()->findBlock(a);
    if (Markdown::verbatim(b)) {
      while (b.position()+b.length()<=z) {
        if (!Markdown::sameVerbatim(b,b.next())) return false;
        b=b.next();
      }
      return true;
    }
    if (z>=b.position()+b.length()) return false;
    for (const auto &range : Formatting::inlineCodeRanges(b))
      if (ScopeKernel::inside(a,z,range.first,range.second)) return true;
    return false;
  }
  void pasteLiteral(const PasteTarget &grant,QTextCursor c,const QString &input,bool literal,int start) {
    const auto head=document()->findBlock(start);
    const bool span=literal && !textOnly() && !Markdown::verbatim(head);
    auto text=input;
    auto face=currentCharFormat();
    if (span) {
      text.replace(u'\n',QChar::LineSeparator);
      if (c.hasSelection()) {
        QTextCursor first(head);
        first.setPosition(start+1);
        face=first.charFormat();
      }
    }
    commitPaste(grant,[&] {
      history.applyText(c,text,[&] {
        const auto style=inputFormat();
        beginReplacement(c);
        if (span) c.insertText(text,face);
        else if (literal) c.insertText(text);
        else Formatting::insertProse(c,text,style);
        c.endEditBlock();
      });
      setTextCursor(c);
      if (!literal) finishPaste(start);
      else if (codeCheckTimer.isActive() && !layoutTimer.isActive()) applyMonoMetrics(c.block());
      else reflowLayout();
    });
  }
  bool pasteText(const PasteTarget &grant, const QString &pasted, bool forceMarkdown,
                 bool imagesPrepared = false, QTextDocument *incoming = nullptr) {
    if (pasted.isEmpty())
      return false;
    if (!grant.current()) return true;
    auto c = textCursor();
    const int start = c.selectionStart();
    const bool literalCode=literalTarget(c);
    const bool insertAsSource =
        !forceMarkdown &&
        preferences().value("insertAsSource", false).toBool();
    if (literalCode || insertAsSource) {
      pasteLiteral(grant,c,pasted,literalCode,start);
      return true;
    }
    // A source preview is not a styled fragment. Parse at the destination
    // before any CSS stripping or detached fragment conversion.
    if (!incoming && pasteSourceRows && pasteSourceRows(grant,pasted,nullptr)) return true;
    if (!grant.current()) return true;
    QString markdownText = pasted;
    static const QRegularExpression styledTag(
        R"(<[a-z][^>]*\sstyle\s*=)", QRegularExpression::CaseInsensitiveOption);
    if (pureMarkdown && styledTag.match(pasted).hasMatch()) {
      QTextDocument stripped;
      // A normal Markdown read would turn TeX into literal prose. Preserve
      // object boundaries on the style-stripping pass, before write().
      Formula::readMarkdown(&stripped,pasted,[](const QString &tex,bool display,double size) {
        return Formula::makeFormat(tex,display,size,1,nullptr,Formula::ReadMode::Metadata);
      },{},Formula::ReadMode::Metadata);
      if (!acceptTableFragment(this, c, stripped))
        return true; // Consumed: do not fall back to replacing the selection with plain text.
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
    if (Formula::mayHaveFormula(markdownText)) {
      Formula::readMarkdown(
          &temp, markdownText,
          [baseFont, zoom](const QString &source, bool display, double storedFont) {
            const double font = storedFont > 0.1 ? storedFont : baseFont;
            return Formula::makeFormat(source, display, font, zoom);
          });
    } else {
      Markdown::read(&temp, markdownText);
    }
    if (incoming && !Markdown::OwnerComparison::keepsStructure(*incoming, temp, true)) {
      // The HTML selection was already normalized and its images were
      // prepared. Keep its structure even if a Markdown round trip did
      // not reproduce the cell owners. Never flatten it through plain.
      commitFragment(grant, *incoming, false);
      return true;
    }
    if (!acceptTableFragment(this, c, temp))
      return true;
    if (!pureMarkdown && styledTag.match(pasted).hasMatch())
      WebMeta::importColors(&temp);
    normalizeHeadings(&temp, baseFont, 1, pureMarkdown);
    if (!imagesPrepared && !preparePastedImages(grant, temp)) return true;
    if (EditorInput::emptyPaste(temp))
      return false;
    commitFragment(grant,temp,false);
    return true;
  }
  template<class Edit>
  QString sourceClipboardMarkdown(const ClipboardInput::Target<Edit> &target, const QMimeData *mime) {
    if (mime->hasFormat("application/x-guidance-rich")) {
      const auto base = QUrl::fromEncoded(mime->data("application/x-guidance-base"));
      const bool relocate = base.isLocalFile() && base != document()->baseUrl() &&
                            (mime->hasImage() || ClipboardInput::markdown(mime).contains("!["));
      if (!relocate && pureMarkdown && mime->hasFormat("text/markdown"))
        return {};
      QTextDocument fragment;
      fragment.setBaseUrl(base);
      if (!RichDocument::read(&fragment, QString::fromUtf8(mime->data("application/x-guidance-rich"))))
        return {};
      Markdown::flattenNestedTables(&fragment);
      if (relocate && !preparePastedImages(target, fragment, {}, mime)) return {};
      return Markdown::write(&fragment, pureMarkdown);
    }
    Markdown::WebFormula math;
    const QString html = math.prepare(webImages(mime->html()));
    if (math.hasSources() || Markdown::WebCode::present(html) || Markdown::WebMarkup::structured(html)) {
      QTextDocument grid;
      grid.setBaseUrl(clipboardBase(html,mime));
      if (!readClipboardHtml(grid,html,mime->text())) return {};
      if (math.hasSources() || !EditorInput::emptyPaste(grid)) {
        Markdown::flattenNestedTables(&grid);
        normalizeWebBody(grid);
        normalizeWebLinks(grid,!grid.baseUrl().isLocalFile());
        math.restore(grid,document(),true);
        if (!preparePastedImages(target,grid)) return {};
        return Markdown::write(&grid,true);
      }
    }
    const bool hasImage = html.contains("<img", Qt::CaseInsensitive);
    if (!hasImage && !htmlVisibleText(html).isEmpty())
      return {};
    const auto pixels = clipboardImageFromMime(mime);
    if (pixels.isNull() && !mime->hasUrls() && !hasImage)
      return {};
    QTextDocument fragment;
    fragment.setBaseUrl(clipboardBase(html, mime));
    if (hasImage) {
      if (!readClipboardHtml(fragment,html,mime->text())) return {};
      Markdown::flattenNestedTables(&fragment);
      normalizeWebLinks(fragment, !fragment.baseUrl().isLocalFile());
    }
    if (!fragment.toRawText().contains(QChar::ObjectReplacementCharacter)) {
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
    if (!preparePastedImages(target, fragment, pixels)) return {};
    splitHeadingImages(&fragment);
    return Markdown::write(&fragment, true).trimmed();
  }
  using Paste = PasteMode;
  void pasteRich() { pasteMime(QApplication::clipboard()->mimeData(), Paste::Rich); }
  void pasteMarkdown() { pasteMime(QApplication::clipboard()->mimeData(), Paste::Markdown); }
  void pastePlain() { pasteMime(QApplication::clipboard()->mimeData(), Paste::Plain); }
  static QString webImages(const QString &html) {
    return Markdown::WebMarkup::project(html,Markdown::WebMarkup::Mode::Images);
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
  // A clipboard can offer a table alongside TSV or a Markdown caption.
  // Inspect the structured alternatives before choosing a fallback flavor.
  bool acceptsTableMime(const QMimeData *mime, Paste mode, const QTextCursor &target) {
    if (mode == Paste::Plain || literalTarget(target))
      return true;
    QTextDocument incoming;
    incoming.setLayoutEnabled(false);
    incoming.setUndoRedoEnabled(false);
    auto allowed = [&](const QString &text, bool html) {
      if (!text.contains('<') && (html || !text.contains('|')))
        return true;
      if (html) {
        if (!Markdown::WebCode::read(incoming,text)) Markdown::readHtml(incoming,text);
      } else
        Markdown::read(&incoming, RawCode::normalized(text));
      return acceptTableFragment(this, target, incoming);
    };
    const auto rich = QString::fromUtf8(mime->data("application/x-guidance-rich"));
    const auto html = mime->html();
    if (!allowed(rich, true) || !allowed(html, true))
      return false;
    // The plain alternative of a code block omits its fences. Only parse
    // that alternative when it is actually the source of Markdown.
    const auto markdown = Markdown::WebCode::formatted(mime,ClipboardInput::markdown(mime));
    if (!markdown.isEmpty())
      return allowed(markdown, false);
    return !rich.isEmpty() || (mode == Paste::Rich && Markdown::WebMarkup::structured(html)) ||
           allowed(mime->text(), false);
  }
  void pasteMime(const QMimeData *mime, Paste mode, const QUrl &origin = {}, ClipboardInput::Delivery *drop=nullptr) {
    const ClipboardInput::Target target(this,drop);
    QMimeData prepared;
    if (!BatchProgress::preparePaste(this, mime, prepared, target)) return;
    mime = &prepared;
    const auto destination = textCursor();
    if (destination.currentTable() && !acceptsTableMime(mime, mode, destination))
      return;
    insertClipboard(target, mime, mode, origin);
  }
  // Resolve clipboard formats, prompts and remote resources before an
  // input range or history block is opened. Only a completed insertion
  // and its optional readings may share the replacement's undo unit.
  void commitPaste(const PasteTarget &grant, const std::function<void()> &insert,bool annotated=false) {
    if (!grant.current()) return;
    grant.committing();
    const auto destination = textCursor();
    const auto intent = inputRange.bind(destination, !automaticReading || annotated);
    const auto replacement = history.expectReplacement(destination);
    if (!automaticReading || annotated || literalTarget(destination))
      return insert();
    // Track what was actually inserted after parsing Markdown or rich text.
    // A replacement, its generated readings and context updates undo together.
    auto edit = destination;
    const int anchor = edit.anchor(), position = edit.position(), start = edit.selectionStart();
    edit.beginEditBlock();
    insert();
    auto pasted = textCursor();
    const bool inserted = !pasted.hasSelection() && pasted.position() > start;
    if (inserted) {
      pasted.setPosition(start, QTextCursor::KeepAnchor);
      Readings::annotate(pasted, readingLanguage(), Readings::Action::Typed, readingCategories());
    }
    edit.endEditBlock();
    if (inserted)
      history.setUndoSelection(anchor, position);
    finishLayout();
  }
  // Only the detached selection is encoded. Feed exactly that spelling
  // to the destination parser before Qt can merge its boundary formats.
  void commitFragment(const PasteTarget &grant,QTextDocument &fragment,bool rich) {
    if (!grant.current()) return;
    splitHeadingImages(&fragment);
    const bool structural=pasteSourceRows && (fragment.blockCount()>1 || !Markdown::bodyLine(fragment.begin()));
    const bool annotated=structural && automaticReading;
    if (structural) {
      if (annotated) {
        QTextCursor all(&fragment);
        all.select(QTextCursor::Document);
        Readings::annotate(all,readingLanguage(),Readings::Action::Typed,readingCategories());
      }
      const auto spelling=Markdown::writeInsertedFrames(fragment.begin(),fragment.lastBlock(),pureMarkdown);
      if (!spelling.isEmpty() && pasteSourceRows(grant,spelling,&fragment)) return;
    }
    commitPaste(grant,[&] { insertBodyFragment(fragment,rich); },annotated);
  }
  // Inserting a file must not bypass the selection, resource and
  // document-structure contracts of the corresponding clipboard flavor.
  void insertDocument(const PasteTarget &grant,const QString &name,const QString &content) {
    if (!grant.current() || content.isEmpty()) return;
    const auto suffix=QFileInfo(name).suffix().toLower();
    const bool html=suffix.startsWith("htm");
    const bool markdown=suffix=="md" || suffix=="markdown";
    const bool literal=literalTarget(textCursor());
    const bool asSource=preferences().value("insertAsSource",false).toBool();
    bool fenced=false;
    if (!literal && !asSource && !markdown && !html) {
      for (auto line:QStringView(content).tokenize(u'\n')) {
        if (!RawCode::FenceBoundary::read(line).marker) continue;
        fenced=true;
        break;
      }
    }
    QMimeData mime;
    switch (ClipboardKernel::fileMode(literal,asSource,html,markdown,fenced)) {
    case ClipboardKernel::FileMode::FileLiteral:
      return pasteLiteral(grant,textCursor(),content,literal,textCursor().selectionStart());
    case ClipboardKernel::FileMode::FileWeb:
      mime.setHtml(content);
      return insertClipboard(grant,&mime,Paste::Rich,QUrl::fromLocalFile(name));
    case ClipboardKernel::FileMode::FileMarkup:
      pasteText(grant,content,true);
      return;
    case ClipboardKernel::FileMode::FileText:
      mime.setText(content);
      return insertClipboard(grant,&mime,Paste::Plain,{});
    }
  }
  void insertClipboard(const PasteTarget &grant, const QMimeData *mime, Paste mode, const QUrl &origin) {
    if (!grant.current()) return;
    const auto target = textCursor();
    const int pasteStart = target.selectionStart();
    if (literalTarget(target)) {
      // Protect code before handling internal fragments, CSS or image URLs.
      auto text = RawCode::normalized(mime->text());
      if (text.isEmpty() && mime->hasHtml())
        text = clipboardText(mime->html());
      // A Markdown-only clipboard still offers literal source. The
      // destination owns both the fence and its language.
      if (text.isEmpty() && mime->hasFormat("text/markdown"))
        text = RawCode::normalized(ClipboardInput::markdown(mime));
      if (!text.isEmpty())
        pasteText(grant, text, false);
      return;
    }
    const auto supplied=RawCode::normalized(ClipboardInput::markdown(mime));
    const auto markdown=mode==Paste::Plain ? supplied : Markdown::WebCode::formatted(mime,supplied);
    auto plain = RawCode::normalized(mime->text());
    if (mode==Paste::Plain && plain.isEmpty())
      plain=markdown.isEmpty() ? clipboardText(mime->html()).remove(QChar::ObjectReplacementCharacter) : markdown;
    auto pasteFallback = [&] {
      if (plain.isEmpty())
        return;
      commitPaste(grant, [&] {
        if (!insertTextWithScriptFonts(plain)) insertPlainText(plain);
        finishLayout();
      });
    };
    if (mode==Paste::Plain) return pasteFallback();
    auto pasteMarkdownFlavor = [&](const QString &text, bool imagesPrepared = false) {
      if (!pasteText(grant, text, true, imagesPrepared))
        pasteFallback();
    };
    const bool markdownDefault = mode == Paste::Rich && pureMarkdown;
    if (mode != Paste::Plain && mime->hasFormat("application/x-guidance-rich")) {
      QTextDocument temp;
      const auto base = QUrl::fromEncoded(mime->data("application/x-guidance-base"));
      temp.setBaseUrl(base.isLocalFile() ? base : document()->baseUrl());
      if (RichDocument::read(
              &temp, QString::fromUtf8(
                         mime->data("application/x-guidance-rich"))) && !EditorInput::emptyPaste(temp)) {
        if (!acceptTableFragment(this, target, temp))
          return;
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
          if (!hasAssets && !markdown.isEmpty()) {
            pasteMarkdownFlavor(markdown);
            return;
          }
        }
        if (!preparePastedImages(grant, temp, {}, mime)) return;
        if (EditorInput::emptyPaste(temp))
          return pasteFallback();
        if (markdownDefault || mode == Paste::Markdown) {
          pasteMarkdownFlavor(Markdown::write(&temp, true), true);
          return;
        }
        normalizeHeadings(&temp, document()->defaultFont().pointSizeF() / ZoomMeta::factor(document()), 1, false);
        commitFragment(grant,temp,true);
        return;
      }
    }
    Markdown::WebFormula math;
    const QString html = math.prepare(webImages(officeLists(mime->html())));
    const bool htmlImage = html.contains("<img", Qt::CaseInsensitive);
    bool webGrid=false;
    const bool webCode=Markdown::WebCode::present(html);
    const bool imageOnly = htmlVisibleText(html,&webGrid).isEmpty() && !webGrid && !math.hasSources() && !webCode;
    const bool preferMarkdown = PasteFormulaKernel::prefer(mode!=Paste::Plain,!markdown.isEmpty(),htmlImage,
        imageOnly,webGrid,webGrid && !markdown.isEmpty() && !SourceFormat::tableRows(markdown).isEmpty());
    // A language or file type never turns program text into a block.
    // Only Markdown structure or an existing code destination can do so.
    const bool structured = webGrid || webCode || math.hasSources() || Markdown::WebMarkup::structured(html);
    if (preferMarkdown) {
      pasteMarkdownFlavor(markdown);
      return;
    }
    const QImage image = clipboardImageFromMime(mime);
    const bool formulaSource = (mode != Paste::Rich || markdownDefault) &&
                               Formula::containsFormula(plain);
    if (mime->hasUrls() && imageOnly) {
      bool handled = false;
      commitPaste(grant, [&] { handled = pasteImageFiles(mime->urls()); });
      if (handled || !grant.current()) return;
    }
    if (!image.isNull() && imageOnly && !formulaSource && !htmlImage &&
        mime->urls().size() == 1 &&
        (mime->urls().first().scheme() == "https" || mime->urls().first().scheme() == "http")) {
      const auto ref = imageReference(mime->urls().first(), image);
      if (!ref.isEmpty()) {
        if (Rendering::Render::Images::localFile(document()->baseUrl(), QUrl(ref)).isEmpty())
          document()->addResource(QTextDocument::ImageResource, document()->baseUrl().resolved(QUrl(ref)), image);
        commitPaste(grant, [&] {
          auto c = textCursor();
          c.insertImage(ref);
          setTextCursor(c);
          reflowLayout();
        });
        return;
      }
    }
    if (!image.isNull() && imageOnly && !formulaSource && !htmlImage && insertPicture) {
      commitPaste(grant, [&] { insertPicture(image); });
      return;
    }
    if (markdownDefault && !plain.isEmpty() &&
        (!structured || (imageOnly && formulaSource))) {
      if (looksLikeMarkdown(plain)) {
        pasteText(grant, plain, false);
        return;
      }
      commitPaste(grant, [&] {
        if (!insertTextWithScriptFonts(plain)) insertPlainText(plain);
      });
      return;
    }
    // The text flavor of a browser selection often contains only the
    // caption. Import images from HTML even in the default Markdown mode.
    // With no text or Markdown alternative, import visible HTML through
    // the same structured path. Empty browser scaffolding is not an edit.
    const bool htmlFallback = ClipboardKernel::externalMarkup(
        mode == Paste::Markdown,plain.isEmpty(),imageOnly,structured);
    if (!html.isEmpty() && (mode == Paste::Rich || htmlFallback ||
                            ((imageOnly || mode == Paste::Markdown) && !formulaSource && htmlImage))) {
      if (!plain.isEmpty() && !structured && looksLikeMarkdown(plain)) {
        pasteText(grant, plain, false);
        return;
      }
      QTextDocument fragment;
      fragment.setBaseUrl(clipboardBase(html, mime, origin));
      fragment.setDefaultFont(document()->defaultFont());
      const bool asMarkdown = (markdownDefault || mode == Paste::Markdown) && !imageOnly;
      // Strip web styles before Qt turns CSS into semantic emphasis.
      if (asMarkdown) {
        if (!readClipboardHtml(fragment,Markdown::WebMarkup::project(html,Markdown::WebMarkup::Mode::Strip),plain))
          return pasteFallback();
      } else {
        if (!readClipboardHtml(fragment,normalizeClipboardHtml(html),plain)) return pasteFallback();
      }
      if (!acceptTableFragment(this, target, fragment))
        return;
      normalizeWebBody(fragment);
      normalizeWebLinks(fragment, !origin.isEmpty() || !fragment.baseUrl().isLocalFile());
      math.restore(fragment,document(),asMarkdown);
      // A screenshot of a table is not the image inside one of its cells.
      const auto preview=PasteFormulaKernel::pixels(webGrid,imageOnly) ? image : QImage();
      if (asMarkdown) {
        if (!preparePastedImages(grant, fragment, preview)) return;
        splitHeadingImages(&fragment);
        if (!pasteText(grant, Markdown::write(&fragment, true), true, true, &fragment) &&
            !EditorInput::emptyPaste(fragment))
          commitFragment(grant, fragment, false);
        return;
      }
      WebMeta::importColors(&fragment);
      for (auto *table : Markdown::tables(&fragment))
        Markdown::normalizeTable(table);
      if (!preparePastedImages(grant, fragment, preview)) return;
      if (EditorInput::emptyPaste(fragment))
        return pasteFallback();
      if (mode == Paste::Rich && !markdownDefault)
        return commitFragment(grant,fragment,true);
      commitPaste(grant, [&] {
        auto c = textCursor();
        // Use the destination's text style. Only the image reference and alt
        // text survive a paste from HTML into Markdown mode.
        auto format = Markdown::textFormat(c.charFormat());
        if (format.isImageFormat())
          format = QTextCharFormat();
        beginReplacement(c);
        for (auto b = fragment.begin(); b.isValid(); b = b.next()) {
          if (b != fragment.begin())
            c.insertBlock(Markdown::standardParagraphFormat(document()), format);
          for (auto it = b.begin(); !it.atEnd(); ++it) {
            const auto frag = it.fragment();
            const auto cf = frag.charFormat();
            if (!cf.isImageFormat()) {
              Formatting::insertProse(c,frag.text(),format);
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
        setTextCursor(c);
        finishPaste(pasteStart);
      });
      return;
    }
    if (!plain.isEmpty()) pasteText(grant, plain, mode == Paste::Markdown);
  }
  QString normalizeClipboardHtml(const QString &html) const {
    static const QRegularExpression sizeRule(
        R"((?<![a-zA-Z0-9_-])font-size\s*:\s*([0-9]+(?:\.[0-9]+)?)\s*(px|pt|em|rem|%)(?=[\s;!}]|$))",
        QRegularExpression::CaseInsensitiveOption);
    double baseSize = document()->defaultFont().pointSizeF() / ZoomMeta::factor(document());
    if (baseSize <= 0)
      baseSize = 11.0;
    return Markdown::WebMarkup::project(html,Markdown::WebMarkup::Mode::Scale,[&](QStringView css) {
      QString result;
      qsizetype last = 0;
      auto it = sizeRule.globalMatchView(css);
      Markdown::CssCursor state;
      qsizetype scanned=0;
      while (it.hasNext()) {
        const auto match = it.next();
        while (scanned<match.capturedStart()) state.advance(css[scanned++]);
        if (!state.eligible()) continue;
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
        result += css.mid(last, match.capturedStart() - last);
        result += QString("font-size:%1pt").arg(points, 0, 'g', 5);
        last = match.capturedEnd();
      }
      result += css.mid(last);
      return result;
    });
  }
  bool insertTextWithScriptFonts(const QString &text) {
    if (text.isEmpty())
      return false;
    auto c = textCursor();
    const auto f = inputFormat();
    const bool resolve = FontMeta::hasQueue(f) || FontMeta::usesFallback(f);
    if (Markdown::verbatim(c.block()) || f.fontFixedPitch() || (!resolve && !c.hasSelection()))
      return false;
    const auto anchor = c.anchor(), pos = c.position();
    beginReplacement(c);
    Formatting::insertProse(c,text,f);
    c.endEditBlock();
    if (anchor != pos)
      history.setUndoSelection(anchor, pos);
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
    else if (codeIsQuote(ch))
      *closing = ch;
    else
      return false;
    return true;
  }
  static bool codeIsQuote(QChar ch) {
    // Fence keys are literal payload except for the explicit exit
    // command in Editor. They are never auto-paired or skipped here.
    return ch == QLatin1Char('"') || ch == QLatin1Char('\'');
  }
  // Qt reveals a cursor synchronously. The edit has committed, but
  // the new line still has provisional metrics. Install only the logical
  // position here and let the caller reveal it after settling the lines.
  void placeLineCaret(const QTextCursor &cursor) {
    const auto hold = surface.keepTrack();
    setTextCursor(cursor);
  }
  bool handleCodeBlockKeyPress(QKeyEvent *event) {
    QTextCursor c = textCursor();
    auto *doc = document();
    if (!doc || !Markdown::code(c.block()))
      return false;
    const auto codeKeyIntent = inputRange.bind(c);
    const auto mods = event->modifiers() & ~Qt::KeypadModifier;
    if (mods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier))
      return false;
    const int key = event->key();
    const auto &unit=MonoMetrics::indentation();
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
      // Changing block margins can make Qt report damage from column zero.
      // Undo must use the user's original endpoints on every layout backend.
      const int anchor = c.anchor(), focus = c.position();
      const auto finishBreak = [&] {
        c.endEditBlock();
        history.setUndoSelection(anchor, focus);
        placeLineCaret(c);
      };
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
        finishBreak();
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
      finishBreak();
      return true;
    }

    if (key == Qt::Key_Backspace && !c.hasSelection()) {
      const QString line = c.block().text();
      const int p = c.positionInBlock();
      if (p > 0 && p < line.size()) {
        const QChar before = line.at(p - 1);
        const QChar after = line.at(p);
        QChar closing;
        const bool pair = codePairFor(before, &closing) && closing == after;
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
             ch == QLatin1Char('}') || codeIsQuote(ch)) &&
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

  // The table's closing marker is followed by a real paragraph, even
  // at EOF and between two tables. A move never appends a row.
  bool leaveTable(QTextTable *table) {
    if (!table || table->document()!=document()) return false;
    const int last=table->lastPosition();
    const int end=document()->characterCount()-1;
    if (!TypingKernel::canLand(last,end)) return false;
    const int at=int(TypingKernel::afterFrame(last,end));
    const auto destination=document()->findBlock(at);
    if (!destination.isValid() || destination.position()!=at || QTextCursor(destination).currentTable())
      return false;
    return Rendering::Viewpoint::locate(*this,QTextCursor(destination),Rendering::Landing::Reveal);
  }
  bool navigateAfter(const QTextCursor &from) {
    if (auto *table=from.currentTable()) return leaveTable(table);
    const auto start=from.block();
    if (!Markdown::code(start)) return false;
    const auto run=codeScroll.fences.span(start.blockNumber());
    auto edge=run.valid() ? document()->findBlockByNumber(run.end-1) : start;
    if (!Markdown::sameCodeBlock(start,edge)) edge=start;
    while (Markdown::sameCodeBlock(edge,edge.next())) edge=edge.next();
    const auto next=edge.next();
    if (!TypingKernel::needsStop(next.isValid(),Markdown::verbatim(next),Markdown::horizontalRule(next)))
      return Rendering::Viewpoint::locate(*this,QTextCursor(next),Rendering::Landing::Reveal);
    if (openCodeStop) openCodeStop(edge);
    return true;
  }

  void leaveCode(QTextBlock edge, bool before, bool removeEmptyLast = false) {
    if (!Markdown::code(edge))
      return;
    QTextCursor transaction(edge);
    if (removeEmptyLast) {
      if (isReadOnly() || before || edge.length() != 1 ||
          !Markdown::sameCodeBlock(edge, edge.previous()) || Markdown::sameCodeBlock(edge, edge.next()))
        return;
      transaction.beginEditBlock();
      transaction.deletePreviousChar();
      edge = transaction.block();
    }
    auto adjacent = [&] { return before ? edge.previous() : edge.next(); };
    while (Markdown::sameCodeBlock(edge, adjacent()))
      edge = adjacent();
    const auto outside = adjacent();
    const auto input = Formatting::storedProseFont(edge.blockFormat());
    auto *table = QTextCursor(edge).currentTable();
    const bool sameContainer = outside.isValid() && QTextCursor(outside).currentTable() == table &&
        (!table || table->cellAt(edge.position()) == table->cellAt(outside.position()));
    // After consuming a closing delimiter, a temporary stop outside
    // this container must never become part of the code transaction.
    if (!before && !table && outside.isValid() && (!sameContainer || Markdown::horizontalRule(outside)) && openCodeStop) {
      if (removeEmptyLast) transaction.endEditBlock();
      openCodeStop(edge);
      return;
    }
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
      if (!removeEmptyLast) transaction.beginEditBlock();
      if (before) {
        const auto codeFormat = edge.blockFormat();
        auto codeChar = Markdown::textFormat(target.blockCharFormat());
        codeChar.setFontFixedPitch(true);
        target.insertBlock(codeFormat, codeChar);
        target.movePosition(QTextCursor::PreviousBlock);
        target.setBlockFormat(plain);
        if (!table)
          target.setBlockCharFormat(input);
      } else {
        target.movePosition(QTextCursor::EndOfBlock);
        target.insertBlock(plain, input);
      }
    }
    if (!sameContainer || removeEmptyLast) {
      transaction.endEditBlock();
      reflowLayout();
    }
    setTextCursor(target);
    if (target.block().text().isEmpty() || Markdown::special(target.charFormat()))
      setCurrentCharFormat(Formatting::resumeProse(target, input));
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
      if (!before) return navigateAfter(c);
      leaveCode(b, true);
      return true;
    }
    if (Markdown::verbatim(b) || !currentCharFormat().fontFixedPitch() || !leaveInline)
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
      eraseText(c);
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
    const auto codeIntent = inputRange.bind(c);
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
  std::optional<QTextCharFormat> replacementFormat(const QTextCursor &c) const {
    return selectionIndex ? selectionIndex->replacementFormat(c) : Formatting::replacementFormat(c);
  }
  QTextCharFormat inputFormat() const {
    if (auto input = replacementFormat(textCursor()))
      return *input;
    return Formatting::insertionFormat(this);
  }
  bool selectedBodyLines(const QTextCursor &c) const {
    if (isReadOnly() || c.hasComplexSelection() || !c.hasSelection())
      return false;
    const auto first = document()->findBlock(c.selectionStart());
    const auto last = document()->findBlock(c.selectionEnd());
    if (selectionIndex && selectionIndex->current(c.document()))
      return first != last && selectionIndex->bodyLines(first.blockNumber(), last.blockNumber());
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
    const int fields = LayoutMeta::paragraphFields(target);
    const int joined = LayoutMeta::withTailSpacing(fields, LayoutMeta::paragraphFields(source));
    if (fields != joined)
      LayoutMeta::setParagraphFields(target, joined);
    if (source.boolProperty(BlockMeta::HardBreak))
      target.setProperty(BlockMeta::HardBreak, true);
    else
      target.clearProperty(BlockMeta::HardBreak);
    if (source.hasProperty(QTextFormat::BlockBottomMargin))
      target.setBottomMargin(source.bottomMargin());
    else
      target.clearProperty(QTextFormat::BlockBottomMargin);
  }
  // Query the selection before beginEditBlock increments Qt's revision.
  void beginReplacement(QTextCursor &c) {
    const bool joinLines = selectedBodyLines(c);
    c.beginEditBlock();
    if (!joinLines) {
      if (c.hasSelection())
        c.removeSelectedText();
      return;
    }
    const auto tail = document()->findBlock(c.selectionEnd()).blockFormat();
    c.removeSelectedText();
    auto merged = LayoutMeta::logicalSpacing(c.blockFormat());
    copySeparator(merged, tail);
    if (merged.lineHeight() <= 0)
      merged.setLineHeight(Markdown::DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
    if (merged != c.blockFormat())
      c.setBlockFormat(merged);
  }
  void insertBodyFragment(QTextDocument &fragment, bool rich) {
    auto c = textCursor();
    const int anchor = c.anchor(), position = c.position();
    const auto block = document()->findBlock(c.selectionStart());
    // The opening frame marker already separates the table from the
    // paragraph above. Replace just the destination's preceding newline
    // with that marker, leaving any earlier intentional blank lines intact.
    const bool joinTable = fragment.begin().length() == 1 && fragment.begin().next().isValid() &&
        QTextCursor(fragment.begin().next()).currentTable() && !c.hasComplexSelection() &&
        block.position() == c.selectionStart() && Markdown::bodyLine(block) &&
        block.previous().isValid() &&
        document()->characterAt(block.position()-1) == QChar::ParagraphSeparator;
    if (joinTable) {
      c.setPosition(c.selectionEnd());
      c.setPosition(block.position()-1, QTextCursor::KeepAnchor);
    }
    const auto intent = inputRange.bind(c, !automaticReading);
    const auto replacement = history.expectReplacement(c);
    const int pasteStart = c.selectionStart();
    // Split around structural owners before installing content. The
    // paragraph before a table is shared with its opening frame.
    const auto head=fragment.begin(), end=fragment.lastBlock();
    const bool standalone=!Markdown::bodyLine(head) || Markdown::verbatim(head);
    const bool terminal=!Markdown::bodyLine(end) || Markdown::verbatim(end);
    beginReplacement(c);
    if (standalone && !c.atBlockStart()) c.insertBlock();
    if (terminal && !c.atBlockEnd()) {
      const int edge=c.position();
      c.insertBlock(c.blockFormat(),c.blockCharFormat());
      c.setPosition(edge);
    }
    if (zoomFragment) zoomFragment(&fragment);
    const bool mergeFirst=!standalone && (!rich || joinTable || c.block().length()!=1 ||
                                          !Markdown::bodyLine(c.block()));
    const bool multiline = !joinTable && fragment.blockCount() > 1 && Markdown::bodyLine(c.block()) &&
                           Markdown::bodyLine(fragment.begin()) && Markdown::bodyLine(fragment.lastBlock());
    const auto tail = LayoutMeta::logicalSpacing(c.blockFormat());
    if (multiline) {
      auto first = tail;
      const auto incoming = fragment.begin().blockFormat();
      copySeparator(first, incoming);
      c.setBlockFormat(first);
    }
    c=Markdown::installContents(c,fragment,mergeFirst);
    if (joinTable) {
      QTextCursor first(document());
      first.setPosition(pasteStart + 1);
      if (auto *table = first.currentTable())
        table->setProperty("guidanceParagraphBefore", true);
    }
    if (multiline && Markdown::bodyLine(c.block())) {
      auto last = LayoutMeta::logicalSpacing(c.blockFormat());
      copySeparator(last, tail);
      if (last.lineHeight() <= 0)
        last.setLineHeight(Markdown::DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
      c.setBlockFormat(last);
    }
    c.endEditBlock();
    if (joinTable)
      history.setUndoSelection(anchor, position);
    setTextCursor(c);
    finishPaste(pasteStart);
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
  // Structural deletion is handled first. Clearing a proper rectangle
  // is a list of non-overlapping contents, not its bounding interval.
  bool clearCellSelection(QTextCursor c) {
    if (!c.hasComplexSelection() || isReadOnly() || c.document()!=document()) return false;
    const EditHistory::CellCuts plan(c);
    if (plan.cuts.isEmpty()) return true;
    const int anchor=c.anchor(),focus=c.position();
    const UndoHistory::SelectionScope selectionScope(&history,c);
    const auto granted=history.expectClear(plan);
    c.clearSelection();
    c.beginEditBlock();
    plan.erase(document());
    c.endEditBlock();
    history.setUndoSelection(anchor,focus);
    c.setPosition(plan.cuts.first().first);
    setTextCursor(c);
    finishLayout();
    return true;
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
    if (!CellSelectionKernel::axis(row,rows,table->rows()) ||
        !CellSelectionKernel::axis(col,cols,table->columns())) return false;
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
    // A structural removal is not a zero-width keystroke in the active
    // cell. Qt may report several disjoint deletions (one per row). Keep
    // the frame as the outer bound and record only actual notifications.
    if (!whole && beforeTableResize)
      beforeTableResize(table,target==TableRemoval::Rows,target==TableRemoval::Rows ? row : col,
                        target==TableRemoval::Rows ? -rows : -cols);
    QTextCursor extent(document());
    extent.setPosition(table->firstPosition()-1);
    extent.setPosition(table->lastPosition()+1, QTextCursor::KeepAnchor);
    const auto tableIntent = inputRange.bind(extent);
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
  static bool clearsOwner(const QTextCursor &range) {
    if (range.isNull() || !range.hasSelection()) return false;
    const auto row = range.document()->findBlock(range.selectionStart());
    return TypingKernel::clearsOwner(range.selectionStart(),range.selectionEnd(),
        range.document()->characterCount()-1,row.position(),row.position()+row.length()-1,
        Markdown::sourceLine(row),range.hasComplexSelection());
  }
  bool automaticDeletion(const QTextCursor &c) const {
    return automaticReading && c.hasSelection() && !c.hasComplexSelection() &&
           !Markdown::verbatim(c.block()) &&
           (c.block() == document()->findBlock(c.anchor()) || selectedBodyLines(c));
  }
  void eraseText(QTextCursor c, bool deferReveal = false) {
    if (isReadOnly() || c.isNull() || c.document()!=document() || !c.hasSelection()) return;
    const auto intent = inputRange.bind(c, !automaticReading);
    const auto original = textCursor();
    const int anchor = original.anchor(), position = original.position();
    const bool release = clearsOwner(c);
    auto input = replacementFormat(c);
    if (release && !input) {
      const auto first = document()->findBlock(c.selectionStart());
      const auto format = first.blockFormat();
      input = format.hasProperty(Formatting::ProseFont)
          ? Formatting::proseFont(Formatting::storedProseFont(format),first)
          : QTextCharFormat{};
    }
    beginReplacement(c);
    if (release && c.block().length()==1) {
      // QTextDocument preserves the block at the join and the character
      // format at the opposite edge. Clear both in this same undo step.
      if (Markdown::verbatim(c.block()) || Markdown::horizontalRule(c.block())) {
        auto plain = Markdown::standardParagraphFormat(document());
        if (!document()->isEmpty()) copySeparator(plain,c.blockFormat());
        c.setBlockFormat(plain);
      }
      if (!c.currentTable() || c.blockCharFormat().objectType()==QTextFormat::NoObject)
        c.setBlockCharFormat(*input);
    }
    if (automaticReading && !release && !c.hasSelection())
      Readings::annotate(c, readingLanguage(), Readings::Action::Typed, readingCategories());
    c.endEditBlock();
    history.setUndoSelection(anchor, position);
    if (input && !c.hasSelection())
      c.setCharFormat(*input);
    if (deferReveal) placeLineCaret(c);
    else setTextCursor(c);
    Q_ASSERT(!input || c.hasSelection() || currentCharFormat() == *input);
    if (!deferReveal) ensureCursorVisible();
  }
  void eraseAndLayout(const QTextCursor &range) {
    eraseText(range, true);
    finishLayout();
    ensureCursorVisible();
  }
  void cut() {
    auto c = textCursor();
    if (!c.hasSelection() || isReadOnly())
      return;
    const ClipboardInput::Target target(this);
    if (preferences().value("copyRichByDefault", true).toBool())
      copyRich();
    else
      copyPlain();
    if (!target.current()) return;
    if (clearCellSelection(c)) return;
    if (clearsOwner(c) || (!removeCodeBlock(c) && !removeWholeInline(c)))
      eraseText(c);
  }
  // A rule has no editable stop. Delete its own separator rather than
  // merging either neighbour into a block which still carries the rule.
  bool eraseAdjacentRule(QTextCursor c, bool back) {
    const auto here=c.block();
    if (!RuleKernel::reaches(back,c.atBlockStart(),c.atBlockEnd(),
                             Markdown::horizontalRule(here.previous()),
                             Markdown::horizontalRule(here.next()))) return false;
    const auto rule=back ? here.previous() : here.next();
    const auto following=rule.next();
    const int at=rule.position();
    if (!following.isValid() || QTextCursor(rule).currentTable() ||
        !RuleKernel::owned(at,document()->characterCount()-1,following.position(),
                           rule.length()==1,document()->characterAt(at)==QChar::ParagraphSeparator))
      return true;
    const auto survivor=following.blockFormat();
    const auto marker=QTextCursor(following).blockCharFormat();
    const int original=c.position();
    c.setPosition(at);
    c.setPosition(following.position(),QTextCursor::KeepAnchor);
    const auto intent=inputRange.bind(c);
    c.beginEditBlock();
    c.removeSelectedText();
    if (c.blockFormat()!=survivor) c.setBlockFormat(survivor);
    if (c.blockCharFormat()!=marker) c.setBlockCharFormat(marker);
    c.endEditBlock();
    history.setUndoSelection(original,original);
    if (!back) c.setPosition(original);
    placeLineCaret(surface.insertionStop(c,back));
    finishLayout();
    ensureCursorVisible();
    return true;
  }
  // An unselected deletion can own a paragraph separator but never a
  // table marker. Keep the following block's class when the left
  // paragraph is empty, even if Qt would otherwise unlist it first.
  bool eraseBlankBoundary(QTextCursor c, bool back) {
    if (isReadOnly() || c.hasSelection() || c.currentTable()) return false;
    if (eraseAdjacentRule(c,back)) return true;
    const auto block=c.block();
    const auto previous=block.previous();
    const auto empty=[](QTextBlock b) {
      return b.isValid() && b.length()==1 && Markdown::bodyLine(b) && !Markdown::sourceLine(b);
    };
    const bool afterFrame=c.atBlockStart() && previous.isValid() && QTextCursor(previous).currentTable();
    const bool beforeFrame=c.atBlockEnd() && block.next().isValid() && QTextCursor(block.next()).currentTable();
    const bool protectedLeft=afterFrame || (previous.isValid() && Markdown::horizontalRule(previous));
    int at=-1;
    if (back && c.atBlockStart() && empty(previous)) at=previous.position();
    else if (empty(block) && (!back || protectedLeft)) at=block.position();
    else if ((back && afterFrame) || (!back && beforeFrame)) return true;
    if (at<0) return false;
    // Qt reports a paragraph separator for its non-editable sentinel too.
    if (at>=document()->characterCount()-1 || document()->characterAt(at)!=QChar::ParagraphSeparator)
      return beforeFrame || protectedLeft;
    c.setPosition(at);
    c.setPosition(at+1,QTextCursor::KeepAnchor);
    eraseAndLayout(c);
    return true;
  }
  void keyPressEvent(QKeyEvent *event) override {
    const auto movement = event->key();
    QScopedValueRollback<bool> direction(movingBackward,
        movement == Qt::Key_Left || movement == Qt::Key_Up || movement == Qt::Key_PageUp);
    if (surface.windowed() && !event->matches(QKeySequence::SelectAll) && !event->matches(QKeySequence::Copy)) {
      const auto key = event->key();
      const auto cursor = textCursor();
      const auto resident = surface.visibleBlocks();
      const int n = cursor.blockNumber();
      const bool start = event->matches(QKeySequence::MoveToStartOfDocument) ||
                         event->matches(QKeySequence::SelectStartOfDocument);
      const bool end = event->matches(QKeySequence::MoveToEndOfDocument) ||
                       event->matches(QKeySequence::SelectEndOfDocument);
      if (start || end) {
        // The destination is known before layout. Publish that screen, then
        // let Qt move the active end and retain the logical selection anchor.
        QScopedValueRollback<bool> guard(changingWindow, true);
        if (!surface.seek(start ? 0 : verticalScrollBar()->maximum()))
          recoverWindow();
      } else if (key == Qt::Key_Left || key == Qt::Key_Right || key == Qt::Key_Up ||
                 key == Qt::Key_Down || key == Qt::Key_Home || key == Qt::Key_End ||
                 key == Qt::Key_PageUp || key == Qt::Key_PageDown) {
        // Native caret motion can use the installed lines, including a
        // line wrap or a paragraph boundary between resident neighbours.
        const bool byWord = event->modifiers() & Qt::ControlModifier;
        const bool previous = key == Qt::Key_Up || (key == Qt::Key_Left && (cursor.atBlockStart() || byWord));
        const bool next = key == Qt::Key_Down || (key == Qt::Key_Right && (cursor.atBlockEnd() || byWord));
        const bool collapse = cursor.hasSelection() && !(event->modifiers() & Qt::ShiftModifier);
        const bool page = key == Qt::Key_PageUp || key == Qt::Key_PageDown;
        if (page || !resident.contains(n) || (previous && n && !resident.contains(n-1)) ||
            (next && n+1 < document()->blockCount() && !resident.contains(n+1)) || collapse) {
          QScopedValueRollback<bool> moving(changingWindow, true);
          const bool left = key == Qt::Key_Left, right = key == Qt::Key_Right;
          const int target = collapse && (left || right)
              ? (left ? cursor.selectionStart() : cursor.selectionEnd()) : cursor.position();
          const int direction = previous || key == Qt::Key_PageUp ? -1 : next || key == Qt::Key_PageDown ? 1 : 0;
          if (!surface.prepareMotion(target, direction, page))
            recoverWindow();
        }
      } else if (!isReadOnly() && (EditorInput::editsAtCaret(key, !event->text().isEmpty()) ||
                 event->matches(QKeySequence::Paste) || event->matches(QKeySequence::Cut) ||
                 event->matches(QKeySequence::Undo) || event->matches(QKeySequence::Redo))) {
        // The selection is logical. Only a collapsed insertion point needs
        // geometry before the key is delivered.
        if (!resident.contains(n) && !cursor.hasSelection()) {
          QScopedValueRollback<bool> moving(changingWindow, true);
          if (!surface.prepareMotion(cursor.position(), 0, false))
            recoverWindow();
        }
      }
    }
    if (event->matches(QKeySequence::SelectAll)) {
      selectAllInContext();
      event->accept();
      return;
    }
    if (event->matches(QKeySequence::Copy)) {
      copy();
      event->accept();
      return;
    }
    const QTextCursor keyStart = textCursor();
    const UndoHistory::SelectionScope selectionScope(&history,keyStart);
    const int key = event->key();
    const auto keyMods = event->modifiers() & ~Qt::KeypadModifier;
    QScopeGuard finishKey([&, rows = document()->blockCount(), top = verticalScrollBar()->value()] {
      // A native scroll copies pixels from the previous layout. When
      // splitting or joining also moves the viewport, those pixels can
      // have stale baselines even above the exposed strip.
      if (rows != document()->blockCount() && top != verticalScrollBar()->value() && !surface.windowed())
        viewport()->update();
      const auto after = textCursor();
      if (surface.windowed() && after.position() != keyStart.position() &&
          (key == Qt::Key_Up || key == Qt::Key_Down || key == Qt::Key_PageUp || key == Qt::Key_PageDown ||
           key == Qt::Key_Left || key == Qt::Key_Right)) {
        const auto caret = surface.caret(after);
        if (!viewport()->rect().intersects(caret)) {
          const bool up = after.position() < keyStart.position();
          alignToViewportTop(after, up ? 0 : qMax(0, viewport()->height() - qMax(1, surface.rowStep(after.block()))));
        }
      }
      if (keyMods == Qt::NoModifier && key == Qt::Key_Right &&
          !after.hasSelection() && after.position() > keyStart.position() &&
          !wrapEndCaretRect(after).isEmpty()) {
        setUpstreamCursor(after.position());
      } else if ((key != Qt::Key_Shift && key != Qt::Key_Control &&
                  key != Qt::Key_Alt && key != Qt::Key_Meta && key != Qt::Key_AltGr) &&
                 (after.hasSelection() || after.position() != upstreamCursorPosition)) {
        setUpstreamCursor(-1);
      }
    });
    if (isReadOnly()) {
      QTextEdit::keyPressEvent(event);
      return;
    }
    const auto lineMods = event->modifiers() & ~Qt::KeypadModifier;
    if (lineMods == Qt::NoModifier &&
        (event->key() == Qt::Key_Left || event->key() == Qt::Key_Right) &&
        leaveCodeAtEdge(event->key() == Qt::Key_Left)) {
      event->accept();
      return;
    }
    if ((lineMods == Qt::NoModifier || lineMods == Qt::ControlModifier) &&
        (event->key() == Qt::Key_Backspace || event->key() == Qt::Key_Delete)) {
      auto c = textCursor();
      const bool back = event->key() == Qt::Key_Backspace;
      const bool word = lineMods==Qt::ControlModifier;
      // Select a character or word only inside an unprotected span.
      // PreviousWord can otherwise select the entire preceding frame.
      if (eraseBlankBoundary(c,back)) {
        event->accept();
        return;
      }
      if (!c.hasSelection() && !Markdown::code(c.block())) {
        const auto unit = word ? (back ? QTextCursor::PreviousWord : QTextCursor::NextWord)
                               : (back ? QTextCursor::PreviousCharacter : QTextCursor::NextCharacter);
        c.movePosition(unit,QTextCursor::KeepAnchor);
      }
      const bool release = clearsOwner(c);
      if (!release && textCursor().hasSelection() &&
          (removeTablePart(TableRemoval::Selection) || clearCellSelection(c) ||
           removeCodeBlock(textCursor()) || removeWholeInline(textCursor()))) {
        event->accept();
        return;
      }
      if (release || (!word && selectedBodyLines(c)) ||
          (automaticDeletion(c) || (textCursor().hasSelection() && replacementFormat(c)))) {
        eraseAndLayout(c);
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
    if ((ctrlOnly && event->key() == Qt::Key_V) || event->matches(QKeySequence::Paste)) {
      // Qt's default Shift+Insert scrolls to the selection even if the
      // user cancelled in insertFromMimeData. Share the Ctrl+V path.
      pasteMime(QApplication::clipboard()->mimeData(), defaultPasteMode());
      event->accept();
      return;
    }
    if (event->matches(QKeySequence::Cut)) {
      cut();
      return;
    }
    const bool lineBreak = event->key() == Qt::Key_Return ||
                           event->key() == Qt::Key_Enter;
    if (!textCursor().hasSelection() && currentCharFormat().isImageFormat() &&
        (lineBreak || !event->text().isEmpty()))
      setCurrentCharFormat(inputFormat());
    const auto handleMods = event->modifiers();
    if (Markdown::code(textCursor().block()) &&
        !(handleMods & (Qt::ControlModifier | Qt::AltModifier |
                        Qt::MetaModifier))) {
      if (handleCodeBlockKeyPress(event)) {
        const QTextBlock current = textCursor().block();
        applyMonoMetrics(current);
        if (current.previous().isValid())
          applyMonoMetrics(current.previous());
        if (lineBreak) ensureCursorVisible();
        event->accept();
        return;
      }
    }
    const auto textMods = event->modifiers();
    const bool plainInput = !lineBreak && !event->text().isEmpty() && event->text().front().isPrint() &&
        !(textMods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier));
    auto selected = textCursor();
    const bool erase = lineMods == Qt::NoModifier &&
                       (event->key() == Qt::Key_Backspace || event->key() == Qt::Key_Delete);
    if (erase && !selected.hasSelection())
      selected.movePosition(event->key() == Qt::Key_Backspace ? QTextCursor::PreviousCharacter :
                            QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
    const bool splitList = lineBreak && lineMods == Qt::NoModifier && !selected.hasSelection() &&
        selected.block().textList() && selected.block().length() > 1;
    const bool known = (surface.windowed() || splitList) && !automaticReading && !selected.hasComplexSelection() &&
        (erase ? selected.hasSelection() : plainInput || (lineBreak && !selected.hasSelection()));
    const auto typing = history.expectTyping(known ? selected.selectionStart() : -1,
                                             selected.selectionEnd()-selected.selectionStart());
    const auto intent = inputRange.bind(selected, (plainInput || erase || splitList) && !automaticReading);
    if (plainInput) {
      if (automaticReading && !Markdown::verbatim(textCursor().block())) {
        auto edit = textCursor();
        const int anchor = edit.anchor(), position = edit.position();
        edit.beginEditBlock();
        if (!insertTextWithScriptFonts(event->text()))
          QTextEdit::keyPressEvent(event);
        annotateCommit(event->text(),textCursor().position()-event->text().size());
        edit.endEditBlock();
        history.setUndoSelection(anchor, position);
        event->accept();
        return;
      }
      if (insertTextWithScriptFonts(event->text())) {
        if (!textCursor().block().layout()->formats().isEmpty())
          applyMonoMetrics(textCursor().block());
        event->accept();
        return;
      }
    }
    const bool exitInline = lineBreak && !Markdown::verbatim(textCursor().block()) &&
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
      const auto splitIntent = inputRange.bind(c, !automaticReading);
      const int anchor = c.anchor(), position = c.position();
      const auto indent = lineMods == Qt::NoModifier ? paragraphTabIndent(c) : QString();
      if (exitEmptyTabLine(c, indent)) {
        history.setUndoSelection(anchor, position);
        placeLineCaret(c);
        finishLayout();
        ensureCursorVisible();
        event->accept();
        return;
      }
      const auto indentFormat = indent.isEmpty() ? QTextCharFormat() : QTextCursor(c.block()).charFormat();
      beginReplacement(c);
      auto next = LayoutMeta::logicalSpacing(c.blockFormat());
      if (!next.hasProperty(QTextFormat::BlockBottomMargin))
        next.setBottomMargin(Markdown::paragraphGap(document()));
      auto current = next;
      // The anchor belongs to the original paragraph, not its formatting.
      if (c.atBlockStart() && !c.atBlockEnd())
        current.clearProperty(BlockMeta::Anchors);
      else
        next.clearProperty(BlockMeta::Anchors);
      current.clearProperty(BlockMeta::HardBreak);
      if (c.block().length() == 1)
        current.setProperty(BlockMeta::EmptyParagraph, true);
      auto input = currentCharFormat();
      if (Markdown::sourceLine(c.block()) && c.atBlockEnd()) {
        current.setProperty(BlockMeta::HardBreak, true);
        next = Markdown::standardParagraphFormat(document());
        copySeparator(next, c.blockFormat());
        input = {};
      }
      if (Markdown::special(input))
        input = QTextCharFormat();
      c.setBlockFormat(current);
      c.insertBlock(next, input);
      if (!indent.isEmpty())
        c.insertText(indent, indentFormat);
      for (auto emptyBlock : {c.block(), c.block().previous()}) {
        if (emptyBlock.isValid() && emptyBlock.length() == 1 &&
            Markdown::bodyLine(emptyBlock)) {
          auto empty = emptyBlock.blockFormat();
          empty.setProperty(BlockMeta::EmptyParagraph, true);
          QTextCursor(emptyBlock).setBlockFormat(empty);
        }
      }
      if (automaticReading) {
        auto seam = c;
        // QTextCursor follows insertions. The original directed endpoints
        // retain the pre-split position even when the selection was empty.
        seam.setPosition(qMin(anchor, position), QTextCursor::KeepAnchor);
        Readings::annotate(seam, readingLanguage(), Readings::Action::Typed, readingCategories());
      }
      c.endEditBlock();
      history.setUndoSelection(anchor, position);
      placeLineCaret(c);
      setCurrentCharFormat(input);
      event->accept();
    } else {
      const auto previous = textCursor().block();
      const bool deleting = event->key() == Qt::Key_Backspace || event->key() == Qt::Key_Delete;
      auto removed = textCursor();
      if (deleting && !removed.hasSelection())
        removed.movePosition(event->key() == Qt::Key_Backspace ? QTextCursor::PreviousCharacter :
                             QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      const auto input = deleting ? replacementFormat(removed) : std::nullopt;
      // Qt adjusts the task marker before inserting its separator. Keep
      // that formatting and the split inside the same user command.
      const bool taskSplit = surface.windowed() && lineBreak && previous.textList();
      if (taskSplit)
        removed.beginEditBlock();
      if (plainInput && !overwriteMode())
        history.applyText(selected,event->text(),[&]{ QTextEdit::keyPressEvent(event); });
      else
        QTextEdit::keyPressEvent(event);
      if (taskSplit)
        removed.endEditBlock();
      if (input && previous == textCursor().block() && previous.length() == 1 && !textCursor().hasSelection())
        setCurrentCharFormat(*input);
    }
    if (exitInline && currentCharFormat().fontFixedPitch())
      leaveInline();
    if (lineBreak && !Markdown::verbatim(textCursor().block())) {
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
      enforceListMarkerFonts(dirtyFirst.isValid() ? textCursor().block() : QTextBlock());
    {
      const QTextBlock current = textCursor().block();
      applyMonoMetrics(current);
      if (lineBreak && current.previous().isValid())
        applyMonoMetrics(current.previous());
    }
    // A queued paint can beat the zero timer. Finish the line metrics
    // before revealing the caret, including native splits and joins.
    if (lineBreak || (erase && layoutTimer.isActive())) {
      finishLayout();
      ensureCursorVisible();
    }
  }
  double compositionPoints(const QTextCharFormat &f) const {
    const auto block=textCursor().block();
    const auto marker=QTextCursor(block).blockCharFormat();
    const auto standard=Prose::Style::defaultPoints(document()) *
                       guidanceHeadingScale(block.blockFormat().headingLevel());
    const auto blockPoints=Prose::Style(marker).points(standard);
    // Use logical points before applying this window's zoom. The fitted
    // CJK face at the caret may have both a smaller size and extra spacing.
    return Prose::Style(f).points(blockPoints)*surface.displayZoom();
  }
  std::optional<MonoMetrics::Metrics> compositionGrid(const QTextCharFormat &f) const {
    const auto block=textCursor().block();
    if (!Markdown::verbatim(block) && (!f.fontFixedPitch() || f.isImageFormat())) return {};
    const auto marker=QTextCursor(block).blockCharFormat();
    const auto family=MonoMeta::family(f,MonoMeta::family(marker,codeFontFamily()));
    return MonoMetrics::get(family,compositionPoints(f));
  }
  QTextCharFormat inputFontFormat(const QTextCharFormat &f,bool western) const {
    auto font = MonoMetrics::insertionFace(f, document()->defaultFont());
    font.setFontPointSize(compositionPoints(f));
    if (Markdown::supportsScriptFont(f)) {
      if (FontMeta::hasQueue(f) || FontMeta::usesFallback(f)) {
        const auto fonts = ScriptFonts::defaults(document()->defaultFont()).forFormat(f);
        const auto families = fonts.families(western);
        if (!families.isEmpty())
          font.setFontFamilies(families);
      }
    }
    return font;
  }
  QTextCharFormat caretFontFormat() const {
    const auto f=inputFormat();
    const auto grid=compositionGrid(f);
    return grid ? MonoMetrics::candidate({},*grid,f) : inputFontFormat(f,true);
  }
  QFont inputMethodFont(const QFont &native) const override {
    const auto format=caretFontFormat();
    return format.hasProperty(QTextFormat::FontFamilies) ? format.font().resolve(native) : native;
  }
  void updateRubyBoundary() {
    if (!textCursor().hasSelection() && currentCharFormat().hasProperty(Ruby::Reading)) {
      const auto input = inputFormat();
      if (!input.hasProperty(Ruby::Reading))
        setCurrentCharFormat(input);
    }
  }
  // Preedit can dirty the complete heading and its following list. Qt's
  // layout formats are transient and never belong in the undo mirror.
  // The scope excludes joins, real commits, and script-font updates.
  void deliverInputMethod(QInputMethodEvent *event) {
    preeditCaret = EditorInput::compositionCursor(*event);
    caretTimer.stop();
    caretOn = true;
    const auto transient = history.preeditScope(surface.windowed() && !textCursor().hasSelection() &&
        event->commitString().isEmpty() && !event->replacementLength());
    QTextEdit::inputMethodEvent(event);
  }
  ResizeAnchor compositionView;
  int compositionTrack = 0;
  void inputMethodEvent(QInputMethodEvent *event) override {
    if (isReadOnly())
      return;
    const auto logical = inputCursor();
    const auto plan = EditorInput::inputPlan(logical,*event);
    if (!plan) return event->ignore();
    auto replacement = textCursor();
    const bool committing = !event->commitString().isEmpty() || event->replacementLength() > 0;
    const bool starting = replacement.hasSelection() && !committing && !event->preeditString().isEmpty();
    if (surface.windowed()) {
      if (starting) {
        compositionView.cursor = {};
        compositionView.capture(this, contentOrigin());
        compositionTrack = verticalScrollBar()->value();
      }
      // Only the insertion point needs live lines. Neither the far end
      // nor the paragraphs between the two ends need to be materialized.
      QScopedValueRollback<bool> moving(changingWindow, true);
      if (!surface.prepareMotion(replacement.selectionStart(), 0, false))
        recoverWindow();
    }
    const MonoMetrics::CompositionRows affected(replacement,*event);
    const bool composing = surface.windowed() && affected.active();
    // Source, body and overlays share the logical selection transition.
    // The body additionally pins its viewport and restores typing style.
    using Step = EditorInput::Composition::Step;
    const auto preview=compositionSelection.preview(!committing && !event->preeditString().isEmpty());
    const auto step = compositionSelection.advance(replacement,committing,!event->preeditString().isEmpty());
    if (step==Step::Commit) {
      QInputMethodEvent clear;
      {
        QScopedValueRollback<bool> clearing(history.automatic, true);
        deliverInputMethod(&clear);
      }
      compositionView.cursor = {};
      setTextCursor(replacement);
    } else if (step==Step::Cancel) {
      QScopedValueRollback<bool> clearing(history.automatic, true);
      QScopedValueRollback<bool> moving(changingWindow, true);
      deliverInputMethod(event);
      if (!surface.windowed()) affected.visit(textCursor().block(),[this](const QTextBlock &b) {
        applyMonoMetrics(b);
      });
      const bool refreshed = !surface.windowed() ||
          surface.refreshComposition(document()->findBlock(replacement.selectionStart()).blockNumber());
      setTextCursor(replacement);
      if (surface.windowed() && (!refreshed || !(compositionView.cursor.isNull()
          ? surface.seek(0) : surface.pin(compositionView.cursor.position(), compositionView.y, compositionTrack))))
        recoverWindow();
      compositionView.cursor = {};
      viewport()->update();
      return;
    }
    auto input = replacementFormat(logical);
    if (committing && event->commitString().isEmpty() && event->preeditString().isEmpty() &&
        !plan->separate()) {
      auto range = logical;
      range.setPosition(plan->firstCut());
      range.setPosition(plan->endCut(),QTextCursor::KeepAnchor);
      if (clearsOwner(range)) {
        eraseAndLayout(range);
        event->accept();
        return;
      }
    }
    if (step==Step::Start) {
      if (input) replacement.setCharFormat(*input);
      setTextCursor(replacement);
    }
    if (!replacement.hasSelection() && plan->erased()) {
      auto range = replacement;
      range.setPosition(plan->target());
      range.setPosition(plan->target()+plan->erased(), QTextCursor::KeepAnchor);
      input = replacementFormat(range);
      if (input)
        setCurrentCharFormat(*input);
    }
    updateRubyBoundary();
    if (!replacement.hasSelection() && currentCharFormat().isImageFormat() &&
        (!event->preeditString().isEmpty() || !event->commitString().isEmpty()))
      setCurrentCharFormat(inputFormat());
    // Updating a composition marks the entire block dirty in Qt even
    // though no document text or line-height preference has changed.
    const bool preeditOnly = !committing;
    const bool annotate = automaticReading && committing &&
                          !Markdown::verbatim(replacement.block());
    const bool linear = committing && !annotate && !logical.hasComplexSelection();
    const UndoHistory::SelectionScope selectionScope(&history,logical);
    const auto insertion = history.expectTyping(surface.windowed() && linear ? plan->firstCut() : -1,
        plan->endCut()-plan->firstCut());
    const auto intent = inputRange.bindCommit(*plan,linear);
    QScopedValueRollback<bool> preedit(history.automatic, history.automatic || preeditOnly);
    const bool join = (committing || !event->preeditString().isEmpty()) &&
        ((input && replacement.hasSelection()) || selectedBodyLines(replacement));
    const int anchor = replacement.anchor(), position = replacement.position();
    // During a compound edit Qt can scroll between removal and insertion.
    // Its revision is already new, but contentsChange has not published the
    // splice yet. Never seek against that intermediate document.
    QScopedValueRollback<bool> editing(changingWindow, changingWindow || (surface.windowed() && join));
    if (annotate && !join)
      replacement.beginEditBlock();
    if (join) {
      beginReplacement(replacement);
      // The live cursor follows the removed selection automatically. Calling
      // setTextCursor here would scroll to a line Qt has not reshaped yet.
      if (input && !textCursor().hasSelection())
        setCurrentCharFormat(*input);
    }
    const auto preeditText = event->preeditString();
    QList<QInputMethodEvent::Attribute> attrs;
    if (!preeditText.isEmpty()) {
      const auto base=inputFormat();
      if (const auto grid=compositionGrid(base)) {
        attrs=MonoMetrics::preedit(*event,*grid,base);
      } else {
        const auto latin = inputFontFormat(base,true);
        const auto primary = inputFontFormat(base,false);
        const auto spans = MonoMetrics::preeditSpans(*event, attrs);
        Formatting::scriptRuns(preeditText, 0, preeditText.size(), [&](int i, int j, bool western) {
          while (i < j) {
            auto format = spans.at(i);
            int end = i + 1;
            while (end < j && spans.at(end) == format) ++end;
            format = MonoMetrics::marked(western ? latin : primary, format);
            attrs.append({QInputMethodEvent::TextFormat, i, end - i, format});
            i = end;
          }
        });
      }
    }
    if (attrs.isEmpty()) {
      if (linear && !join && !plan->separate() && event->replacementStart()==0 &&
          event->replacementLength()==0)
        history.applyText(logical,event->commitString(),[&]{ deliverInputMethod(event); });
      else
        deliverInputMethod(event);
    } else {
      QInputMethodEvent composition(event->preeditString(), attrs);
      composition.setCommitString(event->commitString(), event->replacementStart(),
                                  event->replacementLength());
      deliverInputMethod(&composition);
      event->setAccepted(composition.isAccepted());
    }
    if (annotate) {
      annotateCommit(event->commitString(),plan->target());
      if (plan->separate()) {
        // A replacement may also remove the original selection away from
        // the IME target. Revisit that join without claiming the text between.
        const auto seam = plan->start() + (plan->target() < plan->start()
            ? event->commitString().size() - plan->erased() : 0);
        annotateCommit({},seam);
      }
    }
    if (join || annotate)
      replacement.endEditBlock();
    if (join && surface.windowed()) {
      // Resolve the surviving caret once the edit has a stable revision.
      if (!surface.prepareMotion(textCursor().position(), 0, false))
        recoverWindow();
      else
        ensureCursorVisible();
    }
    if (annotate || join)
      history.setUndoSelection(anchor, position);
    if (!event->commitString().isEmpty() && afterInput)
      afterInput(textCursor().block());
    if (affected.active() && !surface.windowed()) {
      affected.visit(textCursor().block(),[this](const QTextBlock &b) { applyMonoMetrics(b); });
    } else {
      applyMonoMetrics(textCursor().block());
    }
    const bool refresh = composing && surface.windowed();
    QScopedValueRollback<bool> moving(changingWindow, changingWindow || refresh);
    if (!surface.finishComposition(composing, [this](int first, int last) { alignEditedLines(first, last); }))
      recoverWindow();
    if (refresh)
      viewport()->update();
  }
  void addImageFileActions(QMenu &menu, const QString &path) {
    menu.addAction("打开图片", this, [this, path] { imageFiles.openDefault(path); });
    menu.addAction("打开方式", this, [this, path] {
      imageFiles.watch(path);
      ImageFiles::openWith(this, path);
    });
    menu.addAction("打开所在目录", this, [path] {
      DesktopLaunch::open(QUrl::fromLocalFile(QFileInfo(path).absolutePath()));
    });
  }
  void contextMenuEvent(QContextMenuEvent *event) override {
    QMenu menu(this);
    if (linkMenu) {
      auto hit = cursorForPosition(event->pos());
      // Qt returns the nearest caret, including the one after a word when
      // the right half of its last glyph is clicked.
      if (event->reason() == QContextMenuEvent::Keyboard)
        hit.setPosition(textCursor().selectionStart());
      else if (!hit.atBlockStart() && event->pos().x() < cursorRect(hit).left() && !hit.block().text().isRightToLeft())
        hit.movePosition(QTextCursor::PreviousCharacter);
      if (linkMenu)
        linkMenu(menu, hit.position(), event->reason() == QContextMenuEvent::Keyboard
                                      ? hit.charFormat().anchorHref() : anchorAt(event->pos()));
    }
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
    if (readingMenu && !isReadOnly() && !pureMarkdown && !textOnly())
      readingMenu(menu, event->pos());
    menu.addAction("格式化为 Markdown", this, [this] { formatAsMarkdown(); })
        ->setEnabled(hasSelection && !isReadOnly() && !textOnly() && bool(formatAsMarkdown));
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
          QApplication::clipboard()->setMimeData(selectionMime(true, CopyTarget::Picture));
        });
        if (!FormulaMeta::isFormula(ic.charFormat())) {
          if (!isReadOnly() && editPicture)
            menu.addAction("编辑图片", this, [this, ic] { editPicture(ic); });
          const auto filePath = ImageFiles::localPath(document()->baseUrl(), name);
          if (QFileInfo(filePath).isFile())
            addImageFileActions(menu, filePath);
        }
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
    pasteMime(data, defaultPasteMode());
  }
  void dropEvent(QDropEvent *event) override {
    QDragLeaveEvent leave;
    QTextEdit::dragLeaveEvent(&leave);
    const auto mode=defaultPasteMode();
    ClipboardInput::Drop::deliver(this,event,inputRange,
        [&](const QTextCursor &target) { return acceptsTableMime(event->mimeData(),mode,target); },
        [&](ClipboardInput::Delivery *receipt) { pasteMime(event->mimeData(),mode,{},receipt); },
        [&](int a,int b) { history.setUndoSelection(a,b); });
  }
  bool pasteImageFiles(const QList<QUrl> &urls) {
    auto c = textCursor();
    if (Markdown::verbatim(c.block()))
      return false;
    bool handled = false;
    const auto imageIntent = inputRange.bind(c);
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
  void refreshFormulaResources(const Rendering::viewpoint::Frame &frame) {
    auto *doc = document();
    if (!doc)
      return;
    if (doc->property("guidanceFormulaResourcesDirty").toBool())
      doc->setProperty("guidanceFormulaResourcesDirty", false);
    bool changed = false;
    for (const auto &row : frame.rows) {
      const auto b = doc->findBlockByNumber(row.number);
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
  QRectF formulaFrame(int pos, const QTextImageFormat &authored) const {
    if (!surface.windowed())
      return displayedFormulaFrame(pos, authored);
    // Logical image sizes do not include wrapping-dependent baseline pads
    // or the current view zoom. A hidden row has no screen geometry.
    QTextCursor at(document());
    at.setPosition(pos);
    at.setPosition(pos + 1, QTextCursor::KeepAnchor);
    const auto shown = surface.displayFormat(at);
    return FormulaMeta::isFormula(shown) ? displayedFormulaFrame(pos, shown.toImageFormat()) : QRectF();
  }
  QRectF displayedFormulaFrame(int pos, const QTextImageFormat &img) const {
    QTextCursor cursor(document());
    cursor.setPosition(pos);
    const auto object = surface.lineBox(cursor, 1);
    if (object.number < 0) return {};
    QRectF frame(object.bounds.topLeft(), QSizeF(img.width(), img.height()));
    const auto *lines=Rendering::ViewportLayout::visualLines(cursor.block());
    if (!lines || object.number>=lines->lineCount()) return {};
    const auto line=lines->lineAt(object.number);
    if (line.isValid() && !FormulaMeta::formulaOnlyLine(cursor.block(), line))
      frame.translate(0, object.ascent - FormulaMeta::baselineFromTop(img, object.ascent));
    return frame;
  }
  void drawFormulaVectorOverlay(QPainter &painter, const QRegion &dirty, const Rendering::viewpoint::Frame &view) {
    auto *doc = document();
    for (const auto &row : view.rows) {
      const auto snapshot = surface.read(view, row.number);
      if (!snapshot) continue;
      for (const auto &object : snapshot->objects()) {
        const auto &cf = object.format;
        if (!FormulaMeta::isFormula(cf)) continue;
        const auto img = cf.toImageFormat();
        for (int pos = object.position; pos < object.position + object.length; ++pos) {
          const auto frame = displayedFormulaFrame(pos, img);
          if (!dirty.intersects(frame.toAlignedRect()))
            continue;
          const auto tex = FormulaMeta::typeset(cf);
          const auto ink = Formula::inkColor(cf, palette());
          if (Formula::pending(doc, tex, cf.boolProperty(FormulaMeta::Display)) ||
              !Formula::paintFormulaVector(doc, cf, &painter, frame, ink)) {
            painter.save();
            auto font = doc->defaultFont();
            font.setPointSizeF(FormulaMeta::displayFontSize(cf, ZoomMeta::factor(doc)));
            painter.setFont(font);
            painter.setPen(ink);
            // A pending TeX preview has no confirmed advance. Keep it inside
            // its published cell without caching the provisional width.
            auto preview = frame;
            QTextCursor at(doc);
            at.setPosition(pos);
            if (auto *table = at.currentTable()) {
              const auto grid = surface.tableGeometry(table);
              const auto room = grid.cellWidth(table->cellAt(pos), grid.columns, grid.format.cellPadding(), 0);
              preview.setWidth(qMin(room, frame.width()));
            }
            painter.drawText(preview, Qt::AlignVCenter | Qt::TextSingleLine, tex);
            painter.restore();
          }
        }
      }
    }
  }

  // Document coordinates, so the same marks follow native viewport scrolling.
  // One segment per visual line, using the final justified/ruby advances.
  QList<QRectF> dictionaryInk() const {
    QList<QRectF> ink;
    if (lookupLength <= 0 || lookupStart < 0 || !document()->isLayoutEnabled())
      return ink;
    const auto b = document()->findBlock(lookupStart);
    if (!b.isValid() || lookupStart + lookupLength >= b.position() + b.length())
      return ink;
    const auto origin = document()->documentLayout()->blockBoundingRect(b).topLeft();
    const auto *layout=Rendering::ViewportLayout::visualLines(b);
    if (!layout || !layout->preeditAreaText().isEmpty())
      return ink;
    const int from = lookupStart - b.position(), to = from + lookupLength;
    auto line = layout->lineForTextPosition(from);
    while (line.isValid() && line.textStart() < to) {
      const int begin = qMax(from, line.textStart());
      const int end = qMin(to, line.textStart() + line.textLength());
      const auto x1 = origin.x() + line.cursorToX(begin);
      const auto x2 = origin.x() + line.cursorToX(end);
      const auto thickness = qMax(1.0, line.ascent() / 14);
      const auto y = origin.y() + line.y() + line.ascent() + line.descent() * .5;
      ink.append(QRectF(qMin(x1, x2), y, qAbs(x2 - x1), thickness));
      const int next = line.lineNumber() + 1;
      if (end >= to || next >= layout->lineCount())
        break;
      line = layout->lineAt(next);
    }
    return ink;
  }
  // Round outwards for repainting only, including the snapped edge.
  QRegion updateDictionaryInk() {
    const auto next = dictionaryInk();
    if (next == lookupInk)
      return {};
    QRegion damage;
    for (const auto &mark : lookupInk + next)
      damage += mark.toAlignedRect().adjusted(-1, -1, 1, 1);
    lookupInk = next;
    return damage.translated(-documentOffset());
  }
  void setDictionaryMatch(int start = -1, int length = 0) {
    if (lookupStart == start && lookupLength == length)
      return;
    lookupStart = start;
    lookupLength = length;
    viewport()->update(updateDictionaryInk());
  }
  void drawDictionaryUnderline(QPainter &painter, const QRegion &dirty) {
    if (!lookupLength)
      return;
    const auto offset = documentOffset();
    const auto pending = updateDictionaryInk().subtracted(dirty);
    if (!pending.isEmpty())
      viewport()->update(pending);
    for (const auto &mark : std::as_const(lookupInk))
      MonoMetrics::fillHorizontalLine(painter, mark.translated(-offset), palette().highlight());
  }

  void drawCodeNumbers(QPainter &p, const Rendering::viewpoint::Frame &frame) {
    const int gutter = surface.windowed() ? displayGutter() : codeGutter;
    if (!gutter)
      return;
    p.setFont(codeNumberFont());
    p.setPen(QColor("#677586"));
    const bool numbers = preferences().value("codeLineNumbers", false).toBool();
    for (const auto &row : frame.rows) {
      const auto b = document()->findBlockByNumber(row.number);
      if (!RenderKernel::showGutter(Markdown::sourceLine(b), numbers, Markdown::code(b)))
        continue;
      const auto run = codeScroll.fences.span(b.blockNumber());
      if (!run.valid()) continue;
      const int n = b.blockNumber() - run.first + 1;
      const auto rect=row.firstLine.translated(-frame.offset);
      if (rect.height() <= 0 || rect.bottom() < 0 || rect.top() >= viewport()->height())
        continue;
      p.drawText(QRectF(rect.left() - gutter, rect.top(), gutter - 8, rect.height()),
                 Qt::AlignRight | Qt::AlignVCenter, Markdown::sourceLine(b) ? QStringLiteral("E") : QString::number(n));
    }
  }
  QPoint documentOffset() const { return surface.offset(); }
  void refreshReading(const QTextBlock &block) {
    if (surface.windowed()) {
      QScopedValueRollback<bool> moving(changingWindow, true);
      surface.refreshComposition(block.blockNumber());
      viewport()->update();
    } else if (QTextCursor(block).currentTable()) {
      reflowLayout();
    } else {
      QScopedValueRollback<bool> automatic(history.automatic, true);
      stabilizeBodyLines(block, block.next());
    }
  }
  QTextCursor readingAt(const QPointF &pos) const {
    if (!hasRuby || isReadOnly() || pureMarkdown || !viewport()->rect().contains(pos.toPoint()))
      return {};
    return surface.readingAt(pos + documentOffset());
  }
  void paintEvent(QPaintEvent *event) override {
    LayoutTrace::Timer paintTime(&LayoutTrace::Sample::paint);
    if (surface.windowed()) {
      if (changingWindow)
        return;
      auto *layout = static_cast<Rendering::ViewportLayout *>(document()->documentLayout());
      if (!layout->current() || layout->scroll() != verticalScrollBar()->value()) {
        QScopedValueRollback<bool> guard(changingWindow, true);
        if (!surface.seek(verticalScrollBar()->value()) && !recoverWindow()) return;
      }
    } else if (!reflowing && spacedAt != verticalScrollBar()->value()) {
      layoutVisibleLines();
    }
    const auto frame = surface.prepare();
    // 缩放、字体改变和重新排版可能露出新段落而不产生任何滚动事件。
    // 这里只通知实际行范围；读文本和更新诊断必须在绘制完成后进行。
    if (surface.windowed()) codeScroll.finishWindow(frame.blocks.first, frame.blocks.end);
    if (mayHaveObjects)
      refreshFormulaResources(frame);
    const auto c = textCursor();
    const bool active = hasFocus() && !isReadOnly() && !c.hasSelection() && frame.row(c.blockNumber());
    const bool composing = active && !c.block().layout()->preeditAreaText().isEmpty();
    const bool block = active && !composing && cursorWidth() > 1;
    const bool thin = active && !composing && cursorWidth() == 1;
    // Qt damages only its native text box when focus moves to a child.
    // Track the actual overlay, including ruby, leading and wrap affinity.
    const QRect next = composing && preeditCaret != -1
        ? inputMethodQuery(Qt::ImCursorRectangle).toRectF().toAlignedRect()
        : block ? blockCaretRect() : thin ? cursorRect(c) : QRect();
    if (next != caretBounds) {
      const auto dirty = Rendering::canvasDamage(QRegion(caretBounds) | next).subtracted(event->region());
      caretBounds = next;
      if (!dirty.isEmpty())
        viewport()->update(dirty);
    }
    const bool customCaret = !composing && !caretBounds.isEmpty();
    const auto damage = Rendering::canvasDamage(event->region());
    surface.present(frame, [&] {
      if (!frame.codeShades.isEmpty())
        MonoMetrics::drawCodeUnderlay(viewport(), frame, damage);
      // Switching painters for composition also moves existing glyphs on
      // fractional displays. Let the same layout draw the IME's own caret.
      MonoMetrics::drawRichText(this, damage.boundingRect(), frame, composing && caretOn ? preeditCaret : -1);
    }, [&] { paintOverlays(damage, frame, customCaret, block); });
    if (auto *trace = LayoutTrace::current; trace && !trace->firstPaint &&
        trace->event.isValid() && surface.current(frame))
      trace->firstPaint = trace->event.nsecsElapsed();
  }
  void paintOverlays(const QRegion &damage, const Rendering::viewpoint::Frame &frame, bool customCaret, bool block) {
    // The same blink phase covers the native composition caret.
    const int interval = QApplication::cursorFlashTime() / 2;
    if (caretBounds.isEmpty() || interval <= 0) {
      caretTimer.stop();
      caretOn = true;
    } else if (!caretTimer.isActive() || caretTimer.interval() != interval) {
      caretTimer.start(interval);
    }
    using Layer = Rendering::Overlay::Layer;
    using Rendering::pass;
    QRegion selected;
    QPainter painter(viewport());
    Rendering::alignCanvas(painter);
    Rendering::compose(painter, damage,
        pass<Layer::Typography>([&](QPainter &p) {
          // Plain body text has no fixed-pitch CJK runs to redraw.
          // Keep the native caret clip for decorations and always
          // construct selection geometry, even on plain paragraphs.
          if (preeditCaret!=-1 || !frame.selection.ordered().empty() || !frame.decorations.isEmpty() ||
              !selectionIndex || !selectionIndex->current(document()) ||
              selectionIndex->any(Logical::Summary::Inline | Logical::Summary::Fence | Logical::Summary::NonBody))
            selected = MonoMetrics::centerVisible(this, p, frame, damage, !customCaret);
          if (!frame.decorations.isEmpty()) {
            p.setRenderHint(QPainter::Antialiasing);
            p.translate(-frame.offset);
            for (const auto &stroke : frame.decorations) {
              p.setPen(QPen(stroke.ink, stroke.weight, Qt::SolidLine, Qt::FlatCap));
              p.drawLine(stroke.line);
            }
          }
        }),
        pass<Layer::CodeNumbers>([&](QPainter &p) { drawCodeNumbers(p, frame); }),
        pass<Layer::Ruby>([&](QPainter &p) {
          if (!hasRuby)
            return;
          p.translate(-frame.offset);
          // Wide readings replace the native base glyph. Locate them by
          // visible rows, independently of the narrow caret damage clip.
          surface.drawReadings(p, frame);
        }),
        pass<Layer::FormulaVector>([&](QPainter &p) {
          if (mayHaveObjects)
            drawFormulaVectorOverlay(p, damage, frame);
        }),
        pass<Layer::DictionaryUnderline>([&](QPainter &p) { drawDictionaryUnderline(p, damage); }),
        pass<Layer::Selection>([&](QPainter &p) {
          MonoMetrics::paintSelection(this, p, selected);
        }),
        pass<Layer::Caret>([&](QPainter &p) {
          if (!customCaret || !caretOn)
            return;
          if (block)
            MonoMetrics::invertSelection(p, caretBounds);
          else {
            // A logical pixel may cover two columns on a scaled screen.
            // Snap both edges of the insertion bar to one physical pixel.
            const auto device = p.deviceTransform();
            const auto x = device.map(QPointF(caretBounds.topLeft())).x();
            QRectF bar(caretBounds);
            bar.translate((qRound(x) - x) / device.m11(), 0);
            bar.setWidth(1 / device.m11());
            p.fillRect(bar, palette().text());
          }
        }),
        pass<Layer::ImageHandles>([&](QPainter &p) { drawImageHandles(p); }));
  }
  void drawImageHandles(QPainter &painter) {
    if (!canResizeImage(selectedImage))
      return;
    QRect rect;
    if (!imageRectFor(selectedImage, &rect))
      return;
    const QColor color = palette().highlight().color();
    // Paint a one-logical-pixel border inside the hit rectangle. At a
    // fractional device scale the two edge pixels share its coverage.
    painter.setRenderHint(QPainter::Antialiasing);
    painter.setPen(Qt::NoPen);
    painter.setBrush(color);
    QPainterPath outline;
    outline.addRect(QRectF(rect));
    if (rect.width() > 2 && rect.height() > 2)
      outline.addRect(QRectF(rect).adjusted(1, 1, -1, -1));
    painter.drawPath(outline);
    for (const QPoint &corner :
         {rect.topLeft(), rect.topRight(), rect.bottomLeft(), rect.bottomRight()})
      painter.drawRect(QRectF(corner.x()-3, corner.y()-3, 7, 7));
  }
  void wheelEvent(QWheelEvent *event) override {
    if (codeScroll.scrollAt(*event))
      event->accept();
    else {
      const auto wheel=surface.wheelScope();
      QTextEdit::wheelEvent(event);
    }
  }
  bool hitsTaskMarker(const QTextBlock &block, const QPoint &pos) const {
    if (isReadOnly() || !block.textList() ||
        block.blockFormat().marker() == QTextBlockFormat::MarkerType::NoMarker)
      return false;
    // Keep the touch target on the painted checkbox even if the text
    // ascent changes. Leave the first character editable.
    const QRect first = cursorRect(QTextCursor(block));
    const auto marker = surface.listGutter(block).aligned().translated(-documentOffset());
    if (marker.isEmpty()) return false;
    const int width = qMax(24, marker.height() + 6);
    const int x = block.textDirection() == Qt::RightToLeft
                      ? pos.x() - first.left() : first.left() - pos.x();
    return x > 0 && x <= width && pos.y() >= marker.top() - 1 && pos.y() <= marker.bottom() + 1;
  }
  QPoint textHitPoint(const QPoint &pos) const {
    return surface.visualEdge(pos).point;
  }
  static QMouseEvent adjustedMouseEvent(const QMouseEvent &event, const QPoint &local) {
    const QPoint delta = local - event.position().toPoint();
    return QMouseEvent(event.type(), QPointF(local), event.globalPosition() + QPointF(delta),
                       event.button(), event.buttons(), event.modifiers(), event.pointingDevice());
  }
  void mouseDoubleClickEvent(QMouseEvent *event) override {
    // Qt delivers the second press of a rapid pair as a double-click.
    if (event->button() == Qt::LeftButton)
      setUpstreamCursor(-1);
    const auto pos = event->position().toPoint();
    if (event->button() == Qt::LeftButton && event->modifiers() == Qt::NoModifier &&
        hitsTaskMarker(cursorForPosition(pos).block(), pos)) {
      mousePressEvent(event);
      return;
    }
    const QPoint adjusted = event->button() == Qt::LeftButton
                                ? textHitPoint(event->position().toPoint())
                                : event->position().toPoint();
    // Let Qt arm its paragraph gesture and commit any IME composition.
    // Later clicks in the same sequence retain the native behavior.
    const bool repeated = std::exchange(paragraphPress, false);
    pressedWord = {};
    const auto keep = keepTextView(this);
    if (adjusted != pos) {
      QMouseEvent copy = adjustedMouseEvent(*event, adjusted);
      QTextEdit::mouseDoubleClickEvent(&copy);
    } else {
      QTextEdit::mouseDoubleClickEvent(event);
    }
    if (event->button() != Qt::LeftButton || event->modifiers() != Qt::NoModifier)
      return;
    if (repeated) return;
    wordPressPoint = pos;
    pressedWord = wordAtPoint(pos);
    if (pressedWord.hasSelection())
      setTextCursor(pressedWord);
  }
  QTextCursor wordAtPoint(QPoint point) const {
    const int hit = surface.characterAt(point);
    if (hit < 0) return {};
    return EditorInput::wordAt(document()->findBlock(hit), hit);
  }
  void startTextSelection(QMouseEvent *event) {
    auto settleTextPress = [&](const QPoint &point) {
      const auto c = textCursor();
      if (c.hasSelection()) {
        // restartTextSelection cleared the previous selection. Let Qt's
        // own triple-click detection decide whether this is a longer run.
        const auto first = document()->findBlock(c.selectionStart());
        paragraphPress = event->modifiers() == Qt::NoModifier &&
            c.selectionStart() == first.position() &&
            c.selectionEnd() >= first.position() + first.length() - 1;
        return;
      }
      const QRect rect = wrapEndCaretRect(c);
      if (!rect.isEmpty() && point.y() >= rect.top() && point.y() <= rect.bottom() &&
          point.x() >= rect.left() - 2)
        setUpstreamCursor(c.position());
    };
    if (event->button() == Qt::LeftButton && !event->modifiers().testFlag(Qt::ShiftModifier)) {
      const QPoint adjusted = textHitPoint(event->position().toPoint());
      if (adjusted != event->position().toPoint()) {
        QMouseEvent copy = adjustedMouseEvent(*event, adjusted);
        restartTextSelection(this, &copy);
        const auto keep = keepTextView(this);
        QTextEdit::mousePressEvent(&copy);
        settleTextPress(adjusted);
        return;
      }
    }
    restartTextSelection(this, event);
    const auto keep = keepTextView(this);
    QTextEdit::mousePressEvent(event);
    if (event->button() == Qt::LeftButton && event->modifiers() == Qt::NoModifier)
      settleTextPress(event->position().toPoint());
  }
  void startImageResize(const QPoint &pos, const QRect &rect, int handle) {
    dragMode = ImageResize;
    history.setResizing(true);
    dragImagePos = selectedImage;
    dragHandle = handle;
    dragStartPos = pos;
    dragStartRect = rect;
  }
  void mousePressEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton) {
      pressedTask = {};
      pressedWord = {};
      paragraphPress = false;
      setUpstreamCursor(-1);
      const QPoint pos = event->position().toPoint();
      const bool plain = event->modifiers() == Qt::NoModifier;
      int handle = 0;
      QRect rect;
      if (plain && selectedHandleAt(pos, rect, handle)) {
        startImageResize(pos, rect, handle);
        event->accept();
        return;
      }
      clearImageSelection();
      if (isReadOnly() || event->modifiers().testFlag(Qt::ShiftModifier)) {
        startTextSelection(event);
        return;
      }
      // Start a native selection even on the object itself. Only a completed
      // click can expose handles for a subsequent, independent press.
      const auto object = objectAt(pos);
      if (!object.isNull()) {
        startTextSelection(event);
        if (plain) {
          pressedObject = object;
          dragStartPos = pos;
        }
        return;
      }
      QTextTable *table = nullptr;
      int index = 0;
      bool horizontal = false;
      if (tableBoundaryAt(pos, &table, &index, &horizontal, &dragStartWidths)) {
        dragMode = TableResize;
        auto at = textCursor();
        if (!at.hasSelection() && at.currentTable() != table) {
          at = cursorForPosition(pos);
          if (at.currentTable() != table)
            at = table->cellAt(horizontal ? index-1 : 0, horizontal ? 0 : index-1).firstCursorPosition();
        }
        history.setResizing(true, at);
        dragTable = table;
        dragStartPos = pos;
        dragTableHorizontal = horizontal;
        if (horizontal) {
          dragRow = index - 1;
          dragStartExtra = Markdown::rowExtra(table, dragRow);
          viewport()->setCursor(Qt::SplitVCursor);
        } else {
          dragColumn = index;
          viewport()->setCursor(Qt::SplitHCursor);
        }
        event->accept();
        return;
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
          const auto after = document()->findBlock(table->lastPosition()+1);
          if (after.length()==1) {
            const auto line=cursorRect(QTextCursor(after));
            if (line.isValid() && pos.y()>=line.top() && pos.y()<=line.bottom()) {
              leaveTable(table);
              event->accept();
              return;
            }
          }
          const auto before = document()->findBlock(table->firstPosition() - 1);
          if (before.length() == 1 && before.previous().isValid() &&
              QTextCursor(before.previous()).currentTable()) {
            const auto line = cursorRect(QTextCursor(before));
            if (line.isValid() && pos.y() >= line.top() && pos.y() <= line.bottom()) {
              leaveTable(QTextCursor(before.previous()).currentTable());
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
        // A gap may hit the first glyph of the next run. Resolve it
        // against the two published caret rectangles, never the glyph.
        if (Markdown::code(b.previous()) && !Markdown::sameCodeBlock(b.previous(),b)) {
          QTextCursor previous(b.previous());
          previous.movePosition(QTextCursor::EndOfBlock);
          const auto left=cursorRect(previous), right=cursorRect(QTextCursor(b));
          if (left.isValid() && right.isValid() && pos.y() > left.bottom() && pos.y() < right.top()) {
            navigateAfter(previous);
            event->accept();
            return;
          }
        }
        const auto *lines=Rendering::ViewportLayout::visualLines(b);
        if (Markdown::code(b) && lines && lines->lineCount()) {
          const auto line=lines->lineForTextPosition(hit.positionInBlock());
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
            navigateAfter(hit);
            event->accept();
            return;
          }
        } else if (!Markdown::verbatim(b) && hit.charFormat().fontFixedPitch() &&
                   (pos.x() > caret.right() || pos.y() >= box.bottom())) {
          const auto keep = keepTextView(this);
          setTextCursor(hit);
          if (leaveCodeAtEdge(false)) {
            event->accept();
            return;
          }
        }
      }
    }
    startTextSelection(event);
  }
  bool linkCursor(const QPoint &pos, bool control) {
    const bool hand = viewport()->rect().contains(pos) && !anchorAt(pos).isEmpty() &&
                      (control || linkPage || !linksRequireCtrl());
    if (hand)
      viewport()->setCursor(Qt::PointingHandCursor);
    return hand;
  }
  void mouseMoveEvent(QMouseEvent *event) override {
    const QPoint pos = event->position().toPoint();
    if (pressedWord.hasSelection() && event->buttons() == Qt::LeftButton && viewport()->rect().contains(pos)) {
      // Qt still holds its original (often paragraph-wide) double-click
      // anchor. Do not let a small motion restore that wider selection.
      auto range = pressedWord;
      if ((pos - wordPressPoint).manhattanLength() >= QApplication::startDragDistance()) {
        const auto word = wordAtPoint(pos);
        if (word.isNull()) return;
        if (word.selectionStart() < range.selectionStart()) {
          range.setPosition(range.selectionEnd());
          range.setPosition(word.selectionStart(), QTextCursor::KeepAnchor);
        } else if (word.selectionEnd() > range.selectionEnd()) {
          range.setPosition(word.selectionEnd(), QTextCursor::KeepAnchor);
        }
      }
      if (range != textCursor())
        setTextCursor(range);
      event->accept();
      return;
    }
    if (!pressedObject.isNull() && event->buttons().testFlag(Qt::LeftButton) &&
        !EditorInput::clickDistance((pos - dragStartPos).manhattanLength()))
      pressedObject = {};
    if (dragMode != None && !event->buttons().testFlag(Qt::LeftButton))
      finishResize();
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
        (!readingAt(event->position()).isNull() || hitsTaskMarker(cursorForPosition(pos).block(), pos))) {
      viewport()->setCursor(Qt::PointingHandCursor);
      event->accept();
      return;
    }
    if (!event->buttons() && linkCursor(pos, event->modifiers().testFlag(Qt::ControlModifier))) {
      event->accept();
      return;
    }
    int handle = 0;
    QRect imageBox;
    if (!event->buttons() && event->modifiers() == Qt::NoModifier &&
        selectedHandleAt(pos, imageBox, handle)) {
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
    if (!event->buttons() && tableBoundaryAt(pos, &table, &index, &horizontal)) {
      viewport()->setCursor(horizontal ? Qt::SplitVCursor
                                       : Qt::SplitHCursor);
      event->accept();
      return;
    }
    if (viewport()->cursor().shape() != Qt::IBeamCursor)
      viewport()->setCursor(Qt::IBeamCursor);
    if (event->buttons() & Qt::LeftButton) {
      const QPoint adjusted = textHitPoint(pos);
      if (adjusted != pos) {
        QMouseEvent copy = adjustedMouseEvent(*event, adjusted);
        surface.pointerSelection(*event, [&] { QTextEdit::mouseMoveEvent(&copy); });
        return;
      }
    }
    ViewportControl::mouseMoveEvent(event);
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (watched == viewport()) {
      const auto type = event->type();
      if (type == QEvent::UngrabMouse || type == QEvent::WindowDeactivate || type == QEvent::Hide) {
        pressedWord = {};
        paragraphPress = false;
        finishResize();
      }
      if (dragMode == None && type == QEvent::Leave)
        EditorInput::textPointer(viewport());
    }
    if (watched == this) {
      const auto type = event->type();
      if (type == QEvent::ReadOnlyChange) {
        finishResize();
        clearImageSelection();
        EditorInput::textPointer(viewport());
      }
      if (type == QEvent::FocusOut && !caretBounds.isEmpty())
        viewport()->update(Rendering::canvasDamage(caretBounds));
      if (type == QEvent::FocusIn && cursorWidth() > 1)
        viewport()->update(blockCaretRect());
      if ((type == QEvent::KeyPress || type == QEvent::KeyRelease) &&
          static_cast<QKeyEvent *>(event)->key() == Qt::Key_Control && dragMode == None) {
        const bool hand = linkCursor(viewport()->mapFromGlobal(QCursor::pos()), type == QEvent::KeyPress);
        if (!hand && viewport()->cursor().shape() == Qt::PointingHandCursor)
          EditorInput::textPointer(viewport());
      }
      if (type == QEvent::FocusOut && dragMode == None)
        EditorInput::textPointer(viewport());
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
  // A popup or window switch can take the mouse grab before release.
  // Finish the same undo group and disarm resizing on every exit.
  void finishResize() {
    if (dragMode == None)
      return;
    const bool wasTableResize = dragMode == TableResize;
    history.setResizing(false);
    dragMode = None;
    dragTable = nullptr;
    dragTableHorizontal = false;
    dragStartWidths.clear();
    dragImagePos = -1;
    EditorInput::textPointer(viewport());
    // The visible leaf already fitted the edited grid. A global reflow
    // here would fit neighbouring tables into the logical document.
    if (wasTableResize && surface.windowed()) {
      surface.reproject();
      viewport()->update();
    } else {
      reflowLayout();
    }
  }
  void mouseReleaseEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton)
      pressedWord = {};
    if (event->button() == Qt::LeftButton && pressedTask.isValid()) {
      const auto block = std::exchange(pressedTask, {});
      const auto pos = event->position().toPoint();
      if (!isReadOnly() && event->modifiers() == Qt::NoModifier && cursorForPosition(pos).block() == block &&
          hitsTaskMarker(block, pos)) {
        using Mark = QTextBlockFormat::MarkerType;
        QTextCursor taskCursor(block);
        taskCursor.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
        const auto taskIntent = inputRange.bind(taskCursor);
        const auto format = history.expectFormat(taskCursor);
        const auto markers = history.expectMarkers(block.position(), block.position());
        QTextBlockFormat change;
        change.setMarker(block.blockFormat().marker() == Mark::Checked ? Mark::Unchecked
                                                                      : Mark::Checked);
        taskCursor.mergeBlockFormat(change);
      }
      event->accept();
      return;
    }
    if (event->button() == Qt::LeftButton && dragMode != None) {
      finishResize();
      event->accept();
      return;
    }
    // Qt can emit selectionChanged while finalizing the native text gesture.
    const auto object = std::exchange(pressedObject, {});
    ViewportControl::mouseReleaseEvent(event);
    if (event->button() == Qt::LeftButton && !object.isNull()) {
      const auto pos = event->position().toPoint();
      if (!isReadOnly() && event->modifiers() == Qt::NoModifier &&
          EditorInput::clickDistance((pos - dragStartPos).manhattanLength()) &&
          object == objectAt(pos)) {
        const auto keep = keepTextView(this);
        setTextCursor(object);
        selectedImage = canResizeImage(object.selectionStart()) ? object.selectionStart() : -1;
        viewport()->update();
      }
    }
    if (event->button() == Qt::LeftButton && selectionFinished)
      selectionFinished(event);
  }
  void updateScrollRange() {
    if (!scrollHeight)
      return;
    // The last line can scroll to the top. Changing the root frame's bottom
    // margin on every resize would mark the entire document as edited.
    const int line = QFontMetrics(document()->defaultFont()).lineSpacing();
    const auto bottom = document()->rootFrame()->frameFormat().bottomMargin();
    surface.setTrackLimit(scrollHeight - qRound(bottom) - qMin(line, viewport()->height()));
  }
  void updateScrollPastEnd() {
    auto format = document()->rootFrame()->frameFormat();
    const int line = QFontMetrics(document()->defaultFont()).lineSpacing();
    const int extra = qMax(0, viewport()->height() - line);
    // Document padding scrolls away with the first line.
    const int top = qBound(4, qRound(line * 0.5), 20);
    if (format.bottomMargin() == extra && format.topMargin() == top)
      return;
    format.setTopMargin(top);
    format.setBottomMargin(extra);
    QScopedValueRollback<bool> layout(history.automatic, true);
    document()->rootFrame()->setFrameFormat(format);
  }
  void scrollContentsBy(int dx, int dy) override {
    if (dy && !changingWindow && !resizing && !reflowing && !surface.publishing()) {
      if (!surface.acceptScroll(dy)) return;
      resizeAnchor.cursor = {};
    }
    QTextEdit::scrollContentsBy(dx, dy);
    if (!surface.windowed()) {
      // At fractional scale a native backing-store scroll can round its
      // exposed strip differently from our full-height selection tint.
      // Include a small overlap at the seam, even if neither endpoint moved.
      if (dy && textCursor().hasSelection()) {
        const int height = viewport()->height();
        const int band = qMin(height, qAbs(dy)+4);
        viewport()->update(0, dy > 0 ? 0 : height-band, viewport()->width(), band);
      }
      return;
    }
    // A pan only translates the installed rows. Seeking the vertical
    // track here can replace a pinned frame during scrollbar resize.
    if (!dy || surface.publishing() || changingWindow || resizing || reflowing)
      return;
    QScopedValueRollback<bool> guard(changingWindow, true);
    if (!surface.followTrack(dy))
      recoverWindow();
    viewport()->update();
  }
  bool event(QEvent *event) override {
    const bool displayChanged = event->type() == QEvent::ScreenChangeInternal
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
        || event->type() == QEvent::DevicePixelRatioChange
#endif
        ;
    if (displayChanged || event->type() == QEvent::ApplicationFontChange ||
        event->type() == QEvent::FontChange || event->type() == QEvent::StyleChange)
      gutterWidths.widths.clear();
    if (!displayChanged || changingWindow || !surface.windowed())
      return ViewportControl::event(event);
    // A monitor change need not generate a resize in logical coordinates.
    ResizeAnchor pinned;
    pinned.capture(this, contentOrigin());
    QScopedValueRollback<bool> moving(changingWindow, true);
    const bool handled = ViewportControl::event(event);
    surface.invalidate();
    configureWindow();
    if (!(pinned.cursor.isNull() ? surface.seek(0) : surface.pin(pinned.cursor.position(), pinned.y)))
      recoverWindow();
    viewport()->update();
    return handled;
  }
  void fitWindowToViewport(int track = -1) {
    configureWindow();
    if (resizeAnchor.cursor.isNull() ? surface.seek(0)
                                     : surface.pin(resizeAnchor.cursor.position(), resizeAnchor.y, track))
      viewport()->update();
    else
      recoverWindow();
  }
  void resizeEvent(QResizeEvent *event) override {
    if (resizing)
      return;
    QScopedValueRollback<bool> guard(resizing, true);
    if (surface.publishing()) {
      // documentSizeChanged can synchronously show/hide a scrollbar.
      // Replacing the layout here would delete the sender inside install().
      const QPointer<QAbstractTextDocumentLayout> senderLayout(document()->documentLayout());
      const bool sameWidth = event->oldSize().width() == event->size().width();
      QTextEdit::resizeEvent(event);
      QTimer::singleShot(0, this, [this, senderLayout, sameWidth] {
        if (!senderLayout || senderLayout != document()->documentLayout() || !surface.windowed())
          return;
        QScopedValueRollback<bool> moving(changingWindow, true);
        resizeAnchor.capture(this, contentOrigin());
        fitWindowToViewport(sameWidth ? verticalScrollBar()->value() : -1);
      });
      return;
    }
    if (surface.windowed() && !changingWindow) {
      QScopedValueRollback<bool> moving(changingWindow, true);
      resizeAnchor.capture(this, contentOrigin());
      const int track = event->oldSize().width() == event->size().width() ? verticalScrollBar()->value() : -1;
      QTextEdit::resizeEvent(event);
      fitWindowToViewport(track);
      return;
    }
    const auto previous = event->oldSize();
    const int scroll = verticalScrollBar()->value();
    auto *doc = document();
    const bool rewrap = !reflowing && previous.width() != event->size().width() &&
                        doc->isLayoutEnabled();
    if (rewrap)
      resizeAnchor.capture(this, contentOrigin());
    if (rewrap && doc->textWidth() != event->size().width()) {
      // Drop old line-local spacing before Qt wraps at the next width.
      surface.clearSpacing(Justify::clear);
    }
    QTextEdit::resizeEvent(event);
    const auto size = viewport()->size();
    updateScrollRange();
    surface.scrollTo(scroll);
    if (previous.height() != size.height())
      spacedAt = -1;
    if (!rewrap || previous.width() == size.width())
      return;
    // Font metrics, paragraph styles and fixed line heights are unchanged
    // for ordinary prose. Only space the lines around the restored anchor.
    if (forceFullRelayout || widthDependentBlocks || surface.canvasInset() ||
        qMin(previous.width(), size.width()) - 2 * currentSide < minObjectWidth ||
        desiredSideMargin(size.width()) != currentSide || !doc->rootFrame()->childFrames().isEmpty() ||
        layoutTimer.isActive() || codeCheckTimer.isActive()) {
      reflowLayout();
    } else {
      if (!resizeAnchor.cursor.isNull())
        alignToViewportTop(resizeAnchor.cursor, resizeAnchor.y);
      layoutVisibleLines();
    }
    if (!resizeAnchor.cursor.isNull())
      alignToViewportTop(resizeAnchor.cursor, resizeAnchor.y);
  }
  void hideEvent(QHideEvent *event) override {
    monoWarmup.reset();
    surface.releasePixels();
    QTextEdit::hideEvent(event);
  }
  void showEvent(QShowEvent *event) override {
    QTextEdit::showEvent(event);
    if (surface.windowed()) {
      QScopedValueRollback<bool> moving(changingWindow, true);
      configureWindow();
      if (surface.seek(verticalScrollBar()->value()))
        return;
      recoverWindow();
      return;
    }
    // A hidden preview can have a provisional width. Finish its line map
    // before the notebook restores a reading position or switches from source.
    if (!reflowing && !event->spontaneous()) {
      forceFullRelayout = true;
      reflowLayout();
    }
  }
};
