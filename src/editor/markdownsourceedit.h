#pragma once
#include "editor/writingpage.h"
#include "editor/sourceoutline.h"

class MarkdownSourceEdit : public QMarkdownTextEdit {
public:
  Logical::SourceOutline outlineIndex;
  struct Link {
    QString href;
    bool image = false;
  };
private:
  Rendering::viewpoint surface{*this};
  Link pressedLink;
  // Syntax, including fence state and image targets, stays in the source
  // document. Only visible rows need the current point size and CJK grid.
  Rendering::ResidentBlocks<> highlighted;
  // The index handles arbitrary span lengths. Setext headings still
  // need one physical neighbour for their raw underline or title text.
  static QTextBlock neighbour(QTextBlock b, bool forward) {
    const auto step = forward ? b.next() : b.previous();
    return step.isValid() ? step : b;
  }
  void closeSyntaxWindow() {
    QTextCursor first(document());
    first.setKeepPositionOnInsert(true);
    highlighter()->setPendingStart(first);
  }
  bool refreshSizes = false, refreshing = false, localSyntax = false;
  void fitVisibleText(int inputRow = -1) {
    if ((!refreshSizes && !localSyntax) || refreshing || !highlighter())
      return;
    QScopedValueRollback<bool> guard(refreshing, true);
    const auto range = inputRow < 0 ? surface.visibleBlocks()
                                    : Rendering::BlockRange{inputRow, inputRow+1};
    if (range.first >= range.end || highlighted.ready(range))
      return;
    highlightRange(range, inputRow < 0 && refreshSizes);
    if (localSyntax && inputRow < 0) {
      // Applying fonts can expose additional rows at the bottom. Finish
      // this frame before painting: Qt increments the document revision
      // even for a syntax-only batch on a later, unrelated repaint.
      const auto visible = surface.visibleBlocks();
      if (visible.first < visible.end && !highlighted.ready(visible))
        highlightRange(visible, false);
    }
  }
  void highlightRange(Rendering::BlockRange range, bool resized) {
    // The old formats can overestimate line height after a large zoom
    // out. Cover at least one viewport in the new font before painting.
    const int extra = localSyntax ? 1 : 3;
    const int rows = resized ? qMax(1, viewport()->height() / qMax(1, fontMetrics().height())) : 0;
    Rendering::BlockRange next{qMax(0, range.first - extra),
        qMin(document()->blockCount(), qMax(range.first + rows, range.end) + extra)};
    if (localSyntax) {
      const auto first = neighbour(document()->findBlockByNumber(next.first), false);
      next.first = first.blockNumber();
      const auto start = outlineIndex.before(first);
      highlighter()->beginWindow(next.first, start.previous, start.opener, start.continuesIndent,
          [this](int row) { return outlineIndex.closersFrom(row); });
      const auto limit = document()->findBlockByNumber(next.end);
      highlighter()->setPendingStart(limit.isValid() ? QTextCursor(limit) : QTextCursor());
    }
    QTextCursor batch(document());
    batch.beginEditBlock();
    for (auto b = document()->findBlockByNumber(next.first);
         b.isValid() && b.blockNumber() < next.end; b = b.next()) {
      if (highlighted.pending(b.blockNumber()) != Rendering::Dirty::Clean) {
        if (LayoutTrace::current)
          ++LayoutTrace::current->highlightRows;
        highlighter()->rehighlightBlock(b);
        highlighted.publish(b.blockNumber());
      }
    }
    highlighted.retain(next);
    if (localSyntax) {
      highlighter()->endWindow();
      closeSyntaxWindow();
      refreshSizes = false;
    }
    batch.endEditBlock();
  }
  ResizeAnchor resizeAnchor;
public:
  bool syntaxWindow() const { return localSyntax; }
  // A cursor jump, paste and cut can all arrive in one event turn, before
  // paint. Refresh only the input paragraph and its bounded context.
  void prepareInput(const QTextBlock &block) {
    if (localSyntax && block.isValid() && block.document() == document() &&
        highlighted.pending(block.blockNumber()) != Rendering::Dirty::Clean)
      fitVisibleText(block.blockNumber());
  }
  bool codeBlock(const QTextBlock &block) {
    prepareInput(block);
    return MarkdownHighlighter::isCodeBlock(block.userState());
  }
  void setSyntaxWindow(bool enabled) {
    if (enabled == localSyntax) return;
    localSyntax = enabled;
    highlighted.clear();
    if (enabled) {
      closeSyntaxWindow();
      viewport()->update();
    }
  }
  void invalidateSyntax(int pos, int added) {
    if (!localSyntax || !highlighted.size()) return;
    // A changed closer can also affect a preceding opener. The prefix
    // index resolves new state at the next request, even after a far jump.
    const int count = document()->blockCount();
    Rendering::BlockRange damage{0, count};
    if (!outlineIndex.extendedDamage()) {
      const auto a = document()->findBlock(pos);
      const auto z = document()->findBlock(qMin(pos+added, document()->characterCount()-1));
      if (a.isValid() && z.isValid())
        damage = {qMax(0, a.blockNumber()-1), qMin(count, z.blockNumber()+2)};
    }
    if (highlighted.mark(damage, Rendering::Dirty::Content)) viewport()->update();
  }
  void invalidateHighlightSize() {
    refreshSizes = !document()->isEmpty();
    highlighted.mark({0,document()->blockCount()}, Rendering::Dirty::Layout);
    if (isVisible())
      fitVisibleText();
  }
  SourceEdit::InputRange inputRange;
  const Rendering::viewpoint &viewpoint() const { return surface; }
  QTextCursor cursorForPosition(const QPoint &pos) const { return surface.hit(pos); }
  QRect cursorRect(const QTextCursor &cursor) const { return surface.caret(cursor); }
  QRect cursorRect() const { return surface.caret(textCursor()); }
  bool linkPage = false;
  bool singleClickLinks() const { return linkPage || !linksRequireCtrl(); }
  void cancelLinkPress() { pressedLink = {}; }
  std::function<void(const QString &)> openImage;
  std::function<void()> selectionFinished;
  MarkdownSourceEdit() {
    connect(document(), &QTextDocument::blockCountChanged, this, [this] {
      highlighted.clear();
    });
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
    if (hit.isNull() || codeBlock(hit.block()) ||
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
    insertSource(QApplication::clipboard()->mimeData(), formatted);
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
        codeBlock(b) ||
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
    const auto intent = inputRange.bind(c);
    c.removeSelectedText();
    setTextCursor(c);
    return true;
  }
  void cutSource() {
    if (!removeStyledText(true))
      cut();
  }
  QPoint contentOrigin() const {
    // At y=0 Qt can hit the bottom edge of the preceding wrapped line.
    return {qRound(document()->documentMargin()), fontMetrics().height() / 2};
  }
  void alignToViewportTop(const QTextCursor &cursor) {
    // QPlainTextEdit scrolls by visual lines, not pixels.
    const auto block = cursor.block();
    document()->documentLayout()->blockBoundingRect(block);
    const auto line = block.layout()->lineForTextPosition(cursor.positionInBlock());
    verticalScrollBar()->setValue(block.firstLineNumber() + (line.isValid() ? line.lineNumber() : 0));
  }
  void alignToViewportCenter(const QTextCursor &cursor) {
    if (cursor.isNull())
      return;
    const auto block = cursor.block();
    document()->documentLayout()->blockBoundingRect(block);
    const auto line = block.layout()->lineForTextPosition(cursor.positionInBlock());
    const int row = block.firstLineNumber() + (line.isValid() ? line.lineNumber() : 0);
    const int height = qMax(1, line.isValid() ? qCeil(line.height()) : fontMetrics().lineSpacing());
    const int rows = qMax(1, viewport()->height() / height);
    verticalScrollBar()->setValue(row - rows / 2);
    auto *bar = horizontalScrollBar();
    if (bar->maximum() > bar->minimum()) {
      const QRect rect = cursorRect(cursor);
      bar->setValue(bar->value() + rect.center().x() - viewport()->width() / 2);
    }
  }
protected:
  void paintEvent(QPaintEvent *event) override {
    fitVisibleText();
    QMarkdownTextEdit::paintEvent(event);
  }
  void resizeEvent(QResizeEvent *event) override {
    const bool rewrap = lineWrapMode() == WidgetWidth && event->oldSize().width() != event->size().width();
    if (rewrap)
      resizeAnchor.capture(this, contentOrigin());
    QMarkdownTextEdit::resizeEvent(event);
    if (rewrap && !resizeAnchor.cursor.isNull())
      alignToViewportTop(resizeAnchor.cursor);
  }
  bool eventFilter(QObject *object, QEvent *event) override {
    // The Markdown widget implements its own indentation, line moves and cut.
    if (isReadOnly() && event->type() == QEvent::KeyPress)
      return QPlainTextEdit::eventFilter(object, event);
    // QMarkdownTextEdit already continues indentation on Return. On a blank
    // indented paragraph, exit instead of repeatedly creating empty tab lines.
    if (object == this && event->type() == QEvent::KeyPress) {
      const auto *key = static_cast<QKeyEvent *>(event);
      if (key->matches(QKeySequence::Paste)) {
        pasteSelection(defaultPasteMode() != PasteMode::Plain);
        return true;
      }
      prepareInput(textCursor().block());
      if ((key->key() == Qt::Key_Return || key->key() == Qt::Key_Enter) &&
          (key->modifiers() & ~Qt::KeypadModifier) == Qt::NoModifier) {
        auto cursor = textCursor();
        if (!MarkdownHighlighter::isCodeBlock(cursor.block().userState()) &&
            exitEmptyTabLine(cursor, paragraphTabIndent(cursor))) {
          setTextCursor(cursor);
          ensureCursorVisible();
          return true;
        }
      }
    }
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
    LayoutTrace::Timer paintTime(&LayoutTrace::Sample::paint);
    const auto frame = surface.prepare();
    const auto first = firstVisibleBlock();
    surface.present(frame, [&] {
      if (cursorWidth() == 0 && textCursor().hasSelection())
        MonoMetrics::drawUnselected(this, event->rect(), first, contentOffset());
      else
        QPlainTextEdit::paintEvent(event);
    }, [&] {
      using Layer = Rendering::Overlay::Layer;
      MonoMetrics::plainOverlays(this, event->region(), frame,
        getPaintContext().cursorPosition >= 0,
        Rendering::pass<Layer::ColumnSelection>([this](QPainter &p) {
          if (_blockSelectionActive && _blockSelStartBlock >= 0)
            paintBlockSelection(p);
        }),
        Rendering::pass<Layer::LineEndings>([this](QPainter &p) {
          if (_lineEndingMarkersEnabled)
            paintLineEndingMarkers(p);
        }));
    });
    if (auto *trace = LayoutTrace::current; trace && !trace->firstPaint &&
        trace->event.isValid() && surface.current(frame))
      trace->firstPaint = trace->event.nsecsElapsed();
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
    insertSource(mime, defaultPasteMode() != PasteMode::Plain);
  }
private:
  void insertSource(const QMimeData *mime, bool preferMarkdown) {
    QMimeData prepared;
    {
      // A progress dialog can process a pending repaint from e.g. undo.
      // Keep syntax-only revisions outside the clipboard snapshot guard.
      QScopedValueRollback<bool> defer(refreshing, true);
      mime = BatchProgress::preparePaste(this, mime, prepared);
    }
    if (!mime)
      return;
    const auto markdown = preferMarkdown ? QString::fromUtf8(mime->data("text/markdown")) : QString();
    QString text;
    if ((markdown.isEmpty() || mime->hasFormat("application/x-guidance-rich")) &&
        clipboardMarkdown && (preferMarkdown || !mime->hasText()) &&
        !codeBlock(textCursor().block()))
      text = clipboardMarkdown(mime);
    if (text.isEmpty())
      text = RawCode::normalized(markdown.isEmpty() ? mime->text() : markdown);
    // Qt removes a selection even when insertPlainText receives no text.
    // A missing or undecodable clipboard flavor is not a deletion command.
    if (text.isEmpty())
      return;
    const auto intent = inputRange.bind(textCursor());
    insertPlainText(text);
  }
};
