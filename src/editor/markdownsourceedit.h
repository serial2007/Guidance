#pragma once
#include "editor/writingpage.h"
#include "document/location.h"
#include "editor/sourceoutline.h"
#include "editor/sourcegrid.h"

class MarkdownSourceEdit : public Rendering::ViewportControl<QMarkdownTextEdit> {
public:
  // A bare paragraph has no script runs until its source styles are ready.
  // Keep this provisional grid from matching the whole installed font set.
  static QFont gridFont() {
    auto font = codeFont();
    font.setStyleStrategy(QFont::NoFontMerging);
    return font;
  }
  Logical::SourceOutline outlineIndex;
  struct Link {
    QString href;
    bool image = false;
    int start=-1, closing=-1, past=-1;
    QString suffix;
  };
private:
  Link pressedLink;
  int upstream=-1;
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
  void fitVisibleText(Rendering::BlockRange range = {}) {
    if ((!refreshSizes && !localSyntax) || refreshing || !highlighter())
      return;
    QScopedValueRollback<bool> guard(refreshing, true);
    const bool measureVisible = range.first >= range.end;
    if (measureVisible) range = surface.visibleBlocks();
    if (range.first >= range.end || highlighted.ready(range))
      return;
    highlightRange(range, measureVisible && refreshSizes);
    if (localSyntax && measureVisible) {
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
      highlighter()->beginWindow(next.first, start.previous, start.opener,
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
        const auto ticket = highlighted.request(b.blockNumber());
        highlighter()->rehighlightBlock(b);
        if (!highlighted.publish(ticket)) {
          // A nested edit revoked this pass. Its predecessor state is
          // stale for the remaining rows too. Restart from the index.
          viewport()->update();
          break;
        }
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
      fitVisibleText({block.blockNumber(), block.blockNumber()+1});
  }
  void bindFenceLookup(Rendering::Viewpoint::FenceLookup lookup) {
    surface.lookupSourceFence = std::move(lookup);
  }
  bool codeBlock(const QTextBlock &block) {
    const auto fence = surface.sourceFence(block);
    if (fence && fence->contains(block.blockNumber())) return !fence->closer(block.blockNumber());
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
  void invalidateSyntax() {
    // The index already owns the exact old and new cuts. Revoke even
    // when the first row is still being prepared and has no slot yet.
    if (localSyntax && highlighted.mark(outlineIndex.syntaxDamage(), Rendering::Dirty::Content))
      viewport()->update();
  }
  void invalidateHighlightSize() {
    refreshSizes = !document()->isEmpty();
    highlighted.mark({0,document()->blockCount()}, Rendering::Dirty::Layout);
    if (isVisible())
      fitVisibleText();
  }
  SourceEdit::InputRange inputRange;
  QPointer<UndoHistory> inputHistory;
  void applyText(const QTextCursor &range,const QString &text,const UndoHistory::ProjectText &paint) {
    const UndoHistory::SelectionScope selectionScope(inputHistory,textCursor());
    if (inputHistory) inputHistory->applyText(range,text,paint);
    else paint();
  }
  void insertPlainText(const QString &text) override {
    const auto c = textCursor();
    const auto intent = inputRange.bind(c);
    applyText(c,text,[&]{ ViewportControl::insertPlainText(text); });
  }
  bool linkPage = false;
  bool singleClickLinks() const { return linkPage || !linksRequireCtrl(); }
  void cancelLinkPress() { pressedLink = {}; }
  std::function<void(const QString &)> openImage;
  std::function<void()> selectionFinished;
  // Guidance uses Office search and Viewpoint::locate exclusively.
  MarkdownSourceEdit() : ViewportControl(nullptr, true, true) {
    auto *doc=document();
    doc->setDocumentLayout(new MonoMetrics::SourceLayout(doc));
    // Reattach through the host so Qt also records its main layout view.
    setDocument(doc);
    surface.prepareSourceRows = [this](Rendering::BlockRange range) { fitVisibleText(range); };
    surface.measureSourceRows = [this](Rendering::BlockRange range, const std::function<void()> &measure) {
      measureHangingRows(range.first,range.end,[&] {
        if (auto *grid=dynamic_cast<MonoMetrics::SourceLayout *>(document()->documentLayout())) {
          for (auto block=document()->findBlockByNumber(range.first);
               block.isValid() && block.blockNumber()<range.end;block=block.next())
            grid->prepare(block);
        }
        measure();
      });
    };
    connect(this,&QPlainTextEdit::cursorPositionChanged,this,[this] {
      if (upstream>=0 && textCursor().position()!=upstream) {
        upstream=-1;
        viewport()->update();
      }
    });
    setPaperPalette(this);
    lineNumberArea()->setPalette(Markdown::paperPalette());
    setVerticalScrollBarPolicy(Qt::ScrollBarAlwaysOn);
    setCenterOnScroll(true);
  }
  using PasteTarget=ClipboardInput::Target<MarkdownSourceEdit>;
  std::function<QString(const PasteTarget &,const QMimeData *)> clipboardMarkdown;
  std::function<bool(const QTextBlock &,int,int)> codeSpanAt;
  QString imageAt(const QPoint &pos) {
    const auto link = linkAt(pos);
    return link.image ? link.href : QString();
  }
  Link linkAt(const QPoint &pos) { return linkForHit(characterAtViewportPosition(pos)); }
  // Hover, activation and image menus must agree even before the syntax
  // highlighter catches up with a distant fence edit.
  Link linkForHit(const QTextCursor &hit) {
    if (hit.isNull() || codeBlock(hit.block()) ||
        (highlighter() && highlighter()->isPosInACodeSpan(hit.blockNumber(), hit.positionInBlock())))
      return {};
    const auto raw=hit.block().text();
    const int pos=hit.positionInBlock();
    if (raw.contains(u"](")) {
      // Walk the raw label stack once. A nested image owns only its
      // own clickable range. Its target is opaque to the outer label.
      using Location=SourceFormat::Location;
      QList<int> starts;
      for (int close=0;close<raw.size();++close) {
        if (raw[close]==u'\\') { ++close; continue; }
        if (raw[close]==u'[') { starts.append(close); continue; }
        if (raw[close]!=u']' || starts.isEmpty()) continue;
        const int candidate=starts.takeLast();
        if (close+1>=raw.size() || raw[close+1]!=u'(') continue;
        const int end=Location::close(raw,close+1,Location::Syntax::Target);
        if (end<0) continue;
        if (end<pos || candidate>pos+1) { close=end; continue; }
        const auto target=QStringView(raw).sliced(close+2,end-close-2).trimmed();
        const bool angle=target.startsWith(u'<');
        qsizetype stop=int(angle);
        while (stop<target.size()) {
          const auto c=target[stop];
          if (angle ? c==u'>' : c.isSpace()) break;
          if (c==u'\\' && stop+1<target.size()) ++stop;
          ++stop;
        }
        if (angle && stop==target.size()) continue;
        const auto path=target.sliced(int(angle),stop-int(angle));
        const auto suffix=target.sliced(stop+int(angle));
        if (!suffix.isEmpty() && !suffix.front().isSpace()) continue;
        bool image=candidate>0 && raw[candidate-1]==u'!';
        if (image) {
          int at=candidate-1;
          while (at && raw[at-1]==u'\\') --at;
          image=(candidate-1-at)%2==0;
        }
        if (candidate-int(image)>pos) { close=end; continue; }
        const auto href=SourceFormat::decodeDestination(path);
        return {href,image,candidate-int(image),close,end+1,suffix.toString()};
      }
    }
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
    QApplication::clipboard()->setMimeData(EditorInput::sourceMime(EditHistory::captureSelection(textCursor()), formatted));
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
    if (cut) {
      const ClipboardInput::Target target(this);
      copy();
      if (!target.current()) return true;
    }
    c.setPosition(b.position() + open.capturedStart());
    c.setPosition(b.position() + last + 7, QTextCursor::KeepAnchor);
    const auto intent = inputRange.bind(c);
    applyText(c,{},[&]{ c.removeSelectedText(); });
    setTextCursor(c);
    return true;
  }
  void cutSource() {
    if (isReadOnly() || !textCursor().hasSelection() || removeStyledText(true)) return;
    const ClipboardInput::Target target(this);
    copy();
    if (!target.current()) return;
    auto c = textCursor();
    const auto intent = inputRange.bind(c);
    applyText(c,{},[&]{ c.removeSelectedText(); });
    setTextCursor(c);
  }
  QPoint contentOrigin() const {
    // At y=0 Qt can hit the bottom edge of the preceding wrapped line.
    return {qRound(document()->documentMargin()), fontMetrics().height() / 2};
  }
  // 【禁止绕过 Viewpoint】源码按视觉行滚动，正文按像素滚动。
  // 两者共用同一定位入口，不从 Qt 基类指针直接暴露光标。
  void alignToViewportTop(const QTextCursor &cursor) { surface.alignSource(cursor, false); }
  void alignToViewportCenter(const QTextCursor &cursor) { surface.alignSource(cursor, true); }
  using ViewportControl::cursorRect;
  QRect cursorRect(const QTextCursor &cursor) const override {
    if (upstream>=0 && cursor.position()==upstream && cursorWidth()==1) {
      const auto previous=surface.wrapEndCaretRect(cursor,cursorWidth());
      if (previous.isValid()) return previous;
    }
    return surface.caret(cursor);
  }
protected:
  void keyPressEvent(QKeyEvent *event) override {
    const UndoHistory::SelectionScope selectionScope(inputHistory,textCursor());
    const auto text = event->text();
    const auto mods = event->modifiers();
    if (isReadOnly() || overwriteMode() || text.isEmpty() || !text.front().isPrint() ||
        (mods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier)))
      return ViewportControl::keyPressEvent(event);
    const auto c = textCursor();
    const auto intent = inputRange.bind(c);
    applyText(c,text,[&]{ ViewportControl::keyPressEvent(event); });
  }
  QFont inputMethodFont(const QFont &) const override {
    return MonoMetrics::inputFont(document()->defaultFont());
  }
  void refreshCompositionFormats(const MonoMetrics::CompositionRows &affected) override {
    if (!highlighter() || !affected.active()) return;
    const auto rows=surface.visibleBlocks();
    auto restore=[&](const QTextBlock &b) {
      if (localSyntax)
        highlighted.mark({b.blockNumber(),b.blockNumber()+1},Rendering::Dirty::Layout);
      else
        highlighter()->rehighlightBlock(b);
    };
    if (localSyntax) affected.visit(textCursor().block(),restore);
    MonoMetrics::missingGrid(document(),rows.first,rows.end,restore);
    if (localSyntax) fitVisibleText();
    MonoMetrics::isolateGridPreedit(textCursor());
  }
  void inputMethodEvent(QInputMethodEvent *event) override {
    // Qt may report both neighbouring syntax rows for a single IME
    // replacement. Capture the actual selection before dispatch, so the
    // history receipt and the paired draft see the same narrow operation.
    const auto plan = EditorInput::inputPlan(inputCursor(), *event);
    if (!plan) return event->ignore();
    const bool bind = !event->commitString().isEmpty() || plan->erased();
    const auto receipt = inputRange.bindCommit(*plan, bind);
    const UndoHistory::SelectionScope selectionScope(inputHistory,inputCursor());
    const auto &text = event->preeditString();
    if (bind && !isReadOnly() && text.isEmpty() && !plan->separate()) {
      auto range = inputCursor();
      range.setPosition(plan->firstCut());
      range.setPosition(plan->endCut(),QTextCursor::KeepAnchor);
      return applyText(range,event->commitString(),[&]{ ViewportControl::inputMethodEvent(event); });
    }
    if (text.isEmpty() || isReadOnly())
      return ViewportControl::inputMethodEvent(event);
    const auto metrics = MonoMetrics::grid(document()->defaultFont());
    QInputMethodEvent formatted(text, MonoMetrics::preedit(*event,metrics));
    formatted.setCommitString(event->commitString(), event->replacementStart(), event->replacementLength());
    ViewportControl::inputMethodEvent(&formatted);
    event->setAccepted(formatted.isAccepted());
  }
  void scrollByLines(int delta) override {
    surface.scrollTo(verticalScrollBar()->sliderPosition() + delta);
  }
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
        if (!codeBlock(cursor.block()) &&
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
    const auto pos=event->position().toPoint();
    const auto edge=surface.visualEdge(pos);
    const auto previous=std::exchange(upstream,-1);
    const auto keep = keepTextView(this);
    if (event->button()!=Qt::LeftButton || (event->modifiers() & ~Qt::ShiftModifier) ||
        edge.position<0 || !textCursor().block().layout()->preeditAreaText().isEmpty()) {
      restartTextSelection(this,event);
      QMarkdownTextEdit::mousePressEvent(event);
    } else {
      const int anchor=textCursor().anchor();
      QMouseEvent adjusted(event->type(),QPointF(edge.point),event->globalPosition()+QPointF(edge.point-pos),
                           event->button(),event->buttons(),event->modifiers(),event->pointingDevice());
      restartTextSelection(this,&adjusted);
      QMarkdownTextEdit::mousePressEvent(&adjusted);
      auto c=textCursor();
      const bool extend=event->modifiers().testFlag(Qt::ShiftModifier);
      if (extend || !c.hasSelection()) {
        if (extend) c.setPosition(anchor);
        c.setPosition(edge.position,extend ? QTextCursor::KeepAnchor : QTextCursor::MoveAnchor);
        if (c!=textCursor()) setTextCursor(c);
        if (edge.upstream && !c.hasSelection()) upstream=edge.position;
      }
    }
    if (previous!=upstream) viewport()->update();
  }
  void mouseReleaseEvent(QMouseEvent *event) override {
    ViewportControl::mouseReleaseEvent(event);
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
    return !linkForHit(cursor).href.isEmpty();
  }
  void paintText(QPaintEvent *event) override {
    LayoutTrace::Timer paintTime(&LayoutTrace::Sample::paint);
    const auto frame = surface.prepare();
    const auto first = firstVisibleBlock();
    const auto endCaret=upstream>=0 && cursorWidth()==1 && textCursor().position()==upstream
        ? surface.wrapEndCaretRect(textCursor(),cursorWidth()) : QRect{};
    const auto cellCaret=MonoMetrics::gridCaret(this,frame);
    surface.present(frame, [&] {
      if (endCaret.isValid() || cellCaret.isValid() || !frame.selection.ordered().empty())
        MonoMetrics::drawUnselected(this, event->rect(), first, contentOffset(), frame);
      else
        QPlainTextEdit::paintEvent(event);
    }, [&] {
      using Layer = Rendering::Overlay::Layer;
      MonoMetrics::plainOverlays(this, event->region(), frame,
        getPaintContext().cursorPosition >= 0 ? cellCaret : QRect{},
        Rendering::pass<Layer::ColumnSelection>([this](QPainter &p) {
          if (_blockSelectionActive && _blockSelStartBlock >= 0)
            paintBlockSelection(p);
        }),
        Rendering::pass<Layer::LineEndings>([this,endCaret](QPainter &p) {
          if (_lineEndingMarkersEnabled)
            paintLineEndingMarkers(p);
          if (endCaret.isValid() && hasFocus() && getPaintContext().cursorPosition>=0)
            p.fillRect(endCaret,palette().text());
        }));
    });
    if (auto *trace = LayoutTrace::current; trace && !trace->firstPaint &&
        trace->event.isValid() && surface.current(frame))
      trace->firstPaint = trace->event.nsecsElapsed();
  }
  QMimeData *createMimeDataFromSelection() const override {
    return EditorInput::sourceMime(EditHistory::captureSelection(textCursor()),
                                   preferences().value("copyRichByDefault", true).toBool());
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
  void dropEvent(QDropEvent *event) override {
    QDragLeaveEvent leave;
    QMarkdownTextEdit::dragLeaveEvent(&leave);
    ClipboardInput::Drop::deliver(this,event,inputRange,
        [](const QTextCursor &) { return true; },
        [&](ClipboardInput::Delivery *receipt) { insertSource(event->mimeData(),defaultPasteMode()!=PasteMode::Plain,receipt); },
        [&](int a,int b) { if (inputHistory) inputHistory->setUndoSelection(a,b); });
  }
private:
  bool literalTarget(const QTextCursor &c) {
    const int a=c.selectionStart(),z=c.selectionEnd();
    const auto first=document()->findBlock(a),last=document()->findBlock(z);
    if (first==last) return codeBlock(first) ||
        (codeSpanAt && codeSpanAt(first,a-first.position(),z-first.position()));
    const auto fence=surface.sourceFence(first);
    return fence && fence->contains(first.blockNumber()) && fence->contains(last.blockNumber()) &&
           !fence->closer(last.blockNumber());
  }
  void insertSource(const QMimeData *mime, bool preferMarkdown, ClipboardInput::Delivery *drop=nullptr) {
    const ClipboardInput::Target target(this,drop);
    QMimeData prepared;
    if (!BatchProgress::preparePaste(this, mime, prepared, target)) return;
    auto plain=prepared.text();
    const auto supplied=ClipboardInput::markdown(&prepared);
    const bool literal=literalTarget(textCursor());
    if ((literal || !preferMarkdown) && plain.isEmpty() && supplied.isEmpty() && prepared.hasHtml())
      plain=WritingPage::clipboardText(prepared.html()).remove(QChar::ObjectReplacementCharacter);
    const auto markdown=literal || !preferMarkdown ? supplied : Markdown::WebCode::formatted(&prepared,supplied);
    if (!target.current()) return;
    QString text;
    if (clipboardMarkdown && ClipboardKernel::importContent(preferMarkdown, literal,
        !plain.isEmpty(), !markdown.isEmpty(), prepared.hasFormat("application/x-guidance-rich"))) {
      const auto convert = clipboardMarkdown;
      text = convert(target,&prepared);
    }
    if (text.isEmpty())
      text = ClipboardKernel::preferSource(preferMarkdown, literal, !plain.isEmpty(), !markdown.isEmpty())
                 ? markdown : plain;
    // Qt removes a selection even when insertPlainText receives no text.
    // A missing or undecodable clipboard flavor is not a deletion command.
    if (!target.current() || !ClipboardKernel::hasContent(text.size())) return;
    target.committing();
    const auto intent = inputRange.bind(textCursor());
    insertPlainText(RawCode::normalized(text));
  }
};
