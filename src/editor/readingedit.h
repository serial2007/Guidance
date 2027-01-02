#pragma once
#include "editor/overlay.h"
#include "editor/writingpage.h"

// A native one-line editor owns the caret, IME composition, clipboard and
// selection. No provisional text is inserted in the base document.
class ReadingEdit final : public Rendering::OverlayWidget<Rendering::ViewportControl<QTextEdit>, Rendering::Overlay::Layer::Reading> {
  WritingPage *page;
  QList<QTextCursor> targets;
  int index = 0;
  QPointF clicked, draftOrigin;

  QString css;
  Ruby::ReadingFace face;
  Ruby::DraftGeometry shaped;
  bool updating = false;

  void refresh() {
    if (!active() || updating)
      return;
    QScopedValueRollback<bool> guard(updating, true);
    const auto &range = targets.at(index);
    if (range.isNull() || range.document() != page->document())
      return;
    const auto at = page->readingAnchor(range.selectionStart());
    auto f = range.charFormat();
    f.setProperty(Ruby::Reading, EditHistory::captureUnits(document()));
    f.setProperty(Ruby::Style, css);
    auto *doc = page->document();
    Ruby::preview(doc, f);
    face = Ruby::readingFace(f, doc);
    // The toolbar uses the logical face, while this native overlay must
    // match the zoom of the visible reading, including a draft CSS size.
    auto display = face.font;
    display.setPointSizeF(display.pointSizeF() * page->viewpoint().displayZoom() / ZoomMeta::factor(doc));
    shaped = Ruby::draftGeometry({display, face.displayName, face.inherited, face.runs},
                                 f.stringProperty(Ruby::Reading), doc->documentLayout()->paintDevice());
    setFont(display);
    // QWidget resolves inherited font properties against its parent. The
    // draft must shape with the same hinting as the body reading instead.
    document()->setDefaultFont(display);
    auto *layout = document()->begin().layout();
    if (layout->formats() != face.runs) {
      layout->setFormats(face.runs);
      document()->markContentsDirty(0, document()->characterCount());
    }
    auto colors = palette();
    colors.setColor(QPalette::Text, Ruby::ink(f));
    colors.setColor(QPalette::Base, Ruby::background(f));
    setPalette(colors);
    page->refreshReading(range.block());
    page->restoreReading(at);
    place();
    page->viewport()->update();
  }

  void commit() {
    const auto &range = targets.at(index);
    if (range.isNull() || range.document() != page->document())
      return;
    const auto at = page->readingAnchor(range.selectionStart());
    Ruby::preview(page->document());
    const auto cursor = page->textCursor();
    // Qt may combine the projection's format damage with this change.
    // Only the clicked ruby group owns the edit, even after a zoom.
    if (!page->isReadOnly()) {
      const auto intent = page->inputRange.bind(range);
      const auto local = page->history.expectReading(range);
      if (Ruby::change(range, {EditHistory::captureUnits(document()).trimmed(), css}))
        page->history.setUndoSelection(cursor.anchor(), cursor.position(), at.position);
    }
    page->finishLayout();
    if (page->viewpoint().windowed()) page->refreshReading(range.block());
    page->restoreReading(at);
  }

  void activate(int which) {
    index = which;
    const auto &range = targets.at(index);
    const auto f = range.charFormat();
    css = f.stringProperty(Ruby::Style);
    {
      QSignalBlocker block(this);
      setPlainText(f.stringProperty(Ruby::Reading));
    }
    refresh();
    show();
    setFocus(Qt::OtherFocusReason);
    if (clicked.isNull())
      selectAll();
    else
      setTextCursor(cursorForPosition(mapFromParent((clicked - page->documentOffset()).toPoint())));
    page->viewport()->update();
    if (modeChanged)
      modeChanged(true);
  }

public:
  std::function<void(bool)> modeChanged;
  explicit ReadingEdit(WritingPage *view)
      : OverlayWidget(view->viewport()), page(view) {
    setObjectName("readingEdit");
    setAccessibleName("注音");
    setFrameShape(QFrame::NoFrame);
    setAcceptRichText(false);
    setLineWrapMode(QTextEdit::NoWrap);
    setHorizontalScrollBarPolicy(Qt::ScrollBarAlwaysOff);
    setVerticalScrollBarPolicy(Qt::ScrollBarAlwaysOff);
    document()->setDocumentMargin(0);
    // The page already centered the reading. An additional alignment
    // against the rounded child width would shift the native caret.
    auto option = document()->defaultTextOption();
    option.setAlignment(Qt::AlignLeft);
    document()->setDefaultTextOption(option);
    viewport()->setAutoFillBackground(false);
    hide();
    connect(this, &QTextEdit::textChanged, this, [this] { refresh(); });
    // Native caret damage is integer-based. Repaint the one-line overlay
    // to clear the old caret and preserve fractional glyph overhangs.
    connect(this, &QTextEdit::cursorPositionChanged, this, [this] { viewport()->update(); });
    for (auto *bar : {page->verticalScrollBar(), page->horizontalScrollBar()})
      connect(bar, &QScrollBar::valueChanged, this, [this] { place(); });
    page->viewport()->installEventFilter(this);
  }
  bool active() const { return !targets.isEmpty(); }
  int basePosition() const { return active() ? targets.at(index).selectionStart() : -1; }
  bool stepHistory(bool redoStep) {
    if (!active())
      return false;
    if (redoStep ? document()->isRedoAvailable() : document()->isUndoAvailable()) {
      if (redoStep)
        redo();
      else
        undo();
      return true;
    }
    // Never leave a draft or a live range pointing at a restored paragraph.
    finish(true);
    return false;
  }
  void start(const QTextCursor &pressed, QPointF at) {
    if (!pressed.hasSelection() || page->isReadOnly())
      return;
    finish();
    const auto selected = page->textCursor();
    if (selected.hasSelection() && !selected.hasComplexSelection() &&
        selected.selectionStart() <= pressed.selectionStart() && selected.selectionEnd() >= pressed.selectionEnd())
      targets = Ruby::ranges(selected);
    int which = targets.indexOf(pressed);
    if (which < 0) {
      targets = {pressed};
      which = 0;
    }
    clicked = at;
    activate(which);
  }
  void place() {
    if (!active() || targets.at(index).document() != page->document())
      return;
    const auto &range = targets.at(index);
    const auto viewport = page->viewport()->rect();
    const auto bounds = page->viewpoint().readingBounds(range, clicked).translated(-page->documentOffset());
    if (bounds.height() <= 0) {
      auto box = geometry();
      box.moveTop(page->viewpoint().popupEdge(range.blockNumber(), viewport));
      setGeometry(page->viewpoint().popupGeometry(viewport, box));
      return;
    }
    // Clip only at the widget boundary. Keep the fractional origin of the
    // reading separate from the integer space reserved for the native caret.
    auto box = bounds.toAlignedRect();
    box.setWidth(qMax(box.width(), qCeil(document()->idealWidth())) + cursorWidth());
    // The aligned canvas can paint across a fractional widget edge.
    // Include that ink in the child clip, also while the draft grows.
    box.setHeight(qMax(box.height(), qCeil(document()->size().height())));
    box |= shaped.ink.translated(bounds.topLeft()).toAlignedRect();
    box.adjust(-cursorWidth(), 0, cursorWidth(), 0);
    box = Rendering::canvasDamage(box).boundingRect();
    const auto placed = page->viewpoint().popupGeometry(viewport, box);
    draftOrigin = bounds.topLeft() - placed.topLeft();
    setGeometry(placed);
    this->viewport()->update();
  }
  const Ruby::ReadingFace &readingFace() const { return face; }
  void refreshFont() { refresh(); }
  const QString &styleText() const { return css; }
  void setStyleValue(const QString &name, const QString &value) {
    if (!active())
      return;
    css = SourceFormat::withoutProperty(css, name);
    if (!value.isEmpty()) {
      if (!css.isEmpty())
        css += ';';
      css += name + ":" + value;
    }
    refresh();
    setFocus();
  }
  void finish(bool focus = false) {
    if (!active())
      return;
    settlePreedit();
    commit();
    targets.clear();
    hide();
    if (modeChanged)
      modeChanged(false);
    if (focus)
      page->setFocus();
    page->viewport()->update();
  }

protected:
  void paintEvent(QPaintEvent *event) override {
    // Keep Qt's native selection, IME and blinking caret. Only the private
    // draft line moves, never a published line from the body document.
    auto *layout = document()->begin().layout();
    if (layout->lineCount() == 1) {
      QPainter painter(viewport());
      Rendering::alignCanvas(painter, viewport()->mapTo(page->viewport(), QPoint()));
      auto line = layout->lineAt(0);
      const auto inset = line.naturalTextRect().left() - line.x();
      const auto ascent = shaped.ascent > 0 ? shaped.ascent : line.ascent();
      const auto top = Ruby::paintTop(painter.deviceTransform(), draftOrigin, ascent);
      auto origin = painter.worldTransform().map(top) + QPointF(-inset, ascent - line.ascent());
      // QTextLine stores 26.6 coordinates. Pick the nearest representable
      // phase instead of truncating a fractional position toward the left.
      origin.rx() = qRound64(origin.x() * 64.) / 64.;
      if (line.position() != origin) {
        surface.invalidate();
        line.setPosition(origin);
      }
    }
    QTextEdit::paintEvent(event);
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (event->type() == QEvent::Resize && watched == page->viewport() && active())
      QTimer::singleShot(0, this, [this] { place(); });
    return QTextEdit::eventFilter(watched, event);
  }
  void insertFromMimeData(const QMimeData *data) override {
    insertPlainText(data->text().replace(QRegularExpression("[\\r\\n\\x{2028}\\x{2029}]+"), " "));
  }
  void focusOutEvent(QFocusEvent *event) override {
    QTextEdit::focusOutEvent(event);
    if (event->reason() != Qt::PopupFocusReason)
      QTimer::singleShot(0, this, [this] {
        auto *w = QApplication::focusWidget();
        if (active() && !hasFocus() && (!w || (!qobject_cast<QComboBox *>(w) &&
            !qobject_cast<QComboBox *>(w->parentWidget()) && !qobject_cast<QToolButton *>(w))))
          finish();
      });
  }
  bool event(QEvent *event) override {
    if (event->type() == QEvent::ShortcutOverride || event->type() == QEvent::KeyPress) {
      auto *key = static_cast<QKeyEvent *>(event);
      const auto k = key->key();
      const bool undoKey = key->matches(QKeySequence::Undo);
      const bool redoKey = key->matches(QKeySequence::Redo) ||
          (k == Qt::Key_Y && key->modifiers() == Qt::ControlModifier);
      if (undoKey || redoKey) {
        event->accept();
        if (event->type() == QEvent::KeyPress && !stepHistory(redoKey)) {
          if (redoKey)
            page->redoWithCursor();
          else
            page->undoWithCursor();
        }
        return true;
      }
      const bool tab = k == Qt::Key_Tab || k == Qt::Key_Backtab;
      if (tab || k == Qt::Key_Escape || k == Qt::Key_Return || k == Qt::Key_Enter) {
        event->accept();
        if (event->type() == QEvent::ShortcutOverride)
          return true;
        const int next = index + (k == Qt::Key_Backtab || key->modifiers().testFlag(Qt::ShiftModifier) ? -1 : 1);
        if (tab && next >= 0 && next < targets.size()) {
          commit();
          clicked = {};
          activate(next);
        } else {
          finish(true);
        }
        return true;
      }
    }
    return ViewportControl::event(event);
  }
};
