#pragma once
#include "document/draftinterval.h"
#include "editor/overlay.h"
#include "editor/choicebox.h"
#include "editor/writingpage.h"
#include "editor/zoomedit.h"

class FormulaSourceEdit : public Rendering::ViewportControl<QPlainTextEdit> {
public:
  std::function<void(int)> zoomStep;
  std::function<bool(bool, bool, bool)> finish;
  std::function<bool()> display;
  // Only the matching typed opener grants a key the right to close
  // this draft. Reopening an object or changing mode revokes it.
  std::optional<bool> typedOpener;
  explicit FormulaSourceEdit(QWidget *parent = nullptr)
      : ViewportControl(parent) {
    setPaperPalette(this);
  }
  bool closeDelimiter() {
    const auto c = inputCursor();
    const auto line = c.block().text();
    const bool paired = display();
    const bool tail = line.endsWith('$');
    const int end = line.size() - int(paired && tail);
    int i = end;
    while (i > 0 && line[i - 1] == '\\')
      --i;
    if (!DraftKernel::closeDraft(typedOpener==paired,isReadOnly(),c.hasSelection(),c.atEnd(),
                                 paired,tail,(end-i)%2))
      return false;
    // A delimiter inside a TeX group belongs to the group, including
    // inline math nested in a text command. Keep draft edits literal.
    int depth=0;
    bool quoted=false;
    for (auto block=document()->begin();block.isValid();block=block.next()) {
      const auto units=block.text();
      quoted=false;
      for (const auto ch:units) {
        if (quoted) quoted=false;
        else if (ch==u'\\') quoted=true;
        else if (ch==u'{') ++depth;
        else if (ch==u'}' && depth) --depth;
      }
    }
    if (depth)
      return false;
    // A closing token is removed from the submitted copy. A stale or
    // locked target cannot consume text or modify the draft's undo stack.
    return finish(true, false, paired);
  }

protected:
  QFont inputMethodFont(const QFont &) const override {
    return MonoMetrics::inputFont(document()->defaultFont());
  }
  void refreshCompositionFormats(const MonoMetrics::CompositionRows &affected) override {
    // Qt normally reinstalls the formula highlighter itself. Rebuild a
    // missing row only, without changing the document's insertion font.
    auto *syntax = document()->findChild<QSyntaxHighlighter *>();
    if (!syntax) return;
    affected.visit(textCursor().block(),[&](const QTextBlock &b) {
      if (b.length()<=1) return;
      for (const auto &range : b.layout()->formats())
        if (!range.format.boolProperty(MonoMetrics::PreeditGrid)) return;
      syntax->rehighlightBlock(b);
    });
  }
  void inputMethodEvent(QInputMethodEvent *event) override {
    if (event->preeditString().isEmpty() || isReadOnly())
      return ViewportControl::inputMethodEvent(event);
    const auto grid=MonoMetrics::grid(document()->defaultFont());
    QInputMethodEvent projected(event->preeditString(),MonoMetrics::preedit(*event,grid));
    projected.setCommitString(event->commitString(),event->replacementStart(),event->replacementLength());
    ViewportControl::inputMethodEvent(&projected);
    event->setAccepted(projected.isAccepted());
  }
  void mousePressEvent(QMouseEvent *event) override {
    restartTextSelection(this, event);
    ViewportControl::mousePressEvent(event);
  }
  void paintEvent(QPaintEvent *event) override {
    const auto frame = surface.prepare();
    const auto first = firstVisibleBlock();
    const auto cellCaret=MonoMetrics::gridCaret(this,frame);
    surface.present(frame, [&] {
      if (cellCaret.isValid() || !frame.selection.ordered().empty())
        MonoMetrics::drawUnselected(this, event->rect(), first, contentOffset(), frame);
      else
        QPlainTextEdit::paintEvent(event);
    }, [&] {
      MonoMetrics::plainOverlays(this, event->region(), frame, getPaintContext().cursorPosition >= 0 ? cellCaret : QRect{});
    });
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
      finish(false, false, false);
      return;
    }
    if ((key == Qt::Key_Return || key == Qt::Key_Enter) &&
        (ctrl || (!display() && mods == Qt::NoModifier))) {
      finish(true, false, false);
      return;
    }
    if (!c.hasSelection() && mods == Qt::NoModifier &&
        ((key == Qt::Key_Left && c.atStart()) || (key == Qt::Key_Right && c.atEnd()))) {
      finish(true, key == Qt::Key_Left, false);
      return;
    }
    if (!ctrl && event->text() == "$" && closeDelimiter())
      return;
    ViewportControl::keyPressEvent(event);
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

// Some styles inset the spin frame even when the two widgets have exactly
// the same geometry. Use the toolbar field frame and keep native step buttons.
class ToolbarScaleBox final : public QDoubleSpinBox {
  void paintEvent(QPaintEvent *) override {
    QStylePainter painter(this);
    QStyleOptionFrame frame;
    frame.initFrom(this);
    frame.lineWidth = style()->pixelMetric(QStyle::PM_DefaultFrameWidth, &frame, this);
    frame.state |= QStyle::State_Sunken;
    painter.drawPrimitive(QStyle::PE_PanelLineEdit, frame);
    QStyleOptionSpinBox buttons;
    initStyleOption(&buttons);
    buttons.subControls = QStyle::SC_SpinBoxUp | QStyle::SC_SpinBoxDown;
    buttons.frame = false;
    painter.setClipRect(style()->subControlRect(QStyle::CC_SpinBox, &buttons, QStyle::SC_SpinBoxUp, this)
                        | style()->subControlRect(QStyle::CC_SpinBox, &buttons, QStyle::SC_SpinBoxDown, this));
    painter.drawComplexControl(QStyle::CC_SpinBox, buttons);
  }
};

// A viewport child, deliberately outside QTextDocument's layout and history.
class FormulaPanel : public Rendering::OverlayWidget<QFrame, Rendering::Overlay::Layer::Formula> {
  // QTextCursor automatically follows replacement text, even when an
  // original object has been removed. Keep the authorized old range
  // independently. Its owner is renewed for every opening of the panel.
  struct Draft {
    QPointer<QTextDocument> document;
    std::optional<DraftKernel::Interval> range;
    int size;
    const bool reversed, inserting, originalMode;
    const QString originalSource;
    bool publishing = false;
    Draft(const QTextCursor &c, bool create, bool display, const QString &text)
        : document(c.document()), range(DraftKernel::Interval{c.selectionStart(),c.selectionEnd()}),
          size(document->characterCount()-1), reversed(c.anchor()>c.position()), inserting(create),
          originalMode(display), originalSource(text) {}
  };
  std::shared_ptr<Draft> active;
  QPushButton *done = nullptr;
  WritingPage *page;
  ContextToolBar *controls;
  ZoomPercentEdit *percent = new ZoomPercentEdit;
  Formula::Highlighter *highlighter;
  QLabel *caption = new QLabel("LaTeX");
  QVBoxLayout *box = new QVBoxLayout;
  QHBoxLayout *row = new QHBoxLayout;
  QHBoxLayout *zoomButtons = new QHBoxLayout;
  QHBoxLayout *actions = new QHBoxLayout;
  bool placing = false;
  // Opening the edit controls may need extra room below the formula.
  // Remember the logical target and its viewport coordinate, not a
  // QTextLine or a document-space Y that a width change can invalidate.
  qreal originalY = -1;
  int originalScroll = 0, originalRevision = -1;
  QSize originalViewport;
  bool revealed = false, extended = false;
  void restoreRange(const QTextCursor &edited) {
    if (edited.isNull() || edited.document() != page->document()) return;
    if (extended) page->viewpoint().restoreTrackLimit();
    if (!revealed || originalY < 0 || originalRevision != page->document()->revision())
      return;
    auto anchor = edited;
    anchor.setPosition(edited.selectionStart());
    const auto rect = page->viewpoint().caret(anchor);
    if (rect.height() <= 0) return;
    const auto y = qMin(originalY, qreal(qMax(0, page->viewport()->height()-rect.height())));
    page->alignToViewportTop(anchor, y, originalViewport.width() == page->viewport()->width() && y == originalY
                                       ? originalScroll : -1);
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
  ChoiceBox *mode = new ChoiceBox;
  QDoubleSpinBox *scale = new ToolbarScaleBox;
  QToolButton *download = new QToolButton;
  using Ticket = std::shared_ptr<const Draft>;
  Ticket ticket() const { return active; }
  bool inserting() const { return active && active->inserting; }
  bool publishing() const { return active && active->publishing; }
  [[nodiscard]] auto reserve() {
    // Check the old view before the authorized replacement increments
    // the document revision. The new range is for view restoration only.
    if (originalRevision != page->document()->revision()) originalY = -1;
    return QScopedValueRollback<bool>(active->publishing,true);
  }
  // charFormat() at the focus of a reversed selection may refer to
  // the preceding character. Read the one selected unit from its end.
  static QTextCharFormat selectedFormula(QTextCursor c) {
    if (c.isNull() || c.selectionEnd()-c.selectionStart()!=1 ||
        c.document()->characterAt(c.selectionStart())!=QChar::ObjectReplacementCharacter) return {};
    c.setPosition(c.selectionEnd());
    return c.charFormat();
  }
  bool ownsFormula(const QTextCursor &c) const {
    if (!active || c.isNull() || c.document()!=active->document) return false;
    const auto f=selectedFormula(c);
    return DraftKernel::sameObject(c.selectionEnd()-c.selectionStart(),
        c.document()->characterAt(c.selectionStart())==QChar::ObjectReplacementCharacter,
        FormulaMeta::isFormula(f),f.stringProperty(FormulaMeta::Source)==active->originalSource,
        f.boolProperty(FormulaMeta::Display)==active->originalMode);
  }
  QTextCursor target() const {
    if (!active || !active->range || !active->document || active->document!=page->document() ||
        active->size!=active->document->characterCount()-1) return {};
    const auto [a,z]=*active->range;
    QTextCursor c(active->document);
    c.setPosition(active->reversed ? z : a);
    c.setPosition(active->reversed ? a : z, QTextCursor::KeepAnchor);
    return c;
  }
  void observe(QTextDocument *doc, int pos, int removed, int added) {
    if (!active || !active->range || active->document!=doc || (!removed && !added)) return;
    const int size = doc->characterCount()-1;
    if (!SourceEdit::InputRange::editableExtent(active->size,size,pos,removed,added)) {
      active->range.reset();
      return;
    }
    active->range = active->range->follow(pos,removed,added);
    active->size = size;
  }
  void setLocked(bool locked) {
    input->setReadOnly(locked);
    mode->setEnabled(!locked);
    done->setEnabled(!locked);
  }
  FormulaPanel(WritingPage *view, ContextToolBar *bar)
      : OverlayWidget(view->viewport()), page(view), controls(bar) {
    hide();
    setObjectName("formulaPanel");
    setCursor(Qt::ArrowCursor);
    download->setText("下载图片");
    download->setToolButtonStyle(Qt::ToolButtonTextOnly);
    download->setAutoRaise(true);
    download->setCursor(Qt::PointingHandCursor);
    mode->setCursor(Qt::PointingHandCursor);
    setAutoFillBackground(true);
    setFrameShape(QFrame::StyledPanel);
    auto *options = new QWidget;
    options->setObjectName("formulaOptions");
    // Let the text tool button set the same row height as the format painter.
    mode->setSizePolicy(mode->sizePolicy().horizontalPolicy(), QSizePolicy::Ignored);
    scale->setSizePolicy(scale->sizePolicy().horizontalPolicy(), QSizePolicy::Ignored);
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
    options->setSizePolicy(QSizePolicy::Fixed, QSizePolicy::Fixed);
    controls->addWidget(options);
    controls->setMinimumWidth(options->sizeHint().width() + 24);
    setLayout(box);
    box->setContentsMargins(2, 2, 2, 2);
    box->setSpacing(2);
    input->setObjectName("formulaSource");
    input->setTabChangesFocus(false);
    input->setFrameShape(QFrame::NoFrame);
    // The panel already supplies an outer inset. Use the same small inner
    // inset so a short draft does not scroll just to expose a second margin.
    input->document()->setDocumentMargin(contentsMargins().left());
    input->setWordWrapMode(QTextOption::WrapAtWordBoundaryOrAnywhere);
    setWrap(preferences().value("formulaWrap", true).toBool());
    input->setVerticalScrollBarPolicy(Qt::ScrollBarAsNeeded);
    input->setMinimumHeight(20);
    highlighter = new Formula::Highlighter(input->document());
    box->addWidget(input, 1);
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
      return b;
    };
    input->display = [this] { return mode->currentIndex() == 1; };
    connect(mode,&QComboBox::currentIndexChanged,this,[this] { input->typedOpener.reset(); });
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
    done = button(actions, "完成", [this] { input->finish(true, false, false); });
    button(actions, "取消", [this] { input->finish(false, false, false); });
    for (auto *scroll : {page->verticalScrollBar(), page->horizontalScrollBar()})
      connect(scroll, &QScrollBar::valueChanged, this, [this] { place(false); });
    connect(page->verticalScrollBar(), &QScrollBar::actionTriggered, this,
            [this] { originalY = -1; }); // A deliberate scroll supersedes the saved position.
    connect(input, &QPlainTextEdit::textChanged, this, [this] { place(); });
    connect(mode, &QComboBox::activated, input, [this] { input->setFocus(); });
    connect(mode, &QComboBox::currentIndexChanged, this, [this] { place(); });
  }
  void setWrap(bool on) {
    input->setLineWrapMode(on ? QPlainTextEdit::WidgetWidth : QPlainTextEdit::NoWrap);
    input->setHorizontalScrollBarPolicy(on ? Qt::ScrollBarAlwaysOff : Qt::ScrollBarAsNeeded);
    place();
  }
  void placeOnResize() {
    // Keep the panel beneath a visible equation when the viewport shrinks.
    // A deliberate scroll releases this anchor until the next edit opens.
    place(originalY >= 0);
  }
  void place(bool ensureVisible = true) {
    const auto target = this->target();
    const bool inserting = this->inserting();
    if (placing || isHidden() || target.isNull() || target.document() != page->document())
      return;
    QScopedValueRollback<bool> guard(placing, true);
    auto bounds = page->viewport()->rect();
    const auto screen = page->screen()->availableGeometry();
    const bool alignToColumn = !input->display() ||
        (!inserting && !target.charFormat().boolProperty(FormulaMeta::Display));
    if (alignToColumn) {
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
    box->setDirection(QBoxLayout::TopToBottom);
    auto minimum = minimumSizeHint();
    auto anchor = target;
    anchor.setPosition(target.selectionStart());
    auto frame = [&] {
      const auto caret = page->viewpoint().caret(anchor);
      if (caret.height() <= 0) return QRectF();
      return inserting ? QRectF(caret)
                       : page->formulaFrame(anchor.position(), target.charFormat().toImageFormat());
    };
    const auto original = frame();
    // Both modes share the same vertical anchor. Reserve the rendered
    // formula (or insertion line) before sizing the editable draft.
    constexpr int gap = 2;
    const int reserve = qCeil(original.bottom()) - qFloor(original.top()) + gap;
    const int maxHeight = qMin(bounds.height(), qMax(minimum.height(),
        qMin(screen.height() / 3, bounds.height() - reserve)));
    // Measure against the available column, never against the previous panel width.
    auto *doc = input->document();
    const int margin = qCeil(2 * doc->documentMargin());
    const int verticalInsets = insets.top() + insets.bottom();
    int footer = verticalInsets + box->spacing() + row->sizeHint().height();
    const int padding = margin + input->cursorWidth() + 2;
    const int available = qMax(1, bounds.width() - sides - padding);
    const bool wrap = input->lineWrapMode() != QPlainTextEdit::NoWrap;
    qreal textHeight = margin + 2;
    int textWidth = 0;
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
        textHeight += line.height();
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
    // On a short, wide screen the draft itself can fit but the footer
    // can push it over the height limit. Use spare width only if the
    // measured lines and controls both fit without extra wrapping.
    if (textHeight + footer > maxHeight && textHeight + verticalInsets <= maxHeight) {
      const auto direction = row->direction();
      row->setDirection(QBoxLayout::TopToBottom);
      const auto controlsSize = row->sizeHint();
      const int extra = controlsSize.width() + box->spacing();
      if (textWidth + extra <= available && controlsSize.height() + verticalInsets <= maxHeight) {
        box->setDirection(QBoxLayout::LeftToRight);
        minimum = minimumSizeHint();
        textWidth += extra;
        footer = verticalInsets;
      } else {
        row->setDirection(direction);
      }
    }
    const bool overflow = textHeight + footer > maxHeight;
    if (overflow)
      textWidth += input->verticalScrollBar()->sizeHint().width();
    const int width = qMin(bounds.width(), qMax(minimum.width(), textWidth + sides + padding));
    const int height = qMin(maxHeight, qMax(minimum.height(), qCeil(textHeight) + footer));
    if (ensureVisible && original.height() > 0 && original.bottom() >= bounds.top() &&
        original.top() <= bounds.bottom()) {
      const int extent = qMin(bounds.height(), reserve + height);
      page->viewpoint().revealOverlay(*page, anchor,
          qCeil(original.bottom()) + gap + height - extent - bounds.top(),
          extent, bounds.height(), revealed, extended);
    }
    const auto rect = frame();
    const auto alignment = anchor.blockFormat().alignment();
    qreal left = rect.left();
    if (alignToColumn)
      left = bounds.left();
    else if (rect.height() <= 0)
      left = x();
    else if (alignment.testFlag(Qt::AlignHCenter))
      left = rect.center().x() - width / 2.0;
    else if (alignment.testFlag(Qt::AlignRight))
      left = rect.right() - width;
    const int y = rect.height() > 0 ? qCeil(rect.bottom()) + gap :
        page->viewpoint().popupEdge(anchor.blockNumber(), bounds);
    const QRect desired(qRound(left), y, width, height);
    auto avoid = rect.toAlignedRect();
    if (rect.height() > 0) avoid.adjust(0, -gap, 0, gap);
    // Passive scrolling must never re-reveal the formula. If it is near
    // the lower edge, put the editor above it or pin it to the viewport.
    auto placed = page->viewpoint().popupGeometry(bounds, desired, avoid, {}, minimum.height());
    if (placed.isEmpty()) placed = page->viewpoint().popupGeometry(bounds, desired);
    input->setVerticalScrollBarPolicy(textHeight + footer > placed.height()
                                        ? Qt::ScrollBarAsNeeded : Qt::ScrollBarAlwaysOff);
    setGeometry(placed);
  }
  void open(const QTextCursor &cursor, bool create, bool display, const QString &text,
            bool select, bool fromRight, bool typed=false) {
    active = std::make_shared<Draft>(cursor,create,display,text);
    const auto target = cursor;
    // Re-entering a just-committed formula must leave its original pixels
    // and the draft anchor unchanged until this edit closes.
    if (!create) {
      const auto tex = FormulaMeta::typeset(selectedFormula(cursor));
      if (Formula::pending(cursor.document(), tex, display))
        cursor.document()->setProperty("guidanceFormulaDraft", Formula::renderKey(tex, display));
    }
    auto anchor = target;
    anchor.setPosition(target.selectionStart());
    const auto rect = page->viewpoint().caret(anchor);
    originalY = rect.height() > 0 && rect.bottom() >= 0 && rect.top() < page->viewport()->height()
        ? qMax(0., page->viewpoint().lineTop(anchor).value_or(rect.top())) : -1;
    originalScroll = page->verticalScrollBar()->value();
    originalViewport = page->viewport()->size();
    originalRevision = page->document()->revision();
    revealed = extended = false;
    if (page->textCursor().hasSelection()) {
      auto caret = target;
      caret.setPosition(target.selectionStart());
      page->setTextCursor(caret);
    }
    mode->setCurrentIndex(int(display));
    input->typedOpener=typed ? std::optional<bool>(display) : std::nullopt;
    input->setPlainText(text);
    setPoints(preferences().value("formulaEditorFontSize", BasePoints).toDouble());
    if (select)
      input->selectAll();
    else
      input->moveCursor(fromRight ? QTextCursor::End : QTextCursor::Start);
    show();
    controls->setActive(true);
    place();
    input->setFocus();
    syncHistory();
    // A toolbar wrap can resize the viewport and reset the scroll range
    // after the first placement. Reveal the panel in the settled layout.
    QTimer::singleShot(0, this, [this,issued=std::weak_ptr<const Draft>(active)] {
      if (const auto ticket=issued.lock(); ticket && ticket==active) place();
    });
  }
  void dismiss(const QTextCursor &published = {}) {
    const auto points = input->font().pointSizeF();
    if (!qFuzzyCompare(points, preferences().value("formulaEditorFontSize", BasePoints).toDouble()))
      preferences().setValue("formulaEditorFontSize", points);
    const auto edited = published.isNull() ? target() : published;
    if (!published.isNull() && published.document()==page->document())
      originalRevision = published.document()->revision();
    const auto old = std::exchange(active,{});
    if (old && old->document)
      old->document->setProperty("guidanceFormulaDraft", {});
    hide();
    if (active) return;
    auto caret = input->textCursor();
    caret.clearSelection();
    input->setTextCursor(caret);
    controls->setActive(false);
    if (!edited.isNull()) restoreRange(edited);
    else if (extended && old && old->document==page->document()) page->viewpoint().restoreTrackLimit();
    syncHistory();
  }
};
