#pragma once
#include "document/columnbinding.h"
#include "document/ownercomparison.h"
#include "editor/switchmapping.h"
#include "app/desktoplaunch.h"
#include "document/delimiterkernel.h"
#include "document/markupkernel.h"
#include "document/markuptoken.h"
#include "document/location.h"
#include "document/typingkernel.h"
#include "document/repairkernel.h"
#include "editor/choicebox.h"
#include <future>
#include "editor/documentprogress.h"
#include "editor/blocksummary.h"
#include "editor/bodyowners.h"
#include "editor/paragraphcommand.h"
#include "editor/editedblocks.h"
#include "editor/tableprojection.h"
#include "editor/cursorcontext.h"
#include "editor/draftlines.h"
#include "editor/externalrows.h"
#include "editor/reloadmapping.h"
#include "editor/dictionarypanel.h"
#include "editor/formulapanel.h"
#include "editor/formattoolbar.h"
#include "editor/markdownsourceedit.h"
#include "editor/readingedit.h"
#include "editor/sourceoutline.h"
#include "editor/outlinebranch.h"
#include "document/sourceedit.h"
#include "document/markdowntable.h"
#include "document/render.h"

namespace EditorInput {
constexpr bool scrollStep(int key, Qt::KeyboardModifiers mods, bool reading) {
  return (key == Qt::Key_Up || key == Qt::Key_Down) &&
         ((reading && mods == Qt::NoModifier) || mods == (Qt::ControlModifier | Qt::AltModifier));
}
static_assert(scrollStep(Qt::Key_Up, Qt::NoModifier, true) &&
              scrollStep(Qt::Key_Down, Qt::ControlModifier | Qt::AltModifier, false) &&
              !scrollStep(Qt::Key_Down, Qt::NoModifier, false) &&
              !scrollStep(Qt::Key_Up, Qt::ShiftModifier, true) &&
              !scrollStep(Qt::Key_Left, Qt::NoModifier, true));

constexpr bool preferCrlf(int pairs, int singles, bool firstIsPair, bool cached) {
  if (!pairs && !singles) return cached;
  return pairs == singles ? firstIsPair : pairs > singles;
}
static_assert(!preferCrlf(0, 0, false, false) && preferCrlf(0, 0, false, true) &&
              !preferCrlf(1, 2, true, true) && preferCrlf(2, 1, false, false) &&
              !preferCrlf(1, 1, false, true) && preferCrlf(1, 1, true, false),
              "Only a single-line document takes its line ending from local preferences");
}

namespace GuidanceObservation { struct Wire; }
class Editor : public QFrame {
public:
  using ViewPosition = UndoHistory::ViewPosition;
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
  DictionaryPanel *dictionaryPanel = nullptr;
  QTimer dictionaryTimer;
  // All three parts of a pending conversion have one lifetime. A
  // matching text suffix alone cannot authorize restoring old history.
  struct PendingDelimiter {
    QPointer<QTextDocument> document;
    int end;
    int width;
    bool money;
    UndoHistory::Suspended history;
    quint64 group;
    bool matches(const QTextCursor &cursor, bool tick) const {
      const int column = cursor.positionInBlock();
      if (group != cursor.blockFormat().property(BlockMeta::FenceOwner).toULongLong()) return false;
      const bool attached = document && document == cursor.document();
      // Width zero means this uninterrupted run has already issued
      // its one command. No history or pending glyph is owned then.
      if (!width) return tick && attached && !cursor.hasSelection() && cursor.position()==end;
      return MarkupKernel::consecutive(cursor.position(), end, width, column,
          attached, !cursor.hasSelection(), attached && end>0 &&
          document->characterAt(end-1)==(money ? u'$' : u'`'));
    }
  };
  std::optional<PendingDelimiter> delimiter;
  bool taskSeparatorPending = false;
  Formatting formatting{page, page->imageFiles};
  Office *office = new Office(page, &formatting);
  MarkdownSourceEdit *source = new MarkdownSourceEdit;
  QString pressedLink;
  QTextCursor pressedReading;
  ReadingEdit *readingEdit = new ReadingEdit(page);
  bool manualReadOnly = false;
  MarkdownSourceEdit::Link controlLink;
  QString imageFile(const QString &name) const {
    const auto path = ImageFiles::localPath(page->document()->baseUrl(), name);
    if (path.isEmpty() || !QFileInfo(path).isFile() || QImageReader::imageFormat(path).isEmpty())
      return {};
    return path;
  }
  void openImage(const QString &name) {
    const auto path = imageFile(name);
    if (!path.isEmpty())
      page->imageFiles.openDefault(path);
    else if (const auto url = QUrl(name); url.scheme() == "https" || url.scheme() == "http")
      QDesktopServices::openUrl(url);
  }
  UndoHistory sourceHistory;
  QStackedWidget *pages = new QStackedWidget;
  QToolButton *sourceMode = nullptr;
  // 保持宿主的静态类型，禁止用 QPlainTextEdit* 合并源码和公式控件。
  // 一旦擦除类型，Qt 的非虚方法会直接绕过 Viewpoint。
  template<class Action> decltype(auto) withActiveView(Action action) const {
    if (editingFormula()) return action(*formulaPanel->input);
    if (inSource()) return action(*source);
    return action(*page);
  }
  FlowToolBar *tools = new FlowToolBar;
  ContextToolBar *tableTools = new ContextToolBar;
  QList<QAction *> tableLayoutActions;
  ContextToolBar *codeTools = new ContextToolBar;
  ContextToolBar *inlineTools = new ContextToolBar;
  QAction *language = nullptr;
  QTimer outlineTimer, codeHighlightTimer;
  QAction *bold, *italic, *strike, *underline;
  QAction *unorderedList, *orderedList, *taskList;

  bool loading = false;
  bool applyingCodeHighlight = false;
  static_assert(!std::is_constructible_v<Rendering::Render, SourceEdit::Edit> &&
                !std::is_constructible_v<SourceEdit::Edit, Rendering::Render> &&
                !std::is_invocable_v<decltype(&SourceEdit::Edit::commit), Rendering::Render &&, QString>,
                "Rendering and source editing must remain separate");
  SourceEdit::Document committed;
  const QString &markdown = committed.text();
  const QString &html = committed.rich();
  ChoiceBox *lineEndings = new ChoiceBox;
  QToolButton *formatButton = new QToolButton;
  QAction *formatAll = new QAction("格式化全部", this);
  QAction *formatSelection = new QAction("格式化选中", this);
  QAction *convertAll = new QAction("全文格式化为 Markdown", this);
  static bool hasStyles(const QString &text) {
    static const QRegularExpression styled(
        R"(<(?:span|font|u|sub|sup|ruby|table|style)\b|<[a-z][^>\n]*\sstyle\s*=|<!--guidance-(?:tables|formulas):)",
        QRegularExpression::CaseInsensitiveOption);
    if (!text.contains(u'<')) return false;
    auto hits = styled.globalMatch(text);
    if (!hits.hasNext()) return false;
    // A style example inside a fence is literal source. Treating it as
    // authored HTML routes the entire file through a Markdown export on a
    // mode switch and can silently merge adjacent code languages.
    if (!text.contains(u"```") && !text.contains(u"~~~")) return true;
    int active = 0;
    auto next = hits.next().capturedStart();
    for (const auto line : QStringView(text).tokenize(u'\n')) {
      const auto token = RawCode::FenceBoundary::read(line);
      const bool literal = active || token.marker;
      if (!active) active = token.marker;
      else if (token.closes(active)) active = 0;
      const auto end = line.data()-text.constData()+line.size();
      while (next < end) {
        if (!literal) return true;
        if (!hits.hasNext()) return false;
        next = hits.next().capturedStart();
      }
    }
    return false;
  }
  QString portableMarkdown(const QString &text, QString *hidden = nullptr) {
    if (!hasStyles(text))
      return text;
    QTextDocument doc;
    doc.setLayoutEnabled(false);
    doc.setUndoRedoEnabled(false);
    doc.setBaseUrl(page->document()->baseUrl());
    parseSource(&doc, text);
    const auto plain = Markdown::write(&doc, true);
    // Keep the same parsed document for the edit baseline. Reimporting it
    // here would also repeat table and formula processing on every visit.
    if (hidden && plain != text) {
      spaceParagraphs(&doc);
      *hidden = RichDocument::write(&doc);
    }
    return plain;
  }
  QString viewMarkdown() {
    return page->pureMarkdown && !page->linkPage ? portableMarkdown(markdown) : markdown;
  }
  void formatSourceAsMarkdown(bool whole = false) {
    auto cursor = source->textCursor();
    const int anchor = cursor.anchor(), pos = cursor.position();
    if (whole)
      cursor.select(QTextCursor::Document);
    if (!cursor.hasSelection() || source->isReadOnly())
      return;
    const int start = cursor.selectionStart();
    const auto text = EditHistory::captureSelection(cursor);
    whole |= start == 0 && cursor.selectionEnd() == source->document()->characterCount() - 1;
    // Convert only complete styled runs; leave surrounding Markdown and code literal.
    static const QRegularExpression styled(
        R"rx(<(span|a)\b[^>]*\sstyle\s*=\s*"[^"]*"[^>]*>[^<]*</\1>)rx",
        QRegularExpression::CaseInsensitiveOption);
    auto matches = styled.globalMatch(whole ? QString() : text);
    QString result;
    int copied = 0;
    while (matches.hasNext()) {
      const auto m = matches.next();
      const auto block = source->document()->findBlock(start + m.capturedStart());
      if (source->codeBlock(block) ||
          (source->highlighter() && source->highlighter()->isPosInACodeSpan(
              block.blockNumber(), start + m.capturedStart() - block.position())))
        continue;
      QTextDocument run;
      Markdown::readHtml(run,m.captured());
      result += text.mid(copied, m.capturedStart() - copied) + Markdown::write(&run, true);
      copied = m.capturedEnd();
    }
    result += text.mid(copied);
    if (whole)
      result = portableMarkdown(text);
    if (result == text && sourceHistory.origins.rich.isEmpty())
      return;
    cursor.beginEditBlock();
    cursor.insertText(result);
    cursor.endEditBlock();
    if (whole)
      sourceHistory.origins = {};
    sourceHistory.setUndoSelection(anchor, pos);
    if (whole && anchor == pos)
      cursor.setPosition(qMin(pos, int(result.size())));
    else
      cursor.setPosition(start, QTextCursor::KeepAnchor);
    source->setTextCursor(cursor);
  }
  void formatSource(bool selectionOnly) {
    const auto cursor = source->textCursor();
    if (selectionOnly && !cursor.hasSelection())
      return;
    const auto text = sourceUnits();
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
  QString originalEndings, normalizedOriginal;
  int originalEndingIndex = 0;
  QString serializedText(QString value) const {
    if (!originalEndings.isNull() && lineEndings->currentIndex() == originalEndingIndex) {
      if (value == normalizedOriginal) return originalEndings;
      if (sameSnapshot(value, markdown) && sameSnapshot(committed.pieces().original(), normalizedOriginal))
        return SourceEdit::preserveEndings(originalEndings, committed.pieces(), originalEndingIndex == 1);
      return SourceEdit::preserveEndings(originalEndings, normalizedOriginal,
                                         RawCode::normalized(value), originalEndingIndex == 1);
    }
    value = RawCode::normalized(value);
    if (lineEndings->currentIndex() == 1)
      value.replace("\n", "\r\n");
    return value;
  }
  bool standaloneFile = false;
  // The status-bar Markdown view belongs to this open file. It is separate
  // from the notebook preference and from the source/body cursor domain.
  std::optional<bool> fileMarkdownChoice;
  bool fileMarkdownMode(const QString &body, const QString &rich) const {
    if (fileMarkdownChoice) return *fileMarkdownChoice;
    return rich.isEmpty() && !hasStyles(body);
  }
  QPointer<QWidget> folderPane;
  bool contentDirty = false;
  // The source is authoritative. The export of the same unedited view
  // is a comparison baseline only, never a replacement for the source.
  SourceEdit::Baseline bodyBaseline;
  Logical::BodyOwners bodyOwners;
  // Only an actual edit in the body grants the ends of this fence.
  // A raw edit, loading, undo and display-only changes grant nothing.
  QSet<quint64> editedFences;
  void noteFenceEdit(const QTextBlock &block) {
    const auto group = Logical::BodyOwners::groupOf(block);
    if (bodyOwners.extended(group)) editedFences.insert(group);
  }
  void finishFenceWidths() {
    const auto groups = std::exchange(editedFences,{});
    QVector<Logical::BodyOwners::Slice> cuts;
    for (const auto group : groups) {
      const auto *pair = bodyOwners.extended(group);
      if (!pair) continue;
      for (auto edge : {pair->opener, pair->closer}) {
        edge.first += pair->minimum;
        if (edge.first < edge.last) cuts.append(edge);
      }
    }
    if (cuts.isEmpty()) return;
    // Both handles came from the newly bound, post-edit source. Remove
    // suffixes only, in reverse order. No padding or info string is owned.
    std::sort(cuts.begin(),cuts.end(),[](auto a,auto b){ return a.first>b.first; });
    SourceFormat::Origins command;
    command.text=markdown;
    command.runs={{0,0,int(markdown.size())}};
    QString next=markdown;
    for (const auto edge : std::as_const(cuts)) {
      command.replace(edge.first,edge.last-edge.first,0);
      next.remove(edge.first,edge.last-edge.first);
    }
    auto edit=SourceEdit::Edit::begin(committed,command,next.size(),nullptr);
    if (edit.stage(next) && std::move(edit).commit(html)) {
      sourceMatchesSnapshot=false;
      draft.invalidate();
      deferBodyExport(bodyBaseline.visible.text);
    }
  }
  void leaveEditedFence() {
    if (editedFences.isEmpty() || loading || inSource() || !page->history.acceptsInput() ||
        editedFences.contains(Logical::BodyOwners::groupOf(page->textCursor().block()))) return;
    // Do not publish from within a key or IME edit block.
    QTimer::singleShot(0,this,[this] {
      if (!editedFences.isEmpty() && !loading && !inSource() && page->history.acceptsInput())
        flushContent(false);
    });
  }
  // Tie the retained, immutable display spelling to the history endpoint.
  // Equal lengths alone cannot distinguish two edits in repeated text.
  std::optional<SourceEdit::Version> bodyBasis;
  std::function<std::shared_ptr<QTextDocument>()> uneditedBody;
  SourceFormat::Origins uneditedOrigins;
  QString sourceUnits() const {
    if (LayoutTrace::current) ++LayoutTrace::current->fullTexts;
    return EditHistory::captureUnits(source->document());
  }
  static QString bodySpelling(const QTextDocument *doc) {
    if (LayoutTrace::current) ++LayoutTrace::current->fullTexts;
    return EditHistory::captureUnits(doc, EditHistory::TextSpace::BodyIndex);
  }
  void bindBodyOwners(const QString &basis,const SourceFormat::OriginRuns *retained=nullptr) {
    auto *doc=page->document();
    // Layout and IME notifications can precede a structural refresh.
    // Rebuild a stale index before taking any structural coordinates.
    if (!blockSummary.current(doc)) blockSummary.reset(doc);
    bodyOwners.bind(basis,doc,blockSummary,bodyBaseline.visible.text,retained);
  }
  void deferBodyExport(const QString &visible = {}, const SourceEdit::Version *restored = nullptr,
                       const SourceFormat::OriginRuns *retained=nullptr) {
    // Reading and zooming do not need a Markdown round trip. Keep the
    // existing undo mirror until a real edit needs comparison on save.
    uneditedBody = page->history.deferredBaseline();
    uneditedOrigins = page->history.origins;
    bodyBasis = restored ? *restored : SourceEdit::Edit::version(committed);
    bodyBaseline.reset(visible.isNull() ? bodySpelling(page->document()) : visible, {});
    bindBodyOwners(bodyBasis->text(),retained);
  }
  // Saving the source advances its baseline even when no body projection
  // has been published. Only the version represented by the body proves
  // that a restored history endpoint can reuse the hidden view.
  bool bodyRepresents(const QString &text, const QString &rich) const {
    return bodyLoaded && bodyBasis && sameSnapshot(bodyBasis->text(), text) &&
           sameSnapshot(bodyBasis->rich(), rich);
  }
  bool sourceChanged = false;
  bool sourceMatchesSnapshot = false;
  bool sourceVisited = false;
  std::optional<QList<Markdown::Heading>> cachedSourceHeadings;
  bool bodyLoaded = false, sourceLoaded = false;
  // A hidden source pane owns no Qt text. On first activation, transfer
  // its line tree to history and its structural index to the live pane.
  std::unique_ptr<Logical::SemanticLines> indexedSource;
  Logical::SourceOutline indexedOutline;
  QString sourceBaseline, baselineMarkdown, baselineHtml;
  SourceFormat::Origins sourceEdits;
  Logical::DraftLines draft;
  bool projectedDraft = false;
  struct PairedProjection {
    UndoHistory::Projection id;
    Logical::DraftLines::Inverse inverse;
    SourceFormat::OriginRuns bodyRuns, rawRuns, beforeRuns;
    QString baseline;
    bool raw = false, undone = false;
  };
  PairedProjection pairedHistory;
  bool replayingPair(bool raw) const {
    return pairedHistory.raw == raw &&
        (raw ? sourceHistory : page->history).replaying(pairedHistory.id);
  }
  void resetPairedRanges() {
    bodyBaseline.visible.runs = {{0, 0, page->document()->characterCount()-1}};
    resetSourceEdits(markdown);
  }
  void resetSourceEdits(const QString &text) {
    sourceEdits.text = text;
    sourceEdits.runs = {{0, 0, int(text.size())}};
  }
  QTimer sourceHighlightTimer;
  QTextCursor nextSourceLine;
  bool stagedSource = false;
  static bool longText(const QString &text) {
    return text.size() >= WritingPage::windowThreshold;
  }
  void setNextSourceLine(const QTextBlock &block) {
    nextSourceLine = block.isValid() ? QTextCursor(block) : QTextCursor();
    if (!nextSourceLine.isNull())
      nextSourceLine.setKeepPositionOnInsert(true);
    source->highlighter()->setPendingStart(nextSourceLine);
  }
  bool startSourceWindow() {
    if (nextSourceLine.isNull() || nextSourceLine.position() != 0 ||
        !source->outlineIndex.canRestart(source->document()))
      return false;
    // Keep the pending boundary closed until the source viewport has
    // its final geometry. Its first paint opens only the needed rows.
    sourceHighlightTimer.stop();
    nextSourceLine = {};
    source->setSyntaxWindow(true);
    return true;
  }
  void highlightSourceSlice() {
    if (!sourceLoaded || !inSource() || nextSourceLine.isNull() || startSourceWindow())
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
    if (!nextSourceLine.isNull()) {
      sourceHighlightTimer.start(6);
    } else {
      outlineTimer.start(0);
    }
  }
  static bool sameSnapshot(const QString &a, const QString &b) {
    return a.size() == b.size() && a.constData() == b.constData();
  }
  // Entry changes retire the previous source surface even when the new
  // entry never requests source mode. Saved entry stacks travel separately.
  void releaseSourceView() {
    Q_ASSERT(loading && !sourceVisited);
    sourceHistory.detach();
    sourceHighlightTimer.stop();
    source->setSyntaxWindow(false);
    stagedSource = false;
    setNextSourceLine({});
    source->outlineIndex.clear();
    if (!source->document()->isEmpty())
      source->setPlainText({});
    sourceEdits = {};
    cachedSourceHeadings.reset();
    outlinePair->ready = false;
  }
  void prepareSource(const QString &text) {
    releaseSourceView();
    indexedSource = std::make_unique<Logical::SemanticLines>();
    indexedSource->reset(text);
    indexedOutline.reset(*indexedSource);
    sourceLoaded = false;
    acceptSource(text, text);
  }
  void showSourceText(const QString &text, DocumentProgress::Scope *opening = nullptr) {
    // Re-entering an unchanged view must not call setPlainText: Qt clears
    // its command stack even when the text is identical.
    if (sourceLoaded && sourceMatchesSnapshot && sameSnapshot(baselineMarkdown, text) &&
        sameSnapshot(baselineHtml, html)) {
      if (!nextSourceLine.isNull())
        sourceHighlightTimer.start(0);
      return;
    }
    const bool attaching = indexedSource && sameSnapshot(baselineMarkdown, text) &&
                           sameSnapshot(baselineHtml, html);
    bool unchangedText = attaching && indexedSource->plainRoundTrip();
    if (!sourceLoaded || sourceUnits() != text) {
      pairedHistory = {};
      if (!attaching) {
        draft.invalidate();
        indexedSource.reset();
        indexedOutline.clear();
      }
      cachedSourceHeadings.reset();
      outlinePair->ready = false;
      auto stack = sourceHistory.take(source->textCursor(), sourceLoaded && sourceVisited);
      sourceHistory.detach();
      sourceHighlightTimer.stop();
      source->setSyntaxWindow(false);
      stagedSource = longText(text);
      setNextSourceLine(stagedSource ? source->document()->begin() : QTextBlock());
      source->outlineIndex.clear();
      // Build the line index from an immutable QString while Qt installs the
      // single continuous document. No widget or QTextBlock leaves this thread.
      std::future<std::unique_ptr<Logical::SemanticLines>> pendingLines;
      if (opening && !attaching && text.size() >= 4*1024*1024) {
        opening->phase("正在载入全文…", 4, 1);
        pendingLines = std::async(std::launch::async, [snapshot = text] {
          auto lines = std::make_unique<Logical::SemanticLines>();
          lines->reset(snapshot);
          return lines;
        });
      }
      source->setPlainText(text);
      if (pendingLines.valid()) {
        opening->phase("正在建立行索引…", 4, 2);
        indexedSource = pendingLines.get();
        unchangedText = indexedSource->plainRoundTrip();
      }
      if (stagedSource)
        setNextSourceLine(source->document()->begin());
      if (attaching) {
        if (!source->outlineIndex.adopt(indexedOutline, source->document()) ||
            !draft.attach(source->document(), text))
          draft.invalidate();
        indexedOutline.clear();
      }
      sourceHistory.bind(source->document(), &text, std::move(indexedSource));
      sourceHistory.resume(source, std::move(stack), false);
    }
    sourceLoaded = true;
    if (!nextSourceLine.isNull())
      sourceHighlightTimer.start(0);
    acceptSource(text, unchangedText && source->document()->characterCount()-1 == text.size()
                       ? text : sourceUnits());
  }
  void acceptSource(const QString &text, const QString &live) {
    sourceBaseline = live;
    if (sourceBaseline == text)
      sourceBaseline = text;
    resetSourceEdits(sourceBaseline);
    baselineMarkdown = markdown;
    baselineHtml = html;
    sourceHistory.origins.reset(text, hasStyles(text) ? QString() : html);
    sourceMatchesSnapshot = sameSnapshot(text, markdown) && sourceBaseline == text;
    sourceHistory.markSerialized(SourceEdit::Edit::version(committed));
    sourceChanged = false;
  }
  ZoomPercentEdit *scale = new ZoomPercentEdit;
  bool applyingScriptFonts = false;
  qreal baseSize = QFontInfo(page->font()).pointSizeF();
  double zoomSteps = 0;
  double sourceBaseSize = 0;
  double sourceZoom = 1;
  void clearZoomAnchor() {
    page->viewpoint().cancelZoom();
    source->viewpoint().cancelZoom();
  }
  int wheelDelta = 0;
  qreal pinchAccumulator = 0.0;
  QPointer<QWidget> middleZoomView;
  qreal middleZoomY = 0;
  QWidget *navPane = new QWidget;
  QWidget *searchPane = nullptr;
  int searchWidth = 260;
  QSplitter *outlineSplit = nullptr;
  bool fileOutline = false;
  bool outlineRequested = false;
  QString outlineWidthKey() const { return fileOutline ? "markdownOutlineWidth" : "outlineWidth"; }
  QString navigationKey() const { return fileOutline ? "markdownNavigation" : "navigation"; }
  int savedOutlineWidth = 180;
  QTimer outlineWidthTimer, outlineSelectionTimer;
  QTreeWidget *outline = new QTreeWidget;
  // Pair headings at import/serialization, when both snapshots are already
  // being indexed. Item identity, expansion, selection and scroll stay put.
  // The active document determines which cursor a queried row returns.
  struct OutlinePair {
    bool ready = false, raw = false, projectingRows = false;
    int bodyCount = 0, sourceCount = 0;
    // Switching checks both versions of each touched heading. A timer in
    // the same view must revisit only rows changed since its last paint.
    QMap<int, int> pending, repaint;
    QPointer<QTextDocument> body, source;
    bool stableRanks() const {
      return pending.isEmpty() || (body && source && bodyCount == body->blockCount() &&
                                   sourceCount == source->blockCount());
    }
    void checkRanks() {
      // Check every splice. A later removal may restore the original count
      // without restoring any of the intermediate row numbers.
      if (ready && !projectingRows && !stableRanks()) ready = false;
    }
  };
  std::shared_ptr<OutlinePair> outlinePair = std::make_shared<OutlinePair>();
  // A wrapped paragraph can correspond to one unwrapped source line.
  // Keep the precise inverse until the document or that coordinate changes.
  struct SwitchPositions {
    QPointer<const QTextDocument> body, source;
    int bodyRevision, sourceRevision;
    ViewPosition before, after;
    bool matches(bool raw, const QTextDocument *rich, const QTextDocument *plain) const {
      return SwitchKernel::returning(before.raw==raw,body==rich,source==plain,
                                     bodyRevision==rich->revision(),sourceRevision==plain->revision());
    }
  };
  std::optional<SwitchPositions> lastSwitch;
  struct OutlineItem final : QTreeWidgetItem {
    std::shared_ptr<OutlinePair> pair;
    QTextCursor sourceTarget;
    OutlineItem(QTreeWidgetItem *parent, const QString &title, const std::shared_ptr<OutlinePair> &owner)
        : QTreeWidgetItem(parent, {title}), pair(owner) {}
    QVariant data(int column, int role) const override {
      if (column == 0 && role == Qt::UserRole && pair->raw)
        return QVariant::fromValue(sourceTarget);
      return QTreeWidgetItem::data(column, role);
    }
  };

  void refreshSourceHighlightFormats() {
    if (!source) return;
    source->setTabStopDistance(MonoMetrics::tabWidth(source->font(),source->viewport()));
    if (!source->highlighter()) return;
    double size = source->font().pointSizeF();
    if (size <= 0)
      size = source->document()->defaultFont().pointSizeF();
    if (size <= 0)
      return;
    source->highlighter()->refreshTextFormats(qMax(1.0, size));
    source->invalidateHighlightSize();
  }
  bool blockCaret = false;
  QHash<QWidget *, QRegion> caretRegions;
  template <typename Edit> void updateCaret(Edit *edit, const QPaintEvent *painting = nullptr) {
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
          const auto cell = edit->viewpoint().lineBox(c, next - pos);
          width = Rendering::LineBox::pixels(cell.bounds).width();
        }
      }
      if (width < 2) {
        // A blank insertion point takes one Latin space, even after a wide glyph.
        auto format = edit->currentCharFormat();
        if constexpr (std::is_same_v<Edit, WritingPage>)
          format.merge(edit->caretFontFormat());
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
        bounds |= edit->blockCaretRect() | edit->justifiedRow(edit->textCursor());
      current = bounds.adjusted(-1, -1, 1, 1);
    } else if constexpr (std::is_same_v<Edit, WritingPage>) {
      current = Rendering::canvasDamage(edit->selectionEdges());
    }
    // Two caret positions can share a justified row. Moving within that
    // row still needs a repaint, even when its bounding box is unchanged.
    if (current == previous) {
      if constexpr (std::is_same_v<Edit, WritingPage>) {
        if (!painting && !current.isEmpty() && !edit->justifiedRow(edit->textCursor()).isEmpty())
          edit->viewport()->update(current);
      }
      return;
    }
    auto dirty = previous | current;
    previous = current;
    // A paint can discover moved edges after scrolling. Do not schedule
    // another paint for the pixels already being composed in this frame.
    if (painting)
      dirty -= painting->region();
    if (!dirty.isEmpty())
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
    auto words = EditorInput::wordBreaks(text);
    if (words.isNull())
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
      if (other && ListMarkers::sameStyle(other->format(), format)) {
        other->add(block);
        return;
      }
    }
    QTextCursor(block).createList(format);
  }
  bool beforeBodyText(const QTextCursor &c, bool rich) {
    if (c.atBlockStart())
      return true;
    const auto line = c.block().text();
    if (rich || source->codeBlock(c.block()))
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
        Rendering::placeCursor(edit, c);
      return true;
    }
    if (edit->isReadOnly() || (!rich && doc != source->document()) || (rich && Markdown::code(c.block())))
      return false;
    if (!reverse && !c.hasSelection() && !beforeBodyText(c, rich)) {
      c.beginEditBlock();
      c.insertText("\t", rich ? tabFormat(c) : QTextCharFormat());
      c.endEditBlock();
      Rendering::placeCursor(edit, c);
      if (rich)
        page->finishLayout();
      Rendering::revealCursor(edit);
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
          while (count < MonoMetrics::TabColumns && count < text.size() && text.at(count) == ' ')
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
    Rendering::placeCursor(edit, c);
    Rendering::revealCursor(edit);
    return true;
  }
  template<class Edit> void deleteRange(Edit *edit, QTextCursor range) {
    if (edit->document() == page->document())
      return page->eraseText(range);
    const auto original = edit->textCursor();
    const int anchor = original.anchor(), pos = original.position();
    range.beginEditBlock();
    range.removeSelectedText();
    range.endEditBlock();
    (edit->document() == page->document() ? page->history : sourceHistory).setUndoSelection(anchor, pos);
    Rendering::placeCursor(edit, range);
    Rendering::revealCursor(edit);
  }
  template<class Edit> void deleteLines(Edit *edit) {
    auto c = edit->textCursor();
    if (edit->isReadOnly() || c.hasComplexSelection())
      return;
    auto *doc = edit->document();
    const auto first = doc->findBlock(c.selectionStart());
    const auto last = doc->findBlock(qMax(c.selectionStart(), c.selectionEnd() - 1));
    // Never consume a table boundary or merge a cell with a neighbouring row.
    if (doc == page->document())
      for (auto b = first; b != last.next(); b = b.next())
        if (QTextCursor(b).currentTable())
          return;
    int from = first.position(), to = last.position() + last.length() - 1;
    if (last.next().isValid() && !QTextCursor(last.next()).currentTable())
      ++to;
    else if (first.previous().isValid() && !QTextCursor(first.previous()).currentTable())
      --from;
    if (from == to)
      return;
    c.setPosition(from);
    c.setPosition(to, QTextCursor::KeepAnchor);
    deleteRange(edit, c);
  }
  QObject *preeditSelection = nullptr;
  template <typename Edit> bool handleCaret(Edit *edit, QEvent *event) {
    if (event->type() == QEvent::FocusOut && preeditSelection == edit)
      preeditSelection = nullptr;
    if (event->type() == QEvent::KeyPress) {
      auto *key = static_cast<QKeyEvent *>(event);
      const auto mods = key->modifiers() & ~Qt::KeypadModifier;
      const bool documentView = edit->document() == page->document() || edit->document() == source->document();
      if (documentView && key->key() == Qt::Key_K && mods == (Qt::ControlModifier | Qt::ShiftModifier)) {
        deleteLines(edit);
        return true;
      }
      if (documentView && !edit->isReadOnly() && mods == Qt::ControlModifier &&
          (key->key() == Qt::Key_Backspace || key->key() == Qt::Key_Delete)) {
        auto cursor = edit->textCursor();
        if (!cursor.hasSelection() && moveCjkWord(cursor, key->key() == Qt::Key_Delete, true)) {
          deleteRange(edit, cursor);
          return true;
        }
      }
      if ((key->key() == Qt::Key_Tab || key->key() == Qt::Key_Backtab) &&
          (mods == Qt::NoModifier || mods == Qt::ShiftModifier) &&
          handleTab(edit, key->key() == Qt::Key_Backtab || mods == Qt::ShiftModifier))
        return true;
      if ((key->key() == Qt::Key_Left || key->key() == Qt::Key_Right) &&
          (mods & ~Qt::ShiftModifier) == Qt::ControlModifier) {
        auto cursor = edit->textCursor();
        if (moveCjkWord(cursor, key->key() == Qt::Key_Right, mods.testFlag(Qt::ShiftModifier))) {
          Rendering::placeCursor(edit, cursor);
          Rendering::revealCursor(edit);
          return true;
        }
      }
      // Qt offers word, line and page selection, but not all platforms
      // bind paragraph and viewport boundaries in read-only editors.
      if (documentView && edit->isReadOnly() && mods == (Qt::ControlModifier | Qt::ShiftModifier)) {
        auto cursor = edit->textCursor();
        switch (key->key()) {
        case Qt::Key_Up:
          cursor.movePosition(cursor.atBlockStart() ? QTextCursor::PreviousBlock : QTextCursor::StartOfBlock,
                              QTextCursor::KeepAnchor);
          break;
        case Qt::Key_Down:
          if (cursor.atBlockEnd())
            cursor.movePosition(QTextCursor::NextBlock, QTextCursor::KeepAnchor);
          cursor.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
          break;
        case Qt::Key_PageUp:
        case Qt::Key_PageDown: {
          const auto rect = edit->viewport()->rect();
          const auto corner = key->key() == Qt::Key_PageUp ? rect.topLeft() : rect.bottomRight();
          cursor.setPosition(edit->cursorForPosition(corner).position(), QTextCursor::KeepAnchor);
          break;
        }
        default:
          return false;
        }
        Rendering::placeCursor(edit, cursor);
        Rendering::revealCursor(edit);
        return true;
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
      const auto c = edit->inputCursor();
      if (!EditorInput::inputPlan(c,*ime)) {
        ime->ignore();
        return true;
      }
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
    updateHistoryLimits();
  }
  void applyMarginPreset() {
    QScopedValueRollback<bool> guard(loading, true);
    const auto &preset = currentMarginPreset();
    page->setSideLayout(preset.savedWidth(), preset.savedMargin());
    // A geometry change repositions child panels without moving the
    // document a second time after Viewpoint has restored its anchor.
    if (editingFormula())
      formulaPanel->place(false);
    if (dictionaryPanel)
      dictionaryPanel->place(false);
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
    if (page->viewpoint().windowed()) {
      zoomSteps = steps;
      if (!page->zoomReadWindow(font, currentZoomFactor()))
        page->recoverWindow();
      if (readingEdit && readingEdit->active())
        readingEdit->refreshFont();
      return;
    }
    {
      auto defer = page->deferReflow();
      QScopedValueRollback<bool> automatic(page->history.automatic, true);
      // The default font, explicit sizes and viewport margins belong to
      // the same zoom step. Do not lay out intermediate font sizes.
      doc->setLayoutEnabled(false);
      QTextCursor batch(doc);
      batch.beginEditBlock();
      doc->setDefaultFont(font);
      zoomSteps = steps;
      applyDocumentZoom(currentZoomFactor());
      page->updateScrollPastEnd();
      batch.endEditBlock();
      page->updateChineseIndents();
    }
    page->reflowLayout();
    page->viewport()->update();
  }
  void applyDocumentZoom(double factor, QTextDocument *doc = nullptr) {
    if (!doc) doc = page->document();
    if (!doc) return;
    factor = ZoomMeta::usableFactor(factor);
    const double base = headingSize(0);
    doc->setProperty("guidanceBasePoints", base);
    doc->setProperty("guidanceZoomFactor", factor);
    const auto scaled = Rendering::Render::scaleFormats(*doc, base, factor);
    if (scaled.runs.isEmpty() && scaled.markers.isEmpty()) return;
    QScopedValueRollback<bool> guard(loading, true);
    QScopedValueRollback<bool> layout(page->history.automatic, true);
    Markdown::applyFormats(QTextCursor(doc), scaled.runs, scaled.markers);
  }
  bool middleZoom(QWidget *view, QEvent *event) {
    const auto type = event->type();
    if (type == QEvent::MouseButtonPress || type == QEvent::MouseButtonDblClick) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      if (mouse->button() != Qt::MiddleButton)
        return false;
      middleZoomView = view;
      middleZoomY = mouse->globalPosition().y();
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
    // Zoom can move the original link or grip out from under the pointer.
    EditorInput::textPointer(view);
    return release;
  }
  void applyPinchDelta(qreal delta) {
    // A complete step must take effect even when the previous direction
    // left a fraction behind. Only fractions may cancel across a reversal.
    constexpr qreal threshold = 0.08;
    const int whole = int(delta / threshold);
    pinchAccumulator += delta - whole * threshold;
    const int carry = int(pinchAccumulator / threshold);
    pinchAccumulator -= carry * threshold;
    if (whole + carry)
      zoom(viewSteps() + whole + carry);
  }
  void zoom(double steps) {
    const auto base = viewBaseSize();
    const double next = boundedZoomSteps(base, steps);
    const bool sourceActive = pages->currentWidget() == source;
    auto *view = sourceActive ? static_cast<QAbstractScrollArea *>(source) : page;
    const auto ticket = sourceActive ? source->viewpoint().beginZoom(source->contentOrigin())
                                     : page->viewpoint().beginZoom(page->contentOrigin());
    QScopedValueRollback<bool> guard(loading, true);
    if (sourceActive) {
      sourceZoom = (base + next) / base;
      applySourceZoom();
    } else {
      auto scope = page->history.zoomScope();
      applyBodyZoom(next);
    }
    applyCursorOptions();
    updateZoomLabel();
    auto restoreZoomAnchor = [this, ticket, sourceActive] {
      if (sourceActive != inSource()) return;
      QScopedValueRollback<bool> restoring(loading, true);
      if (!(sourceActive ? source->viewpoint().restoreZoom(*source, ticket)
                         : page->viewpoint().restoreZoom(*page, ticket)))
        return;
      if (editingFormula())
        formulaPanel->place(false);
      if (dictionaryPanel)
        dictionaryPanel->place(false);
    };
    restoreZoomAnchor();
    // Geometry and hit testing already reflect this input. Let the
    // backing store paint it in the regular update pass. Preferences stay
    // in memory until shutdown, so no settings I/O needs a nested flush.
    view->viewport()->update();
    preferences().setZoom(sourceActive, sourceActive ? sourceZoom : currentZoomFactor());
    QTimer::singleShot(0, this, restoreZoomAnchor);
  }
  ScriptFonts defaultScriptFonts() const {
    const auto fonts = ScriptFonts::defaults(page->document()->defaultFont());
    if (qApp) {
      qApp->setProperty("guidanceFontQueue", fonts.primary);
      qApp->setProperty("guidanceEnglishFont", fonts.english);
    }
    return fonts;
  }
  void applyListMarkerFonts(const QTextBlock &onlyBlock = QTextBlock(), int end = -1) {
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
         b.isValid() && (end < 0 || b.blockNumber() < end); b = onlyBlock.isValid() && end < 0 ? QTextBlock() : b.next()) {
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
      if (cf.boolProperty(FontMeta::AutoFamily) || families.isEmpty()) {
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
  QList<Markdown::FormatChange> scriptFontChanges(QTextDocument *doc, const ScriptFonts &fonts,
      const QTextBlock &onlyBlock = {}, int end = -1, const std::function<void(int)> &advance = {}) const {
    // An explicit family may equal today's default. Only inherited runs
    // and local script queues should be resolved again on a settings change.
    auto matchesAuto = [](const QTextCharFormat &f) {
      return Markdown::supportsScriptFont(f) &&
             (FontMeta::hasQueue(f) || FontMeta::usesFallback(f));
    };
    QList<Markdown::FormatChange> changes;
    for (auto b = onlyBlock.isValid() ? onlyBlock : doc->begin();
         b.isValid() && (end < 0 || b.blockNumber() < end); b = onlyBlock.isValid() && end < 0 ? QTextBlock() : b.next()) {
      if (advance && !(b.blockNumber() % 4096))
        advance(44 + int(7LL*b.blockNumber()/doc->blockCount()));
      if (Markdown::verbatim(b))
        continue;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        auto f = frag.charFormat();
        const bool recentLink = page->linkPage && !f.anchorHref().isEmpty();
        if (!recentLink && Markdown::supportsScriptFont(f))
          FontMeta::useFallbackIfMissing(f);
        if (!recentLink && !matchesAuto(f))
          continue;
        if (recentLink && !f.anchorHref().startsWith("guidance:delete/") &&
            !f.anchorHref().startsWith("guidance:pin/"))
          f.setForeground(Qt::black);
        Formatting::appendTextFormats(changes, fonts, frag, frag.position(), frag.position()+frag.length(), f);
      }
    }
    return changes;
  }
  void applyDefaultScriptFonts(bool clearUndo = true,
                               const QTextBlock &onlyBlock = QTextBlock(), int end = -1,
                               const std::function<void(int)> &advance = {}) {
    if (applyingScriptFonts)
      return;
    auto *doc = page->document();
    const auto fonts = defaultScriptFonts();
    if (fonts.primary.isEmpty() && fonts.english.isEmpty())
      return;
    const auto changes = scriptFontChanges(doc, fonts, onlyBlock, end, advance);
    if (changes.isEmpty()) {
      applyListMarkerFonts(onlyBlock, end);
      return;
    }
    applyingScriptFonts = true;
    QScopedValueRollback<bool> layout(page->history.automatic, true);
    if (advance) advance(51);
    Markdown::applyFormats(QTextCursor(doc), changes);
    if (advance) advance(53);
    if (clearUndo)
      doc->clearUndoRedoStacks();
    applyingScriptFonts = false;
    applyListMarkerFonts(onlyBlock, end);
  }
  void applyCodeFont(Rendering::BlockRange rows = {}, Logical::ImportLayout *features = nullptr) {
    const QString family = codeFontFamily();
    if (qApp)
      qApp->setProperty("guidanceCodeFont", family);
    QFont mono = MarkdownSourceEdit::gridFont();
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
    for (auto b = doc->findBlockByNumber(rows.first);
         b.isValid() && (!rows.end || b.blockNumber() < rows.end); b = b.next()) {
      const bool blockCode = Markdown::verbatim(b);
      if (features) features->block(b, blockCode);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (Prose::Style::face(cf, blockCode) != TypographyKernel::Face::Code)
          continue;
        if (features && !blockCode) features->fixedPitch();
        const auto nf = Rendering::Render::codeFormat(cf, family);
        if (nf != cf)
          changes.append({frag.position(), frag.position() + frag.length(), nf});
      }
      if (blockCode) {
        QTextCursor bc(b);
        const auto bcf = bc.blockCharFormat();
        const auto marker = Rendering::Render::codeFormat(bcf, family);
        if (marker != bcf)
          blockChanges.append({b.position(), marker});
      }
    }
    if (!changes.isEmpty() || !blockChanges.isEmpty()) {
      QScopedValueRollback<bool> layout(page->history.automatic, true);
      Markdown::applyFormats(QTextCursor(doc), changes, blockChanges);
    }
    page->viewport()->update();
  }
  void applyGlobal(bool initial = false) {
    // Zoom belongs to the window. Saved factors seed new editors only.
    const auto bodyZoom = currentZoomFactor();
    QScopedValueRollback<bool> guard(loading, true);
    QFont font = QApplication::font();
#ifdef Q_OS_WIN
    // At 100% Qt can use GDI and snap every glyph to a whole pixel.
    // Request fractional horizontal positions before measuring body text.
    if (qFuzzyCompare(qApp->devicePixelRatio(), 1.0))
      font.setHintingPreference(QFont::PreferVerticalHinting);
#endif
    QStringList queue = preferences().value("fontQueue").toStringList();
    if (queue.isEmpty() && preferences().contains("font"))
      queue << preferences().value("font").toString();
    if (!queue.isEmpty())
      font.setFamilies(queue);
    baseSize = preferences().value("fontSize", QFontInfo(font).pointSizeF()).toDouble();
    if (baseSize <= 0 || !std::isfinite(baseSize))
      baseSize = 11;
    // The model keeps the import zoom even when the window has zoomed
    // independently. Its inherited sizes use that same coordinate system.
    font.setPointSizeF(baseSize * (page->viewpoint().windowed() ? ZoomMeta::factor(page->document()) : 1.0));
    // Keep the layout installed while changing logical defaults. The
    // viewport invalidates its metrics at the new font and zoom below.
    if (page->viewpoint().windowed()) {
      page->document()->setProperty("guidanceBasePoints", baseSize);
      page->refreshWindowFonts();
    }
    page->document()->setDefaultFont(font);
    double steps = (bodyZoom - 1) * baseSize;
    if (initial)
      steps = preferences().contains("bodyZoomFactor")
          ? (preferences().value("bodyZoomFactor").toDouble() - 1) * baseSize
          : preferences().value("zoom", 0).toDouble();
    applyBodyZoom(boundedZoomSteps(baseSize, steps));
    if (!preferences().contains("bodyZoomFactor"))
      preferences().setValue("bodyZoomFactor", currentZoomFactor());
    if (initial)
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
    return InterfaceIcon::make([operation](bool dark) { return tableIcon(operation, dark); });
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
      return InterfaceIcon::finished(pixmap);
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
    return InterfaceIcon::finished(pixmap);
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
      if (format.hasProperty(LayoutMeta::ParagraphDefault))
        continue;
      const int headingLevel = format.headingLevel();
      format.setTopMargin(0);
      const int height = headingLevel || Markdown::bodyLine(b) ? Markdown::DefaultLineHeight : 100;
      format.setLineHeight(height != 100 && hasBlockImage(b) ? 100 : height,
                           QTextBlockFormat::ProportionalHeight);
      format.setBottomMargin(headingLevel ? paragraphGap + 2 : paragraphGap);
      if (headingLevel > 0)
        guidanceApplyHeadingSpacing(format, headingLevel, doc);
      if (Markdown::standaloneFormula(b)) {
        const int gap = guidanceBlockSpacingGap(doc);
        format.setTopMargin(gap);
        format.setBottomMargin(gap);
      }
      if (Markdown::verbatim(b))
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
  using Heading = Markdown::Heading;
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
    auto title = Markdown::headingTitle(parsed.begin());
    for (int i = 0; i < formulas.size(); ++i)
      title.replace(Formula::formulaPlaceholder(i, prefix), formulas[i].source);
    return title;
  }
  static int atxLevel(QStringView text) {
    static const QRegularExpression atx(R"(^(?:>\s*)*(#{1,6})(?:[ \t]|$))");
    if (text.startsWith(u"    ")) return 0;
    const auto match = atx.matchView(text.trimmed());
    return match.hasMatch() ? int(match.capturedLength(1)) : 0;
  }
  QList<Heading> sourceHeadings(QTextDocument *doc) {
    if (cachedSourceHeadings)
      return *cachedSourceHeadings;
    // Highlighting can still be pending thousands of lines before a heading.
    // Read structural markers separately so the outline is ready on opening.
    QList<Heading> result;
    QString fence, references;
    static const QRegularExpression underline(R"(^(=+|-+)$)");
    static const QRegularExpression definition(R"(^\[[^\]]+\]:\s*\S)");
    QTextBlock previous;
    source->outlineIndex.visit(doc, [&](const QTextBlock &b) {
      if (LayoutTrace::current) ++LayoutTrace::current->outlineVisited;
      const auto text = b.text();
      const auto line = QStringView(text).trimmed();
      const auto prior = std::exchange(previous, QTextBlock());
      if ((fence.isEmpty() && (text.startsWith("    ") ||
                               (text.startsWith('\t') && !atxLevel(text)))) ||
          RawCode::fencedLine(line, fence) || line.isEmpty())
        return;
      if (line.startsWith('#') || line.startsWith('>')) {
        if (const int level = atxLevel(text))
          result.append({b, level, text});
      } else if (prior.isValid() && (line.startsWith('=') || line.startsWith('-')) &&
                 underline.matchView(line).hasMatch()) {
        result.append({prior, line.front() == '=' ? 1 : 2, prior.text() + '\n' + text});
      } else if (line.startsWith('[') && definition.matchView(line).hasMatch()) {
        references += "\n\n" + text;
      } else {
        previous = b;
      }
    }, [&](int row) {
      if (!fence.isEmpty()) return -1;
      const auto extent = source->viewpoint().sourceFence(doc->findBlockByNumber(row));
      if (!extent || extent->first != row) return -1;
      previous = {};
      return extent->end;
    });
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
    Markdown::arrangeHeadings(result);
    cachedSourceHeadings = result;
    return result;
  }
  QTextCursor viewportStart() const {
    return inSource() ? source->cursorForPosition(source->contentOrigin())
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
  void pairOutline() {
    const auto headings = sourceHeadings(source->document());
    if (inSource() || outlinePair->raw || outlineTimer.isActive())
      return;
    outlinePair->ready = false;
    int n = 0;
    for (QTreeWidgetItemIterator it(outline); *it; ++it) {
      auto *item = dynamic_cast<OutlineItem *>(*it);
      if (!item) {
        if (!headings.isEmpty() || (*it)->flags() != Qt::NoItemFlags)
          return;
        continue;
      }
      if (n >= headings.size() || item->text(0) != headings[n].title ||
          item->data(0, Qt::UserRole + 1).toInt() != headings[n].level)
        return;
      // Duplicate headings pair by document order, never by their title.
      item->sourceTarget = QTextCursor(headings[n++].block);
    }
    if (n == headings.size()) {
      outlinePair->body = page->document();
      outlinePair->source = source->document();
      outlinePair->pending.clear();
      outlinePair->repaint.clear();
      outlinePair->ready = true;
      // The tree now owns the targets. Retiring the temporary list here
      // keeps the first changed heading from destroying a whole snapshot.
      cachedSourceHeadings.reset();
    }
  }
  // Qt can include the paragraph terminator in a replay or a fragment
  // replacement. The summary deliberately visits both adjacent blocks.
  // Keep the heading index only when the *old and new* right boundary
  // coincide and the following heading is provably unchanged.
  bool unchangedHeadingNeighbour(int pos, int removed, int added) const {
    const auto previous = page->history.beforeEdit();
    const auto *live = page->document();
    if (!previous || previous->blockCount() != live->blockCount()) return false;
    const auto a = previous->findBlock(pos), b = live->findBlock(pos);
    if (!a.isValid() || !b.isValid() || a.blockNumber() != b.blockNumber() ||
        a.position() != b.position() || a.blockFormat().headingLevel() || b.blockFormat().headingLevel() ||
        a.position()+a.length() != pos+removed || b.position()+b.length() != pos+added) return false;
    const auto old = a.next(), now = b.next();
    return old.isValid() && now.isValid() && old.blockFormat().headingLevel() &&
           old.blockFormat().headingLevel() == now.blockFormat().headingLevel() && old.text() == now.text();
  }
  bool trackHeading(bool raw, int pos, int removed, int added) {
    auto &pair = *outlinePair;
    if (!pair.ready || pair.body != page->document() || pair.source != source->document() ||
        !draft.current(pair.body, pair.source))
      return false;
    auto *doc = raw ? source->document() : page->document();
    const auto block = doc->findBlock(pos);
    if (!block.isValid()) return false;
    // A local font refresh after projection can also report the paragraph
    // separator. No characters beyond it were changed.
    const int end = block.position()+block.length();
    if (pos+added > end || (pos+added == end && (raw || !loading || removed != added)))
      return false;
    const int line = raw ? block.blockNumber() : draft.sourceRow(block.blockNumber());
    const int row = raw ? draft.bodyRow(line) : block.blockNumber();
    if (line < 0 || row < 0 || draft.sourceRow(row) != line || draft.bodyRow(line) != row)
      return false;
    if (pos+added == end && pair.pending.value(line, -1) != row) return false;
    const auto body = page->document()->findBlockByNumber(row);
    if (!body.isValid() || (!body.blockFormat().headingLevel() && !Markdown::bodyLine(body)))
      return false;
    if (pair.pending.isEmpty()) {
      pair.bodyCount = pair.body->blockCount();
      pair.sourceCount = pair.source->blockCount();
    }
    pair.pending.insert(line, row);
    pair.repaint.insert(line, row);
    return true;
  }
  bool patchHeadings(bool raw) {
    auto &pair = *outlinePair;
    if (pair.pending.isEmpty()) return true;
    if (!pair.stableRanks()) return false;
    const bool switching = pair.raw != raw;
    const auto &changed = switching ? pair.pending : pair.repaint;
    if (changed.isEmpty()) return true;
    const QSignalBlocker guard(outline);
    auto *root = outline->invisibleRootItem();
    for (auto it = changed.cbegin(); it != changed.cend(); ++it) {
      const auto b = pair.body->findBlockByNumber(it.value());
      const auto line = pair.source->findBlockByNumber(it.key());
      if (!b.isValid() || !line.isValid()) return false;
      auto label = [&](bool fromSource) {
        const auto text = fromSource ? line.text() : QString();
        const int level = fromSource ? atxLevel(text) : b.blockFormat().headingLevel();
        if (!level) return std::pair(0, QString());
        QList<Heading> one{{fromSource ? line : b, level,
                            fromSource ? sourceHeadingTitle(text) : Markdown::headingTitle(b)}};
        Markdown::arrangeHeadings(one);
        return std::pair(level, one.front().title);
      };
      const auto next = label(raw);
      // Before publishing a new cursor domain, both views must agree
      // exactly on the level and text of every touched occurrence.
      if (switching && next != label(!raw)) return false;
      if (root->childCount() == 1 && root->child(0)->flags() == Qt::NoItemFlags)
        delete root->takeChild(0);
      Logical::OutlineBranch branch;
      if (!branch.locate(root, pair.raw ? line : b)) return false;
      branch.splice(*outline, next.first, preferences().value("outlineExpanded", true).toBool(),
          [&]() { return new OutlineItem(nullptr, next.second, outlinePair); },
          [&](QTreeWidgetItem *item) {
            auto *target = static_cast<OutlineItem *>(item);
            target->sourceTarget = QTextCursor(line);
            target->setData(0, Qt::UserRole, QVariant::fromValue(QTextCursor(b)));
            target->setData(0, Qt::UserRole+1, next.first);
            target->setText(0, next.second);
            target->setToolTip(0, next.second);
          });
    }
    if (!root->childCount()) addOutlinePlaceholder();
    pair.repaint.clear();
    if (switching) pair.pending.clear();
    outlineSelectionTimer.start();
    return true;
  }
  void addOutlinePlaceholder() {
    auto *empty = new QTreeWidgetItem(outline, {"无标题书签"});
    empty->setFlags(Qt::NoItemFlags);
  }
  void updateOutline() {
    outlineTimer.stop();
    const bool raw = inSource();
    if (outlinePair->ready && outlinePair->body == page->document() &&
        outlinePair->source == source->document() && patchHeadings(raw)) {
      if (raw != outlinePair->raw) {
        outlinePair->raw = raw;
        outlineSelectionTimer.start();
      }
      return;
    }
    outlinePair->ready = false;
    if (LayoutTrace::current) ++LayoutTrace::current->outlineBuilds;
    auto *doc = raw ? source->document() : page->document();
    QList<Heading> headings;
    if (raw)
      headings = sourceHeadings(doc);
    else if (blockSummary.current(doc)) {
      blockSummary.visit(Logical::Summary::Heading, [&](const QTextBlock &b) {
        headings.append({b, b.blockFormat().headingLevel(), Markdown::headingTitle(b)});
      });
      Markdown::arrangeHeadings(headings);
    } else
      headings = Markdown::headings(doc);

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
    outlinePair = std::make_shared<OutlinePair>();
    if (headings.isEmpty()) {
      addOutlinePlaceholder();
      return;
    }
    QList<QTreeWidgetItem *> items;
    for (const auto &h : headings) {
      auto *parent = h.parent < 0 ? outline->invisibleRootItem() : items.at(h.parent);
      QTreeWidgetItem *item = raw ? new QTreeWidgetItem(parent, {h.title})
                                  : new OutlineItem(parent, h.title, outlinePair);
      item->setData(0, Qt::UserRole, QVariant::fromValue(QTextCursor(h.block)));
      item->setData(0, Qt::UserRole + 1, h.level);
      item->setToolTip(0, h.title);
      const int number = h.block.blockNumber();
      item->setExpanded(expanded.isEmpty() ? previous.value(items.size(), defaultOpen)
                                           : expanded.value(number, defaultOpen));
      if (number == current)
        outline->setCurrentItem(item);
      items.append(item);
    }
    (raw ? source->viewpoint() : page->viewpoint()).restorePanelTrack(*outline, scroll);
    outlineSelectionTimer.start();
  }
  void alignToViewportTop(const QTextCursor &cursor, qreal y = 0) {
    if (inSource())
      source->alignToViewportTop(cursor);
    else
      page->alignToViewportTop(cursor, y);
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
      Rendering::Viewpoint::locate(*view, cursor, Rendering::Landing::BlockTop);
      view->setFocus();
    };
    if (inSource())
      jump(source);
    else
      jump(page);
  }
  using MarkdownCursorMap = SourceFormat::CursorMap;
  static MarkdownCursorMap buildMarkdownCursorMap(const QString &md, bool forStyles = false,
                                                 bool search = false, bool inlineCell = false) {
    MarkdownCursorMap out;
    auto add = [&](QChar ch, int start) {
      out.plain.append(ch);
      out.sourceStart.append(start);
    };
    const int n = md.size();
    QList<Markdown::SourceLines::Range> formulas;
    const auto literalRows = Markdown::SourceLines::mapped(md,formulas);
    qsizetype mathIndex=0;
    int literalIndex = 0;
    int i = 0;
    bool lineStart = !inlineCell;
    SourceFormat::InlineContext context;
    using Syntax = SourceFormat::Location::Syntax;
    QHash<int,int> destinations;
    SourceFormat::CellCode ticks(QStringView{});
    int tickStart=0, tickEnd=0;
    const auto appendEntity = [&](int &at, int stop) {
      const auto token=QStringView(md).sliced(at,qMin(stop-at,SourceFormat::entityLimit));
      const int length=int(token.indexOf(u';'));
      if (length<=1) return false;
      const auto decoded=SourceFormat::cursorEntity(token.sliced(1,length-1));
      if (decoded.isEmpty()) return false;
      out.compounds.append({at,at,at+length});
      for (const auto unit:decoded)
        add(inlineCell ? EditHistory::textUnit(unit) : unit,at);
      at+=length+1;
      return true;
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
      while (literalIndex < literalRows.size() && literalRows[literalIndex].end <= i) ++literalIndex;
      if (literalIndex < literalRows.size() && literalRows[literalIndex].first == i) {
        const int end = literalRows[literalIndex++].end;
        for (; i < end; ++i) add(md[i], i);
        lineStart = false;
        continue;
      }
      if (lineStart) {
        int lineEnd = md.indexOf('\n', i);
        if (lineEnd < 0)
          lineEnd = n;
        // Consume list and quote prefixes in the same coordinate space
        // as the reader. Any remaining prose indentation is authored text.
        if (!inlineCell) {
          const auto line=QStringView(md).sliced(i,lineEnd-i);
          const auto parsed=context.scan(line);
          if (parsed.kind!=SourceFormat::InlineContext::Prose) {
            if (parsed.kind==SourceFormat::InlineContext::Payload) {
              for (int k=i+int(parsed.prefix); k<lineEnd; ++k) add(md[k],k);
              if (lineEnd<n) add(u'\n',lineEnd);
            }
            i=lineEnd+int(lineEnd<n);
            continue;
          }
          if (parsed.prefix && parsed.prefix<line.size()) {
            i+=int(parsed.prefix);
            const auto prefix=line.first(parsed.prefix).trimmed();
            if (!prefix.isEmpty() && prefix.back()!=u'>') skipTask(i,lineEnd);
            if (i==lineEnd) continue;
          }
        }
        int q=i;
        while (q<lineEnd && (md[q]==u' ' || md[q]==u'\t')) ++q;
        const int marker = q;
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
        if (q > marker) {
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
        if (!out.plain.isEmpty() && out.plain.back() != '\n')
          add('\n', i);
        // Collapse blank rows, stopping at the start of the first row
        // with content so its literal spaces and tabs keep their offsets.
        ++i;
        for (int j = i; j < n; ++j) {
          const auto unit = md[j];
          if (unit == '\n') i = j+1;
          else if (unit != '\r' && unit != ' ' && unit != '\t') break;
        }
        lineStart = true;
        continue;
      }
      // Use the reader's scoped, escaped and shielded TeX intervals.
      // A larger owner (literal row, code, image) can skip an interval.
      while (mathIndex<formulas.size() && formulas.at(mathIndex).first<i) ++mathIndex;
      if (mathIndex<formulas.size() && formulas.at(mathIndex).first==i) {
        const int past=formulas.at(mathIndex).end;
        out.appendObject(i,past);
        ++mathIndex;
        i=past;
        continue;
      }
      if (ch == '<') {
        if (search && QStringView(md).mid(i, 4) == u"<!--") {
          const int end = md.indexOf("-->", i + 4);
          i = end < 0 ? n : end + 3;
          continue;
        }
        int j = i + 1;
        if (j < n && (md[j].isLetter() || md[j] == '/' || md[j] == '!' ||
                      md[j] == '?')) {
          const int close=SourceFormat::Location::close(md,i,Syntax::Tag);
          if (close>=0) {
            j=close+1;
            const auto tag=QStringView(md).sliced(i+1,close-i-1);
            auto named=[&](QStringView name) {
              return tag.startsWith(name,Qt::CaseInsensitive) &&
                     (tag.size()==name.size() || tag[name.size()].isSpace() || tag[name.size()]==u'/');
            };
            if (named(u"img")) out.appendObject(i,j);
            if (named(u"br")) {
              out.compounds.append({i,i,close});
              add(QChar::LineSeparator,i);
            }
            // Ruby readings don't occupy positions in the editable base text.
            if (j >= i + 4 && (md[i + 3] == '>' || md[i + 3].isSpace()) &&
                (QStringView(md).mid(i, 3).compare(u"<rt", Qt::CaseInsensitive) == 0 ||
                 QStringView(md).mid(i, 3).compare(u"<rp", Qt::CaseInsensitive) == 0)) {
              const auto close = "</" + md.mid(i + 1, 2) + ">";
              const int end = md.indexOf(close, j, Qt::CaseInsensitive);
              if (end >= 0)
                j = end + close.size();
            }
            if (j >= i + 7 && QStringView(md).mid(i, 6).compare(u"<style", Qt::CaseInsensitive) == 0 &&
                (md[i + 6] == '>' || md[i + 6].isSpace())) {
              const int end = md.indexOf("</style>", j, Qt::CaseInsensitive);
              j = end < 0 ? n : end + 8;
            }
            i = j;
            continue;
          }
        }
      }
      if (ch == '&' && appendEntity(i,n)) continue;
      if (ch == '\\' && i + 1 < n && MarkupKernel::punctuation(md[i+1].unicode())) {
        out.compounds.append({i+1,i,i+1});
        add(md[i + 1], i + 1);
        i += 2;
        continue;
      }
      if (ch == '`') {
        // A maximal run closes only a run of the same width. Never
        // interpret markup, entities or images within the payload.
        if (i>=tickEnd) {
          tickStart=i;
          tickEnd=md.indexOf(u'\n',i);
          if (tickEnd<0) tickEnd=n;
          ticks=SourceFormat::CellCode(QStringView(md).sliced(i,tickEnd-i));
        }
        const int past=tickStart+ticks.end(i-tickStart);
        const int start=i;
        while (i<n && md[i]==u'`') ++i;
        if (past>i) {
          out.codeSpans.append({start,past});
          int stop=past-(i-start);
          if (Markdown::InlineCode::padded(QStringView(md).sliced(i,stop-i))) {
            ++i;
            --stop;
          }
          const bool encoded=Markdown::InlineCode::protectedBody(QStringView(md).sliced(i,stop-i));
          if (encoded) {
            i+=int(Markdown::InlineCode::prefix.size());
            --stop;
          }
          while (i<stop) {
            if (encoded && md[i]==u'&' && appendEntity(i,stop)) continue;
            add(md[i],i);
            ++i;
          }
          i=past;
        } else {
          for (int k=start; k<i; ++k) add(md[k],k);
        }
        continue;
      }
      if (!forStyles && (ch == '*' || ch == '_')) {
        if (i > 0 && i + 1 < n &&
            ((search && md[i - 1].isSpace() && md[i + 1].isSpace()) ||
             (ch == '_' && md[i - 1].isLetterOrNumber() && md[i + 1].isLetterOrNumber())))
          add(ch, i);
        ++i;
        continue;
      }
      const bool image = ch == '!' && i + 1 < n && md[i + 1] == '[';
      if (image || ch == '[') {
        const int close=SourceFormat::Location::close(md,i+int(image),Syntax::Label);
        if (close>=0 && close+1<n && md.at(close+1)==u'(') {
          const int end=SourceFormat::Location::close(md,close+1,Syntax::Target);
          if (end>=0) {
            if (image) {
              out.appendObject(i,end+1);
              i=end+1;
            } else {
              destinations.insert(close,end+1);
              ++i;
            }
            continue;
          }
        }
      }
      if (ch==u']' && destinations.contains(i)) {
        i=destinations.take(i);
        continue;
      }
      add(ch, i);
      ++i;
      lineStart = false;
    }
    return out;
  }
  MarkdownCursorMap documentCursorMap() const {
    const auto base = buildMarkdownCursorMap(markdown, true);
    MarkdownCursorMap out;
    // Both sides of this map must refer to the same pre-edit snapshot.
    // A replacement in the live document would otherwise be an unmapped
    // gap exactly where the original source range must be authorized.
    out.plain = bodyBaseline.visible.text;
    out.compounds = base.compounds;
    out.sourceStart = QList<int>(out.plain.size(), -1);
    // Split before aligning text. An object is a hard boundary between
    // two independent diffs, never a repeated character in either diff.
    // A missing peer cannot authorize a later equal-looking object.
    auto textRun=[&](int from,int end,int dest,int stop) {
      const auto a=QStringView(base.plain).sliced(from,end-from);
      const auto b=QStringView(out.plain).sliced(dest,stop-dest);
      SourceFormat::ColumnBinding::assign(a,b,base.sourceStart,out.sourceStart,from,dest);
    };
    const QChar marker=QChar::ObjectReplacementCharacter;
    const bool paired=base.plain.count(marker)==out.plain.count(marker);
    int x=0,y=0;
    if (!paired) {
      // Text may still be alignable when an external object is missing.
      // No placeholder in this ambiguous batch receives an anchor.
      textRun(0,int(base.plain.size()),0,int(out.plain.size()));
      for (int j=0; j<out.plain.size(); ++j)
        if (out.plain.at(j)==marker) out.sourceStart[j]=-1;
    }
    while (paired) {
      const int a=int(base.plain.indexOf(marker,x));
      const int b=int(out.plain.indexOf(marker,y));
      if (a<0 || b<0) {
        textRun(x,int(base.plain.size()),y,int(out.plain.size()));
        break;
      }
      textRun(x,a,y,b);
      const auto token=base.at(a);
      if (token.first>=0 && token.first<=token.last && token.last<markdown.size() &&
          bodyOwners.sameObject(b,QStringView(markdown).sliced(token.first,token.last-token.first+1)))
        out.sourceStart[b]=token.anchor;
      x=a+1;
      y=b+1;
    }
    // A navigation hint is not a grant. In particular "the character
    // before the next token" may be a closing bracket or a URL. Only
    // a physical LF at a known paragraph edge supplies a missing LF.
    for (int i=0;i<out.sourceStart.size();++i) {
      auto &at=out.sourceStart[i];
      if (at>=0 || out.plain.at(i)!=u'\n') continue;
      const auto line=bodyOwners.lineAt(i);
      if (!line) continue;
      const int end=line->raw.last;
      const bool inside=end>=0 && end<markdown.size();
      if (ColumnKernel::physicalBreak(inside,out.plain.at(i).unicode(),
                                    inside ? markdown.at(end).unicode() : 0,line->body.last==i))
        at=end;
    }
    if (bodyBasis && sameSnapshot(bodyBasis->text(),markdown)) {
      bodyOwners.constrainSeparators(markdown,bodyBaseline.visible.runs,out);
      bodyOwners.constrainFrameStarts(markdown,bodyBaseline.visible.runs,out);
    }
    return out;
  }

  struct Navigation {
    QString sourceText, bodyText;
    MarkdownCursorMap map;
    mutable Logical::CursorContext body, plain;
    mutable bool indexed = false;
    bool aligned = false;
    void alignParagraphs() {
      // The lexical map collapses runs of newlines. Resolve them against
      // the real paragraphs, including the final one. Never count blank
      // rows inside a fence twice or assign a character to a missing LF.
      auto sameUnit = [](QChar body, QChar plain) {
        return SwitchKernel::translated(body==plain,plain==u'\n',
                                        body==u' ' || body==QChar::LineSeparator);
      };
      if (bodyText.size() == map.plain.size()) {
        aligned = std::equal(bodyText.cbegin(), bodyText.cend(), map.plain.cbegin(), sameUnit);
        return;
      }
      MarkdownCursorMap exact;
      exact.compounds = map.compounds;
      qsizetype i = 0;
      for (qsizetype pos = 0; pos < bodyText.size(); ++pos) {
        if (i < map.plain.size() && sameUnit(bodyText[pos], map.plain[i])) {
          exact.plain += map.plain[i];
          exact.sourceStart.append(map.sourceStart[i++]);
          continue;
        }
        if (bodyText[pos] != u'\n' || (pos && bodyText[pos-1] != u'\n')) return;
        const int at = pos ? exact.token(exact.sourceStart.back()).last+1 : 0;
        const auto limit = i < map.sourceStart.size() ? map.at(i).first : sourceText.size();
        if (at >= limit || sourceText[at] != u'\n') return;
        exact.plain += u'\n';
        exact.sourceStart.append(at);
      }
      // A structural closer may consume the final source break.
      while (i < map.plain.size() && map.plain[i] == u'\n') ++i;
      if (i == map.plain.size()) {
        map = std::move(exact);
        aligned = true;
      }
    }
    int mapPosition(bool toSource, int pos) const {
      const auto &target = toSource ? map.plain : bodyText;
      const auto &from = toSource ? bodyText : map.plain;
      if (aligned) return qBound(0, pos, int(target.size()));
      if (!indexed) {
        const int at = Logical::CursorContext::nearby(target, from, pos);
        if (at >= 0) return at;
        if (LayoutTrace::current) ++LayoutTrace::current->contextBuilds;
        body.build(bodyText, map.plain);
        plain.build(map.plain, bodyText);
        indexed = true;
      }
      return toSource ? plain.mapFrom(body, pos) : body.mapFrom(plain, pos);
    }
    int toPlain(int pos) const { return mapPosition(true, pos); }
    int toBody(int pos) const { return mapPosition(false, pos); }
  } navigation;
  const Navigation &navigationFor(const QString &text) {
    const auto &visible = bodyBaseline.visible.text;
    if (!sameSnapshot(navigation.sourceText, text) || !sameSnapshot(navigation.bodyText, visible)) {
      if (LayoutTrace::current) ++LayoutTrace::current->navigationBuilds;
      navigation = {};
      navigation.sourceText = text;
      navigation.bodyText = visible;
      navigation.map = buildMarkdownCursorMap(text);
      navigation.alignParagraphs();
    }
    return navigation;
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

  // A draft row is the strongest correspondence. Complex imports may not
  // have one; the paired outline still identifies headings by rank, including
  // repeated titles. Walk only a bounded prefix from that verified landmark.
  int pairedSectionPoint(bool raw, const QTextCursor &from) const {
    const auto &pair = *outlinePair;
    if (!pair.ready || pair.raw != raw || !pair.pending.isEmpty() ||
        pair.body != page->document() || pair.source != source->document()) return -1;
    QTreeWidgetItem *item = outline->invisibleRootItem();
    while (item->childCount()) {
      int lo = 0, hi = item->childCount();
      while (lo < hi) {
        const int mid = (lo + hi) / 2;
        const auto at = item->child(mid)->data(0, Qt::UserRole).value<QTextCursor>();
        if (at.isNull()) return -1;
        if (at.blockNumber() <= from.blockNumber()) lo = mid + 1;
        else hi = mid;
      }
      if (!lo) break;
      item = item->child(lo-1);
    }
    const auto *heading = dynamic_cast<const OutlineItem *>(item);
    if (!heading) return -1;
    const auto bodyTarget = heading->QTreeWidgetItem::data(0, Qt::UserRole).value<QTextCursor>();
    if (bodyTarget.isNull() || heading->sourceTarget.isNull()) return -1;
    auto rich = bodyTarget.block();
    auto line = heading->sourceTarget.block();
    for (int budget = 64; budget && line.isValid() && rich.isValid(); --budget) {
      if (line.text().trimmed().isEmpty()) {
        line = line.next();
        continue;
      }
      if (QTextCursor(rich).currentTable() || Markdown::code(rich)) return -1;
      const auto map = buildMarkdownCursorMap(line.text());
      if (map.plain != rich.text()) return -1;
      if (from.block() == (raw ? line : rich)) {
        const auto x = from.positionInBlock();
        return raw ? rich.position() + plainOffsetForSource(map, x)
                   : line.position() + map.sourceStart.value(x, line.length()-1);
      }
      rich = rich.next();
      line = line.next();
    }
    return -1;
  }
  bool hasNavigationPair() const {
    return bodyBasis && SwitchKernel::snapshot(contentDirty,projectedDraft,
        sourceMatchesSnapshot || sameSnapshot(sourceEdits.text,markdown),sameSnapshot(bodyBasis->text(),markdown),
        bodyBaseline.visible.text.size()==page->document()->characterCount()-1,
        markdown.size()==source->document()->characterCount()-1);
  }
  int pairedCellPoint(bool raw, const QTextCursor &from, bool paired) const {
    auto *table = raw ? nullptr : from.currentTable();
    if (!raw && !table) return -1;
    int header = -1;
    if (paired) {
      const auto [rich, line] = draft.tableHeaders(raw, from.blockNumber());
      if (line < 0 || rich < 0) return -1;
      if (raw) table = QTextCursor(page->document()->findBlockByNumber(rich)).currentTable();
      header = line;
    } else {
      if (!hasNavigationPair()) return -1;
      if (raw) {
        const int edge = bodyOwners.originalFrameEdge(from.blockNumber());
        if (edge < 0 || edge+1 >= page->document()->characterCount()) return -1;
        table = QTextCursor(page->document()->findBlock(edge+1)).currentTable();
      }
      if (!table) return -1;
      const auto grid = bodyOwners.frame(table->firstPosition()-1, *table);
      if (!grid) return -1;
      header = source->document()->findBlock(grid->start).blockNumber();
    }
    if (!table || header < 0) return -1;
    const auto cell = raw ? QTextTableCell() : table->cellAt(from);
    if (!raw && !cell.isValid()) return -1;
    const int row = raw ? qMax(0, from.blockNumber()-header-1) : cell.row();
    if (row >= table->rows()) return -1;
    const auto line = raw ? from.block() : source->document()->findBlockByNumber(header+row+int(row > 0));
    if (!line.isValid()) return -1;
    const auto text = line.text();
    const auto cells = SourceFormat::tableCells(text,table->columns());
    if (cells.size() != table->columns()) return -1;
    int column = raw ? 0 : cell.column();
    while (raw && column+1 < cells.size() && from.positionInBlock() > cells.at(column).second) ++column;
    const auto owner = table->cellAt(row, column);
    if (!owner.isValid() || owner.rowSpan() != 1 || owner.columnSpan() != 1) return -1;
    // Divider widths need not match header widths. Use this row's column.
    if (raw && from.blockNumber()==header+1) return owner.firstPosition();
    auto [start, end] = cells.at(column);
    SourceFormat::trimCellPadding(text, start, end);
    const auto map = buildMarkdownCursorMap(text.mid(start,end-start), false, false, true);
    const int bodyStart = owner.firstPosition();
    const int rawStart = line.position()+start;
    const auto body=EditHistory::captureUnits(page->document(),bodyStart,owner.lastPosition()-bodyStart);
    const int local=raw ? qBound(0,from.position()-rawStart,end-start) : from.position()-bodyStart;
    const int peer=Logical::SwitchMapping::column(raw,local,end-start,map,body);
    return peer<0 ? -1 : (raw ? bodyStart : rawStart)+peer;
  }
  // A bound row outranks a global context search. It remains an
  // occurrence even when an identical paragraph exists in another section.
  int pairedLinePoint(bool raw, const QTextCursor &from) const {
    const auto &visible=bodyBaseline.visible.text;
    if (!hasNavigationPair()) return -1;
    const auto line=raw ? bodyOwners.sourceLineAt(from.position()) : bodyOwners.lineAt(from.position());
    if (!line) return -1;
    const auto a=line->raw, b=line->body;
    if (a.first<0 || b.first<0 || a.last<a.first || b.last<b.first ||
        a.last>markdown.size() || b.last>visible.size()) return -1;
    const auto src=QStringView(markdown).sliced(a.first,a.last-a.first);
    const auto rich=QStringView(visible).sliced(b.first,b.last-b.first);
    const int at=from.position()-(raw ? a.first : b.first);
    const int base=raw ? b.first : a.first;
    if (src==rich) return base+at;
    if (line->fence) return -1;
    const auto map=buildMarkdownCursorMap(src.toString());
    const int peer=Logical::SwitchMapping::column(raw,at,a.last-a.first,map,rich);
    return peer<0 ? -1 : base+peer;
  }
  int pairedPoint(bool raw, const QTextCursor &from) const {
    const bool paired = draft.current(page->document(), source->document()) && !draft.changed();
    if (paired) {
      const int at = draft.caret(raw, from, [](const QString &line) { return buildMarkdownCursorMap(line); },
                                 Logical::DraftLines::CaretUse::Navigation);
      if (at >= 0) return at;
    }
    const int cell = pairedCellPoint(raw, from, paired);
    if (cell>=0) return cell;
    const int line=pairedLinePoint(raw,from);
    if (line>=0) return line;
    if (paired) {
      const int gap=draft.blankPoint(raw,from);
      if (gap>=0) return gap;
    }
    return pairedSectionPoint(raw,from);
  }
  void prepareDraft() {
    pairedHistory = {};
    const auto &nav = navigationFor(markdown);
    draft.invalidate();
    if (bodyLoaded && (sourceLoaded || indexedSource) && sourceMatchesSnapshot &&
        sameSnapshot(baselineMarkdown, markdown) && !page->linkPage && html.isEmpty() &&
        (!page->pureMarkdown || !hasStyles(markdown))) {
      if (indexedSource)
        draft.bind(page->document(), *indexedSource, nav.map, markdown);
      else
        draft.bind(page->document(), source->document(), nav.map, markdown);
    }
  }
  static QByteArray draftStyles(const QTextBlock &b) {
    QByteArray out;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto part = it.fragment();
      const auto f = part.charFormat();
      if (Markdown::special(f) || f.hasProperty(Ruby::Reading))
        return QByteArray();
      const int mask = (f.fontWeight() >= QFont::Bold) | (f.fontItalic() << 1) |
                       (f.fontStrikeOut() << 2) | (f.fontUnderline() << 3);
      out.append(part.length(), char(mask));
    }
    return out;
  }
  // Mixed documents can still contain ordinary Markdown paragraphs.
  // A fresh CSS run in the live text must never disappear on a tab switch.
  static bool literalParagraph(const QTextBlock &live, const QString &original) {
    if (Markdown::sourceLine(live)) return false;
    if ((!Markdown::bodyLine(live) && !live.blockFormat().headingLevel() && !live.textList()) ||
        live.blockFormat().intProperty(QTextFormat::BlockQuoteLevel) || hasStyles(original) ||
        !Markdown::paragraphStyle(live).isEmpty() || QTextCursor(live).currentFrame() != live.document()->rootFrame())
      return false;
    for (auto it = live.begin(); !it.atEnd(); ++it)
      if (!Markdown::span(it.fragment()).isEmpty())
        return false;
    return true;
  }
  static std::optional<Logical::DraftLines::Patch> emphasisPatch(
      const QTextBlock &live, const QTextBlock &peer, Logical::DraftLines::Range range) {
    const auto original = peer.text(), plain = live.text();
    if (!Markdown::bodyLine(live) || !literalParagraph(live, original)) return {};
    const auto map = buildMarkdownCursorMap(original);
    if (map.plain != plain) return {};
    const int p = range.start, n = range.removed;
    const int at = map.literalOffset(p,n,original.size());
    if (n <= 0 || at < 0) return {};
    const auto selected = plain.mid(p, n);
    if (selected.trimmed() != selected || original.mid(at, n) != selected)
      return {};
    auto styles = [&](const QString &md) -> QByteArray {
      QTextDocument parsed;
      parsed.setLayoutEnabled(false);
      parsed.setUndoRedoEnabled(false);
      Markdown::read(&parsed, md);
      const auto b = parsed.begin();
      return parsed.blockCount() == 1 && Markdown::bodyLine(b) && b.text() == plain
          ? draftStyles(b) : QByteArray{};
    };
    const auto prior = styles(original), now = draftStyles(live);
    if (prior.isEmpty() || now.isEmpty()) return {};
    const int bit = prior.at(p)^now.at(p);
    if (bit != 1 && bit != 2) return {};
    for (int i = 0; i < prior.size(); ++i)
      if ((prior.at(i)^now.at(i)) != (i >= p && i < p+n ? bit : 0))
        return {};
    const QString token(bit == 1 ? 2 : 1, '*');
    const auto wrapped = token+selected+token;
    Logical::DraftLines::Patch result{peer, at, n, wrapped};
    if (prior.at(p)&bit) {
      const int start = at-token.size();
      if (start < 0 || original.mid(start, wrapped.size()) != wrapped) return {};
      result = {peer, start, int(wrapped.size()), selected};
    }
    const auto next = QString(original).replace(result.offset, result.removed, result.inserted);
    if (buildMarkdownCursorMap(next).plain != plain || styles(next) != now) return {};
    return result;
  }
  // Reparse the touched line, including both sides of its delimiters.
  // Never infer an editing position from proportional navigation hints.
  // A displayed fence uses a fixed-pitch font even if the Markdown importer
  // left it implicit. Compare authored attributes, not that display font.
  static bool literalCodeStyle(const QTextBlock &block) {
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto f = it.fragment().charFormat();
      if (f.isAnchor() || f.isImageFormat() || f.hasProperty(Ruby::Reading) ||
          f.fontWeight() >= QFont::Bold || f.fontItalic() || f.fontStrikeOut() || f.fontUnderline())
        return false;
    }
    return true;
  }
  bool verifyDraftLine(const QTextBlock &live, int row, const QString &original, const QString &candidate,
                       const QString &before, const QString &after,
                       const QVector<Logical::DraftLines::Range> &changes) const {
    if (Markdown::sourceLine(live)) return false;
    if (Markdown::code(live)) {
      if (before != original || after != candidate || (live.text() != before && live.text() != after) ||
          QTextCursor(live).currentFrame() != live.document()->rootFrame() || live.textList() ||
          live.blockFormat().intProperty(QTextFormat::BlockQuoteLevel)) return false;
      if (!literalCodeStyle(live)) return false;
      const auto lang = live.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
      return indexedSource ? indexedSource->literalFenceRow(row, before, after, lang)
                           : sourceHistory.literalFenceRow(row, before, after, lang);
    }
    if (!literalParagraph(live, original) || original.isEmpty() || candidate.isEmpty())
      return false;
    auto literal = [](QStringView s) {
      for (auto ch : s)
        if (!ch.isLetterOrNumber() && !ch.isMark() && ch != ' ' && !ch.isSurrogate() &&
            !(ch.unicode() > 127 && ch.isPunct()))
          return false;
      return true;
    };
    int shift = 0;
    for (const auto r : changes) {
      if (!literal(QStringView(before).sliced(r.start, r.removed)) ||
          !literal(QStringView(after).sliced(r.start+shift, r.added)))
        return false;
      shift += r.added-r.removed;
    }
    QTextDocument old, next;
    auto parse = [&](QTextDocument &doc, const QString &md, const QString &text) {
      doc.setUndoRedoEnabled(false);
      doc.setLayoutEnabled(false);
      Markdown::read(&doc, md);
      const auto b = doc.begin();
      if (doc.blockCount() != 1 || b.text() != text || !literalParagraph(b, md))
        return false;
      // Either side of a literal edit must carry the same complete
      // block role. The text alone never witnesses a structural edit.
      return (live.text()==before || live.text()==after) && Markdown::OwnerComparison::sameBlockRole(live,b);
    };
    if (!parse(old, original, before) || !parse(next, candidate, after))
      return false;
    const auto a = draftStyles(old.begin()), b = draftStyles(next.begin());
    if (a.isEmpty() || b.isEmpty() || draftStyles(live) != (live.text() == before ? a : b))
      return false;
    int previous = 0;
    shift = 0;
    for (const auto r : changes) {
      const int gap = r.start-previous;
      if (QByteArrayView(a).sliced(previous, gap) != QByteArrayView(b).sliced(previous+shift, gap) ||
          (r.added && b.mid(r.start+shift,r.added) != QByteArray(r.added, a.at(qMax(0,r.start-1)))))
        return false;
      previous = r.end();
      shift += r.added-r.removed;
    }
    return QByteArrayView(a).sliced(previous) == QByteArrayView(b).sliced(previous+shift);
  }
  // A table is not a contiguous piece of visible prose. Prove the one
  // edited cell in its own header and separator context. Never parse the
  // surrounding document, guess a duplicate occurrence, or grant the row.
  std::optional<Logical::DraftLines::Patch> planCell(const QTextBlock &b, const QString &old,
      const QVector<Logical::DraftLines::Range> &changes, int header) const {
    if (!indexedSource || changes.size() != 1 || !page->pureMarkdown) return {};
    auto *grid = QTextCursor(b).currentTable();
    if (!grid) return {};
    const auto cell = grid->cellAt(b.position());
    if (!cell.isValid() || cell.rowSpan() != 1 || cell.columnSpan() != 1 ||
        cell.firstPosition() != b.position() || cell.lastPosition() != b.position()+b.length()-1) return {};
    const auto r = changes.first();
    const auto live = b.text();
    if (old == live || r.start < 0 || r.removed < 0 || r.added < 0 || r.end() > old.size() ||
        r.next() > live.size() || live.size()-old.size() != r.added-r.removed ||
        QStringView(old).first(r.start) != QStringView(live).first(r.start) ||
        QStringView(old).mid(r.end()) != QStringView(live).mid(r.next())) return {};
    // A literal patch has one identical UTF-16 delta in both views.
    // Structural punctuation and escapes use the general cell writer.
    auto literal = [](QStringView value) {
      for (auto ch : value)
        if (!ch.isLetterOrNumber() && !ch.isMark() && !ch.isSurrogate() && ch != u' ') return false;
      return value.isValidUtf16();
    };
    const auto inserted = live.mid(r.start, r.added);
    if (!literal(inserted) || !literal(QStringView(old).sliced(r.start, r.removed))) return {};
    const int row = header + cell.row() + int(cell.row() > 0);
    const auto line = indexedSource->line(row).toString();
    const auto cells = SourceFormat::tableCells(line,grid->columns());
    if (cells.size() != grid->columns() || !line.trimmed().startsWith(u'|')) return {};
    auto [left, right] = cells[cell.column()];
    SourceFormat::trimCellPadding(line, left, right);
    if (left >= right) return {};
    const auto spelling = line.mid(left, right-left);
    const auto map = buildMarkdownCursorMap(spelling, false, false, true);
    if (map.plain != old || hasStyles(spelling)) return {};
    SourceEdit::Baseline base;
    base.reset(old, {});
    const QList<TextDiff::Change> delta{{r.start, r.removed, r.start, r.added}};
    int tried = -1;
    for (bool rightEdge : {false, true}) {
      QList<TextDiff::Change> proposal;
      const auto next = base.splice(spelling, live, map, delta, rightEdge, &proposal);
      if (!next || proposal.size() != 1 || *next == spelling) continue;
      const int offset = left+proposal.first().before;
      if (offset == tried) continue;
      tried = offset;
      auto updated = line;
      updated.replace(left, right-left, *next);
      QString sample = row == header ? updated : indexedSource->line(header).toString();
      sample += u'\n';
      sample += indexedSource->line(header+1);
      if (row != header) sample += u'\n' + updated;
      QTextDocument parsed;
      parsed.setUndoRedoEnabled(false);
      parsed.setLayoutEnabled(false);
      parsed.setDefaultFont(b.document()->defaultFont());
      Markdown::read(&parsed, sample);
      const auto tables = Markdown::tables(&parsed);
      if (tables.size() != 1 || tables.front()->columns() != grid->columns() ||
          tables.front()->rows() != (row == header ? 1 : 2)) continue;
      const auto restored = tables.front()->cellAt(int(row != header), cell.column());
      const auto other = restored.firstCursorPosition().block();
      if (!other.isValid() || other != restored.lastCursorPosition().block() || other.text() != live ||
          !Markdown::OwnerComparison::sameParagraphRole(b,other) || !Markdown::OwnerComparison::sameInlineContent(b,other,page->pureMarkdown)) continue;
      return Logical::DraftLines::Patch{{}, offset, r.removed, inserted, row, b.position()+r.start};
    }
    return {};
  }
  QVector<Logical::DraftLines::Patch> planDraft(bool raw) const {
    return draft.plan(raw, [](const QString &line) { return buildMarkdownCursorMap(line); },
        [this](const auto &...args) { return verifyDraftLine(args...); }, indexedSource.get(),
        [this](const auto &...args) { return planCell(args...); });
  }
  using Frozen = std::shared_ptr<const Logical::FrozenDraft>;
  Frozen pendingSection;
  // A pending source section has its own current edit basis. Keep the
  // *display* deltas separate from those grants until the next real save,
  // so a mode switch never needs to produce a full body string.
  std::optional<SourceFormat::Origins> sectionSpelling;

  // The old immutable Markdown and the surviving ranges are shared. Read
  // only the user insertions, preserving exact occurrence identities.
  struct SourceSlice {
    int start;
    QString text;
    int end() const { return start+int(text.size()); }
  };
  Frozen freezeSection(const QVector<SourceSlice> &slices) const {
    if (!sourceLoaded || !bodyLoaded || !sourceHistory.origins.rich.isEmpty() ||
        !page->history.origins.rich.isEmpty() || !baselineHtml.isEmpty() ||
        !sameSnapshot(sourceEdits.text, markdown) || !sameSnapshot(baselineMarkdown, markdown) ||
        (!pendingSection && (projectedDraft || !bodyBaseline.visible.intact())))
      return {};
    return freezeChanges(source->document(), sourceEdits, slices);
  }
  // Read only the holes between immutable runs. The two surfaces use the
  // same offsets and validation, whether the consumer is a switch or save.
  static Frozen freezeChanges(QTextDocument *doc, const SourceFormat::Origins &base,
                              const QVector<SourceSlice> &slices = {}) {
    const auto &markdown = base.text;
    const int total = doc->characterCount()-1;
    auto snapshot = std::shared_ptr<Logical::FrozenDraft>(new Logical::FrozenDraft);
    snapshot->origins = base;
    snapshot->size = total;
    int x = 0, y = 0;
    auto gap = [&](int end, int next) {
      if (end < x || next < y || end > markdown.size() || next > total) return false;
      if (end == x && next == y) return true;
      if ((x && x < markdown.size() && markdown[x].isLowSurrogate()) ||
          (end && end < markdown.size() && markdown[end].isLowSurrogate())) return false;
      auto captured = base.runs.text(y, next-y);
      if (!captured) return false;
      auto inserted = std::move(*captured);
      if (inserted.contains(QChar(0xfdd0)) || inserted.contains(QChar(0xfdd1))) return false;
      if (inserted.size() != next-y || (!inserted.isEmpty() &&
          (inserted.front().isLowSurrogate() || inserted.back().isHighSurrogate())))
        return false;
      snapshot->changes.append({x, end-x, std::move(inserted)});
      return true;
    };
    int first = 0;
    for (const auto run : base.runs) {
      if (!gap(run.original, run.start) || run.original+run.length > markdown.size() ||
          run.start+run.length > total) return {};
      while (first < slices.size() && slices.at(first).end() <= run.start) ++first;
      for (int i = first; i < slices.size() && slices.at(i).start < run.start+run.length; ++i) {
        const auto &slice = slices.at(i);
        const int left = qMax(slice.start, run.start);
        const int right = qMin(slice.end(), run.start+run.length);
        if (right > left && QStringView(slice.text).sliced(left-slice.start, right-left) !=
                             QStringView(markdown).sliced(run.original+left-run.start, right-left))
          return {};
      }
      x = run.original+run.length;
      y = run.start+run.length;
    }
    if (!gap(markdown.size(), total) || snapshot->changes.isEmpty()) return {};
    return snapshot;
  }
  static std::optional<QString> spelling(const Frozen &snapshot) {
    if (!snapshot) return {};
    SourceEdit::RangeBuilder<> builder(snapshot->origins.text);
    for (const auto &change : snapshot->changes)
      if (!builder.replace(change.first, change.removed, change.inserted)) return {};
    auto next = std::move(builder).commit();
    if (!next || next->size() != snapshot->size) return {};
    return next;
  }
  static bool publishFrozen(SourceEdit::Document &document, const Frozen &snapshot,
                            const std::optional<QString> &companion = {}) {
    if (!snapshot || !sameSnapshot(document.text(), snapshot->origins.text) ||
        (!document.rich().isEmpty() && !companion)) return false;
    const auto next = spelling(snapshot);
    if (!next) return false;
    auto edit = SourceEdit::Edit::begin(document, snapshot->origins, snapshot->size, nullptr);
    return edit.stage(*next) && std::move(edit).commit(companion.value_or(QString()));
  }
  // A Markdown style map can retain delimiters and thousands of blank
  // lines. A budgeted diff may not locate a later literal edit. Match the
  // original visible rows in order, with no text search, then require every
  // granted gap AND its two neighbours to be contiguous raw characters.
  std::optional<MarkdownCursorMap> literalGrantMap(const QString &live) const {
    const auto &before = bodyBaseline.visible.text;
    const auto raw = buildMarkdownCursorMap(markdown);
    MarkdownCursorMap exact;
    exact.plain = before;
    exact.sourceStart.reserve(before.size());
    int i = 0;
    for (int n = 0; n < before.size(); ++n) {
      if (i >= raw.plain.size() || raw.plain[i] != before[n]) return {};
      const int at = raw.sourceStart.at(i++);
      if (before[n] == '\n') {
        const int first = n;
        while (n+1 < before.size() && before[n+1] == '\n') ++n;
        // Cursor navigation folds a run of blank lines into one marker.
        // Verify the entire original LF run. No separator can issue a grant.
        if (n > first) {
          int stop = at;
          while (stop >= 0 && stop < markdown.size() && markdown[stop] == '\n') ++stop;
          if (stop-at != n-first+(stop == markdown.size() ? 1 : 2)) return {};
        }
        for (int k = first; k <= n; ++k) exact.sourceStart.append(-1);
      } else {
        exact.sourceStart.append(at >= 0 && at < markdown.size() && markdown[at] == before[n] ? at : -1);
      }
    }
    if (i < raw.plain.size() && raw.plain[i] == '\n') ++i;
    if (i != raw.plain.size()) return {};
    int x = 0, y = 0;
    auto gap = [&](int end, int next) {
      if (end == x && next == y) return true;
      if (!x || end < x || end >= before.size() || next < y || next > live.size()) return false;
      return exact.literalOffset(x,end-x,markdown.size(),MarkdownCursorMap::Edges::Adjacent)>=0;
    };
    for (const auto run : bodyBaseline.visible.runs) {
      if (!gap(run.original, run.start) || run.original+run.length > before.size() ||
          run.start+run.length > live.size() ||
          QStringView(before).sliced(run.original, run.length) != QStringView(live).sliced(run.start, run.length))
        return {};
      x = run.original+run.length; y = run.start+run.length;
    }
    if (!gap(before.size(), live.size())) return {};
    return exact;
  }
  static std::optional<SourceEdit::Version> materialize(const Frozen &snapshot) {
    if (!snapshot) return {};
    SourceEdit::Document local;
    SourceEdit::Edit::load(local, snapshot->origins.text, {});
    if (!publishFrozen(local, snapshot)) return {};
    return SourceEdit::Edit::version(local);
  }
  // The same verified, closed group of paragraphs is used for local source
  // projections and disk reloads. Neither path can grant an edit to the other.
  struct SectionReplacement {
    int start, last;
    std::shared_ptr<QTextDocument> document;
    QVector<Logical::DraftLines::Row> after;
    std::optional<QString> literal;
    int leading = 0, trailing = 0;
    int count() const { return literal ? 1 : document->blockCount(); }
    QString text() const {
      return literal ? *literal : EditHistory::captureUnits(document.get(), EditHistory::TextSpace::BodyIndex);
    }
  };
  bool independentCodeRow(int line, QStringView prior, QStringView next) const {
    const int row = draft.bodyRow(line);
    if (row < 0 || prior.isEmpty() || next.isEmpty() || draft.sourceRow(row) != line) return false;
    const auto b = page->document()->findBlockByNumber(row);
    if (!Markdown::code(b) || b.text() != prior) return false;
    const auto old = prior.toString(), replacement = next.toString();
    return verifyDraftLine(b, line, old, replacement, old, replacement, {});
  }
  std::optional<SectionReplacement> prepareSection(const Logical::DraftLines::Section &change,
                                                   const QStringList &lines, bool onDisk = false) {
    auto *doc = page->document();
    using Row = Logical::DraftLines::Row;
    // Closed replacements and interior windows use the same lexical rule.
    // A shorter delimiter is literal payload, not a structural boundary.
    auto closedFence = [](const QStringList &raw) {
      if (raw.size() < 3) return false;
      const int marker = RawCode::FenceBoundary::read(raw.first()).marker;
      if (!marker || !RawCode::FenceBoundary::read(raw.last()).closes(marker)) return false;
      for (int i = 1; i+1 < raw.size(); ++i)
        if (RawCode::FenceBoundary::read(raw.at(i)).closes(marker)) return false;
      return true;
    };
    // A complete-looking pair inside another fence is still literal text.
    const bool wasFence = draft.bodyRow(change.first) < 0 && closedFence(change.before);
    const int start = draft.bodyRow(change.first + int(wasFence));
    const int last = draft.bodyRow(change.first+change.before.size()-1-int(wasFence));
    if (start < 0 || last < start) return {};
    if (change.before.size() == 1 && lines.size() == 1 &&
        independentCodeRow(change.first, change.before.first(), lines.first()))
      return SectionReplacement{start, last, {}, {Row::Start}, lines.first()};
    // An internal edit of a large fence needs neither surrounding prose
    // nor a walk back to its opener. Resolve the owner from the prefix
    // index, then interpret just the replacement between parser-only
    // delimiters. These synthetic rows have no grant and never enter the
    // source, the history spelling or the body/source rank relationship.
    QString open, close;
    const bool interior = !wasFence && Markdown::code(doc->findBlockByNumber(start));
    if (interior) {
      const auto fence = indexedSource ? std::optional{indexedSource->fenceAt(change.first)}
          : source->viewpoint().sourceFence(source->document()->findBlockByNumber(change.first));
      const int extent = onDisk ? int(change.before.size()) : change.count;
      if (!fence || fence->first < 0 || fence->first >= change.first ||
          change.first+extent > fence->end-int(fence->closed) ||
          last-start+1 != change.before.size() || draft.sourceRow(start) != change.first ||
          draft.sourceRow(last) != change.first+change.before.size()-1) return {};
      open = indexedSource ? indexedSource->line(fence->first).toString()
                           : source->document()->findBlockByNumber(fence->first).text();
      const int marker = RawCode::FenceBoundary::read(open).marker;
      if (!marker || open.startsWith(u' ') || lines.isEmpty()) return {};
      close = QString(qAbs(marker), open.front());
    }
    auto parse = [&](QTextDocument &parsed, const QStringList &raw, QVector<Row> &rows) {
      const bool code = interior || closedFence(raw);
      if (interior) {
        const int marker = RawCode::FenceBoundary::read(open).marker;
        for (const auto &line : raw)
          if (RawCode::FenceBoundary::read(line).closes(marker)) return false;
      }
      static const QRegularExpression unsafe(R"rx([\[\]<>|\x60$&\\\t\x{fffc}]|^~~~)rx");
      if (!code)
        for (const auto &line : raw)
          if (line.trimmed() != line || line.contains(unsafe))
            return false;
      parsed.setLayoutEnabled(false);
      parsed.setUndoRedoEnabled(false);
      parsed.setDefaultFont(doc->defaultFont());
      const auto content = raw.join('\n');
      Markdown::read(&parsed, interior ? open + u'\n' + content + u'\n' + close : content);
      spaceParagraphs(&parsed);
      normalizeHeadings(&parsed, headingSize(0), 1., page->pureMarkdown);
      auto block = parsed.begin();
      if (code) {
        // Trust the same Markdown importer as a complete open. Every text
        // row must have exactly one literal peer, in the same code group.
        const int edge = int(!interior);
        if (!interior) rows.append(Row::FenceOpen);
        for (int i = edge; i+edge < raw.size(); ++i, block = block.next()) {
          if (!Markdown::code(block) || block.text() != raw.at(i) ||
              (i > edge && !Markdown::sameCodeBlock(block.previous(), block)) ||
              QTextCursor(block).currentFrame() != parsed.rootFrame()) return false;
          rows.append(Row::Start);
        }
        if (!interior) rows.append(Row::FenceClose);
        return !block.isValid();
      }
      int offset = 0;
      for (const auto &line : raw) {
        if (line.isEmpty()) {
          if (offset) return false;
          rows.append(Row::Blank);
          continue;
        }
        if (!block.isValid() || (!Markdown::bodyLine(block) && !block.blockFormat().headingLevel()) ||
            block.textList() || block.blockFormat().intProperty(QTextFormat::BlockQuoteLevel) ||
            QTextCursor(block).currentFrame() != parsed.rootFrame() || draftStyles(block).isEmpty())
          return false;
        const auto text = block.text(), visible = buildMarkdownCursorMap(line).plain;
        rows.append(offset ? Row::Continuation : Row::Start);
        if (offset && (offset >= text.size() || text.at(offset++) != ' ')) return false;
        if (visible.isEmpty() || QStringView(text).mid(offset, visible.size()) != visible) return false;
        offset += visible.size();
        if (offset == text.size()) {
          block = block.next();
          offset = 0;
        }
      }
      return !block.isValid() && !offset;
    };
    QTextDocument old;
    auto next = std::make_shared<QTextDocument>();
    QVector<Row> before, after;
    if (!parse(old, change.before, before) || !parse(*next, lines, after) ||
        old.blockCount() != last-start+1)
      return {};
    auto target = doc->findBlockByNumber(start);
    if (wasFence && (Markdown::sameCodeBlock(target.previous(), target) ||
                     Markdown::sameCodeBlock(doc->findBlockByNumber(last), doc->findBlockByNumber(last+1))))
      return {};
    for (auto prior = old.begin(); prior.isValid(); prior = prior.next(), target = target.next()) {
      if (!target.isValid() || target.textList() || QTextCursor(target).currentFrame() != doc->rootFrame() ||
          ((wasFence || interior) ? !Markdown::code(target) ||
              target.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) !=
                  prior.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)
              : !Markdown::bodyLine(target) && !target.blockFormat().headingLevel()) ||
          target.blockFormat().intProperty(QTextFormat::BlockQuoteLevel) ||
          target.blockFormat().headingLevel() != prior.blockFormat().headingLevel() ||
          target.text() != prior.text() ||
          ((wasFence || interior) ? !literalCodeStyle(target) || !literalCodeStyle(prior)
                    : draftStyles(target) != draftStyles(prior)))
        return {};
    }
    if (interior) {
      // Parsing a slice used temporary delimiters. Only the real opener
      // owns these rows, including when an edit split one row into many.
      QTextBlockFormat owner;
      owner.setProperty(BlockMeta::FenceOwner,
                        doc->findBlockByNumber(start).blockFormat().property(BlockMeta::FenceOwner));
      QTextCursor range(next.get());
      range.select(QTextCursor::Document);
      range.mergeBlockFormat(owner);
    }
    SectionReplacement result{start, last, next, std::move(after)};
    // Interior empty paragraphs belong to the separator, independently
    // of either neighbour's role (Automatic.paragraph_inverse). Changing
    // this section must not remove or synthesize its neighbours. Only at
    // EOF does the terminal owner's structural LF count affect the span.
    const auto gap = draft.gap(change.first+int(change.before.size()),last+1,false);
    if (gap.terminal && Markdown::blockKind(old.lastBlock()) != Markdown::blockKind(next->lastBlock())) {
      const auto preceding = Markdown::BlockBoundary::end(Markdown::blockKind(old.lastBlock()));
      const auto following = Markdown::BlockBoundary::end(Markdown::blockKind(next->lastBlock()));
      if (gap.visible != preceding.additional(gap.raw)) return {};
      result.last += gap.visible;
      result.trailing = following.additional(gap.raw);
      Markdown::appendEmptyParagraphs(next.get(), result.trailing);
    }
    // A section can publish a visible leaf as soon as its text changes.
    // Resolve the destination scripts on the detached replacement first,
    // using the same inheritance rules as a full import.
    Markdown::applyFormats(QTextCursor(next.get()), scriptFontChanges(next.get(), defaultScriptFonts()));
    return result;
  }
  void replaceSection(const SectionReplacement &part, bool finish = true) {
    auto *doc = page->document();
    if (part.literal) {
      const auto block = doc->findBlockByNumber(part.start);
      QTextCursor row(block);
      const auto format = row.charFormat();
      row.setPosition(block.position()+block.length()-1, QTextCursor::KeepAnchor);
      row.insertText(*part.literal, format);
      return;
    }
    const auto &next = *part.document;
    const int start = part.start, last = part.last;
    QTextCursor c(doc->findBlockByNumber(start));
    const auto end = doc->findBlockByNumber(last);
    c.setPosition(end.position()+end.length()-1, QTextCursor::KeepAnchor);
    const auto section = page->history.expectSection(c, next);
    c.beginEditBlock();
    c.removeSelectedText();
    Markdown::installContents(c,next);
    c.endEditBlock();
    if (!finish) return;
    {
      QScopedValueRollback<bool> automatic(page->history.automatic, true);
      if (Markdown::code(next.begin()))
        page->afterPaste({start, start+next.blockCount()});
      page->finishLayout();
    }
  }
  bool projectSourceSection(bool defer = false) {
    auto *doc = page->document();
    // A notebook entry can contain ordinary Markdown too. Both snapshots
    // must be locally representable. Companion HTML is never projected.
    if (page->linkPage || !page->viewpoint().windowed() ||
        !html.isEmpty() || isReadOnly() || editingInlineContent())
      return false;
    const auto changes = draft.sourceSections(doc, source->document());
    if (changes.isEmpty()) return false;
    QVector<SectionReplacement> plan;
    QVector<SourceSlice> slices;
    QVector<UndoHistory::ProjectionSpan> rows;
    for (const auto &change : changes) {
      QStringList lines;
      auto b = source->document()->findBlockByNumber(change.first);
      const int at = b.position();
      for (int i = 0; i < change.count; ++i, b = b.next())
        lines.append(b.text());
      auto part = prepareSection(change, lines);
      if (!part || (!plan.isEmpty() && part->start <= plan.last().last))
        return false;
      const int count = part->last-part->start+1;
      if (changes.size() > 1 && (count != 1 || part->count() != 1) &&
          (!EditHistory::closedRun(doc->findBlockByNumber(part->start), count) ||
           !part->document || !EditHistory::closedRun(part->document->begin(), part->count())))
        return false;
      if (defer) slices.append({at, lines.join('\n')});
      rows.append({part->start, count, part->count()});
      plan.append(std::move(*part));
    }
    Frozen frozen;
    if (defer) {
      frozen = freezeSection(slices);
      if (!frozen) return false;
      if (!pendingSection) sectionSpelling = bodyBaseline.visible;
    }
    QScopedValueRollback<bool> syncing(loading, true);
    const auto previous = page->textCursor();
    const int anchor = previous.anchor(), position = previous.position();
    // A single source paragraph retains its rank across a change of role.
    // Never look up intermediate body ranks from a half-applied batch.
    auto &pair = *outlinePair;
    bool rebase = pair.ready && pair.raw && pair.stableRanks() && pair.body == doc &&
                  pair.source == source->document() && draft.current(doc, pair.source);
    for (int i = 0; rebase && i < plan.size(); ++i) {
      const auto &change = changes.at(i);
      const auto &part = plan.at(i);
      const int prior = draft.bodyRow(change.first);
      rebase = change.count == 1 && change.before.size() == 1 &&
               prior >= part.start && prior <= part.last && draft.sourceRow(prior) == change.first &&
               part.after.size() == 1 && part.after.first() == Logical::DraftLines::Row::Start &&
               part.count() == part.leading+part.trailing+1;
    }
    QScopedValueRollback<bool> projecting(pair.projectingRows, rebase);
    auto apply = [&](int i) {
      const auto &part = plan.at(i);
      replaceSection(part);
      draft.splice(changes.at(i), part.after, part.start, rows.at(i).before, rows.at(i).after,
                   part.leading, part.trailing);
    };
    if (plan.size() == 1) {
      apply(0);
      page->history.setUndoSelection(anchor, position);
    } else {
      const auto projection = page->history.projection(rows, previous, true);
      // Source and body ranks are those of the unchanged input. Replace
      // from the end so a removed separator never moves a pending slice.
      for (int i = plan.size()-1; i >= 0; --i) apply(i);
    }
    if (rebase && pair.ready) {
      pair.ready = draft.current(doc, pair.source);
      for (auto it = pair.pending.begin(); pair.ready && it != pair.pending.end(); ++it) {
        const int row = draft.bodyRow(it.key());
        pair.ready = row >= 0 && draft.sourceRow(row) == it.key();
        it.value() = row;
        auto marked = pair.repaint.find(it.key());
        if (marked != pair.repaint.end()) marked.value() = row;
      }
      pair.bodyCount = doc->blockCount();
      pair.sourceCount = pair.source->blockCount();
    }
    if (defer) {
      if (!pendingSection) draft.rememberSection(frozen, *sectionSpelling);
      beginSection(std::move(frozen));
      page->history.markSerialized(pendingSection);
      sourceHistory.markSerialized(pendingSection);
    }
    return true;
  }
  void beginSection(Frozen target) {
    pendingSection = std::move(target);
    uneditedBody = page->history.deferredBaseline();
    uneditedOrigins = page->history.origins;
    // Identity by length suffices for subsequent body input. Materialize
    // the deferred undo mirror only when a real export requires it.
    bodyBasis.reset();
    bodyBaseline.reset({}, {});
    bodyBaseline.visible.runs = {{0, 0, page->document()->characterCount()-1}};
    projectedDraft = true;
  }
  // Both Qt views are drafts until an explicit serialization boundary.
  // Mirror only a verified literal replacement. No committed version or
  // cache is published by a view switch, and neither grant is enlarged.
  int projectDraft(bool toSource) {
    if ((toSource && !editedFences.isEmpty()) || toSource == inSource() ||
        !page->viewpoint().windowed() ||
        page->linkPage || editingInlineContent() || !html.isEmpty() ||
        !draft.current(page->document(), source->document()))
      return -1;
    auto mapLine = [](const QString &line) { return buildMarkdownCursorMap(line); };
    const auto active = toSource ? page->textCursor() : source->textCursor();
    if (!draft.changed()) {
      // A source save can keep the verified row pairing. Use it until
      // navigation actually needs a nonliteral position (e.g. a blank line).
      if (!projectedDraft && (contentDirty || !sourceMatchesSnapshot || sourceChanged ||
                              sameSnapshot(navigation.sourceText, markdown)))
        return -1;
      return draft.caret(!toSource, active, mapLine);
    }
    if (isReadOnly()) return -1;
    if (!draft.changingRow(active.blockNumber()) && draft.caret(!toSource, active, mapLine) < 0)
      return -1;
    {
      const bool returning = pairedHistory.undone && !contentDirty && toSource != pairedHistory.raw;
      auto patches = planDraft(!toSource);
      const bool remember = !patches.isEmpty() && !returning && !pendingSection &&
          (!toSource || sourceVisited) && sameSnapshot(baselineMarkdown, markdown) &&
          sameSnapshot(sourceEdits.text, markdown) && sameSnapshot(sourceBaseline, markdown) &&
          baselineHtml.isEmpty() && page->history.origins.rich.isEmpty() &&
          sourceHistory.origins.rich.isEmpty();
      if (patches.isEmpty() && toSource)
        if (auto patch = draft.formatPatch(emphasisPatch))
          patches.append(*patch);
      if (patches.isEmpty())
        return -1;
      QScopedValueRollback<bool> syncing(loading, true);
      auto &history = toSource ? sourceHistory : page->history;
      const auto previous = toSource ? source->textCursor() : page->textCursor();
      QVector<UndoHistory::ProjectionSpan> rows;
      rows.reserve(patches.size());
      // Patches are applied backwards. History snapshots and replays in
      // increasing rank order, independently of the patch application order.
      for (auto it = patches.crbegin(); it != patches.crend(); ++it)
        if (rows.isEmpty() || rows.last().first != it->target.blockNumber())
          rows.append(UndoHistory::ProjectionSpan{it->target.blockNumber()});
      pairedHistory = {};
      if (remember) {
        pairedHistory.id = std::make_shared<UndoHistory::ProjectionId>();
        pairedHistory.raw = toSource;
        pairedHistory.baseline = markdown;
        pairedHistory.beforeRuns = toSource ? sourceEdits.runs : bodyBaseline.visible.runs;
      }
      const auto session = history.projection(rows, previous, !toSource || sourceVisited, pairedHistory.id);
      for (int i = 0; i < patches.size(); ++i) {
        const auto &patch = patches.at(i);
        const int start = patch.target.position()+patch.offset;
        QTextCursor c(patch.target);
        c.setPosition(start);
        const auto f = c.charFormat();
        c.setPosition(start+patch.removed, QTextCursor::KeepAnchor);
        auto &range = toSource ? source->inputRange : page->inputRange;
        const auto intent = range.bind(c);
        const auto insertion = history.expectTyping(start, patch.removed);
        c.beginEditBlock();
        if (patch.inserted.isEmpty())
          c.removeSelectedText();
        else if (toSource)
          c.insertText(patch.inserted);
        else
          c.insertText(patch.inserted, f);
        c.endEditBlock();
        range.record(toSource ? sourceEdits : bodyBaseline.visible, start, patch.removed, patch.inserted.size(),
                     [&](int at, int size) { return patch.inserted.mid(at-start, size); });
        if (!toSource && (i+1 == patches.size() || patches.at(i+1).target != patch.target)) {
          applyDefaultScriptFonts(false, c.block());
          page->finishLayout();
        }
      }
      if (remember) {
        pairedHistory.inverse = Logical::DraftLines::inverse(toSource, patches);
        pairedHistory.bodyRuns = bodyBaseline.visible.runs;
        pairedHistory.rawRuns = sourceEdits.runs;
      }
      if (returning) {
        // Both surfaces now display the original immutable version. The
        // intervening replay is a history boundary, not a new source edit.
        resetPairedRanges();
        history.markSerialized(SourceEdit::Edit::version(committed));
        sourceMatchesSnapshot = true;
        sourceChanged = false;
      } else if (toSource) {
        sourceMatchesSnapshot = false;
      }
      projectedDraft = !returning;
      draft.accept();
    }
    return draft.caret(!toSource, active, mapLine);
  }

  Logical::BlockSummary &blockSummary = office->blockSummary;
  // Only this slice is granted, even when parsing needs more rows.
  // Keep the original and final coordinates in the document's int domain.
  bool publishSlice(qsizetype first, qsizetype stop, const QString &value, QString rich = {}) {
    if (first<0 || stop<first ||
        !EditKernel::spliceable(markdown.size(), first, stop-first, value.size(),
                                (std::numeric_limits<int>::max)()-1) ||
        !SourceEdit::RangeBuilder<>::boundary(markdown,first) ||
        !SourceEdit::RangeBuilder<>::boundary(markdown,stop)) return false;
    SourceFormat::Origins command;
    command.text=markdown;
    command.runs={{0,0,int(markdown.size())}};
    command.replace(first,stop-first,value.size());
    const auto next=QString(markdown).replace(first,stop-first,value);
    auto edit=SourceEdit::Edit::begin(committed,command,next.size(),nullptr);
    return edit.stage(next) && std::move(edit).commit(std::move(rich));
  }
  // End the local parse at an owner boundary, never at an interior
  // delimiter. Its right edge is in the OLD source coordinate system.
  std::optional<SectionReplacement> prepareFenceProjection(
      QTextBlock first, QTextBlock last, int sourceEnd, QString &joined) {
    auto *doc=page->document();
    // The newly consumed row and the end of its old owner are distinct.
    // Resume only in the part of the old owner after the actual match.
    // A subsequent pair may enlarge the read interval again. Each step
    // advances the right frontier; no previous payload is scanned twice.
    auto residual=joined;
    while (!residual.isEmpty()) {
      std::optional<Logical::BodyOwners::Closure> edge;
      for (const auto &r : Markdown::SourceLines::damaged(residual)) {
        const auto line=QStringView(residual).sliced(r.first,r.end-r.first);
        const auto token=RawCode::FenceBoundary::read(line);
        if (token.marker && (edge=bodyOwners.nextClosure(sourceEnd,token.marker))) break;
      }
      if (!edge) break;
      const auto endBlock=doc->findBlock(edge->bodyEnd);
      if (!endBlock.isValid() || endBlock.position()<=last.position() ||
          edge->matchedEnd<=sourceEnd || edge->sourceEnd>markdown.size()) return {};
      joined+=QStringView(markdown).sliced(sourceEnd,edge->sourceEnd-sourceEnd);
      last=endBlock;
      sourceEnd=edge->sourceEnd;
      if (edge->matchedEnd==edge->sourceEnd) break;
      residual=markdown.mid(edge->matchedEnd+1,edge->sourceEnd-edge->matchedEnd-1);
    }
    auto part=std::make_shared<QTextDocument>();
    part->setLayoutEnabled(false);
    part->setBaseUrl(doc->baseUrl());
    importBody(part.get(),bodyOwners.contextual(joined),{});
    spaceParagraphs(part.get());
    normalizeHeadings(part.get(),headingSize(0),1.,page->pureMarkdown);
    applyDocumentZoom(ZoomMeta::factor(doc),part.get());
    if (last.blockFormat().boolProperty(BlockMeta::HardBreak)) {
      QTextBlockFormat edge;
      edge.setProperty(BlockMeta::HardBreak,true);
      QTextCursor(part->lastBlock()).mergeBlockFormat(edge);
    }
    return SectionReplacement{first.blockNumber(),last.blockNumber(),std::move(part),{}};
  }

  // A paste issues an edit. A dependent reparse only enlarges that
  // existing step's presentation and inverse, never its source grant.
  void installFenceProjection(const SectionReplacement &change, Logical::Endpoints interior,
                              const SourceEdit::Version *previous) {
    auto *doc=page->document();
    const auto c=page->textCursor();
    const auto first=doc->findBlockByNumber(change.start);
    const auto last=doc->findBlockByNumber(change.last);
    const auto &part=change.document;
    const int before=change.last-change.start+1;
    const int after=part->blockCount();
    const bool rowsOnly = (before==1 && after==1) || (EditHistory::closedRun(first,before) &&
                                                       EditHistory::closedRun(part->begin(),after));
    const int row=first.blockNumber(), at=first.position();
    const int priorUnits=last.position()+last.length()-1-at;
    const int outside=doc->characterCount()-1-priorUnits;
    auto selection=Logical::AnchoredSelection::from({c.anchor(),c.position()});
    const bool located=selection.apply({{at,at+priorUnits},part->characterCount()-1},
                                       doc->characterCount()-1,interior);
    {
      QScopedValueRollback<bool> guard(loading,true);
      if (!previous) {
        page->history.foldProjection(row,before,after,EditHistory::closedRun(part->begin(),after));
        QScopedValueRollback<bool> automatic(page->history.automatic,true);
        replaceSection(change,false);
      } else if (rowsOnly) {
        auto projecting=page->history.projection({{row,before,after}},c,true);
        replaceSection(change,false);
      } else {
        page->history.checkpoint(*previous,c);
        QScopedValueRollback<bool> automatic(page->history.automatic,true);
        replaceSection(change,false);
      }
      page->codeScroll.fences.change(doc,at,part->characterCount()-1);
      page->updateCodeGutter();
      page->afterPaste({row,row+after});
      page->reflowLayout();
      if (located && selection.endpoints().valid(doc->characterCount()-1)) {
        QTextCursor end(doc);
        end.setPosition(selection.anchor.offset);
        end.setPosition(selection.focus.offset,QTextCursor::KeepAnchor);
        page->setTextCursor(end);
      }
      auto visible=bodyBaseline.visible.text;
      const int installed=doc->characterCount()-1-outside;
      visible.replace(at,priorUnits,EditHistory::textUnits(
          EditHistory::captureUnits(doc,at,installed),EditHistory::TextSpace::BodyIndex));
      draft.invalidate();
      sourceMatchesSnapshot=false;
      deferBodyExport(visible);
    }
  }

  // A displayed line can hide delimiters, but neither a cursor nor an
  // edit command may use it to address a different source line.
  int sourceBoundary(const QTextBlock &b, Logical::BodyOwners::Line owner, int pos) const {
    if (!b.isValid() || owner.body.first!=b.position() || pos<b.position() ||
        pos>owner.body.last || owner.raw.first<0 || owner.raw.last<owner.raw.first ||
        owner.raw.last>markdown.size()) return -1;
    const int index=pos-b.position();
    const int length=owner.raw.last-owner.raw.first;
    if (Markdown::verbatim(b))
      return index<=length && b.length()-1==length ? owner.raw.first+index : -1;
    const auto map=buildMarkdownCursorMap(markdown.mid(owner.raw.first,length));
    if (index>map.plain.size() || map.plain!=b.text()) return -1;
    if (!index) return owner.raw.first;
    if (index==map.plain.size()) return owner.raw.last;
    const int at=map.at(index).first, prior=map.at(index-1).last;
    return prior>=0 && prior<at && at<length ? owner.raw.first+at : -1;
  }

  // Logical cursors track the existing projection until the input has
  // its own history step. A replaced request cannot flush a later edit.
  std::shared_ptr<QTextCursor> pendingFences;
  void settleProjection() {
    if (!pendingFences || loading || inSource() || !page->history.acceptsInput()) return;
    if (contentDirty) flushContent(false);
    else pendingFences.reset();
  }
  void noteFenceDependency(QTextBlock witness, const RawCode::Closers &closers) {
    const auto first=blockSummary.affectedOpener(witness,closers);
    if (!first.isValid()) return;
    const int start=first.position(), stop=witness.position();
    if (pendingFences && pendingFences->document()==page->document()) {
      const int from=qMin(start,pendingFences->selectionStart());
      const int to=qMax(stop,pendingFences->selectionEnd());
      pendingFences->setPosition(from);
      pendingFences->setPosition(to,QTextCursor::KeepAnchor);
      return;
    }
    pendingFences=std::make_shared<QTextCursor>(first);
    pendingFences->setPosition(stop,QTextCursor::KeepAnchor);
    pendingFences->setKeepPositionOnInsert(true);
    QTimer::singleShot(0,this,[this,issued=std::weak_ptr<QTextCursor>(pendingFences)] {
      if (const auto ticket=issued.lock(); ticket && ticket==pendingFences) settleProjection();
    });
  }
  void reconcileFences() {
    const auto span=std::exchange(pendingFences,{});
    auto *doc=page->document();
    if (!span || span->isNull() || span->document()!=doc || inSource() ||
        !bodyRepresents(markdown,html)) return;
    const auto first=doc->findBlock(span->selectionStart());
    const auto witness=doc->findBlock(span->selectionEnd());
    if (!Markdown::sourceLine(first) || !Markdown::code(witness)) return;
    const auto run=page->codeScroll.fences.span(witness.blockNumber());
    const auto a=bodyOwners.lineAt(first.position()), z=bodyOwners.lineAt(witness.position());
    if (!run.valid() || !a || !z || !z->fence || z->closingEnd<=a->raw.first ||
        z->closingEnd>markdown.size() ||
        markdown.mid(a->raw.first,a->raw.last-a->raw.first)!=first.text()) return;
    const auto last=doc->findBlockByNumber(run.end-1);
    if (!last.isValid()) return;
    const int lf=int(markdown.indexOf(u'\n',z->closingEnd));
    const int stop=lf<0 ? int(markdown.size()) : lf;
    auto joined=markdown.mid(a->raw.first,stop-a->raw.first);
    const auto change=prepareFenceProjection(first,last,stop,joined);
    if (!change || !Markdown::code(change->document->begin())) return;
    const auto cursor=page->textCursor();
    std::optional<MarkdownCursorMap> map;
    const auto image=[&](int position) {
      const auto block=doc->findBlock(position);
      if (!block.isValid() || block.blockNumber()<change->start || block.blockNumber()>change->last) return -1;
      const auto line=bodyOwners.lineAt(position);
      if (!line) return -1;
      const int raw=sourceBoundary(block,*line,position);
      if (raw<a->raw.first || raw-a->raw.first>joined.size()) return -1;
      if (!map) map=buildMarkdownCursorMap(joined);
      return plainOffsetForSource(*map,raw-a->raw.first);
    };
    const int anchor=image(cursor.anchor());
    installFenceProjection(*change,{anchor,cursor.hasSelection()?image(cursor.position()):anchor},nullptr);
  }
  // When a frame opens at the beginning of the destination paragraph
  // the previous one supplies its opening separator. Re-read that row
  // with the frame but keep it outside the immutable source grant.
  static QTextBlock pasteContext(QTextBlock opener,const QTextDocument *fragment,
                                 const QTextBlock &first,int start) {
    if (opener.isValid() || !fragment || start!=first.position()) return opener;
    const auto b=fragment->begin();
    if (b.length()!=1 || !b.next().isValid() || !QTextCursor(b.next()).currentTable()) return {};
    return first.previous();
  }
  bool safePasteWindow(const QTextCursor &c,const QTextBlock &first,const QTextBlock &last) const {
    if (first==last && first.length()==1) return true;
    int previous=-1;
    for (auto b=first;b.isValid();b=b.next()) {
      const auto loc=bodyOwners.lineAt(b.position());
      if (!loc || loc->fence || loc->body.first!=b.position() ||
          loc->body.last!=b.position()+b.length()-1 || loc->raw.first<0 ||
          loc->raw.first>loc->raw.last || loc->raw.last>markdown.size()) return false;
      // Hidden definitions between two editable rows are not selected
      // glyphs. A splice across them needs the disjoint owner writer.
      if (previous>=0) {
        if (previous>=loc->raw.first) return false;
        for (int i=previous;i<loc->raw.first;++i) if (markdown.at(i)!=u'\n') return false;
      }
      // A physical line with hidden markup can have open inline scopes
      // at a cut. Preserve both styled runs through the fragment writer.
      const auto inside=[&](int at) { return loc->body.first<at && at<loc->body.last; };
      if ((inside(c.selectionStart()) || inside(c.selectionEnd())) &&
          QStringView(markdown).sliced(loc->raw.first,loc->raw.last-loc->raw.first)!=b.text()) return false;
      if (b==last) return true;
      previous=loc->raw.last;
    }
    return false;
  }
  // The grant is the selected source interval, while parsing needs the
  // complete destination rows. Mixing the two lets the visual fixed-pitch
  // fallback for an E row turn into authored inline code on paste.
  bool pasteSourceRows(const WritingPage::PasteTarget &target,const QString &input,
                       const QTextDocument *fragment) {
    if (!target.current()) return true;
    if (loading || page->linkPage || !html.isEmpty()) return false;
    QString payload=input;
    const auto c=page->textCursor();
    if (inSource() || page->isReadOnly() || c.hasComplexSelection() || c.currentTable()) return false;
    // A well-formed standalone fragment can close a previously unmatched
    // delimiter. Decide in the context of the host before selecting a path.
    const bool broken = !Markdown::SourceLines::damaged(payload).isEmpty();
    if (!fragment && !broken && (!blockSummary.any(Logical::Summary::SourceFence) ||
        (!payload.contains(u"```") && !payload.contains(u"~~~")))) return false;
    auto *doc=page->document();
    auto first=doc->findBlock(c.selectionStart()), last=doc->findBlock(c.selectionEnd());
    if (!first.isValid() || !last.isValid() || !Markdown::bodyLine(first) ||
        !Markdown::bodyLine(last)) return false;
    for (auto b=first; b.isValid(); b=b.next()) {
      if (!Markdown::bodyLine(b) || Markdown::verbatim(b)) return false;
      if (b==last) break;
    }
    flushContent(false);
    if (!target.current() || inSource()) return true;
    if (!first.isValid() || !last.isValid() || contentDirty || pendingSection || projectedDraft ||
        !bodyRepresents(markdown,html) || !html.isEmpty() || !bodyBaseline.visible.intact() ||
        (fragment && !safePasteWindow(c,first,last)) ||
        bodyBaseline.visible.text.size()!=doc->characterCount()-1) return false;
    const SourceEdit::Document::Observation basis(committed);
    const auto site=first==last && first.length()==1 ? bodyOwners.blankSite(first,markdown)
                                                     : std::optional<Logical::BodyOwners::BlockSite>{};
    auto endpoint = [&](const QTextBlock &b) -> std::optional<Logical::BodyOwners::Line> {
      if (site) return Logical::BodyOwners::Line{{b.position(),b.position()},{site->at,site->at}};
      return bodyOwners.lineAt(b.position());
    };
    auto a=endpoint(first), z=endpoint(last);
    if (!a || !z || a->body.first!=first.position() || z->body.first!=last.position()) return false;
    const int from=sourceBoundary(first,*a,c.selectionStart()), to=sourceBoundary(last,*z,c.selectionEnd());
    if (from<0 || to<from || to>z->raw.last) return false;
    // A fenced block, heading or list cannot share a physical row
    // with surviving text. Neither seam may consume a neighbour.
    if (fragment) {
      const auto head=fragment->begin(), tail=fragment->lastBlock();
      // A real empty paragraph needs its separator. Let the shared
      // owner writer resolve its seam with the destination. A table's
      // mandatory exit can stand alone only at the end of a row.
      if (ClipboardKernel::deferTail(tail.length()==1,Markdown::bodyLine(tail),to<z->raw.last,
            tail.previous().isValid() && QTextCursor(tail.previous()).currentTable())) return false;
      if (ClipboardKernel::splitBlock(from>a->raw.first,Markdown::bodyLine(head),head.length()==1))
        payload.prepend(QStringLiteral("\n\n"));
      if (ClipboardKernel::splitBlock(to<z->raw.last,Markdown::bodyLine(tail),tail.length()==1))
        payload.append(QStringLiteral("\n\n"));
    }
    // Grow only the analysis span. The input grant [from,to) above
    // cannot change when the peer is outside the current selection.
    auto joined=markdown.mid(a->raw.first,from-a->raw.first)+payload+markdown.mid(to,z->raw.last-to);
    RawCode::Closers candidates;
    for (auto line : QStringView(joined).tokenize(u'\n'))
      candidates.include(RawCode::FenceBoundary::read(line));
    const auto other=pasteContext(blockSummary.affectedOpener(first,candidates),fragment,first,c.selectionStart());
    if (other.isValid()) {
      const auto owner=bodyOwners.lineAt(other.position());
      if (!owner || owner->raw.first<0 || owner->raw.last<owner->raw.first || owner->raw.last>a->raw.first ||
          owner->fence || QTextCursor(other).currentTable() ||
          markdown.mid(owner->raw.first,owner->raw.last-owner->raw.first)!=other.text()) return false;
      if (site) joined.prepend(site->leading);
      joined.prepend(QStringView(markdown).sliced(owner->raw.first,a->raw.first-owner->raw.first));
      first=other;
      a=owner;
    } else if (!fragment && !broken) return false;
    const auto change=prepareFenceProjection(first,last,z->raw.last,joined);
    // This optimization may publish directly only if the projection
    // still owns all incoming cells. The normal typed insertion retains
    // the original fragment when host punctuation changes the parse.
    if (!change || (fragment && !Markdown::OwnerComparison::keepsStructure(
                        *fragment,*change->document,page->pureMarkdown))) return false;
    const auto insertionEnd=from-a->raw.first+payload.size()+(site && other.isValid() ? site->leading.size() : 0);
    const int caret=insertionEnd==joined.size() ? change->document->characterCount()-1 :
        plainOffsetForSource(buildMarkdownCursorMap(joined),insertionEnd);
    if (site) payload=site->leading+payload+site->trailing;
    if (!target.current() || inSource() || !basis.current()) return true;
    const auto previous=SourceEdit::Edit::version(committed);
    page->history.markSerialized(previous);
    if (!publishSlice(from,to,payload)) return false;
    target.committing();
    installFenceProjection(*change,{caret,caret},&previous);
    lastSwitch.reset();
    pairedHistory={};
    contentDirty=false;
    page->history.markSerialized(SourceEdit::Edit::version(committed));
    updateContext();
    if (touched) touched();
    if (edited) edited(serializedText(markdown),html);
    return true;
  }
  // A text command owns an interval. A single edited row remains literal
  // while the caret stays there. A multiline splice also leaves completed
  // rows behind, so classify the entire affected interval in one pass.
  QTextCursor pendingSourceLine;
  void noteLiteralEdit(QTextBlock first, int end) {
    auto last = first;
    while (last.position()+last.length() <= end && Markdown::sourceLine(last.next()) &&
           !QTextCursor(last).currentTable() && !QTextCursor(last.next()).currentTable())
      last = last.next();
    pendingSourceLine = QTextCursor(first);
    if (last!=first) pendingSourceLine.setPosition(last.position(), QTextCursor::KeepAnchor);
    pendingSourceLine.setKeepPositionOnInsert(true);
    leaveSourceLine();
  }
  // A container fence can only close while every enclosing list/quote
  // continues. Displayed paragraphs have already lost their prefixes.
  // Read the surviving interval between its two seams, never a synthetic
  // paragraph or the document outside the two indexed candidates.
  std::optional<QStringView> betweenOwners(const QTextBlock &first,const QTextBlock &last) const {
    if (!bodyBasis || !sameSnapshot(bodyBasis->text(),markdown)) return {};
    const int left=first.position()+first.length()-1, right=last.position();
    const auto run=bodyBaseline.visible.runs.containing(left);
    if (!run.length || run.start+run.length<right) return {};
    const int start=run.original+(left-run.start), stop=run.original+(right-run.start);
    const auto a=bodyOwners.lineAt(start), z=bodyOwners.lineAt(stop);
    if (!a || !z || a->body.last!=start || z->body.first!=stop ||
        a->raw.last>=z->raw.first || z->raw.first>markdown.size()) return {};
    return QStringView(markdown).sliced(a->raw.last,z->raw.first-a->raw.last);
  }
  bool containerPair(const QTextBlock &first, const QTextBlock &last,
                     SourceFormat::InlineContext context, QStringView ending) const {
    using Parser = SourceFormat::InlineContext;
    auto candidate=context;
    if (candidate.scan(ending).kind!=Parser::Close) return false;
    const auto between=betweenOwners(first,last);
    if (!between) return false;
    auto text=between->sliced(1);
    while (!text.isEmpty()) {
      const auto lf=text.indexOf(u'\n');
      if (lf<0 || context.scan(text.first(lf)).kind!=Parser::Payload) return false;
      text=text.sliced(lf+1);
    }
    return context.scan(ending).kind==Parser::Close;
  }
  // Only a compatible pair can request an interval. The rank summary
  // avoids walking the intervening document to find the other edge.
  QTextBlock pairedLiteral(const QTextBlock &changed) const {
    const auto token = RawCode::FenceBoundary::read(changed.text());
    if (token.marker) {
      const auto indexed = blockSummary.fencePeer(changed,token);
      if (indexed.isValid()) return indexed;
    }
    if (!blockSummary.current(changed.document())) return {};
    const int marker = token.marker ? token.marker : Logical::Summary::literalMarker(changed.text());
    for (bool before : {true,false}) {
      const auto other = blockSummary.adjacentLiteral(changed.blockNumber(),before,marker);
      if (!other.isValid() || QTextCursor(other).currentTable()) continue;
      const auto first=before ? other : changed, last=before ? changed : other;
      const auto start=first.text(), end=last.text();
      SourceFormat::InlineContext context;
      const auto opening=context.scan(start);
      if (opening.kind==SourceFormat::InlineContext::Open) {
        if (opening.prefix && containerPair(first,last,context,end)) return other;
        continue;
      }
      if (marker) continue;
      // Use the real intervening spelling for all cross-row grammars.
      // An unrelated damaged row inside the interval may remain literal.
      const auto between=betweenOwners(first,last);
      if (!between) continue;
      const auto source=start+between->toString()+end;
      const auto faults=Markdown::SourceLines::damaged(source);
      if (faults.isEmpty() || (faults.first().first>=start.size() &&
                               faults.last().end<=source.size()-end.size())) return other;
    }
    return {};
  }
  // A provisional row may expose its glyphs as source only when all
  // retained pieces have that same spelling. In particular, a save
  // between keys can already have quoted a literal or preserved a style.
  // Inspect just the runs of this row. Never unescape a surviving owner.
  bool literalSpelling(const QTextBlock &line) const {
    const auto &base = bodyBaseline.visible;
    const int end = line.position()+line.length()-1;
    for (int at=line.position(); at<end;) {
      const auto run=base.runs.containing(at);
      if (!run.length) {
        const auto gap=base.runs.gapAt(at,int(base.text.size()));
        if (!gap || gap->start+gap->length<=at) return false;
        at=gap->start+gap->length;
        continue;
      }
      if (!bodyBasis || !sameSnapshot(bodyBasis->text(),markdown)) return false;
      const int old=run.original+(at-run.start);
      const auto owner=bodyOwners.lineAt(old);
      if (!owner || owner->body.last<=old || owner->fence ||
          owner->body.last-owner->body.first != owner->raw.last-owner->raw.first) return false;
      const int n=qMin(qMin(end-at,run.start+run.length-at),owner->body.last-old);
      const int start=owner->raw.first+(old-owner->body.first);
      if (QStringView(markdown).sliced(start,n)!=QStringView(base.text).sliced(old,n)) return false;
      at+=n;
    }
    return true;
  }
  // SourceLines can isolate several physical rows for one failed
  // cross-line span. Keep their spelling together when a middle row
  // changes. A cell is an independent document and a code fence uses
  // the indexed owner lookup below, not a walk to the other end.
  static bool repairNeighbour(const QTextBlock &row,const QTextBlock &peer) {
    if (!Markdown::sameVerbatim(row,peer)) return false;
    return RepairKernel::adjacent(true,QTextCursor(peer).currentTable()!=nullptr,
                                  Logical::Summary::literalMarker(peer.text())!=0);
  }
  std::shared_ptr<QTextDocument> readRepair(const QTextBlock &first,const QString &spelling,bool grid) {
    auto parsed = std::make_shared<QTextDocument>();
    parsed->setLayoutEnabled(false);
    if (grid) {
      // Cell content is inline. Parsing it as a standalone document
      // would promote e.g. a literal list prefix to a block command.
      QTextDocument host;
      host.setLayoutEnabled(false);
      importBody(&host, bodyOwners.contextual("| h |\n|---|\n| "+spelling+" |"), {});
      const auto tables=Markdown::tables(&host);
      if (tables.isEmpty() || !RepairKernel::cellReady(tables.size(),tables.first()->rows(),tables.first()->columns())) return {};
      const auto cell=tables.first()->cellAt(1,0);
      const auto block=cell.firstCursorPosition().block();
      if (!RepairKernel::cellResolved(block==cell.lastCursorPosition().block(),Markdown::sourceLine(block))) return {};
      QTextCursor out(parsed.get());
      auto format=block.blockFormat();
      format.setAlignment(first.blockFormat().alignment());
      if (first.blockFormat().hasProperty(TableMeta::ColumnAlignment))
        format.setProperty(TableMeta::ColumnAlignment,first.blockFormat().property(TableMeta::ColumnAlignment));
      out.setBlockFormat(format);
      for (auto it=block.begin(); !it.atEnd(); ++it)
        out.insertText(it.fragment().text(),it.fragment().charFormat());
    } else importBody(parsed.get(), bodyOwners.contextual(spelling), {});
    spaceParagraphs(parsed.get());
    normalizeHeadings(parsed.get(), headingSize(0), 1., page->pureMarkdown);
    Markdown::applyFormats(QTextCursor(parsed.get()), scriptFontChanges(parsed.get(), defaultScriptFonts()));
    applyDocumentZoom(ZoomMeta::factor(page->document()), parsed.get());
    return parsed;
  }
  // Compare memberships by the first item relative to this projection.
  // Two lists can have identical bullets and text while numbering their
  // items independently. Native object indices belong to one document.
  static bool retainReferenceFormat(const QTextBlock &old,const QTextBlock &start,const QTextBlock &fresh) {
    const auto *a=old.textList(), *b=fresh.textList();
    if (bool(a)!=bool(b)) return false;
    if (a && (a->count()!=b->count() || a->format()!=b->format() ||
              a->item(0).blockNumber()-start.blockNumber()!=b->item(0).blockNumber()))
      return false;
    auto format=old.blockFormat();
    const auto local=fresh.blockFormat();
    if (format.indent()!=local.indent() || format.marker()!=local.marker() ||
        format.headingLevel()!=local.headingLevel() ||
        format.intProperty(QTextFormat::BlockQuoteLevel)!=local.intProperty(QTextFormat::BlockQuoteLevel) ||
        Markdown::horizontalRule(old)!=Markdown::horizontalRule(fresh) ||
        Markdown::code(old)!=Markdown::code(fresh)) return false;
    format.setObjectIndex(local.objectIndex());
    QTextCursor(fresh).setBlockFormat(format);
    return true;
  }
  // A completed definition disappears. Its clients may be on either
  // side of it. Reinterpret only candidate rows, taking the spelling
  // from the bound source, never from the currently visible glyphs.
  void installDefinition(const QTextBlock &definition,const QTextBlock &final) {
    auto *doc=page->document();
    const int def=definition.blockNumber();
    const int declared=final.blockNumber()+1-def;
    QVector<SectionReplacement> updates;
    QVector<UndoHistory::ProjectionSpan> rows;
    int seen=-1;
    blockSummary.visitReferenceCandidates(doc,[&](const QTextBlock &b) {
      if (b.blockNumber()<=seen || (b.blockNumber()>=def && b.blockNumber()<def+declared) ||
          Markdown::code(b)) return;
      auto start=b, stop=b;
      auto *table=QTextCursor(b).currentTable();
      Logical::BodyOwners::Slice range;
      if (table) {
        const auto cell=table->cellAt(b.position());
        const auto field=bodyOwners.cellParagraph(markdown,bodyBaseline.visible,*table,cell,b.position());
        if (!field || field->body.first!=b.position() || field->body.last!=b.position()+b.length()-1) return;
        range=field->raw;
      } else {
        auto bound=[&](const QTextBlock &row)->std::optional<Logical::BodyOwners::Slice> {
          if (!row.isValid() || QTextCursor(row).currentTable() || Markdown::code(row) ||
              (row.blockNumber()>=def && row.blockNumber()<def+declared)) return {};
          const auto line=bodyOwners.lineAt(row.position());
          if (!line || line->fence || line->body.first!=row.position() ||
              line->body.last!=row.position()+row.length()-1) return {};
          return line->raw;
        };
        auto own=bound(b);
        if (!own) return;
        range=*own;
        while (auto left=bound(start.previous())) {
          if (!bodyOwners.adjacent(left->last,range.first)) break;
          start=start.previous();
          range.first=left->first;
        }
        while (auto right=bound(stop.next())) {
          if (!bodyOwners.adjacent(range.last,right->first)) break;
          stop=stop.next();
          range.last=right->last;
        }
        seen=stop.blockNumber();
      }
      const auto source=QStringView(markdown).sliced(range.first,range.last-range.first);
      if (!source.contains(u'[')) return;
      auto next=readRepair(start,source.toString(),table!=nullptr);
      const int count=stop.blockNumber()+1-start.blockNumber();
      if (!next || (count==1 && Markdown::sourceLine(next->begin()))) return;
      const auto fresh=next->begin();
      if (count==next->blockCount()) {
        bool same=true;
        auto newBlock=fresh;
        for (auto old=start;old.isValid();old=old.next(),newBlock=newBlock.next()) {
          if (!Markdown::sourceLine(old) && !Markdown::sourceLine(newBlock) &&
              !retainReferenceFormat(old,start,newBlock)) same=false;
          if (Markdown::sourceLine(old)!=Markdown::sourceLine(newBlock) || old.text()!=newBlock.text() ||
              !Markdown::OwnerComparison::sameInlineContent(old,newBlock,page->pureMarkdown)) same=false;
          if (old==stop) break;
        }
        if (same) return;
      }
      rows.append({start.blockNumber(),count,next->blockCount()});
      updates.append({start.blockNumber(),stop.blockNumber(),std::move(next),{}});
    });
    // A real neighbour supplies the one paragraph that survives removal.
    // Never consume a table frame marker or the root's mandatory block.
    const auto prior=definition.previous(), following=final.next();
    const bool left=prior.isValid() && !QTextCursor(prior).currentTable();
    const bool right=!left && following.isValid() && !QTextCursor(following).currentTable();
    int shift=0;
    for (const auto &dep : std::as_const(rows))
      if (dep.first<def) shift+=dep.after-dep.before;
    page->history.foldDefinition(def-int(left),declared+int(left || right),rows);
    auto visible=bodyBaseline.visible.text;
    for (auto it=updates.crbegin(); it!=updates.crend(); ++it) {
      const auto block=doc->findBlockByNumber(it->start);
      const auto tail=doc->findBlockByNumber(it->last);
      const int at=block.position(), removed=tail.position()+tail.length()-1-at;
      if (!page->history.projectClosed(it->start,it->last+1-it->start,it->document.get()))
        replaceSection(*it,false);
      visible.replace(at,removed,it->text());
      page->codeScroll.fences.change(doc,at,it->document->characterCount()-1);
    }
    const auto current=doc->findBlockByNumber(def+shift);
    const auto end=doc->findBlockByNumber(def+shift+declared-1);
    const int at=current.position()-int(left);
    const int stop=end.position()+end.length()-1+int(right);
    const auto retained=left ? current.previous() : end.next();
    const auto format=left || right ? retained.blockFormat() : Markdown::standardParagraphFormat(doc);
    const auto marker=left || right ? retained.charFormat() : QTextCharFormat();
    QTextCursor remove(doc);
    remove.setPosition(at);
    remove.setPosition(stop,QTextCursor::KeepAnchor);
    remove.beginEditBlock();
    remove.removeSelectedText();
    // At an empty seam Qt can keep the deleted E row's marker even
    // when it retained the neighbouring paragraph's characters.
    if (remove.blockFormat()!=format) remove.setBlockFormat(format);
    if (remove.blockCharFormat()!=marker) remove.setBlockCharFormat(marker);
    remove.endEditBlock();
    visible.remove(at,stop-at);
    page->codeScroll.fences.change(doc,at,0);
    page->updateCodeGutter();
    page->reflowLayout();
    draft.invalidate();
    deferBodyExport(visible);
    updateContext();
  }
  // A broken pipe row may have split an existing table. Its source
  // grant is still just the literal edit. Extend only the parser input
  // to the preceding frame, its stylesheet and the remaining E rows.
  bool restoreTableRows(QTextBlock first,QTextBlock last) {
    auto *doc=page->document();
    if (!first.text().contains(u'|') || !last.text().contains(u'|')) return false;
    const auto &base=bodyBaseline.visible;
    const auto original=first.position() ? base.original(first.position()-1)+1 : 0;
    const auto owner=bodyOwners.lineAt(original);
    if (!owner || owner->body.first!=original || owner->fence) return false;
    const int raw=owner->raw.first;
    int header=raw;
    int at=first.position() ? first.position()-1 : 0;
    const auto previous=first.previous();
    auto *table=previous.isValid() && previous.length()==1 && previous.previous().isValid()
        ? QTextCursor(previous.previous()).currentTable() : nullptr;
    if (table && table->lastPosition()+1==previous.position() && raw>=2 && markdown.at(raw-2)!=u'\n') {
      const auto edge=table->firstPosition()-1;
      const auto grid=bodyOwners.frame(base.original(edge),*table);
      if (!grid || grid->start>=raw) return false;
      header=grid->start;
      at=edge;
    }
    const auto source=EditHistory::captureUnits(doc,first.position(),
        last.position()+last.length()-1-first.position());
    const auto rows=markdown.mid(header,raw-header)+source;
    const auto groups=SourceFormat::tableRows(rows);
    if (groups.size()!=1 || groups.first().first!=0 || groups.first().rows!=rows.count(u'\n')) return false;
    const auto attachment=TableCss::attached(markdown,header).first;
    if (header==raw && attachment<header && previous.length()==1 && at>0) --at;
    const auto local=markdown.mid(attachment,header-attachment)+rows;
    const auto parsed=readRepair(first,local,false);
    if (!parsed) return false;
    const auto frames=Markdown::tables(parsed.get());
    if (frames.size()!=1 || frames.first()->rows()!=groups.first().rows ||
        frames.first()->columns()!=groups.first().columns) return false;
    // The table supplies one mandatory closing paragraph. Consume a
    // pre-existing empty seam once, leaving any extra paragraphs alone.
    const auto following=last.next();
    if (following.isValid() && following.length()==1 && Markdown::bodyLine(following) &&
        !QTextCursor(following).currentTable() && !Markdown::sourceLine(following))
      last=following;
    return installTableRows(first,last,at,attachment,local,parsed);
  }
  void restoreLiteralRow(QTextTable &grid,const QTextBlock &first) {
    const auto cell=grid.cellAt(first.position());
    const int at=grid.firstPosition()-1;
    const int edge=bodyBaseline.visible.original(at);
    const auto frame=bodyOwners.frame(edge,grid);
    const auto raw=bodyOwners.physicalRow(edge,grid,cell.row());
    const int end=bodyOwners.frameEnd(edge,grid);
    if (!frame || !raw || end<raw->last || first!=cell.lastCursorPosition().block()) return;
    const int attachment=TableCss::attached(markdown,frame->start).first;
    const auto local=markdown.mid(attachment,raw->first-attachment)+first.text()+
                     markdown.mid(raw->last,end-raw->last);
    auto parsed=readRepair(first,local,false);
    if (!parsed) return;
    const auto frames=Markdown::tables(parsed.get());
    if (frames.size()!=1 || frames.first()->rows()!=grid.rows() ||
        frames.first()->columns()!=grid.columns() ||
        Markdown::literalTableRow(frames.first()->cellAt(cell.row(),0).firstCursorPosition().block())) return;
    installTableRows(first,grid.document()->findBlock(grid.lastPosition()+1),at,attachment,local,parsed);
  }
  bool installTableRows(QTextBlock first,QTextBlock last,int at,int attachment,
                        const QString &local,const std::shared_ptr<QTextDocument> &parsed) {
    auto *doc=page->document();
    const int stop=last.position()+last.length()-1;
    const auto anchor=doc->findBlock(at);
    const int start=anchor.blockNumber(), count=last.blockNumber()-start+1;
    page->history.preservePrevious([&](const auto &runs) { return freezeWrittenBody(runs); });
    flushContent(false);
    if (inSource() || doc!=page->document() || !first.isValid() || !last.isValid() ||
        first.document()!=doc || last.position()+last.length()-1!=stop ||
        QStringView(markdown).mid(attachment,local.size())!=local) return false;
    QScopedValueRollback<bool> guard(loading,true);
    QScopedValueRollback<bool> automatic(page->history.automatic,true);
    const auto keep=keepTextView(page);
    page->history.foldProjection(start,count,parsed->blockCount(),false);
    QTextCursor c(doc);
    c.setPosition(at);
    c.setPosition(stop,QTextCursor::KeepAnchor);
    const bool keepAnchor=!Markdown::sourceLine(anchor);
    const auto oldFormat=anchor.blockFormat();
    const auto oldMarker=QTextCursor(anchor).blockCharFormat();
    c.beginEditBlock();
    c.removeSelectedText();
    c.setBlockFormat(keepAnchor ? oldFormat : Markdown::standardParagraphFormat(doc));
    c.setBlockCharFormat(keepAnchor ? oldMarker : QTextCharFormat{});
    Markdown::installContents(c,*parsed,keepAnchor);
    c.endEditBlock();
    auto visible=bodyBaseline.visible.text;
    const auto value=EditHistory::captureUnits(parsed.get(),EditHistory::TextSpace::BodyIndex);
    visible.replace(at,stop-at,value);
    page->codeScroll.fences.change(doc,at,value.size());
    page->updateCodeGutter();
    page->afterPaste({start,start+parsed->blockCount()});
    page->reflowLayout();
    draft.invalidate();
    deferBodyExport(visible);
    updateContext();
    return true;
  }
  // A protected E placeholder temporarily splits the surrounding
  // paragraph. Its removal may rejoin either side (quotes, list items,
  // inline HTML and soft continuations). Select physical neighbours
  // only through the committed binding. No source range is granted.
  void expandRepair(QTextBlock &first,QTextBlock &last,QString &spelling) {
    if (!bodyBasis || !sameSnapshot(bodyBasis->text(),markdown)) return;
    auto a=bodyOwners.lineAt(first.position()), z=bodyOwners.lineAt(last.position());
    if (!a || !z || a->fence || z->fence || a->body.first!=first.position() ||
        z->body.last!=last.position()+last.length()-1 || z->raw.last<a->raw.first ||
        QStringView(markdown).sliced(a->raw.first,z->raw.last-a->raw.first)!=spelling) return;
    auto neighbour=[&](const QTextBlock &b) -> std::optional<Logical::BodyOwners::Line> {
      if (!b.isValid() || b.length()==1 || QTextCursor(b).currentTable() ||
          Markdown::verbatim(b) || Markdown::horizontalRule(b)) return {};
      const auto owner=bodyOwners.lineAt(b.position());
      if (!owner || owner->fence || owner->body.first!=b.position() ||
          owner->body.last!=b.position()+b.length()-1) return {};
      return owner;
    };
    while (auto earlier=neighbour(first.previous())) {
      if (earlier->raw.last+1!=a->raw.first) break;
      first=first.previous();
      a=earlier;
    }
    while (auto later=neighbour(last.next())) {
      if (z->raw.last+1!=later->raw.first) break;
      last=last.next();
      z=later;
    }
    spelling=markdown.mid(a->raw.first,z->raw.last-a->raw.first);
  }
  void leaveSourceLine() {
    if (loading || inSource() || pendingSourceLine.isNull()) return;
    if (!page->history.acceptsInput()) return;
    if (pendingSourceLine.document() != page->document()) {
      pendingSourceLine = {};
      return;
    }
    if (RepairKernel::hold(!pendingSourceLine.hasSelection(), pendingSourceLine.block()==page->textCursor().block())) return;
    const auto left = std::exchange(pendingSourceLine, {});
    // Let Qt finish the move/IME commit before replacing a displayed row.
    QTimer::singleShot(0, this, [this, left] {
      if (loading || inSource() || left.isNull() || left.document() != page->document()) return;
      const auto b = left.document()->findBlock(left.selectionStart());
      const auto tail = left.document()->findBlock(left.selectionEnd());
      if (!b.isValid() || !tail.isValid()) return;
      if (RepairKernel::hold(b==tail,b==page->textCursor().block())) {
        pendingSourceLine = left;
        return;
      }
      auto first = b, last = tail;
      auto *grid = QTextCursor(first).currentTable();
      if (!ScopeKernel::canRestore(grid!=nullptr,first!=last,grid!=QTextCursor(last).currentTable())) return;
      const bool literal = Markdown::sourceLine(b);
      if (literal && !grid && first==last && !Logical::Summary::literalMarker(b.text())) {
        while (repairNeighbour(first,first.previous())) first=first.previous();
        while (repairNeighbour(last,last.next())) last=last.next();
      }
      if (literal && grid && Markdown::literalTableRow(first)) return restoreLiteralRow(*grid,first);
      if (literal && !grid && restoreTableRows(first,last)) return;
      bool multiple = first!=last;
      auto spelling = multiple ? EditHistory::captureUnits(first.document(),first.position(),
          last.position()+last.length()-1-first.position()) : first.text();
      if (multiple && !literal) return;
      if (!literal) {
        // Only pending literal input may become a source row. Visible
        // glyphs of rich runs are not a spelling of the user's markup.
        if (!Markdown::bodyLine(b) || !literalSpelling(b)) return;
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto f = it.fragment().charFormat();
          if (Markdown::special(f) || f.hasProperty(Ruby::Reading) || f.boolProperty(InlineMeta::Escaped) ||
              f.fontWeight()>=QFont::Bold || f.fontItalic() || f.fontStrikeOut() || f.fontUnderline() ||
              !Markdown::span(it.fragment()).isEmpty()) return;
        }
      }
      const bool incomplete = RepairKernel::inspectAlone(grid!=nullptr,multiple) &&
                              !Markdown::SourceLines::damaged(bodyOwners.contextual(spelling)).isEmpty();
      if (literal && incomplete) {
        const auto other = pairedLiteral(b);
        if (!other.isValid() || QTextCursor(other).currentTable()) return;
        // Before committing the new spelling freeze the previous command's
        // typed source ranges. Its inverse may cover a different number of
        // blocks once a fence hides objects, lists or complete table frames.
        page->history.preservePrevious([&](const auto &runs) {
          return freezeWrittenBody(runs);
        });
        if (other.position() < b.position()) first = other;
        else last = other;
        multiple=true;
        flushContent(false);
        if (!first.isValid() || !last.isValid() || b.text()!=spelling) return;
        const auto a = bodyOwners.lineAt(first.position()), z = bodyOwners.lineAt(last.position());
        if (!a || !z || z->raw.first <= a->raw.first ||
            markdown.mid(a->raw.first,a->raw.last-a->raw.first) != first.text() ||
            markdown.mid(z->raw.first,z->raw.last-z->raw.first) != last.text()) return;
        spelling = markdown.mid(a->raw.first,z->raw.last-a->raw.first);
      } else if (!literal && !incomplete) return;
      if (literal && !grid && !incomplete) {
        flushContent(false);
        if (!first.isValid() || !last.isValid() || first.document()!=page->document()) return;
        expandRepair(first,last,spelling);
        multiple=first!=last;
      }
      auto parsed=readRepair(first,grid ? Markdown::RepairField::encode(spelling) : spelling,grid!=nullptr);
      if (!parsed) return;
      if (!RepairKernel::replace(literal,Markdown::sourceLine(parsed->begin()),!multiple,parsed->blockCount())) return;
      if (last.blockFormat().boolProperty(BlockMeta::HardBreak) && !Markdown::code(parsed->lastBlock())) {
        QTextBlockFormat edge;
        edge.setProperty(BlockMeta::HardBreak, true);
        QTextCursor(parsed->lastBlock()).mergeBlockFormat(edge);
      }
      // Publish the typed spelling before changing the projection. The
      // replacement below has no input grant and no undo command of its own.
      if (literal) flushContent(false);
      if (!first.isValid() || !last.isValid() ||
          !RepairKernel::current(first.document()==page->document(),grid==QTextCursor(first).currentTable(),
                                 multiple || first.text()==spelling,
                                 !multiple && first==page->textCursor().block())) return;
      QScopedValueRollback<bool> guard(loading, true);
      QScopedValueRollback<bool> automatic(page->history.automatic, true);
      const auto keep = keepTextView(page);
      if (literal && !grid && bodyOwners.hides(first)) {
        auto end=first;
        while (end!=last && bodyOwners.hides(end.next())) end=end.next();
        // A trailing paragraph break in a paste belongs to the next
        // editable paragraph. A source-less E row cannot own it.
        for (auto row=end; row!=last; ) {
          row=row.next();
          if (row.length()==1 && Markdown::sourceLine(row)) {
            QTextCursor c(row);
            c.setBlockFormat(Markdown::standardParagraphFormat(page->document()));
            c.setBlockCharFormat(QTextCharFormat{});
          }
        }
        return installDefinition(first,end);
      }
      const int row = first.blockNumber(), at = first.position();
      const int removed = last.position()+last.length()-1-at;
      const SectionReplacement part{row,last.blockNumber(),parsed,{}};
      const Rendering::BlockRange affected{row,row+part.count()};
      page->history.foldProjection(row,part.last-row+1,part.count(),
                                   !grid && EditHistory::closedRun(parsed->begin(),part.count()));
      replaceSection(part, false);
      page->codeScroll.fences.change(page->document(), at, parsed->characterCount()-1);
      page->updateCodeGutter();
      if (multiple || Markdown::verbatim(parsed->begin())) {
        applyCodeFont(affected);
        normalizeBlockBackgrounds(affected);
        applyCodeHighlighting(false, {}, affected);
      }
      page->reflowLayout();
      draft.invalidate();
      if (literal) {
        auto visible = bodyBaseline.visible.text;
        visible.replace(at, removed, part.text());
        deferBodyExport(visible);
      }
      updateContext();
    });
  }
  void wirePageDocument(const std::function<void(int)> &advance = {}) {
    auto *doc = page->document();
    editedFences.clear();
    delimiter.reset();
    projectedStop={};
    pendingSourceLine = {};
    pendingFences.reset();
    if (!blockSummary.current(doc)) {
      if (advance)
        blockSummary.reset(doc, [&](int percent) { advance(70 + percent/25); });
      else
        blockSummary.reset(doc);
    }
    connect(doc, &QTextDocument::contentsChange, this, [this, doc](int pos, int removed, int added) {
      if (doc != page->document())
        return;
      if (page->history.zooming() || page->history.displayChange(removed, added)) {
        blockSummary.acknowledgeDisplay(doc);
        return;
      }
      // Qt announces existing content on a layout swap.
      if (pos == 0 && !removed && added == doc->characterCount() && blockSummary.current(doc))
        return;
      // A distinct edit invalidates the suspended undo endpoint even
      // when neither the caret nor the visible marker changed.
      if (!page->history.automatic && (removed || added)) {
        delimiter.reset();
        taskSeparatorPending = false;
      }
      outlinePair->checkRanks();
      page->history.narrowSection(pos, removed, added);
      page->history.narrowFormat(pos, removed, added);
      page->history.narrowTyping(pos, removed, added);
      if (formulaPanel && !page->history.automatic)
        formulaPanel->observe(doc,pos,removed,added);
      // Also observe the verified programmatic patch while loading. This
      // mirror reconstructs display text only. It never issues edit grants.
      if (sectionSpelling)
        sectionSpelling->runs.replace(pos, removed, EditHistory::captureUnits(doc, pos, added));
      if (page->history.gridChange(removed, added)) {
        blockSummary.acknowledgeDisplay(doc);
        if (!loading && !page->history.automatic) {
          pairedHistory = {};
          draft.note(false, pos, removed, added, [](int) { return QString(); });
          page->history.recordInput(page->inputRange, bodyBaseline.visible, pos, removed, added);
        }
        return;
      }
      const unsigned affected = blockSummary.changed(doc, pos, added);
      if (!outlinePair->projectingRows && (affected & Logical::Summary::Heading) &&
          !unchangedHeadingNeighbour(pos, removed, added)) {
        if (!trackHeading(false, pos, removed, added)) outlinePair->ready = false;
        if (!loading) outlineTimer.start(120);
      }
      if (!page->history.automatic && (affected & Logical::Summary::Fence) && !applyingCodeHighlight &&
          !longFences.changed(doc, pos, added)) {
        const auto first = doc->findBlock(pos);
        const auto last = doc->findBlock(qMin(pos+added,doc->characterCount()-1));
        if (!first.isValid() || !last.isValid()) return;
        // The language or a split can change either join. Track the edits
        // through the debounce interval without scanning the intervening prose.
        QTextCursor a(first), z(last);
        a.setKeepPositionOnInsert(true);
        if (pendingCode.isEmpty() || pendingCode.last().first.block() != first ||
            pendingCode.last().second.block() != last)
          pendingCode.append({a,z});
        longFences.discard(first.blockNumber(), last.blockNumber()+1);
        codeHighlightTimer.start(10);
      }
      if (loading || page->history.automatic)
        return;
      if (page->history.acceptsInput() && (affected & Logical::Summary::Fence) && (added || removed)) {
        const auto last = qMin(pos+added,doc->characterCount()-1);
        for (auto b=doc->findBlock(pos); b.isValid() && b.position()<=last; b=b.next())
          if (Markdown::code(b)) noteFenceEdit(b);
      }
      const auto change = page->history.recordInput(page->inputRange, bodyBaseline.visible, pos, removed, added);
      // An IME notification can include the following paragraph marker.
      // Only the text owned by the command can release a pending E row.
      if (page->history.acceptsInput() && (affected & Logical::Summary::SourceLine) &&
          Markdown::sourceLine(doc->findBlock(change.after))) {
        noteLiteralEdit(doc->findBlock(change.after), change.after+change.added);
      }
      if (!replayingPair(false)) {
        pairedHistory = {};
        draft.note(false, change.before, change.removed, change.added, [&](int) {
          // During replay the mirror still describes the preceding step
          // until the live fragment has finished issuing its notifications.
          const auto mirror = page->history.beforeEdit();
          const auto b = mirror ? mirror->findBlock(change.before) : QTextBlock();
          return b.isValid() ? b.text() : QString();
        });
      }
    });
    if (advance) advance(74);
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
  bool importBody(QTextDocument *fresh, const QString &body, const QString &companion,
                  Formula::ReadMode mode = Formula::ReadMode::Render, SourceFormat::Origins *baseline = nullptr,
                  const std::function<void()> &formulasReady = {},
                  const std::function<void(int)> &progress = {}) {
    LayoutTrace::Timer parseTime(&LayoutTrace::Sample::parse);
    const bool pure = page->pureMarkdown && !page->linkPage;
    QString hidden = companion;
    const auto markdown = pure ? portableMarkdown(body, baseline && hidden.isEmpty() ? &hidden : nullptr) : body;
    if (pure && baseline && !hidden.isEmpty())
      baseline->reset(markdown, hidden);
    const auto html = pure ? QString() : companion;
    const auto inheritedFont = page->viewpoint().displayFont();
    fresh->setUndoRedoEnabled(false);
    fresh->setBaseUrl(page->document()->baseUrl());
    fresh->setDocumentMargin(0);
    fresh->setDefaultFont(inheritedFont);
    fresh->setDefaultTextOption(page->document()->defaultTextOption());
    const bool rich = RichDocument::read(fresh, html);
    const bool hasFormulas = !rich && Formula::mayHaveFormula(markdown);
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
      if (hasFormulas && mode == Formula::ReadMode::Preview) {
        Formula::readMarkdown(fresh, markdown, {});
      } else if (hasFormulas) {
        const double zoom = currentZoomFactor();
        const double baseFont = baseSize > 0.1 ? baseSize : 11.0;
        Formula::readMarkdown(
            fresh, markdown,
            [baseFont, zoom, fresh, mode](const QString &source, bool display, double storedFont) {
              const double font = storedFont > 0.1 ? storedFont : baseFont;
              LayoutTrace::Timer formulaTime(&LayoutTrace::Sample::formula);
              return Formula::makeFormat(source, display, font, zoom, fresh, mode);
            }, formulasReady, mode);
      } else {
        Markdown::read(fresh, markdown, progress);
      }
      fresh->setDefaultFont(inheritedFont);
    } else if (!rich) {
      static const QRegularExpression bodySize("<body\\b[^>]*>");
      QString content = html;
      Markdown::readHtml(*fresh,content.replace(bodySize, "<body>"));
      for (auto *table : Markdown::tables(fresh))
        Markdown::normalizeTable(table);
    }
    Markdown::flattenNestedTables(fresh);
    // A companion can contain a link brush from another desktop theme.
    // Use the same paper ink as Markdown without modifying the saved HTML.
    if (!page->linkPage && (!html.isEmpty() || markdown.contains("<a ", Qt::CaseInsensitive))) {
      QList<Markdown::FormatChange> links;
      const auto ink = Markdown::paperPalette().link();
      for (auto b = fresh->begin(); b.isValid(); b = b.next()) {
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          auto f = frag.charFormat();
          if (f.anchorHref().isEmpty() || f.isImageFormat() || f.foreground() == ink)
            continue;
          f.setForeground(ink);
          links.append({frag.position(), frag.position() + frag.length(), f});
        }
      }
      Markdown::applyFormats(QTextCursor(fresh), links);
    }
    if (progress) progress(35);
    splitHeadingImages(fresh);
    return rich;
  }
  static_assert(!std::is_invocable_v<decltype(&Editor::importBody), Editor &, QTextDocument *,
                                     const SourceEdit::Edit &, const QString &, Formula::ReadMode,
                                     SourceFormat::Origins *, const std::function<void()> &>,
                "Rendering must not accept an edit transaction");
  std::function<void()> formulaReflow(QTextDocument *doc) {
    return [this, doc] {
      if (page->document() != doc)
        return;
      QScopedValueRollback<bool> guard(loading, true);
      ResizeAnchor anchor;
      anchor.capture(page, page->contentOrigin());
      page->reflowLayout();
      if (!anchor.cursor.isNull())
        page->alignToViewportTop(anchor.cursor, anchor.y);
    };
  }
  void render(DocumentProgress::Scope *transition = nullptr) {
    pairedHistory = {};
    draft.invalidate();
    projectedDraft = false;
    tableCommand = {};
    // Import is an editor operation. Render can only receive resident rows.
    const QString snapshot = markdown;
    // QTextEdit keeps extra selections across setDocument(). Release their
    // cursors while the old document is still alive, before deleteLater().
    page->setExtraSelections({});
    codeHighlightTimer.stop();
    longFences.reset();
    pendingCode.clear();
    backgroundCode.clear();
    ++highlightGeneration;
    syntaxBuffer.reset();
    bodyLoaded = true;
    page->noteDocumentReloaded();
    page->clearImageSelection();
    auto fresh = std::make_unique<QTextDocument>();
    SourceFormat::Origins baseline;
    // The first editor document is imported before the window is shown.
    // It needs the same asynchronous layout updates as later navigation.
    fresh->setProperty(Formula::FullHeightInline, preferences().value("fullHeightInlineFormulas", false).toBool());
    const auto formulasReady = formulaReflow(fresh.get());
    // Keep the native layout dormant through import and style preparation.
    if (page->wantsWindow(snapshot.size()))
      fresh->setLayoutEnabled(false);
    std::optional<DocumentProgress::Scope> own;
    if (!transition) own.emplace("正在加载正文…", 100, this);
    auto &progress = transition ? *transition : *own;
    progress.phase("正在解析正文…", 100, 6);
    const auto advance = [&](int step) { progress.set(step); };
    const bool rich = importBody(fresh.get(), snapshot, html, Formula::ReadMode::Render, &baseline,
                                 formulasReady, advance);
    progress.phase("正在准备段落…", 100, 36);
    installFormulaPlaceholders(fresh.get());
    Logical::ImportLayout features;
    {
      LayoutTrace::Timer prepareTime(&LayoutTrace::Sample::prepare);
      // setDocument may synchronously resize the viewport (scrollbars).
      // Never derive CJK metrics until the inherited zoom is installed.
      auto defer = page->deferReflow();
      fresh->setLayoutEnabled(false);
      page->adoptDocument(fresh.release());
      if (!rich)
        spaceParagraphs(page->document());
      normalizeHeadings(page->document(), headingSize(0), 1.0, page->pureMarkdown,
                        rich ? snapshot : QString());
      progress.phase("正在应用正文字体…", 100, 44);
      applyDefaultScriptFonts(true, {}, -1, advance);
      progress.phase("正在设置代码样式…", 100, 54);
      applyCodeFont({}, &features);
      const auto fences = normalizeBlockBackgrounds();
      progress.phase("正在应用缩放…", 100, 59);
      applyDocumentZoom(currentZoomFactor());
      page->updateChineseIndents();
      applyCodeHighlighting(true, {}, {}, &fences);
      page->updateScrollPastEnd();
    }
    progress.phase("正在建立视口…", 100, 65);
    if (!page->startImportWindow(snapshot.size(), features, [&](int percent) { advance(65 + percent/20); }))
      page->reflowLayout();
    page->document()->setUndoRedoEnabled(true);
    Q_ASSERT_X(markdown == snapshot,
               "Editor::render", "rendering modified the source");
    progress.phase("正在建立编辑索引…", 100, 70);
    wirePageDocument(advance);
    progress.phase("正在关联原文…", 100, 76);
    page->history.markSerialized(SourceEdit::Edit::version(committed));
    if (page->wantsWindow())
      page->enterReadWindow();
    if (!baseline.rich.isEmpty()) {
      baseline.runs = {{0, 0, page->document()->characterCount() - 1}};
      page->history.origins = std::move(baseline);
    }
    deferBodyExport();
    updateContext();
    if (!inSource())
      updateOutline();
    progress.set(transition ? 80 : 100);
  }
  QVector<Rendering::BlockRange> normalizeBlockBackgrounds(Rendering::BlockRange rows = {}) {
    QVector<Rendering::BlockRange> fences;
    auto *doc = page->document();
    if (!doc) return fences;
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (auto b = doc->findBlockByNumber(rows.first);
         b.isValid() && (!rows.end || b.blockNumber() < rows.end); b = b.next()) {
      auto format = b.blockFormat();
      bool changed = false;
      if (Markdown::verbatim(b)) {
        if (!rows.end) {
          const int n = b.blockNumber();
          if (fences.isEmpty() || fences.constLast().end != n ||
              !Markdown::sameVerbatim(b.previous(), b))
            fences.append({n, n+1});
          else
            fences.last().end = n+1;
        }
        codeAppearance(format);
        changed = format != b.blockFormat();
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
    return fences;
  }
  void codeAppearance(QTextBlockFormat &format) {
    if (format.boolProperty(BlockMeta::SourceLine) || preferences().value("codeBlockShading", false).toBool())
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
  using CodeRows = QList<QPair<QTextCursor, QTextCursor>>;
  CodeRows pendingCode, backgroundCode;
  void highlightChangedCode(CodeRows changes, const QHash<QString, QVector<QColor>> &colors = {}) {
    auto *doc = page->document();
    if (!page->viewpoint().windowed()) {
      applyCodeHighlighting(colors.isEmpty(),colors);
      return;
    }
    QVector<Rendering::BlockRange> parts;
    for (const auto &item : std::as_const(changes)) {
      if (item.first.document() != doc || item.second.document() != doc) continue;
      int a = item.first.blockNumber(), z = item.second.blockNumber()+1;
      if (a < 0 || z <= a) continue;
      // A deleted boundary can join two runs. A newly plain row can split
      // one into two. In either case both neighbour states need updating.
      if (!Markdown::verbatim(item.first.block()) && a) --a;
      if (!Markdown::verbatim(item.second.block()) && z < doc->blockCount()) ++z;
      const auto left = page->codeScroll.fences.span(a);
      const auto right = page->codeScroll.fences.span(z-1);
      parts.append({left.valid() ? left.first : a, right.valid() ? right.end : z});
    }
    std::sort(parts.begin(), parts.end(), [](auto a, auto b) { return a.first < b.first; });
    int through = 0;
    for (auto rows : std::as_const(parts)) {
      rows.first = qMax(rows.first, through);
      if (rows.first >= rows.end) continue;
      applyCodeHighlighting(false, colors, rows);
      through = rows.end;
    }
  }
  QThreadPool syntaxPool;
  quint64 highlightGeneration = 0;
  using SyntaxColors = QHash<QString, QVector<QColor>>;
  void applyCodeHighlighting(bool background = false, const SyntaxColors &ready = {},
                             Rendering::BlockRange rows = {},
                             const QVector<Rendering::BlockRange> *imported = nullptr) {
    if (applyingCodeHighlight)
      return;
    auto *doc = page->document();
    if (!doc)
      return;
    QList<QList<QTextBlock>> runs;
    QList<QTextBlock> current;
    if (!rows.end) longFences.reset();
    else longFences.discard(rows.first, rows.end);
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
    // Import already identified the fences during block normalization.
    // Never scan unrelated prose or materialize the interior of a long
    // run just to rediscover its end. Its syntax comes from the viewport's
    // prefix summaries, including when the first visit is near EOF.
    if (imported) {
      for (const auto &span : *imported) {
        const auto first = doc->findBlockByNumber(span.first);
        const auto last = doc->findBlockByNumber(span.end-1);
        if (last.position()+last.length()-1-first.position() > CodeSyntax::LexerLimit) {
          longFences.add(first, last);
          if (LayoutTrace::current) LayoutTrace::current->highlightRows += 2;
          continue;
        }
        for (auto b = first; b.isValid() && b.blockNumber() < span.end; b = b.next()) {
          if (LayoutTrace::current) ++LayoutTrace::current->highlightRows;
          current.append(b);
        }
        finishRun();
      }
    } else {
      for (auto b = doc->findBlockByNumber(rows.first);
           b.isValid() && (!rows.end || b.blockNumber() < rows.end); b = b.next()) {
        if (LayoutTrace::current) ++LayoutTrace::current->highlightRows;
        if (!current.isEmpty() && !Markdown::sameVerbatim(current.last(), b))
          finishRun();
        if (rows.end && page->viewpoint().windowed() && current.isEmpty() && Markdown::verbatim(b)) {
          const auto span = page->codeScroll.fences.span(b.blockNumber());
          if (span.valid()) {
            const auto start = doc->findBlockByNumber(span.first);
            const auto stop = doc->findBlockByNumber(span.end-1);
            if (stop.position()+stop.length()-1-start.position() > CodeSyntax::LexerLimit) {
              longFences.add(start,stop);
              b = stop;
              continue;
            }
          }
        }
        if (Markdown::verbatim(b))
          current.append(b);
        else
          CodeSyntax::LongFences::clear(b);
      }
      finishRun();
    }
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
        const auto generation = ++highlightGeneration;
        backgroundCode.clear();
        for (const auto &run : std::as_const(runs))
          backgroundCode.append({QTextCursor(run.first()),QTextCursor(run.last())});
        syntaxPool.start([this, generation, jobs = std::move(jobs)] {
          SyntaxColors colors;
          for (const auto &job : jobs)
            colors.insert(job.first + '\n' + job.second, CodeSyntax::colors(job.first, job.second));
          QMetaObject::invokeMethod(this, [this, generation, colors = std::move(colors)] {
            if (!RenderKernel::deliver(!loading && !inSource(),generation == highlightGeneration,
                                       !backgroundCode.isEmpty(),pendingCode.isEmpty())) return;
            ++highlightGeneration;
            highlightChangedCode(std::exchange(backgroundCode,{}),colors);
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
        const QString fenced = Markdown::sourceLine(run.first()) ? code : QString("```%1\n%2\n```").arg(lang, code);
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
          const auto tb = buffer->doc.findBlockByNumber(i + int(!Markdown::sourceLine(run.first())));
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
    if (Markdown::verbatim(c.block()))
      return false;
    if (!c.hasSelection())
      return c.charFormat().fontFixedPitch();
    return blockSummary.selected(c).any & Logical::Summary::Inline;
  }
  void scheduleDictionary() {
    if (!dictionaryPanel || !dictionaryPanel->active())
      return;
    dictionaryTimer.start();
  }
  void updateDictionary() {
    if (!dictionaryPanel || !dictionaryPanel->active())
      return;
    if (pages->currentWidget() != page || loading) {
      dictionaryPanel->showPlaceholder();
      return;
    }
    const QTextCursor cursor = dictionaryPanel->lookupCursor();
    const QTextBlock block = cursor.block();
    const QString text = block.text();
    const int base = block.position();
    int position = cursor.position() - base;
    if (position < 0 || position > text.size()) {
      dictionaryPanel->showPlaceholder();
      return;
    }
    int selectionStart = -1, selectionEnd = -1;
    const bool crossBlockSelection =
        cursor.hasSelection() &&
        (cursor.selectionStart() < base ||
         cursor.selectionEnd() > base + block.length() - 1);
    if (cursor.hasSelection() && !crossBlockSelection &&
        !cursor.hasComplexSelection()) {
      selectionStart = cursor.selectionStart() - base;
      selectionEnd = cursor.selectionEnd() - base;
    }
    DictionaryEntry entry;
    if (crossBlockSelection) {
      entry.surface = QStringLiteral("…");
      entry.start = 0;
      entry.length = 0;
    } else {
      entry = Dictionary::lookup(text, position, selectionStart, selectionEnd);
    }
    if (entry.found)
      page->setDictionaryMatch(base + entry.start, entry.length);
    else
      page->setDictionaryMatch();
    dictionaryPanel->showEntry(entry);
    dictionaryPanel->place();
  }
  void updateContext() {
    auto c = page->textCursor();
    bool visual = pages->currentWidget() == page;
    syncListButtons();
    if (formulaPanel)
      office->formulaToolbar()->setActive(visual && editingFormula());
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
      const auto alignment = page->centerTable(table) ? Qt::Alignment(Qt::AlignHCenter) : f.alignment();
      tableLayoutActions[3]->setChecked(!alignment || alignment.testFlag(Qt::AlignLeft));
      tableLayoutActions[4]->setChecked(alignment.testFlag(Qt::AlignHCenter));
      tableLayoutActions[5]->setChecked(alignment.testFlag(Qt::AlignRight));
    }
    for (auto *a : inlineTools->actions())
      a->setEnabled(inlineActive && !page->isReadOnly());
    codeTools->setActive(inCode);
    // The recent-files list uses a table for layout. Showing table controls
    // on press can move the link out from under the pointer before release.
    tableTools->setActive(visual && table && !page->linkPage);
    inlineTools->setActive(inlineActive);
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
  // A stop is a temporary input position. Once it receives an edit it
  // belongs to that edit. Without input it disappears on departure.
  QTextCursor projectedStop;
  void mirrorStop(int at, bool insert, bool terminal) {
    auto *doc=page->document();
    page->history.noteStop(at,insert);
    page->codeScroll.fences.change(doc,at,int(insert));
    draft.invalidate();
    auto visible=bodyBaseline.visible.text;
    if (insert) visible.insert(at,u'\n');
    else visible.remove(at,1);
    if (terminal) {
      uneditedBody=page->history.deferredBaseline();
      uneditedOrigins=page->history.origins;
      bodyBaseline.reset(std::move(visible),{});
      bodyOwners.setTerminal(insert ? int(markdown.size()) : -1);
    } else {
      deferBodyExport(visible);
    }
  }
  void releaseCodeStop(bool replay = false) {
    if (projectedStop.isNull() || loading || !page->history.acceptsInput()) return;
    const auto current=page->textCursor();
    if (!replay && (current.hasSelection() || current.block()==projectedStop.block())) return;
    auto old=projectedStop;
    auto *doc=page->document();
    if (old.document()!=doc || contentDirty || old.block().length()!=1 ||
        !Markdown::code(old.block().previous()) || !old.atBlockStart()) return;
    const int at=old.position()-1;
    if (at!=page->history.currentStop()) return;
    projectedStop={};
    const bool terminal=!old.block().next().isValid();
    const auto keep=keepTextView(page);
    QScopedValueRollback<bool> guard(loading,true);
    QScopedValueRollback<bool> automatic(page->history.automatic,true);
    const bool modified=doc->isModified();
    // Qt transfers the right format when the left run is empty.
    // Removing the view separator must be an inverse for both formats.
    const auto left=old.block().previous();
    const auto paragraph=left.blockFormat();
    const auto face=left.charFormat();
    old.beginEditBlock();
    old.deletePreviousChar();
    if (old.blockFormat()!=paragraph) old.setBlockFormat(paragraph);
    if (old.blockCharFormat()!=face) old.setBlockCharFormat(face);
    old.endEditBlock();
    doc->setModified(modified);
    mirrorStop(at,false,terminal);
  }
  void projectCodeStop(const QTextBlock &edge) {
    if (loading || inSource() || page->isReadOnly()) return;
    if (contentDirty) flushContent(false);
    auto *doc=page->document();
    if (!edge.isValid() || edge.document()!=doc || !Markdown::code(edge) || QTextCursor(edge).currentTable()) return;
    const bool terminal=!edge.next().isValid();
    QTextCursor after(edge);
    after.movePosition(QTextCursor::EndOfBlock);
    const int end=after.position();
    {
      QScopedValueRollback<bool> guard(loading,true);
      QScopedValueRollback<bool> automatic(page->history.automatic,true);
      const bool modified=doc->isModified();
      after.insertBlock(Markdown::standardParagraphFormat(doc),Formatting::storedProseFont(edge.blockFormat()));
      // Display-only edits bypass the normal layout timer. Install the
      // paragraph grid and page column before the first caret lookup.
      page->stabilizeBodyLines(after.block(),after.block().next());
      doc->setModified(modified);
      mirrorStop(end,true,terminal);
      projectedStop=after;
    }
    Rendering::Viewpoint::locate(*page,after,Rendering::Landing::Reveal);
  }
  // View-only movement must not become an undo step. Normalize the
  // current projection before any block ordinal is used for capture.
  bool prepareReplayStop(bool redo) {
    const int desired=page->history.requiredStop(redo);
    if (page->history.currentStop()==desired) return true;
    if (page->history.currentStop()>=0) releaseCodeStop(true);
    if (page->history.currentStop()>=0) return false;
    if (desired<0) return true;
    const auto edge=page->document()->findBlock(desired);
    if (!edge.isValid() || edge.position()+edge.length()-1!=desired || !Markdown::code(edge)) return false;
    projectCodeStop(edge);
    return page->history.currentStop()==desired;
  }
  void rememberReplayStop() {
    projectedStop={};
    const int at=page->history.currentStop();
    if (at<0) return;
    const auto b=page->document()->findBlock(at+1);
    if (b.isValid() && b.position()==at+1 && b.length()==1 && Markdown::code(b.previous()))
      projectedStop=QTextCursor(b);
  }
  void exitCode(bool removeEmptyLast = false) {
    page->leaveCode(page->textCursor().block(), false, removeEmptyLast);
    page->setFocus();
    updateContext();
  }
  // Freeze the immediately preceding input from its retained boundaries.
  // Never materialize the deferred QTextDocument just to enter a block.
  void describePriorParagraph(const QTextBlock &row) {
    auto &base=bodyBaseline.visible;
    if (!bodyBasis || !sameSnapshot(bodyBasis->text(),markdown) || !row.isValid() ||
        base.runs.covered()!=page->document()->characterCount()-1) return;
    const int end=row.position()+row.length()-1;
    const auto gap=base.runs.gapAt(end,int(base.text.size()));
    if (!gap || gap->start+gap->length!=end || gap->start!=gap->before ||
        base.runs.description(*gap)) return;
    const auto left=base.runs.containing(gap->start-1), right=base.runs.containing(end);
    if ((gap->start && (left.start!=0 || left.original!=0 || left.length!=gap->start)) ||
        (end<base.runs.covered() && (right.start!=end || right.original!=gap->before+gap->removed ||
         right.length!=base.runs.covered()-end))) return;
    const int size=int(base.text.size());
    if (!gap->removed && gap->length==row.length() && row.position()==gap->start+1 &&
        row.length()>1 && page->document()->characterAt(gap->start)==QChar::ParagraphSeparator) {
      const auto site=bodyOwners.blankSite(row,markdown,gap->length);
      if (!site) return;
      const auto source=site->leading+Markdown::writeBlocks(row,row,page->pureMarkdown)+site->trailing;
      if (!base.runs.describe(*gap,size,{gap->before,0,gap->length,site->at,site->at,source})) return;
    } else if (!gap->length && gap->removed) {
      // A save between keys made the temporary suffix real source.
      // Each escaped character owns its complete token, not the first
      // character of the next paragraph, table, or cell.
      const auto owner=bodyOwners.lineAt(gap->before);
      if (!owner || owner->fence || owner->body.first!=row.position() ||
          owner->body.last!=gap->before+gap->removed) return;
      const auto old=markdown.mid(owner->raw.first,owner->raw.last-owner->raw.first);
      const auto map=buildMarkdownCursorMap(old);
      const int from=gap->before-owner->body.first;
      if (map.plain!=QStringView(base.text).sliced(owner->body.first,owner->body.last-owner->body.first) ||
          from<0 || from>=map.plain.size()) return;
      const int a=map.at(from).first, z=map.at(int(map.plain.size())-1).last+1;
      // If the whole visible row disappears, a surrounding wrapper has
      // no surviving payload. Do not publish that wrapper in isolation.
      if (a<0 || z<=a || z>old.size() || (from && map.at(from-1).last>=a) ||
          (!from && (a || z!=old.size()))) return;
      if (!base.runs.describe(*gap,size,{gap->before,gap->removed,0,
           owner->raw.first+a,owner->raw.first+z,{}})) return;
    }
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
    // A newly typed paragraph or a delimiter saved between keystrokes
    // must have its own source endpoint before acquiring the next grant.
    if (code && !c.hasSelection() && !Markdown::code(c.block()) && contentDirty &&
        !bodyBaseline.visible.intact()) {
      describePriorParagraph(c.block());
      if (saveIndexedDraft() || saveWrittenBody())
        page->history.markSerialized(SourceEdit::Edit::version(committed));
      if (c.isNull() || c.document()!=page->document() || inSource()) return;
    }
    const auto command=code ? ParagraphEdit{} : prepareParagraph(c);
    if (c.isNull() || c.document()!=page->document() || inSource()) return;
    const UndoHistory::SelectionScope selectionScope(&page->history,c);
    const auto input = Formatting::textInputFormat(page);
    const auto intent = page->inputRange.bind(Formatting::paragraphRange(c));
    c.beginEditBlock();
    const auto insertion=changeBlockStyle(c, code, lang, input);
    c.endEditBlock();
    finishParagraph(command);
    finishBlockStyle(c, code, insertion);
  }
  struct BlockInsertion {
    QPointer<QTextDocument> document;
    QString basis;
    int at, stop, boundary;
    bool split;
    QString value;
  };
  using Insertion = std::optional<BlockInsertion>;
  // Bind the command to the old paragraph and its source, before applying
  // any format. A blank paragraph has a location but no character receipt.
  Insertion prepareBlock(const QTextBlock &row, const QString &lang, bool wave) const {
    const auto &base=bodyBaseline.visible;
    if (!row.isValid() || !bodyBasis || !sameSnapshot(bodyBasis->text(),markdown) ||
        (!html.isEmpty() && page->pureMarkdown) || pendingSection || projectedDraft || page->linkPage ||
        !base.intact() || base.text.size()!=page->document()->characterCount()-1) return {};
    const int boundary=row.position()+row.length()-1;
    const bool split=row.length()!=1;
    const auto unit=RawCode::FencedUnit::encode({},lang,wave);
    // An empty item still owns a source prefix. Converting it must
    // consume that prefix and no other part of the surrounding list.
    if (!split && row.textList()) {
      const auto item=bodyOwners.item(boundary);
      if (!item) return {};
      return BlockInsertion{page->document(),markdown,item->first,item->last,boundary,false,unit};
    }
    const auto slot=bodyOwners.blankSite(row,markdown);
    if (!slot) return {};
    const auto value=slot->leading+unit+slot->trailing;
    return BlockInsertion{page->document(),markdown,slot->at,slot->at,boundary,split,value};
  }
  // The caller owns the edit block. Never let the text control expose a
  // cursor or reflow between deleting a prefix and committing its style.
  Insertion changeBlockStyle(QTextCursor &c, bool code, const QString &lang, const QTextCharFormat &input) {
    const auto insertion=code && !c.hasSelection() && !Markdown::code(c.block())
        ? prepareBlock(c.block(),lang,lang.contains(u'`')) : Insertion{};
    // Resolving a pending delimiter may have cancelled the last change
    // without a save. Bind the verified pre-conversion spelling for undo.
    if (insertion) page->history.markSerialized(SourceEdit::Edit::version(committed));
    if (code && !c.hasSelection() && !Markdown::code(c.block()) &&
        !c.block().text().isEmpty()) {
      c.movePosition(QTextCursor::EndOfBlock);
      c.insertBlock(Markdown::standardParagraphFormat(page->document()),
                    QTextCharFormat());
    }
    int start = c.selectionStart(), end = qMax(start, c.selectionEnd()-1);
    auto first = page->document()->findBlock(start);
    bool turnOn =
        code ? !Markdown::code(first)
             : !first.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
    auto fence = code && turnOn ? Markdown::openFence("`", lang) : QTextBlockFormat();
    if (code && turnOn) {
      const auto marker = RawCode::FenceBoundary::read(lang.contains(u'`') ? u"~~~" : u"```");
      fence.setProperty(BlockMeta::NewFence,marker.marker);
    }
    // codeRange includes the final empty row of an existing group.
    if (code && !turnOn) end = c.selectionEnd();
    const auto defaults = ScriptFonts::defaults(page->document()->defaultFont());
    for (auto b = first; b.isValid() && b.position() <= end; b = b.next()) {
      QTextCursor line(b);
      auto f = Markdown::withoutParagraphDefault(b.blockFormat(), page->document());
      if (code) {
        if (turnOn) {
          f = fence;
          codeAppearance(f);
          Formatting::rememberProseFont(f, c.hasSelection() ? line.charFormat() : input, b);
        } else {
          const auto original = f;
          f = Markdown::standardParagraphFormat(page->document());
          if (original.hasProperty(QTextFormat::BlockAlignment))
            f.setAlignment(original.alignment());
        }
        QTextCharFormat cf;
        if (turnOn) {
          cf.setFontFamilies(
              {codeFontFamily()});
          cf.setFontFixedPitch(true);
        } else if (line.blockFormat().hasProperty(Formatting::ProseFont)) {
          cf = Formatting::storedProseFont(line.blockFormat());
        }
        if (turnOn) {
          line.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
          line.setCharFormat(cf);
        } else {
          // Never apply the resolved family for one script to an entire
          // row. First read all fragments, then publish this row at once.
          FontMeta::useFallbackIfMissing(cf);
          QList<Markdown::FormatChange> runs;
          for (auto it=b.begin(); !it.atEnd(); ++it) {
            const auto frag=it.fragment();
            Formatting::appendTextFormats(runs,defaults,frag,frag.position(),
                                          frag.position()+frag.length(),cf);
          }
          auto apply = line;
          Markdown::setFormats(apply,runs);
          defaults.forFormat(cf).apply(cf,false);
        }
        if (!line.currentTable() || line.blockCharFormat().objectType() == QTextFormat::NoObject)
          line.setBlockCharFormat(cf);
      } else {
        f.setProperty(QTextFormat::BlockQuoteLevel, turnOn ? 1 : 0);
        f.setLeftMargin(turnOn ? 30 : 0);
        f.setProperty(LayoutMeta::BaseLeft, turnOn ? 30.0 : 0.0);
      }
      line.setBlockFormat(f);
    }
    return insertion;
  }
  void publishBlock(const BlockInsertion &insertion) {
    const auto &base=bodyBaseline.visible;
    auto *doc=page->document();
    if (insertion.document!=doc || !sameSnapshot(insertion.basis,markdown) ||
        base.text.size()+int(insertion.split)!=doc->characterCount()-1) return;
    const auto row=doc->findBlock(insertion.boundary+int(insertion.split));
    if (!row.isValid() || row.length()!=1 || !Markdown::code(row)) return;
    auto visible=base.text;
    if (insertion.split) {
      // The command owns this separator, including when Qt only reports
      // a style change. A different notification cannot widen that grant.
      if (doc->characterAt(insertion.boundary)!=QChar::ParagraphSeparator) return;
      if (!base.intact()) {
        const auto gap=base.runs.gapAt(insertion.boundary,int(base.text.size()));
        if (!gap || gap->start!=insertion.boundary || gap->before!=insertion.boundary ||
            gap->removed || gap->length!=1) return;
      }
      visible.insert(insertion.boundary,u'\n');
    } else if (!base.intact()) return;
    const auto rich=html.isEmpty() ? QString() : RichDocument::write(doc);
    if (!publishSlice(insertion.at,insertion.stop,insertion.value,rich)) return;
    draft.invalidate();
    sourceMatchesSnapshot=false;
    deferBodyExport(visible);
    page->history.markSerialized(SourceEdit::Edit::version(committed));
    contentDirty=false;
    if (edited) edited(serializedText(markdown),html);
  }
  void finishBlockStyle(QTextCursor c, bool code, const Insertion &insertion) {
    if (insertion) publishBlock(*insertion);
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
  // A top-level fence owns its header even if its body has zero glyphs.
  // Table cells and container code use their enclosing writer instead.
  bool publishLanguage(const QTextCursor &range, const QString &label) {
    if (contentDirty || !html.isEmpty() || page->linkPage || !bodyBasis ||
        !sameSnapshot(bodyBasis->text(),markdown)) return false;
    const auto owner = bodyOwners.lineAt(range.selectionStart());
    if (!owner || !owner->fence || owner->body.first!=range.selectionStart() ||
        owner->openingEnd<0 || owner->openingEnd>=markdown.size()) return false;
    const int start = owner->openingEnd;
    const auto end = markdown.indexOf(u'\n', start);
    if (end<0) return false;
    const auto info = QStringView(markdown).sliced(start,end-start);
    const auto field = RawCode::LanguageField::read(info);
    return publishSlice(start+field.first,start+field.end,field.spelling(label));
  }
  void codeActions() {
    language = codeTools->addAction("语言：纯文本", this, [this] {
      if (loading || inSource() || isReadOnly() || !Markdown::code(page->textCursor().block())) return;
      // A modal picker runs an event loop. Its cursor may stay valid
      // even when a reload or another edit has changed the owner.
      const QPointer<Editor> self(this);
      auto c = codeRange();
      const QPointer<QTextDocument> doc(c.document());
      const int revision = doc->revision();
      const auto current = [&] {
        return self && doc && doc==page->document() && revision==doc->revision() &&
               !loading && !inSource() && !isReadOnly() && !c.isNull() && Markdown::code(c.block());
      };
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
      if (lang == "纯文本") lang.clear();
      if (!ok || lang==old || !current()) return;
      flushContent(false);
      if (!current()) return;
      QTextBlockFormat f;
      f.setProperty(QTextFormat::BlockCodeLanguage,lang);
      const auto rows = Rendering::BlockRange{c.document()->findBlock(c.selectionStart()).blockNumber(),
                                               c.document()->findBlock(c.selectionEnd()).blockNumber()+1};
      const bool published = publishLanguage(c,lang);
      if (published) {
        QScopedValueRollback<bool> guard(loading,true);
        const int count = rows.end-rows.first;
        auto projecting = page->history.projection({{rows.first,count,count}},page->textCursor(),true);
        c.mergeBlockFormat(f);
        draft.invalidate();
        sourceMatchesSnapshot=false;
        deferBodyExport(bodyBaseline.visible.text);
        noteFenceEdit(c.block());
        finishFenceWidths();
        page->history.markSerialized(SourceEdit::Edit::version(committed));
      } else {
        c.mergeBlockFormat(f);
      }
      applyCodeHighlighting(false,{},rows);
      updateContext();
      if (published && touched) touched();
      if (published && self && edited) edited(serializedText(markdown),html);
    });
    codeTools->addAction("复制代码", this, [this] {
      QApplication::clipboard()->setText(EditHistory::captureSelection(codeRange()));
    });
    codeTools->addAction("退出代码块", this, [this] {
      page->navigateAfter(page->textCursor());
      page->setFocus();
    });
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
    const auto command=prepareParagraph(c);
    if (c.isNull() || c.document()!=page->document() || inSource()) return;
    const UndoHistory::SelectionScope selectionScope(&page->history,c);
    const auto current = selectionTaskMarker(c);
    QTextBlockFormat change;
    change.setMarker(current == Mark::Unchecked ? Mark::Checked
                     : current == Mark::Checked ? Mark::NoMarker : Mark::Unchecked);
    const int end = qMax(c.selectionStart(), c.selectionEnd() - 1);
    const auto markers = page->history.expectMarkers(c.selectionStart(), end);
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
    finishParagraph(command);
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
        auto f = Formatting::textInputFormat(page);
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
    const auto defaults = ScriptFonts::defaults(doc->defaultFont());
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
        Formatting::appendTextFormats(changes,defaults,frag,from,to,f);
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
    else if (page->textCursor().hasSelection() || Markdown::supportsScriptFont(Formatting::textInputFormat(page)))
      setInlineCode(true);
  }
  bool canInsertFormula(const QTextCursor &c) const {
    return DraftKernel::allowNew(!page->isReadOnly(),!inSource(),formulaPanel->isHidden(),
        Formatting::protectedBlocks(c),hasInlineCode(),c.hasComplexSelection());
  }
  void insertFormula(bool display, const QString &initial = {}) {
    const auto c = page->textCursor();
    if (!canInsertFormula(c)) return;
    formulaPanel->open(c, true, display, initial.isNull() ? "latex" : initial,
                       initial.isNull(), true);
  }
  void editFormula(const QTextCursor &target) {
    const auto f = FormulaPanel::selectedFormula(target);
    if (!target.hasSelection() || !FormulaMeta::isFormula(f) || page->isReadOnly())
      return;
    page->clearImageSelection();
    formulaPanel->open(target, false, f.boolProperty(FormulaMeta::Display),
                       f.stringProperty(FormulaMeta::Source), false, false);
  }
  void downloadFormula() {
      auto *editor = formulaPanel->input;
      auto *mode = formulaPanel->mode;
      auto *scaleSpin = formulaPanel->scale;
      auto &dialog = *formulaPanel;
      const auto src = EditHistory::captureUnits(editor->document()).trimmed();
      if (src.isEmpty()) {
        QMessageBox::warning(&dialog, "下载图片", "公式内容不能为空。");
        return;
      }
      const bool isDisplay = mode->currentIndex() == 1;
      const auto targetCursor = dialog.target();
      const auto tex = dialog.inserting() || targetCursor.isNull()
          ? src : FormulaMeta::typesetDraft(FormulaPanel::selectedFormula(targetCursor), src);
      const QString svg = Formula::mathjaxSvg(tex, isDisplay);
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
      const QColor ink = Formula::inkColor(targetCursor.charFormat(), page->palette());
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
  bool finishFormula(bool accept = true, bool before = false, bool focus = true, bool paired = false) {
    if (!formulaPanel || formulaPanel->isHidden())
      return true;
    if (accept && !formulaPanel->publishing()) formulaPanel->input->settlePreedit();
    const auto ticket = formulaPanel->ticket();
    if (!ticket || formulaPanel->publishing()) return false;
    const QPointer<Editor> self(this);
    auto c = formulaPanel->target();
    const bool create = formulaPanel->inserting();
    const bool display = formulaPanel->input->display();
    const auto draft = EditHistory::captureUnits(formulaPanel->input->document());
    const auto current = [&] {
      if (!self) return false;
      c = formulaPanel->target();
      return DraftKernel::authorized(DraftKernel::sameDraft(ticket==formulaPanel->ticket(),
          draft==EditHistory::captureUnits(formulaPanel->input->document()),display==formulaPanel->input->display()),
          !c.isNull() && (create || formulaPanel->ownsFormula(c)),
          !formulaPanel->publishing(),!page->isReadOnly(),!inSource());
    };
    if (!current()) {
      if (accept) {
        if (isReadOnly() || inSource()) return false;
        formulaPanel->input->setFocus();
        QToolTip::showText(formulaPanel->mapToGlobal(QPoint()), "原公式已变动，请复制输入内容后按 Esc", formulaPanel);
        return false;
      }
      formulaPanel->dismiss();
      return true;
    }
    if (paired && (!display || !draft.endsWith(u'$'))) return false;
    // Keep the authored units. Only rendering and the empty check
    // normalize whitespace. A typed closing key is not part of TeX.
    const auto src = paired ? draft.chopped(1) : draft;
    const auto old = create ? (c.hasSelection() ? c.charFormat() : Formatting::textInputFormat(page))
                            : FormulaPanel::selectedFormula(c);
    const auto input = create ? old : Formatting::resumeProse(c, old);
    const bool wasDisplay = !create && old.boolProperty(FormulaMeta::Display);
    const bool changed=DraftKernel::submit(accept,src.trimmed().isEmpty(),create,
                       display!=wasDisplay,src!=old.stringProperty(FormulaMeta::Source));
    QTextImageFormat next;
    if (changed) {
      const double zoom = currentZoomFactor();
      double size = create ? ZoomMeta::basePointSize(old) : old.doubleProperty(FormulaMeta::FontSize);
      if (size <= 0.1)
        size = baseSize > 0.1 ? baseSize : 11.0;
      // Commit the complete TeX now. Only the display metrics depend on the TeX renderer.
      auto *doc = page->document();
      const auto tex = create ? src.trimmed() : FormulaMeta::typesetDraft(old, src.trimmed());
      Formula::prefetchMarkdownFormulas({{tex, display}}, doc, formulaReflow(doc),
                                        Formula::RenderRequest::Edit);
      next = Formula::makeFormat(tex, display, size, zoom, doc);
      Formula::retainSource(next, src, tex);
      Formatting::rememberProseFont(next, input, c.block());
      if (old.boolProperty(FontMeta::AutoSize) || (create && ZoomMeta::basePointSize(old) <= 0))
        next.setProperty(FontMeta::AutoSize, true);
      if (!page->pureMarkdown && (!create || !Markdown::special(old)))
        next.merge(Markdown::inlineDecorations(old, display));
      Q_ASSERT(!next.name().isEmpty());
    }
    if (!current()) return false;
    // Keep this session reserved through Qt notifications. Closing the
    // overlay can run callbacks, so it must follow the edit, never be
    // the operation separating the final authorization from the write.
    const auto publishing = formulaPanel->reserve();
    if (changed) {
      int left = c.selectionStart(), right = c.selectionEnd();
      const auto intent = page->inputRange.bind(c);
      const auto replacement = page->history.expectReplacement(c);
      c.beginEditBlock();
      if (create || (display && !wasDisplay)) {
        if (c.hasSelection())
          c.removeSelectedText();
        const auto plain = Markdown::standardParagraphFormat(page->document());
        if (display) {
          const auto f = LayoutMeta::logicalAlignment(c.blockFormat());
          if (!c.atBlockStart())
            c.insertBlock(plain, QTextCharFormat());
          if (!c.atBlockEnd()) {
            c.insertBlock(f, QTextCharFormat());
            c.movePosition(QTextCursor::PreviousBlock);
          }
          auto block = plain;
          block.setAlignment(Markdown::displayAlignment(f));
          c.setBlockFormat(block);
        }
        left = c.position();
        c.insertImage(next);
        right = c.position();
        if (display && !c.block().next().isValid()) {
          c.insertBlock(plain, Formatting::proseFont(input, c.block()));
          right = c.position();
        }
      } else {
        c.setCharFormat(next);
        if (!display && wasDisplay)
          c.setBlockFormat(Markdown::standardParagraphFormat(page->document()));
      }
      // Endpoints for the view follow any synchronous edits made by
      // observers during endEditBlock or hide. They grant no write access.
      auto view = c;
      view.setPosition(left);
      view.setPosition(right, QTextCursor::KeepAnchor);
      c.endEditBlock();
      if (!self || ticket!=formulaPanel->ticket() || c.document()!=page->document()) return true;
      c = view;
      page->reflowLayout();
    }
    if (!self || ticket!=formulaPanel->ticket()) return true;
    formulaPanel->dismiss(c);
    if (!self || formulaPanel->ticket() || c.isNull() || c.document()!=page->document()) return true;
    if (!create || changed) {
      c.setPosition(before ? c.selectionStart() : c.selectionEnd());
      page->setTextCursor(c);
      if (!before || Markdown::special(page->currentCharFormat()))
        page->setCurrentCharFormat(Formatting::resumeProse(c, input));
    } else if (c.hasSelection()) {
      page->setTextCursor(c);
    }
    if (focus) {
      page->setFocus();
      page->ensureCursorVisible();
    }
    return true;
  }
  void tableDialog() {
    formatting.table(page->pureMarkdown,[this](QTextTable *t) { page->placeNewTable(t); });
    page->reflowLayout();
  }
  void extraTools(QToolBar *bar) {
    bar->addAction(icon("M3 20L10 4h2l7 16M6 14h10M16 5h6M19 5v5"),
                   "字体和字号", this,
                   [this] { office->openFontOptions(); });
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
                         f.clearProperty(QTextFormat::TextUnderlineStyle);
                         f.clearProperty(QTextFormat::FontUnderline);
                       } else {
                         f = QTextCharFormat();
                       }
                     }, page->pureMarkdown ? Markdown::Effect::Emphasis : Markdown::Effect::Clear);
                     syncTools();
                     page->setFocus();
                   });
    auto *inlineCode = bar->addAction(
        icon("M8 7l-5 5 5 5M16 7l5 5-5 5"), "行内代码", this,
        [this] { toggleInlineCode(); });
    inlineCode->setToolTip("行内代码（再次点击退出，保留原代码）");
    bar->addAction(icon("M2 4h20v16H2zM6 8l4 4-4 4M13 16h5"),
                   "代码块", QKeySequence("Ctrl+Alt+C"), this,
                   [this] { blockStyle(true); });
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
    image->setToolTip("插入图片（双击打开，右键编辑尺寸和旋转）");
    bar->addAction(icon("M3 4h18v16H3zM3 10h18M3 15h18M9 4v16M15 4v16"),
                   "表格", this, &Editor::tableDialog);
    bar->addSeparator();
    taskList = bar->addAction(icon("M2 6l2 2 4-5M12 6h10M2 14h6v6H2zM12 17h10"),
                              "任务列表：待办 / 完成 / 普通列表", this, &Editor::task);
    taskList->setCheckable(true);
    bar->addAction(icon("M4 6h6v8l-5 5m-1-7h6M14 6h6v8l-5 5m-1-7h6"), "引用",
                   this, [this] { blockStyle(false); });
    bar->addAction(icon("M3 12h18"), "分隔线", this, [this] {
      auto c = page->textCursor();
      c.insertHtml("<hr>");
      c.insertBlock(Markdown::standardParagraphFormat(page->document()), QTextCharFormat());
      page->setTextCursor(c);
      page->reflowLayout();
    });
    page->beforeTableResize = [this](QTextTable *table,bool rows,int at,int count) {
      beginTableCommand(table,rows,at,count);
    };
    QStringList actions = {"上方插行", "下方插行", "左侧插列", "右侧插列",
                           "删行",     "删列",     "删除表格"};
    for (int i = 0; i < actions.size(); ++i)
      tableTools->addAction(tableIcon(i), actions[i], this, [this, i] {
        // Capture the target before Qt announces damage. The frame identity
        // is local to this document and is never inferred from export text.
        if (loading || inSource() || page->isReadOnly()) return;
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
          beginTableCommand(t,true,row,1);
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
          const int column = cell.column() + (i - 2);
          if (widths.size() == t->columns())
            widths.insert(column, widths.value(cell.column()));
          beginTableCommand(t,false,column,1);
          t->insertColumns(column, 1);
          // The Markdown reader assigns an explicit left alignment to a
          // plain new column. Record that same intent before serialization
          // so verification can remain strict for all existing columns.
          if (page->pureMarkdown) {
            QTextBlockFormat left;
            left.setAlignment(Qt::AlignLeft);
            for (int row = 0; row < t->rows(); ++row) {
              const auto inserted = t->cellAt(row, column);
              if (inserted.column() == column && inserted.columnSpan() == 1 && inserted.row() == row)
                inserted.firstCursorPosition().mergeBlockFormat(left);
            }
          }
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
      tableDialog();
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
    page->openCodeStop = [this](const QTextBlock &edge) { projectCodeStop(edge); };
    page->leaveInline = [this] {
      auto f = page->currentCharFormat();
      const auto c = page->textCursor();
      const auto code = f;
      f.clearProperty(QTextFormat::FontFixedPitch);
      if (!restoreInlineBase(f, c.block()))
        f = code;
      page->setCurrentCharFormat(Formatting::resumeProse(c, f));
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
    if (readingEdit->active()) {
      const auto font = readingEdit->font();
      bold->setChecked(font.bold());
      italic->setChecked(font.italic());
      underline->setChecked(font.underline());
      strike->setChecked(font.strikeOut());
      return;
    }
    const auto c = page->textCursor();
    if (c.hasSelection()) {
      const auto s = blockSummary.selected(c);
      bold->setChecked(s.style(Logical::Summary::Bold));
      italic->setChecked(s.style(Logical::Summary::Italic));
      underline->setChecked(s.style(Logical::Summary::Underline));
      strike->setChecked(s.style(Logical::Summary::Strike));
    } else {
      const auto f = page->currentCharFormat();
      bold->setChecked(f.fontWeight() >= QFont::Bold);
      italic->setChecked(f.fontItalic());
      underline->setChecked(f.fontUnderline());
      strike->setChecked(f.fontStrikeOut());
    }
  }
  using ParagraphEdit=std::optional<Logical::ParagraphCommand>;
  ParagraphEdit prepareParagraph(const QTextCursor &cursor) {
    if (loading || inSource() || page->linkPage || cursor.isNull() || cursor.hasComplexSelection() ||
        cursor.document()!=page->document() || cursor.currentTable()) return {};
    // Settle preceding typing before granting the structural command.
    // A projected source peer must not later win over this new format.
    if (contentDirty) flushContent(false);
    if (cursor.isNull() || cursor.document()!=page->document() || inSource() || contentDirty ||
        pendingSection || projectedDraft || !bodyRepresents(markdown,html) ||
        !bodyBaseline.visible.intact() || bodyBaseline.visible.text.size()!=page->document()->characterCount()-1)
      return {};
    auto command=Logical::ParagraphCommand::bind(cursor,markdown,bodyOwners);
    if (command) page->history.markSerialized(SourceEdit::Edit::version(committed));
    return command;
  }
  void finishParagraph(const ParagraphEdit &command) {
    // A role-only edit can have zero visible delta. An unavailable
    // contiguous grant still needs the normal disjoint owner writer.
    if (!command) {
      if (!loading && !inSource() && !isReadOnly() && !page->history.automatic) {
        if (!contentDirty && touched) touched();
        contentDirty = true;
        draft.invalidate();
      }
      return;
    }
    if (!command->current(page->document(),markdown)) return;
    auto *doc=page->document();
    const auto revision=doc->revision();
    auto wire=command->spelling(page->pureMarkdown);
    // A menu can reapply the current style. Only retain an old spelling
    // when its complete role, run styles and object payloads still agree.
    const auto old=markdown.mid(command->cut.first,command->cut.last-command->cut.first);
    if (command->cut.first<command->cut.last && old!=wire &&
        replaysOwner(command->first,command->last,old)) wire=old;
    const auto rich=html.isEmpty() ? QString() : RichDocument::write(doc);
    if (!command->current(page->document(),markdown) || revision!=doc->revision()) return;
    if (!publishSlice(command->cut.first,command->cut.last,wire,rich)) return;
    draft.invalidate();
    lastSwitch.reset();
    pairedHistory={};
    sourceMatchesSnapshot=false;
    deferBodyExport();
    page->history.markSerialized(SourceEdit::Edit::version(committed));
    contentDirty=false;
    if (edited) edited(serializedText(markdown),html);
  }
  void heading(int level) {
    auto original = page->textCursor();
    if (Formatting::protectedBlocks(original))
      return;
    auto c = original;
    const auto command=prepareParagraph(c);
    if (c.isNull() || c.document()!=page->document() || inSource()) return;
    const UndoHistory::SelectionScope selectionScope(&page->history,c);
    const auto intent = page->inputRange.bind(Formatting::paragraphRange(c));
    c.beginEditBlock();
    changeHeading(c, level);
    c.endEditBlock();
    finishParagraph(command);
    finishHeading(original);
  }
  void changeHeading(const QTextCursor &c, int level) {
    const int start = c.selectionStart(), end = qMax(start, c.selectionEnd() - 1);
    auto *doc = page->document();
    const double zoom = ZoomMeta::factor(doc);
    const double body = headingSize(0);
    for (auto b = doc->findBlock(start); b.isValid() && b.position() <= end; b = b.next())
      if (!Markdown::code(b))
        resolveParagraphLevel(b, level, body, zoom, true);
  }
  void finishHeading(const QTextCursor &original) {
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
    if (visual && c.hasSelection() && !c.hasComplexSelection()) {
      const auto flags = blockSummary.selected(c).every;
      unorderedList->setChecked(flags & Logical::Summary::Disc);
      orderedList->setChecked(flags & Logical::Summary::Decimal);
      taskList->setChecked(flags & Logical::Summary::Task);
      return;
    }
    const auto kind = visual ? selectionListKind(c) : QTextListFormat::ListStyleUndefined;
    unorderedList->setChecked(kind == QTextListFormat::ListDisc);
    orderedList->setChecked(kind == QTextListFormat::ListDecimal);
    taskList->setChecked(visual && selectionTaskMarker(c) != QTextBlockFormat::MarkerType::NoMarker);
  }
  void list(const QString &marker, bool toggle = true) {
    const auto selected = ListMarkers::format(marker);
    const auto type = marker.size() == 1 ? QTextListFormat::ListDisc : QTextListFormat::ListDecimal;
    auto c = page->textCursor();
    if (Formatting::protectedBlocks(c)) {
      syncListButtons();
      return;
    }
    const auto command=prepareParagraph(c);
    if (c.isNull() || c.document()!=page->document() || inSource()) return;
    const UndoHistory::SelectionScope selectionScope(&page->history,c);
    const auto intent=page->inputRange.bind(Formatting::paragraphRange(c));
    const auto first = c.document()->findBlock(c.selectionStart());
    const auto last = c.document()->findBlock(qMax(c.selectionStart(), c.selectionEnd() - 1));
    const bool remove = toggle && selectionListKind(c) == type && !first.text().startsWith('\t');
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
          auto format = selected;
          format.setIndent(depth);
          levels.insert(depth, line.createList(format));
        }
      }
    }
    c.endEditBlock();
    page->history.setUndoSelection(anchor, position);
    finishParagraph(command);
    page->reflowLayout();
    page->setFocus();
  }
  QAction *toggle(const QString &name, QKeySequence key,
                  std::function<void(QTextCharFormat &, bool)> change, QToolBar *bar = nullptr) {
    auto *action = (bar ? bar : tools)->addAction(name);
    action->setShortcut(key);
    action->setCheckable(true);
    connect(action, &QAction::triggered, this, [this, change, action](bool on) {
      if (readingEdit->active()) {
        if (action == bold)
          office->setReadingStyle("font-weight", on ? "700" : "normal");
        else if (action == italic)
          office->setReadingStyle("font-style", on ? "italic" : "normal");
        else {
          QStringList decorations;
          if (underline->isChecked()) decorations << "underline";
          if (strike->isChecked()) decorations << "line-through";
          office->setReadingStyle("text-decoration", decorations.join(' '));
        }
        return;
      }
      const auto c = page->textCursor();
      const auto revision = c.document()->revision();
      const auto effect = action == underline ? Markdown::Effect::Underline : Markdown::Effect::Emphasis;
      const auto target = formatting.decorationRange(effect);
      const auto intent = page->inputRange.bind(target, target.hasSelection() && !target.hasComplexSelection());
      const auto formatRange = page->history.expectFormat(target);
      formatting.changeRange(target, [&](auto &f) {
        if (!f.boolProperty(FormulaMeta::Display)) change(f, on);
      }, effect);
      if (target.hasSelection() && c.document()->revision() != revision)
        page->history.setUndoSelection(c.anchor(), c.position());
      syncTools();
      page->setFocus();
    });
    return action;
  }
  struct LinkTarget {
    QTextCursor range;
    QString href, label, suffix;
  };
  void linkMenu(QMenu &menu, const LinkTarget &link) {
    const auto href = link.href;
    if (href.isEmpty() || href.startsWith("guidance:"))
      return;
    const auto url = documentLink(href, linkDirectory());
    const bool local = url.isLocalFile() && !href.startsWith('#');
    if (local && office->canOpenDocument && !office->canOpenDocument(url.toLocalFile()))
      return;
    menu.addAction("打开超链接", &menu, [this, href] {
      if (activateLink)
        activateLink(href);
    });
    if (local) {
      const QFileInfo file(url.toLocalFile());
      const auto folder = file.isDir() ? file.absoluteFilePath() : file.absolutePath();
      menu.addAction("打开所在文件夹", &menu, [this, folder, url] {
        if (!office->canOpenDocument || office->canOpenDocument(url.toLocalFile()))
          DesktopLaunch::open(QUrl::fromLocalFile(folder));
      })->setEnabled(QFileInfo(folder).isDir());
    }
    menu.addAction("复制超链接", &menu, [href] { QApplication::clipboard()->setText(href); });
    const bool writable = !isReadOnly() && !page->linkPage && link.range.hasSelection();
    menu.addAction("编辑超链接…", &menu, [this, link] { editLink(link); })->setEnabled(writable);
    menu.addAction("删除超链接", &menu, [this, link] {
      auto c = link.range;
      if (isReadOnly() || page->linkPage || c.isNull() || c.document() != office->activeDocument())
        return;
      if (inSource()) {
        c.beginEditBlock();
        c.insertText(link.label);
        c.endEditBlock();
        source->setTextCursor(c);
      } else {
        QList<Markdown::FormatChange> changes;
        const auto fonts = ScriptFonts::defaults(c.document()->defaultFont());
        for (auto it = c.block().begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          if (frag.position() < c.selectionStart() || frag.position() >= c.selectionEnd())
            continue;
          auto f = frag.charFormat();
          f.clearProperty(QTextFormat::IsAnchor);
          f.clearProperty(QTextFormat::AnchorHref);
          f.clearProperty(QTextFormat::TextToolTip);
          f.clearProperty(QTextFormat::TextUnderlineStyle);
          f.clearProperty(QTextFormat::FontUnderline);
          if (f.foreground() == page->palette().link() || f.foreground() == QApplication::palette().link())
            f.clearForeground();
          Formatting::appendTextFormats(changes,fonts,frag,frag.position(),
                                        frag.position()+frag.length(),f);
        }
        Markdown::applyFormats(c, changes);
        page->setTextCursor(c);
      }
      office->focusActive();
    })->setEnabled(writable);
    menu.addSeparator();
  }
  void bodyLinkMenu(QMenu &menu, int pos, const QString &href) {
    if (href.isEmpty())
      return;
    const auto block = page->document()->findBlock(pos);
    int start = -1, end = -1;
    QString title;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto format=frag.charFormat();
      const bool matches=Markdown::linked(format) && format.anchorHref()==href;
      if (!matches || (start>=0 && title!=format.toolTip())) {
        if (end>pos) break;
        start=-1;
      }
      if (!matches) continue;
      if (start<0) {
        start=frag.position();
        title=format.toolTip();
      }
      end=frag.position()+frag.length();
    }
    if (start < 0 || pos < start || pos > end)
      return;
    QTextCursor range(block);
    range.setPosition(start);
    range.setPosition(end, QTextCursor::KeepAnchor);
    linkMenu(menu, {range, href, range.selectedText(), {}});
  }
  void sourceLinkMenu(QMenu &menu, const QPoint &point) {
    const auto hit = source->linkAt(point);
    if (hit.href.isEmpty() || hit.image)
      return;
    auto c = source->cursorForPosition(point);
    const auto block = c.block();
    if (hit.start>=0 && hit.past<=block.length()-1) {
      c.setPosition(block.position()+hit.start);
      c.setPosition(block.position()+hit.past,QTextCursor::KeepAnchor);
      linkMenu(menu,{c,hit.href,block.text().mid(hit.start+1,hit.closing-hit.start-1),hit.suffix});
      return;
    }
    linkMenu(menu, {{}, hit.href, {}, {}});
  }
  void insertLink() { editLink({}); }
  void editLink(const LinkTarget &link) {
    const bool editing = !link.href.isEmpty();
    auto c = editing ? link.range : page->textCursor();
    if (isReadOnly() || page->linkPage || c.isNull() || c.document() != office->activeDocument())
      return;
    if (!editing && (Formatting::protectedBlocks(c) || c.hasComplexSelection() ||
        c.selectedText().contains(QChar::ObjectReplacementCharacter) ||
        c.selectedText().contains(QChar::ParagraphSeparator) ||
        formatting.cursorInInlineCode(c)))
      return;
    QDialog dialog(this);
    dialog.setWindowTitle(editing ? "编辑超链接" : "插入链接");
    dialog.resize(500, 160);
    QFormLayout form(&dialog);
    QLineEdit display(link.label);
    if (editing)
      form.addRow("显示文字", &display);
    ChoiceBox kind;
    kind.addItems({"网址", "文件链接", "日记本内页面"});
    form.addRow("类型", &kind);
    QLineEdit address;
    address.setObjectName("linkAddress");
    address.setPlaceholderText("https://");
    QPushButton browse("选择文件…");
    auto *targetRow = new QHBoxLayout;
    targetRow->addWidget(&address);
    targetRow->addWidget(&browse);
    form.addRow(targetRow);
    ChoiceBox pages;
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
      const auto file = QFileDialog::getOpenFileName(&dialog, "选择文件", linkDirectory());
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
    if (editing) {
      const auto target = documentLink(link.href, linkDirectory());
      if (target.isLocalFile() && !link.href.startsWith('#')) {
        kind.setCurrentIndex(1);
        address.setText(QDir::toNativeSeparators(target.toLocalFile()));
        relative.setChecked(QUrl(link.href).isRelative() && QDir::isRelativePath(link.href));
        fragment.setText(target.fragment(QUrl::FullyDecoded));
      } else {
        address.setText(link.href);
      }
    }
    if (dialog.exec() != QDialog::Accepted || isReadOnly() || c.isNull() || c.document() != office->activeDocument())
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
        file = QDir(linkDirectory()).absoluteFilePath(QDir::fromNativeSeparators(url));
        // A file chosen in the picker can itself have '#' in its name.
        const auto hash = url.lastIndexOf('#');
        if (hash > 0 && !QFileInfo::exists(file)) {
          if (id.isEmpty())
            id = QUrl::fromPercentEncoding(url.mid(hash + 1).toUtf8());
          file.truncate(file.lastIndexOf('#'));
        }
      }
      if (!editing)
        preferences().setValue("relativeFileLinks", relative.isChecked());
      label = QFileInfo(file).fileName();
      url = encodeFileLink(linkDirectory(), file, relative.isChecked());
    } else if (kind.currentIndex() == 2) {
      label = pages.currentText();
      url = encodeFileLink(linkDirectory(), pages.currentData().toString(), true);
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
    if (editing) {
      if (!display.text().isEmpty())
        label = display.text();
      if (inSource()) {
        url=Markdown::LinkText::attribute(url,false,false);
        if (label!=link.label) label=Markdown::LinkText::encode(label);
        c.beginEditBlock();
        c.insertText("[" + label + "](" + url + link.suffix + ")");
        c.endEditBlock();
        source->setTextCursor(c);
      } else {
        c.beginEditBlock();
        if (label == link.label) {
          QTextCharFormat change;
          change.setAnchorHref(url);
          c.mergeCharFormat(change);
        } else {
          auto f = c.charFormat();
          f.setAnchorHref(url);
          Formatting::insertProse(c,label,f);
        }
        c.endEditBlock();
        page->setTextCursor(c);
      }
      office->focusActive();
      return;
    }
    const auto old = page->inputFormat();
    QTextCharFormat f;
    f.setAnchor(true);
    f.setAnchorHref(url);
    f.setFontUnderline(true);
    f.setForeground(page->palette().link());
    c.beginEditBlock();
    if (c.hasSelection()) {
      c.mergeCharFormat(f);
      c.setPosition(c.selectionEnd());
    } else {
      auto style = old;
      style.merge(f);
      Formatting::insertProse(c,label,style);
    }
    c.endEditBlock();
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
    while (close && text[close - 1] == ch && !literalMarkup(block, close - 1)) {
      if (pos - close >= 2)
        return false;
      --close;
    }
    const int width = pos - close + 1;
    if (!close || text[close - 1].isSpace() || width > (ch == '*' ? 3 : 2))
      return false;
    // A single closing star cannot consume one half of a double opener.
    // Skip completed inner pairs and never use a literal or code delimiter.
    int open = close;
    while (open > 0) {
      const int end = QStringView(text).left(open).lastIndexOf(ch) + 1;
      if (!end)
        return false;
      open = end;
      while (open && text[open - 1] == ch && !literalMarkup(block, open - 1)) {
        if (end - open >= width)
          return false;
        --open;
      }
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
      // The IME leaves the insertion font on the last CJK character. Record
      // the closing glyph with its opener's style before the undo checkpoint.
      auto opener = c;
      opener.setPosition(start + width);
      const auto outside = opener.charFormat();
      c.insertText(QString(ch), outside);
      const int undoPos = c.position();
      c.beginEditBlock();
      c.setPosition(finish, QTextCursor::KeepAnchor);
      c.removeSelectedText();
      c.setPosition(start + width);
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
      }, ch == '_' ? Markdown::Effect::Underline : Markdown::Effect::Emphasis);
      for (const auto &[a, b] : ranges) {
        QTextCursor run(block);
        run.setPosition(a);
        run.setPosition(b, QTextCursor::KeepAnchor);
        run.mergeCharFormat(style);
      }
      c.clearSelection();
      c.endEditBlock();
      page->history.setUndoMarkup(start, undoPos, width);
      page->setTextCursor(c);
      page->setCurrentCharFormat(outside);
      page->ensureCursorVisible();
      return true;
    }
    return false;
  }
  static QRegularExpressionMatch blockPrefix(const QString &prefix) {
    static const QRegularExpression marker(
        QStringLiteral(R"(^(?:#{1,6}|>|---|(?:\x60{3}|~~~)(?<language>[\w+#.-]*)|(?<tabs>\t*)(?<mark>[-+*•●○◦▪■]|)") +
        ListMarkers::orderedPattern() + "))$");
    return marker.match(prefix);
  }
  static void applyListPrefix(QTextCursor &c, const QRegularExpressionMatch &match) {
    const auto marker = match.captured("mark");
    const auto format = ListMarkers::format(marker, match.capturedLength("tabs") + 1);
    const auto previous = c.block().previous();
    auto *list = previous.isValid() ? previous.textList() : nullptr;
    if (list && ListMarkers::sameStyle(list->format(), format) &&
        previous.blockFormat().marker() == QTextBlockFormat::MarkerType::NoMarker &&
        (marker.size() == 1 || ListMarkers::start(format) ==
         ListMarkers::start(list->format()) + ListMarkers::rank(list, previous) + 1))
      list->add(c.block());
    else
      c.createList(format);
  }
  bool typeBlockPrefix(QTextCursor c) {
    if (page->isReadOnly() || c.hasSelection() || !c.positionInBlock())
      return false;
    const auto first = c.document()->characterAt(c.block().position());
    if (!first.isLetterOrNumber() && !QStringLiteral("#>-+*`~\t(（•●○◦▪■").contains(first))
      return false;
    // The text to the right of the caret is the content, not part of the marker.
    if (first.isLetter() && (first.unicode() > 127 || c.positionInBlock() != 2))
      return false;
    const auto prefix = c.block().text().left(c.positionInBlock());
    const auto match = blockPrefix(prefix);
    if (!match.hasMatch() || !Markdown::bodyLine(c.block()) || Formatting::protectedBlocks(c))
      return false;
    for (int i = 0; i < prefix.size(); ++i)
      if (literalMarkup(c.block(), i))
        return false;
    const bool fence = match.hasCaptured("language");
    if (fence && (c.currentTable() || c.block().text().contains(QChar::ObjectReplacementCharacter)))
      return false;
    if (prefix == "---")
      return insertRule(c);
    const auto command=fence ? ParagraphEdit{} : prepareParagraph(c);
    if (c.isNull() || c.document()!=page->document() || inSource() ||
        c.block().text().left(c.positionInBlock())!=prefix) return false;
    const int undoPos = c.position();
    const auto input = fence ? Formatting::textInputFormat(page) : QTextCharFormat();
    const auto intent = page->inputRange.bind(Formatting::paragraphRange(c));
    c.beginEditBlock();
    c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
    c.removeSelectedText();
    if (match.hasCaptured("tabs")) {
      applyListPrefix(c, match);
      // setTextCursor asks Qt for cursorToX. Justified lines still refer to
      // the old glyphs until endEditBlock has invalidated the layout.
      c.endEditBlock();
      page->setTextCursor(c);
      syncListButtons();
    } else {
      if (fence && !c.atBlockEnd()) {
        // Convert the existing line instead of appending an empty code block.
        c.movePosition(QTextCursor::EndOfBlock);
        c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
      }
      Insertion insertion;
      if (prefix.startsWith('#'))
        changeHeading(c, prefix.size());
      else
        insertion=changeBlockStyle(c, fence, match.captured("language"), input);
      c.endEditBlock();
      if (prefix.startsWith('#'))
        finishHeading(c);
      else
        finishBlockStyle(c, fence, insertion);
    }
    page->history.setUndoMarkup(undoPos - prefix.size(), undoPos);
    finishParagraph(command);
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
    const auto command=prepareParagraph(c);
    if (c.isNull() || c.document()!=page->document() || inSource()) return false;
    const int undoStart = c.block().position();
    c.insertText("]");
    const int undoPos = c.position();
    const auto intent = page->inputRange.bind(Formatting::paragraphRange(c));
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
    page->history.setUndoMarkup(undoStart, undoPos);
    page->setTextCursor(c);
    applyListMarkerFonts(c.block());
    finishParagraph(command);
    taskSeparatorPending = true;
    return true;
  }
  bool typePunctuation(QChar ch) {
    auto c = page->textCursor();
    if (page->isReadOnly() || c.hasSelection() || Markdown::code(c.block()) ||
        Markdown::special(page->inputFormat()))
      return false;
    if (c.positionInBlock() && c.document()->characterAt(c.position() - 1) == '\\' &&
        !literalMarkup(c.block(), c.positionInBlock() - 1)) {
      auto input = page->inputFormat();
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
        !Markdown::bodyLine(c.block()) || Markdown::special(page->inputFormat()))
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
    Markdown::setHorizontalRule(rule);
    const auto intent = page->inputRange.bind(Formatting::paragraphRange(c));
    c.beginEditBlock();
    c.movePosition(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
    c.removeSelectedText();
    c.setBlockFormat(rule);
    c.insertBlock(body, QTextCharFormat());
    c.endEditBlock();
    page->history.setUndoMarkup(end - 3, end);
    page->setTextCursor(c);
    page->reflowLayout();
    page->ensureCursorVisible();
    return true;
  }
  static bool printableHead(QStringView text) {
    if (text.isEmpty()) return false;
    const auto first=text.front();
    if (!first.isHighSurrogate()) return first.isPrint();
    return text.size()>=2 && text[1].isLowSurrogate() &&
           QChar::isPrint(QChar::surrogateToUcs4(first,text[1]));
  }
  bool typeDelimiter(const QString &text) {
    if (page->textOnly() || editingFormula()) {
      delimiter.reset();
      return false;
    }
    if (delimiter && !delimiter->matches(page->textCursor(),text==u"`")) delimiter.reset();
    const bool afterTask = std::exchange(taskSeparatorPending, false);
    if (!delimiter && text.size() == 1 && TypingKernel::typed(text[0].unicode()) &&
        typePunctuation(text[0]))
      return true;
    if (!delimiter && text == " ") {
      const auto c = page->textCursor();
      if (typeBlockPrefix(c))
        return true;
      if (afterTask && !c.hasSelection() && c.currentList() && c.atBlockStart() &&
          c.blockFormat().marker() != QTextBlockFormat::MarkerType::NoMarker)
        return true;
    }
    if (!delimiter && text != "`" && text != "$")
      return text.startsWith('-') && typeHorizontalRule(text);
    auto c = page->textCursor();
    if (page->isReadOnly() || c.hasSelection() || !printableHead(text)) {
      delimiter.reset();
      return false;
    }
    const bool block = Markdown::code(c.block());
    // A cursor at an object boundary can still carry the image format
    // of its neighbour. Use the format that will own the next character.
    const auto input = page->inputFormat();
    const int column = c.positionInBlock();
    const int pending = delimiter ? delimiter->width : 0;
    const bool money = delimiter && delimiter->money;
    const bool spent = delimiter && !pending;
    auto original = delimiter ? std::move(delimiter->history) : UndoHistory::Suspended{};
    delimiter.reset();
    auto consume = [&] {
      c.setPosition(c.position() - pending, QTextCursor::KeepAnchor);
      page->history.applyText(c,{},[&]{ c.removeSelectedText(); });
      page->setTextCursor(c);
      // An incomplete delimiter is ordinary editable text. Once resolved,
      // neither cancelling nor undoing the object may bring it back.
      page->history.resumeInput(page, std::move(original));
    };
    const bool tick = text == "`";
    const bool dollar = text == "$";
    if (input.fontFixedPitch() && !block) {
      if (tick) {
        for (const auto &range : Formatting::inlineCodeRanges(c.block()))
          if (range.second == c.position()) {
            exitInlineCode();
            return true;
          }
      }
      return false;
    }
    const bool edge = MarkupKernel::fenceAtCaret(block, c.currentTable() != nullptr,
        c.atBlockEnd(), !block || !Markdown::sameCodeBlock(c.block(), c.block().next()));
    using namespace DelimiterKernel;
    const auto stage = money ? Stage::Money : pending == 1 ? Stage::Single :
                       pending >= 2 ? Stage::Double : Stage::Idle;
    const auto key = tick ? Key::Backtick : dollar ? Key::Dollar : Key::TextKey;
    const int opening = block ? bodyOwners.opening(c.block()) : 0;
    if (block && opening<3) return false;
    int slash = column;
    while (slash && c.document()->characterAt(c.block().position()+slash-1) == '\\' &&
           (block || !literalMarkup(c.block(),slash-1)))
      --slash;
    const auto requested = decide(stage, key, block, edge, !block && Markdown::special(input),
        (column-slash)%2, stage == Stage::Money && canInsertFormula(c));
    // Once the first two keys belong to this run the next key makes
    // a bare marker of width pending+1. It need not be materialized.
    const auto action = authorize(requested, block, block && requested == Action::Fence &&
        RawCode::FenceBoundary{pending+1,true}.closes(opening));
    if (action == Action::Literal) return false;
    if (action == Action::Inline) {
      auto format = input;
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
    if (action == Action::Math) {
      consume();
      page->setCurrentCharFormat(input);
      formulaPanel->open(c,true,dollar,dollar ? QStringLiteral("") : text,false,true,true);
      return true;
    }
    if (action == Action::Fence) {
      if (!block && c.atBlockEnd()) {
        const auto token = RawCode::FenceBoundary::read(c.block().text()+text);
        const auto peer = blockSummary.fencePeer(c.block(),token);
        if (peer.isValid()) {
          // A delimiter completing a source interval is literal input.
          // Creating a second empty code object here would emit two
          // closers on save. Defer the conversion until the caret leaves.
          c.beginEditBlock();
          c.insertText(text);
          // An explicit closing marker follows the preceding source line
          // immediately. A paragraph gap here would be a new code row.
          if (peer.position() < c.position() && Markdown::bodyLine(c.block().previous())) {
            QTextBlockFormat join;
            join.setProperty(BlockMeta::HardBreak,true);
            QTextCursor(c.block().previous()).mergeBlockFormat(join);
          }
          c.setBlockFormat(Markdown::SourceLines::format(
              c.blockFormat().boolProperty(BlockMeta::HardBreak)));
          c.endEditBlock();
          page->setTextCursor(c);
          pendingSourceLine = QTextCursor(c.block());
          pendingSourceLine.setKeepPositionOnInsert(true);
          return true;
        }
      }
      consume();
      if (block)
        exitCode(c.atBlockStart() && Markdown::sameCodeBlock(c.block(), c.block().previous()));
      else
        blockStyle(true);
      const auto at = page->textCursor();
      // The spent run belongs to the opener. A closing command moves
      // to another paragraph, where the next delimiter starts afresh.
      if (!block) delimiter = PendingDelimiter{at.document(),at.position(),0,false,{},
          at.blockFormat().property(BlockMeta::FenceOwner).toULongLong()};
      return true;
    }
    // The first delimiter is real text until the next keystroke resolves it.
    // Suppress the code editor's ordinary paired-backtick completion here.
    if (!spent && action == Action::Begin)
      original = page->history.suspend();
    if (!page->insertTextWithScriptFonts(text)) {
      page->history.applyText(c,text,[&]{ c.insertText(text,input); });
      page->setTextCursor(c);
    }
    delimiter = PendingDelimiter{page->document(), page->textCursor().position(),
        spent ? 0 : action == Action::Extend ? pending+1 : 1, dollar, std::move(original),
        c.blockFormat().property(BlockMeta::FenceOwner).toULongLong()};
    if (!block) {
      pendingSourceLine = QTextCursor(page->textCursor().block());
      pendingSourceLine.setKeepPositionOnInsert(true);
    }
    return true;
  }
  // Scan only the undispatched suffix. A word cannot activate a command
  // in its interior. The first space can end a prefix; later spaces in
  // that same word run cannot. See InputStream.exactly_once and seam.
  qsizetype inputRun(QStringView text, bool math) const {
    const auto cursor = math ? formulaPanel->input->inputCursor() : page->inputCursor();
    const bool code = !math && (Markdown::code(cursor.block()) || page->inputFormat().fontFixedPitch());
    bool inspectSpace = !math && !code;
    for (qsizetype i=0; i<text.size(); ++i) {
      const auto ch = text[i];
      bool space = false;
      if (inspectSpace && ch==u' ') {
        inspectSpace = false;
        space = (i==0 && taskSeparatorPending) ||
            (Markdown::bodyLine(cursor.block()) && !Markdown::special(page->inputFormat()) &&
             blockPrefix(cursor.block().text().left(cursor.positionInBlock()) + text.first(i).toString()).hasMatch());
      }
      const bool line = ch==u'\r' || ch==u'\n' || ch==QChar::LineSeparator || ch==QChar::ParagraphSeparator;
      if (!TypingKernel::splitUnit(ch.unicode(),math,code,TypingKernel::typed(ch.unicode()),space,line))
        continue;
      if (i) return i;
      return ch==u'\r' && text.size()>1 && text[1]==u'\n' ? 2 : 1;
    }
    return text.size();
  }
  bool commitMarkup(QObject *target, QInputMethodEvent *event) {
    const auto text = event->commitString();
    if (text.isEmpty()) return false;
    const bool math = target == formulaPanel->input;
    const auto cursor = math ? formulaPanel->input->inputCursor() : page->inputCursor();
    if (!TypingKernel::eligible(cursor.hasSelection(),page->isReadOnly(),
        !event->preeditString().isEmpty(),event->replacementLength() || event->replacementStart(),
        !math && (page->textOnly() || editingFormula()))) return false;
    if (text.size()>1) {
      const auto n = inputRun(text,math);
      if (n < text.size()) {
        // A dispatched segment is either one complete operator or a
        // maximal plain run. Never send the remainder to a new document.
        const QPointer<Editor> self(this);
        const QPointer<QTextDocument> document(page->document());
        qsizetype at=0, length=n;
        bool formula=math;
        while (true) {
          QInputMethodEvent part;
          part.setCommitString(text.sliced(at,length));
          QApplication::sendEvent(formula ? static_cast<QWidget *>(formulaPanel->input) : page, &part);
          at+=length;
          if (at==text.size() || !self || !document || page->document()!=document || inSource() || isReadOnly())
            break;
          formula=editingFormula();
          length=inputRun(QStringView(text).sliced(at),formula);
        }
        return true;
      }
    }
    if (math)
      return text == "$" && formulaPanel->input->closeDelimiter();
    return typeDelimiter(text);
  }
  void startReadings(const QTextCursor &selection, Readings::Action action) {
    if (!office->readingAction->isEnabled() || editingFormula() || !selection.hasSelection())
      return;
    readingEdit->finish();
    const auto previous = page->textCursor();
    const auto at = page->readingAnchor(selection);
    {
      const auto intent = page->inputRange.bind(selection);
      const auto local = page->history.expectReading(selection);
      if (!Readings::annotate(selection, WritingPage::readingLanguage(), action, WritingPage::readingCategories()))
        return;
    }
    page->history.setUndoSelection(previous.anchor(), previous.position(), at.position);
    page->finishLayout();
    page->restoreReading(at);
    page->viewport()->update();
    page->setFocus();
  }
  void setupReadings() {
    office->readingInput = readingEdit;
    office->readingFace = [this]() -> const Ruby::ReadingFace & { return readingEdit->readingFace(); };
    office->readingStyle = [this] { return readingEdit->styleText(); };
    office->setReadingStyle = [this](const QString &name, const QString &value) {
      readingEdit->setStyleValue(name, value);
      office->sync();
      syncTools();
    };
    connect(office->readingAction, &QAction::triggered, this, [this] {
      startReadings(page->textCursor(), Readings::Action::Add);
    });
    connect(office->autoReadingAction, &QAction::changed, this, [this] {
      page->automaticReading = office->autoReadingAction->isEnabled() && office->autoReadingAction->isChecked();
    });
    connect(office->autoReadingAction, &QAction::triggered, this, [this](bool enabled) {
      if (enabled && !readingEdit->active())
        page->setFocus();
    });
    page->readingMenu = [this](QMenu &menu, QPoint pos) {
      auto range = page->textCursor();
      if (!range.hasSelection())
        range = page->readingAt(pos);
      if (!range.hasSelection() || range.hasComplexSelection())
        return;
      auto *ruby = menu.addMenu(office->readingAction->icon(), "注音");
      ruby->addAction("自动创建注音", this, [this, range] {
        startReadings(range, Readings::Action::Replace);
      });
      ruby->addAction("清除注音", this, [this, range] {
        startReadings(range, Readings::Action::Clear);
      });
      ruby->addSeparator();
      ruby->addMenu(office->readingLanguage);
    };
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
  bool dismissMode() {
    if (office->paintingSelection())
      office->setPainter(nullptr);
    else if (readingEdit->active())
      readingEdit->finish(true);
    else if (page->automaticReading)
      office->autoReadingAction->setChecked(false);
    else if (dictionaryPanel && dictionaryPanel->active())
      office->dictionaryAction->setChecked(false);
    else if (office->closeSearch())
      return true;
    else if (manualReadOnly && page->isReadOnly() && office->files.readOnly->isEnabled())
      office->files.readOnly->trigger();
    else
      return false;
    return true;
  }
  bool eventFilter(QObject *object, QEvent *event) override {
    const auto type = event->type();
    if ((type == QEvent::InputMethod ||
         (type == QEvent::KeyPress && static_cast<QKeyEvent *>(event)->key() != Qt::Key_Control)) &&
        (object == page || object == source || (formulaPanel && object == formulaPanel->input)) &&
        !QApplication::mouseButtons())
      EditorInput::textPointer(static_cast<QAbstractScrollArea *>(object)->viewport());
    if (object == folderPane &&
        (event->type() == QEvent::ShowToParent || event->type() == QEvent::HideToParent))
      updateDocumentFrame();
    if (object == page->viewport() || object == source->viewport() ||
        (formulaPanel && object == formulaPanel->input->viewport())) {
      auto *view = static_cast<QWidget *>(object);
      if (middleZoom(view, event))
        return true;
      if (type == QEvent::Wheel && !static_cast<QWheelEvent *>(event)->buttons())
        EditorInput::textPointer(view);
    }
    if (object == page->viewport() || object == source->viewport()) {
      if (event->type() == QEvent::MouseButtonPress || event->type() == QEvent::MouseButtonDblClick) {
        const auto *mouse = static_cast<QMouseEvent *>(event);
        mouseOrigin.reset();
        clickPoint.reset();
        pressedReading = {};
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
            EditorInput::clickDistance((mouse->globalPosition() - *clickPoint).manhattanLength()))
          return true;
        clickPoint.reset();
      } else if (event->type() == QEvent::MouseButtonRelease) {
        const auto *mouse = static_cast<QMouseEvent *>(event);
        // A drag stays a drag even if the selection collapses again, or
        // another copy of the same URL lies under the release point.
        if (mouse->button() == Qt::LeftButton &&
            (!clickPoint || !EditorInput::clickDistance((mouse->globalPosition() - *clickPoint).manhattanLength()))) {
          pressedLink.clear();
          source->cancelLinkPress();
          if (!pressedReading.isNull()) {
            pressedReading = {};
            clickPoint.reset();
            return true;
          }
          if (!controlLink.href.isEmpty()) {
            controlLink = {};
            clickPoint.reset();
            return true;
          }
        }
        clickPoint.reset();
      }
      if (!pressedReading.isNull()) {
        if (type == QEvent::MouseMove) {
          if (static_cast<QMouseEvent *>(event)->buttons().testFlag(Qt::LeftButton))
            return true;
          pressedReading = {};
        }
        if (event->type() == QEvent::Wheel || event->type() == QEvent::Leave)
          clickPoint.reset();
        if (event->type() == QEvent::Hide || event->type() == QEvent::UngrabMouse)
          pressedReading = {};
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
        const bool reading = rich && mouse->modifiers() == Qt::NoModifier &&
                             !page->readingAt(mouse->position()).isNull();
        if (mouse->button() == Qt::LeftButton && (reading || (follow &&
            !(rich ? page->anchorAt(pos) : source->linkAt(pos).href).isEmpty()))) {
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
    // A scroll moves the painted thin caret as well as selection edges,
    // without emitting a cursor signal. Remember the current frame's ink.
    if (event->type() == QEvent::Paint && (blockCaret || object == page->viewport())) {
      const auto *painting = static_cast<QPaintEvent *>(event);
      if (object == page->viewport())
        updateCaret(page, painting);
      else if (object == source->viewport())
        updateCaret(source, painting);
      else if (formulaPanel && object == formulaPanel->input->viewport())
        updateCaret(formulaPanel->input, painting);
    }
    if ((object == page || object == source || object == outline) && event->type() == QEvent::KeyPress &&
        scrollDocument(static_cast<QKeyEvent *>(event), object))
      return true;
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
    if (dictionaryPanel && object == page->viewport() &&
        (event->type() == QEvent::Resize || event->type() == QEvent::Show)) {
      QTimer::singleShot(0, dictionaryPanel, [this] {
        if (dictionaryPanel)
          dictionaryPanel->place(false);
      });
    }
    if (formulaPanel && !formulaPanel->isHidden() && object == page->viewport()) {
      if (event->type() == QEvent::Resize)
        QTimer::singleShot(0, formulaPanel, &FormulaPanel::placeOnResize);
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
      if (target && mods == Qt::NoModifier && key->key() == Qt::Key_Escape)
        return key->isAutoRepeat() || dismissMode();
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
    if (object == page->viewport() && !office->paintingSelection() &&
        event->type() == QEvent::MouseButtonDblClick) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      if (mouse->button() != Qt::LeftButton || mouse->modifiers() != Qt::NoModifier)
        return false;
      auto c = page->objectAt(mouse->position().toPoint());
      if (!c.isNull()) {
        if (FormulaMeta::isFormula(c.charFormat())) {
          if (page->isReadOnly())
            return false;
          editFormula(c);
        } else {
          openImage(ImageFiles::original(c.charFormat().toImageFormat()));
        }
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
          // A task marker changes block structure independently of a
          // pending brush stroke. Keep both operations separately anchored.
          if (rich && contentDirty && office->paintingSelection() &&
              page->cursorForPosition(pos).blockFormat().marker() != QTextBlockFormat::MarkerType::NoMarker)
            flushContent();
          // Capture only the reading. The base remains ordinary editable text.
          if (rich && mouse->modifiers() == Qt::NoModifier)
            pressedReading = page->readingAt(mouse->position());
          if (!pressedReading.isNull()) {
            mouseOrigin.reset();
            pressedLink.clear();
            controlLink = {};
            return true;
          }
          pressedLink = rich && mouse->modifiers() == Qt::NoModifier && (page->linkPage || !linksRequireCtrl())
                            ? page->anchorAt(pos) : QString();
          controlLink = control ? target() : MarkdownSourceEdit::Link{};
          if (!controlLink.href.isEmpty())
            clickPoint = mouse->globalPosition();
          return !controlLink.href.isEmpty();
        }
        if (!pressedReading.isNull()) {
          auto pressed = std::exchange(pressedReading, {});
          if (rich && mouse->modifiers() == Qt::NoModifier &&
              pressed == page->readingAt(mouse->position())) {
            EditorInput::textPointer(page->viewport());
            readingEdit->start(pressed, mouse->position() + page->documentOffset());
          }
          return true;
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
      sourceLinkMenu(menu, contextEvent->pos());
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
      menu.addAction("全选", source, &MarkdownSourceEdit::selectAll);
      const auto image = imageFile(source->imageAt(contextEvent->pos()));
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
      menu.addAction("格式化为 Markdown", this, [this] { formatSourceAsMarkdown(); })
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
        source->pasteSelection(defaultPasteMode() != PasteMode::Plain);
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
    // A formula occupies one ordinary cursor step. Only explicit
    // activation (the double-click handler above) opens an existing one.
    if (key->key() != Qt::Key_Shift && key->key() != Qt::Key_CapsLock) {
      if (mods & (Qt::ControlModifier | Qt::AltModifier | Qt::MetaModifier))
        delimiter.reset();
      // A compose key can carry no text before the IME commits the word.
      else if (!key->text().isEmpty() && typeDelimiter(key->text()))
        return true;
    }
    if ((key->key() == Qt::Key_Return || key->key() == Qt::Key_Enter) && mods == Qt::ControlModifier)
      return page->navigateAfter(page->textCursor());
    return false;
  }

public:
  bool isReadOnly() const { return page->isReadOnly(); }
  QString readWindowStatus() const { return inSource() ? QStringLiteral("source") : page->readWindowStatus(); }
  void setReadOnly(bool on, bool manual = false) {
    manualReadOnly = on && manual;
    if (isReadOnly() == on)
      return;
    if (on)
      readingEdit->finish();
    if (!on && !page->wantsEditWindow())
      page->leaveReadWindow();
    page->setReadOnly(on);
    source->setReadOnly(on);
    if (formulaPanel) formulaPanel->setLocked(on);
    if (on) {
      // Qt's read-only preset only enables mouse selection.
      page->setTextInteractionFlags(page->textInteractionFlags() | Qt::TextSelectableByKeyboard);
      source->setTextInteractionFlags(source->textInteractionFlags() | Qt::TextSelectableByKeyboard);
    }
    if (on && !inSource() && qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_READ") == 1)
      page->enterReadWindow();
    lineEndings->setEnabled(!on);
    formatButton->setEnabled(!on);
    formatAll->setEnabled(!on);
    convertAll->setEnabled(!on);
    formatSelection->setEnabled(!on && source->textCursor().hasSelection());
    office->updateWriteAccess();
    page->history.changed();
    updateContext();
  }
  std::function<void(const QString &, const QString &)> edited;
  std::function<void()> touched, reverted;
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
    auto *reading = add("注音模式");
    auto *automatic = add("自动注音");
    reading->setObjectName("readingMode");
    automatic->setObjectName("automaticReadingMode");
    auto *dictionary = add("词典模式");
    dictionary->setObjectName("dictionaryModeIndicator");
    connect(dictionary, &QToolButton::clicked, this, [this] {
      if (office->dictionaryAction && office->dictionaryAction->isChecked())
        office->dictionaryAction->setChecked(false);
    });
    connect(office->dictionaryAction, &QAction::toggled, dictionary, [dictionary](bool on) {
      dictionary->setVisible(on);
    });
    connect(reading, &QToolButton::clicked, this, [this] { readingEdit->finish(true); });
    connect(automatic, &QToolButton::clicked, this, [this] { office->autoReadingAction->setChecked(false); });
    connect(office->autoReadingAction, &QAction::changed, automatic, [this, automatic] {
      automatic->setVisible(page->automaticReading);
    });
    readingEdit->modeChanged = [this, reading](bool active) {
      reading->setVisible(active);
      scheduleDictionary();
      office->sync();
      syncTools();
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
                       std::function<bool()> isAtlas, std::function<bool()> entryPrivate,
                       std::function<Office::FileResult(const Office::FileSearch &)> scan) {
    office->currentEntryId = [this, entryId] { return editingFormula() ? QString() : entryId(); };
    office->currentEntryName = std::move(entryName);
    office->currentIsAtlas = std::move(isAtlas);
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
      if (!rich.isEmpty() && normalized.isEmpty() &&
          importBody(&preview, normalized, rich, Formula::ReadMode::Preview))
        normalized = Markdown::write(&preview, false);
      preview.setPlainText(normalized);
    } else {
      importBody(&preview, normalized, rich, Formula::ReadMode::Preview);
    }
    if (query.prepare) return query.prepare(&preview);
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
    panel->insertLayout(0, header);
    return bar;
  }
  static void addSidebarTitle(QToolBar *bar, const QString &title) {
    auto *label = new QToolButton;
    label->setText(title);
    label->setToolButtonStyle(Qt::ToolButtonTextOnly);
    label->setAutoRaise(true);
    label->setFocusPolicy(Qt::NoFocus);
    label->setAttribute(Qt::WA_TransparentForMouseEvents);
    bar->addWidget(label);
  }
  void addExpansionOptions(QMenu *menu, const QString &key, bool initial,
                           const std::function<void(bool)> &apply, QToolBar *bar = nullptr) {
    for (bool open : {true, false}) {
      auto *action = menu->addAction(icon(open ? "M6 9l6-6 6 6M6 15l6 6 6-6" : "M6 3l6 6 6-6M6 21l6-6 6 6"),
                                     open ? "全部展开" : "全部折叠", menu, [apply, open] { apply(open); });
      if (bar) {
        bar->addAction(action);
        bar->widgetForAction(action)->setFixedSize(sidebarButtonSize);
      }
    }
    menu->addSeparator();
    auto *defaults = new QActionGroup(menu);
    for (bool open : {true, false}) {
      auto *action = menu->addAction(open ? "默认展开" : "默认折叠");
      defaults->addAction(action);
      action->setCheckable(true);
      action->setChecked(open == preferences().value(key, initial).toBool());
      connect(action, &QAction::triggered, menu, [key, open, apply] {
        preferences().setValue(key, open);
        apply(open);
      });
    }
  }
  static void addSidebarOptions(QToolBar *bar, QMenu *menu, const QString &name) {
    auto *more = new QToolButton;
    // A mathematical ellipsis forces a platform-wide font fallback on some desktops.
    more->setIcon(InterfaceIcon::svg(R"(<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 16 16" fill="currentColor">
      <circle cx="3" cy="8" r="1.3"/><circle cx="8" cy="8" r="1.3"/><circle cx="13" cy="8" r="1.3"/>
    </svg>)", 16));
    more->setIconSize(bar->iconSize());
    more->setFixedSize(sidebarButtonSize);
    more->setAccessibleName(name);
    more->setToolTip(name);
    more->setAutoRaise(true);
    connect(more, &QToolButton::clicked, menu, [menu, more] {
      menu->popup(more->mapToGlobal(QPoint(0, more->height())));
    });
    bar->addWidget(more);
  }
  void attachSearch(QWidget *pane, QMenu *options) {
    searchPane = pane;
    auto *bar = addSidebarHeader(qobject_cast<QVBoxLayout *>(pane->layout()), "关闭搜索",
                                 [pane] { pane->hide(); });
    addSidebarTitle(bar, "搜索");
    addSidebarOptions(bar, options, "搜索与索引选项");
    outlineSplit->insertWidget(1, pane);
    outlineSplit->setStretchFactor(1, 0);
    outlineSplit->setStretchFactor(2, 1);
  }
  int requestedSearchWidth() const {
    return searchPane && !searchPane->isHidden() ? searchWidth + 4 : 0;
  }
  void syncSearchLayout() {
    outlineSplit->setHandleWidth(outlineVisible() || requestedSearchWidth() ? 4 : 0);
    outlineWidthTimer.start(0);
  }
  std::function<void(bool)> outlineToggled;
  int requestedOutlineWidth() const {
    return outlineRequested ? qMax(navPane->minimumWidth(), savedOutlineWidth) + 4 : 0;
  }
  void applyOutlineWidth() {
    if (!outlineSplit || (!outlineVisible() && !requestedSearchWidth()))
      return;
    int total = outlineSplit->width();
    if (total <= 10)
      total = navPane->width() + pages->width();
    if (total <= 10)
      total = 1000;
    const int search = requestedSearchWidth() ? qMin(searchWidth, qMax(170, total - 180)) : 0;
    const int width = outlineVisible() ? qBound(80, savedOutlineWidth, qMax(80, total - search - 160)) : 0;
    QList<int> widths{width};
    if (searchPane)
      widths << search;
    widths << qMax(100, total - width - search);
    outlineSplit->setSizes(widths);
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
  void protectMarkdown(bool disabled) {
    QScopedValueRollback<bool> guard(loading, true);
    office->disableHtml(disabled);
    if (disabled || !standaloneFile)
      setPureMarkdownMode(disabled || preferences().value("pureMarkdown", false).toBool());
  }
  void setLinkPage(bool on) {
    page->linkPage = source->linkPage = on;
    if (!on && page->viewport()->cursor().shape() == Qt::PointingHandCursor)
      EditorInput::textPointer(page->viewport());
  }
  void watchFolderPane(QWidget *pane) {
    folderPane = pane;
    pane->installEventFilter(this);
  }
  void updateDocumentFrame() {
    // The splitter already draws the one separator next to a visible sidebar.
    const bool framed = standaloneFile && !outlineVisible() && (!folderPane || folderPane->isHidden());
    const int style = framed ? int(QFrame::StyledPanel) | QFrame::Sunken : QFrame::NoFrame;
    page->setStyleSheet(framed ? "QTextEdit { border: 1px solid #b4b4b4; }" : "");
    source->setStyleSheet(framed ? "QPlainTextEdit { border: 1px solid #b4b4b4; }" : "");
    page->setFrameStyle(style);
    source->setFrameStyle(style);
  }
  void setFileLayout(bool standalone) {
    standaloneFile = standalone;
    if (!standalone) fileMarkdownChoice.reset();
    updateDocumentFrame();
  }
  bool inSource() const { return pages->currentWidget() == source; }
  static SourceFormat::CursorMap searchText(const QString &markdown) {
    return buildMarkdownCursorMap(markdown, false, true);
  }
  bool scrollDocument(QKeyEvent *event, const QObject *receiver = nullptr) {
    const auto mods = event->modifiers() & ~Qt::KeypadModifier;
    // The outline and notebook trees share the page shortcuts, but own their arrows.
    const bool reading = (receiver == page && page->isReadOnly()) ||
                         (receiver == source && source->isReadOnly());
    QAbstractSlider::SliderAction action;
    if (EditorInput::scrollStep(event->key(), mods, reading)) {
      action = event->key() == Qt::Key_Up ? QAbstractSlider::SliderSingleStepSub
                                         : QAbstractSlider::SliderSingleStepAdd;
    } else if (mods == Qt::NoModifier) {
      switch (event->key()) {
      case Qt::Key_PageUp: action = QAbstractSlider::SliderPageStepSub; break;
      case Qt::Key_PageDown: action = QAbstractSlider::SliderPageStepAdd; break;
      case Qt::Key_Home: action = QAbstractSlider::SliderToMinimum; break;
      case Qt::Key_End: action = QAbstractSlider::SliderToMaximum; break;
      default: return false;
      }
    } else {
      return false;
    }
    (inSource() ? source->viewpoint() : page->viewpoint()).scrollBy(action);
    return true;
  }
  bool importWebPage(QUrl url, QString &error) {
    if (!isEnabled() || page->isReadOnly() || editingFormula()) {
      error = "请先选择可编辑的正文。";
      return false;
    }
    const bool raw = inSource();
    const ClipboardInput::Target bodyTarget(page);
    const ClipboardInput::Target sourceTarget(source);
    const QPointer<Editor> owner(this);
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
      QPointer<QProgressDialog> progress = new QProgressDialog("正在读取网页…", "取消", 0, 0, this);
      const auto cleanup = qScopeGuard([&] { delete progress.data(); });
      progress->setWindowModality(Qt::WindowModal);
      progress->setMinimumDuration(0);
      progress->setValue(0);
      connect(progress, &QProgressDialog::canceled, reply, &QNetworkReply::abort);
      connect(progress, &QObject::destroyed, reply, &QNetworkReply::abort);
      connect(reply, &QNetworkReply::readyRead, reply, [reply] {
        if (reply->bytesAvailable() > limit)
          reply->abort();
      });
      connect(reply, &QNetworkReply::finished, &loop, &QEventLoop::quit);
      QTimer::singleShot(30000, reply, &QNetworkReply::abort);
      if (!reply->isFinished())
        loop.exec();
      if (!progress || progress->wasCanceled()) {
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
    if (!owner || raw != inSource() || !(raw ? sourceTarget.current() : bodyTarget.current())) {
      error.clear();
      return false;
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
      Markdown::WebFormula math;
      if (!Markdown::WebCode::read(fragment,math.prepare(WritingPage::webImages(html)))) {
        error="无法确认网页中代码的位置，未修改文档。";
        return false;
      }
      Markdown::flattenNestedTables(&fragment);
      WritingPage::normalizeWebLinks(fragment, true);
      math.restore(fragment,page->document(),true);
      if (!page->preparePastedImages(sourceTarget, fragment)) {
        error.clear();
        return false;
      }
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
    updateDocumentFrame();
    if (outlineSplit)
      outlineSplit->setHandleWidth(visible || requestedSearchWidth() ? 4 : 0);
    if (visible || requestedSearchWidth())
      outlineWidthTimer.start(0);
    else
      outlineWidthTimer.stop();
  }
  QList<FlowToolBar *> toolbars() const { return office->toolbars(); }
  void syncToolbarChecks() { office->syncToolbarChecks(); }
  void refreshContext() { updateContext(); }
  explicit Editor() {
    outlineWidthTimer.setSingleShot(true);
    connect(&outlineWidthTimer, &QTimer::timeout, this, &Editor::applyOutlineWidth);
    page->pureMarkdown = preferences().value("pureMarkdown", false).toBool();
    if (qApp)
      qApp->setProperty("guidanceCodeFont", codeFontFamily());
    QFont codeFont = MarkdownSourceEdit::gridFont();
    sourceBaseSize = codeFont.pointSizeF() > 0 ? codeFont.pointSizeF() : 11.0;
    source->setFont(codeFont);
    source->setFrameShape(QFrame::NoFrame);
    source->document()->setDefaultFont(codeFont);
    refreshSourceHighlightFormats();
    source->setLineNumbersCurrentLineColor(QColor("#245da4"));
    source->highlighter()->setSourceContrast(true);
    source->setLineNumbersOtherLineColor(QColor("#505967"));
    source->setLineNumberEnabled(preferences().value("sourceLineNumbers", true).toBool());
    auto *layout = new QVBoxLayout(this);
    layout->setContentsMargins(0, 0, 0, 0);
    layout->setSpacing(0);
    tools->setIconSize({17, 17});
    tools->setToolButtonStyle(Qt::ToolButtonIconOnly);
    auto *bar = new FlowToolBar;
    bar->keepTogether();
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
    formatMenu->addSeparator();
    formatMenu->addAction(convertAll);
    connect(convertAll, &QAction::triggered, this, [this] {
      if (inSource())
        formatSourceAsMarkdown(true);
      else
        convertBody(true);
    });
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
    auto *extra = new FlowToolBar;
    extra->setIconSize(tools->iconSize());
    extraTools(extra);
    for (auto *context : {tableTools, codeTools, inlineTools}) {
      context->setToolButtonStyle(context == tableTools ? Qt::ToolButtonIconOnly
                                                       : Qt::ToolButtonTextOnly);
      context->hide();
    }
    source->bindFenceLookup([this](const QTextBlock &block) { return sourceHistory.sourceFence(block); });
    source->openImage = [this](const QString &name) { openImage(name); };
    source->clipboardMarkdown = [this](const MarkdownSourceEdit::PasteTarget &target,const QMimeData *mime) {
      return page->sourceClipboardMarkdown(target,mime);
    };
    source->codeSpanAt=[](const QTextBlock &row,int a,int z) {
      const auto text=row.text();
      if (!text.contains(u'`')) return false;
      const auto map=buildMarkdownCursorMap(text,true);
      for (const auto span:map.codeSpans) {
        if (span.first<0 || span.past<=span.first || span.past>text.size()) continue;
        int from=span.first;
        while (from<span.past && text.at(from)==u'`') ++from;
        const int past=span.past-(from-span.first);
        if (past>=from && ScopeKernel::inside(a,z,from,past)) return true;
      }
      return false;
    };
    page->zoomFragment = [this](QTextDocument *fragment) {
      applyDocumentZoom(currentZoomFactor(), fragment);
    };
    page->insertPicture = [this](QImage image) {
      formatting.insertPastedImage(image);
      page->reflowLayout();
    };
    page->editPicture = [this](const QTextCursor &target) {
      formatting.picture({}, target);
      page->reflowLayout();
    };
    page->afterInput = [this](const QTextBlock &block) {
      applyDefaultScriptFonts(false, block);
    };
    page->linkMenu = [this](QMenu &menu, int pos, const QString &href) {
      bodyLinkMenu(menu, pos, href);
    };
    page->formatAsMarkdown = [this] { convertBody(false); };
    page->pasteSourceRows = [this](const WritingPage::PasteTarget &grant,const QString &input,
                                   const QTextDocument *fragment) {
      return pasteSourceRows(grant,input,fragment);
    };
    office->convertAll = convertAll;
    page->history.branchChanged = [this] { sourceHistory.discardReloadRedo(); };
    sourceHistory.branchChanged = [this] { page->history.discardReloadRedo(); };
    sourceHistory.sourcePreedit = [this] { return source->deliveringPreedit(); };
    page->history.replayReload = sourceHistory.replayReload =
        [this](const UndoHistory::External &target, bool redo) { return replayReload(target, redo); };
    page->history.swapVersion = [this](const UndoHistory::Version &version, int anchor, int position) -> std::optional<UndoHistory::Version> {
      flushContent();
      const auto old = SourceEdit::Edit::version(committed);
      if (!replaceBody(version, anchor, position))
        return {};
      return old;
    };
    page->afterPaste = [this](Rendering::BlockRange rows) {
      QScopedValueRollback<bool> guard(page->history.automatic, true);
      auto *doc = page->document();
      const auto first = doc->findBlockByNumber(rows.first);
      if (!first.isValid() || rows.first >= rows.end) return;
      // A newly created table may already have unstyled cells from the
      // same input batch. Resolve the small row group containing the join.
      if (auto *table = QTextCursor(first).currentTable()) {
        const int row = table->cellAt(first.position()).row();
        const int from = row / Rendering::maxRunRows * Rendering::maxRunRows;
        const int to = qMin(table->rows(), from + Rendering::maxRunRows);
        applyDefaultScriptFonts(false, doc->findBlockByNumber(Rendering::rowBlock(table, from)),
                                qMax(rows.end, Rendering::rowBlock(table, to)));
      } else {
        applyDefaultScriptFonts(false, first, rows.end);
      }
      applyCodeFont(rows);
      normalizeBlockBackgrounds(rows);
      page->updateChineseIndents(rows);
      applyCodeHighlighting(false, {}, rows);
    };
    page->beforeUndoRedo = [this](bool redo) {
      settleProjection();
      return prepareReplayStop(redo);
    };
    page->afterUndoRedo = [this] {
      rememberReplayStop();
      QScopedValueRollback<bool> guard(page->history.automatic, true);
      if (page->finishLocalRestore()) {
        updateContext();
        return;
      }
      // A restored fragment can predate the current font settings.
      // Re-resolve just its rows, never the unaffected document between
      // two edits. Display zoom belongs exclusively to the projection.
      if (page->viewpoint().windowed()) {
        auto refresh = [&](Rendering::BlockRange rows) {
          if (rows.first < 0 || rows.first >= rows.end) return;
          const auto first = page->document()->findBlockByNumber(rows.first);
          if (!first.isValid()) return;
          applyDefaultScriptFonts(false, first, rows.end);
          applyCodeFont(rows);
          page->updateChineseIndents(rows);
        };
        const auto &ranges = page->history.restoredBlocks;
        if (ranges.isEmpty()) refresh(page->viewpoint().visibleBlocks());
        for (const auto &r : ranges) refresh({r.first, r.first+r.count});
      } else {
        applyDefaultScriptFonts(false);
        applyCodeFont();
        applyDocumentZoom(currentZoomFactor());
        page->updateChineseIndents();
      }
      page->reflowLayout();
      updateContext();
    };
    page->selectionIndex = &blockSummary;
    page->supportsWindow = [this] {
      // A hidden document may have completed its initial import while
      // layout signals were blocked. Establish its first usable snapshot.
      if (!blockSummary.current(page->document()))
        blockSummary.reset(page->document());
      return !blockSummary.any(Logical::Summary::NativeLayout);
    };
    page->bodyPoints = [this] { return headingSize(0); };
    page->restoreNativeZoom = [this] {
      auto scope = page->history.zoomScope();
      QScopedValueRollback<bool> guard(loading, true);
      applyBodyZoom(zoomSteps);
    };
    page->enforceListMarkerFonts = [this](QTextBlock block) { applyListMarkerFonts(block); };
    applyGlobal(true);
    auto *navLayout = new QVBoxLayout(navPane);
    navLayout->setContentsMargins(0, 0, 0, 0);
    navLayout->setSpacing(0);
    auto *navBar = addSidebarHeader(navLayout, "关闭大纲", [this] { outlineAction()->trigger(); });
    addSidebarTitle(navBar, "大纲");
    outline->setObjectName("headingOutline");
    outline->setFrameShape(QFrame::NoFrame);
    outline->installEventFilter(this);
    outline->setHeaderHidden(true);
    outline->setIndentation(16);
    outline->setUniformRowHeights(true);
    outline->setExpandsOnDoubleClick(false);
    outline->setAccessibleName("大纲");
    auto *options = new QMenu(navPane);
    addExpansionOptions(options, "outlineExpanded", true, [this](bool open) {
      if (open)
        outline->expandAll();
      else
        outline->collapseAll();
    }, navBar);
    addSidebarOptions(navBar, options, "大纲选项");
    outline->setContextMenuPolicy(Qt::CustomContextMenu);
    connect(outline, &QTreeWidget::customContextMenuRequested, options, [this, options](QPoint pos) {
      options->popup(outline->viewport()->mapToGlobal(pos));
    });
    navLayout->addWidget(outline, 1);
    navPane->setMinimumWidth(120);
    outlineSplit = new QSplitter(Qt::Horizontal);
    outlineSplit->setObjectName("outlineSplit");
    outlineSplit->setStyleSheet(
        "QSplitter#outlineSplit::handle:horizontal { background: palette(window); }");
    outlineSplit->setChildrenCollapsible(false);
    outlineSplit->setHandleWidth(4);
    outlineSplit->addWidget(navPane);
    outlineSplit->addWidget(pages);
    // The handle belongs to pages, so it follows the document when a panel is inserted.
    auto *edge = new QHBoxLayout(outlineSplit->handle(1));
    edge->setContentsMargins(0, 0, 0, 0);
    auto *rule = new QWidget;
    rule->setFixedWidth(1);
    rule->setStyleSheet("background: #b4b4b4;");
    rule->setAttribute(Qt::WA_TransparentForMouseEvents);
    edge->addWidget(rule, 0, Qt::AlignRight);
    outlineSplit->setStretchFactor(1, 1);
    outlineSplit->setSizes({180, 820});
    // Persist the user's drag, not a temporary constraint in a narrow window.
    connect(outlineSplit, &QSplitter::splitterMoved, this,
            [this](int, int) {
              if (requestedSearchWidth())
                searchWidth = qBound(170, searchPane->width(), 1200);
              if (navPane && navPane->isVisible() &&
                  navPane->width() >= 80) {
                savedOutlineWidth = navPane->width();
                preferences().setValue(outlineWidthKey(), savedOutlineWidth);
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
                      source->verticalScrollBar(), source->horizontalScrollBar()}) {
      connect(bar, &QScrollBar::valueChanged, this, [this] { office->showLinkLocation({}); });
    }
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
    unorderedList = tools->addAction(
        icon("M9 5h12M9 12h12M9 19h12M3 5h1M3 12h1M3 19h1"), "无序列表",
        this, [this] { list(preferences().value("list/bullet", "-").toString()); });
    orderedList = tools->addAction(
        icon("M10 6h11M10 17h11M3 4l2-1v6M3 15c1-3 6-1 3 2l-3 3h4"), "有序列表",
        this, [this] { list(preferences().value("list/number", "1.").toString()); });
    unorderedList->setCheckable(true);
    orderedList->setCheckable(true);
    auto listMenu = [this](QAction *action, const QString &key, const QStringList &choices) {
      auto *button = qobject_cast<QToolButton *>(tools->widgetForAction(action));
      auto *menu = new QMenu(button);
      auto *group = new QActionGroup(menu);
      for (const auto &choice : choices) {
        const auto marker = choice.section(' ', 0, 0);
        auto *option = menu->addAction(choice);
        option->setData(marker);
        option->setCheckable(true);
        group->addAction(option);
        connect(option, &QAction::triggered, this, [this, key, marker] {
          preferences().setValue(key, marker);
          list(marker, false);
        });
      }
      connect(menu, &QMenu::aboutToShow, menu, [this, group, key, choices] {
        const auto *current = page->textCursor().currentList();
        const auto fallback = preferences().value(key, choices.first().section(' ', 0, 0));
        for (auto *option : group->actions()) {
          const auto f = ListMarkers::format(option->data().toString(), current ? current->format().indent() : 1);
          option->setChecked(current ? ListMarkers::sameStyle(current->format(), f) : option->data() == fallback);
        }
      });
      button->setMenu(menu);
      button->setPopupMode(QToolButton::MenuButtonPopup);
    };
    listMenu(unorderedList, "list/bullet", {"-    ●  实心圆", "*    ○  空心圆", "+    ▪  方块"});
    listMenu(orderedList, "list/number", {"1.    2.    3.", "1)    2)    3)", "(1)    (2)    (3)",
        "1、  2、  3、", "1）  2）  3）", "（1） （2） （3）", "a.    b.    c.", "A.    B.    C.",
        "a)    b)    c)", "A)    B)    C)" });
    connect(page, &QTextEdit::textChanged, this, &Editor::syncListButtons);
    auto *undo = tools->addAction(
        icon("M4 11l5-5M4 11l5 5M4 11h11q6 0 6 7"), "撤销", this, [this] {
          if (readingEdit->stepHistory(false))
            return;
          if (editingFormula())
            formulaPanel->input->undo();
          else if (pages->currentWidget() == source)
            sourceHistory.step(source, false);
          else
            page->undoWithCursor();
        });
    auto *redo = tools->addAction(
        icon("M20 11l-5-5M20 11l-5 5M20 11H9q-6 0-6 7"), "重做", this, [this] {
          if (readingEdit->stepHistory(true))
            return;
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
      undo->setEnabled(!isReadOnly() && (active.canUndo() ||
          (readingEdit->active() && readingEdit->document()->isUndoAvailable())));
      redo->setEnabled(!isReadOnly() && (active.canRedo() ||
          (readingEdit->active() && readingEdit->document()->isRedoAvailable())));
    };
    connect(readingEdit, &QTextEdit::undoAvailable, this, syncHistory);
    connect(readingEdit, &QTextEdit::redoAvailable, this, syncHistory);
    // Navigation panes keep keyboard focus after selecting an entry. Text
    // fields still take precedence through Qt's ShortcutOverride event.
    undo->setShortcut(QKeySequence("Ctrl+Z"));
    redo->setShortcuts({QKeySequence("Ctrl+Y"), QKeySequence("Ctrl+Shift+Z")});
    page->history.changed = sourceHistory.changed = syncHistory;
    page->history.inputRuns = [this] { return bodyBaseline.visible.runs; };
    source->inputHistory = &sourceHistory;
    sourceHistory.authorText = page->history.authorText = [this](const QTextCursor &c, const QString &value,
                                                                 const UndoHistory::ProjectText &paint) {
      return authorText(c,value,paint);
    };
    page->history.inputRecorded = [this](const auto &receipt) { describeBodyInput(receipt); };
    page->history.gridRecorded = [this](auto runs, QTextTable *table, int row) {
      return describeGrid(std::move(runs), table, row);
    };
    page->history.markersRecorded = [this](auto runs, int first, int last) {
      return describeMarkers(std::move(runs), first, last);
    };
    sourceHistory.inputRuns = [this] { return sourceEdits.runs; };
    page->history.restoreInput = [this](const auto &runs) { bodyBaseline.visible.runs = runs; };
    page->history.inputBasis = [this](const SourceEdit::Version *published) -> std::optional<UndoHistory::InputBasis> {
      if (!bodyBasis || !bodyBasis->rich().isEmpty() || pendingSection || projectedDraft ||
          !sameSnapshot(bodyBasis->text(),markdown)) return {};
      if (published && (!published->rich().isEmpty() || !sameSnapshot(published->text(),markdown))) return {};
      return UndoHistory::InputBasis{*bodyBasis,bodyBaseline.visible.text};
    };
    page->history.resolveInput = [](const auto &basis, const auto &runs, std::optional<QString> &visible)
        -> std::optional<SourceEdit::Version> {
      const auto &old=basis.visible.get();
      QString next;
      const auto draft = recordedSpelling(basis.source.text(),int(old.size()),runs,old,&next);
      if (!draft) return {};
      SourceEdit::Document local;
      if (!SourceEdit::Edit::restore(local,basis.source) || !publishFrozen(local,draft)) return {};
      visible=std::move(next);
      return SourceEdit::Edit::version(local);
    };
    sourceHistory.restoreInput = [this](const auto &runs) { sourceEdits.runs = runs; };
    page->history.resolveCheckpoint = sourceHistory.resolveCheckpoint =
        [this](const Frozen &target, bool eligible) -> std::optional<UndoHistory::Endpoint> {
      if (eligible && !loading && bodyLoaded && sourceLoaded && !sourceChanged &&
          (inSource() ? page->history : sourceHistory).atCheckpoint(target)) {
        if (projectedDraft && pendingSection == target && sectionSpelling) return target;
        if (!projectedDraft && !inSource() && !pendingSection && sameSnapshot(target->origins.text, markdown) &&
            draft.returningTo(target, page->document(), source->document())) return target;
      }
      return materialize(target && target->cold ? target->restore() : target);
    };
    page->history.rejoined = sourceHistory.rejoined = [this](const Frozen &target) {
      // The active side just replayed the exact partner of the hidden
      // checkpoint. Neither side is saved. Keep both original input grants
      // and the frozen section instead of publishing an intermediate file.
      pairedHistory = {};
      if (!pendingSection) {
        sectionSpelling = draft.returnSection();
        beginSection(target);
      }
      if (!draft.restoreBaseline(page->document(), source->document(), markdown))
        draft.invalidate();
      contentDirty = true;
    };
    page->history.projectionReplayed = sourceHistory.projectionReplayed = [this](bool redo) {
      if (!replayingPair(inSource())) return;
      // When both views have edits since the last save, neither endpoint
      // is a published Version. Restore the exact surviving ranges for
      // this side alone. No source is published by the history replay.
      if (!redo && !pairedHistory.undone) {
        pairedHistory.undone = true;
        draft.reverse(pairedHistory.inverse);
        (inSource() ? sourceEdits.runs : bodyBaseline.visible.runs) = pairedHistory.beforeRuns;
      } else if (redo && pairedHistory.undone) {
        draft.accept();
        pairedHistory.undone = false;
        bodyBaseline.visible.runs = pairedHistory.bodyRuns;
        sourceEdits.runs = pairedHistory.rawRuns;
        sourceMatchesSnapshot = false;
        sourceChanged = false;
        projectedDraft = true;
      }
    };
    page->history.restored = sourceHistory.restored =
        [this](const UndoHistory::Version &saved, const std::optional<UndoHistory::Version> &geometryBase,
               const std::optional<QString> &recorded) {
      if (!contentDirty || loading)
        return;
      // A sparse, single-generation mirror can be reversed without
      // extracting either document. Leave the inactive history untouched
      // until the tab is actually requested. Redo can then cancel the work.
      if (replayingPair(inSource()) && !pairedHistory.undone && projectedDraft &&
          !pendingSection && !draft.changed() && draft.current(page->document(), source->document()) &&
          sameSnapshot(pairedHistory.baseline, markdown) && sameSnapshot(saved.text(), markdown) &&
          saved.rich().isEmpty() && html.isEmpty()) {
        pairedHistory.undone = true;
        draft.reverse(pairedHistory.inverse);
        if (inSource()) {
          resetSourceEdits(markdown);
          sourceMatchesSnapshot = true;
          sourceChanged = true;
        } else {
          bodyBaseline.visible.runs = {{0, 0, page->document()->characterCount()-1}};
          sourceMatchesSnapshot = false;
        }
        contentDirty = false;
        if (reverted) reverted();
        return;
      }
      pairedHistory = {};
      const bool staleBody = inSource() && (projectedDraft || !bodyRepresents(saved.text(), saved.rich()));
      // Undo may visit several saved versions before redo returns to
      // the one still displayed by the inactive peer. Identity is proved
      // by the serialized snapshot AND the untouched peer, never length.
      auto *raw = sourceLoaded ? source->document() : nullptr;
      const bool serialized = !pendingSection && !projectedDraft;
      const bool atPair = serialized && !sourceChanged && sameSnapshot(baselineMarkdown, markdown) &&
          sameSnapshot(sourceBaseline, markdown) && bodyBasis && sameSnapshot(bodyBasis->text(), markdown) &&
          (inSource() || sourceMatchesSnapshot);
      const bool same = sameSnapshot(saved.text(), markdown) && sameSnapshot(saved.rich(), html);
      const bool held = draft.holding();
      // An undo of the projection itself returns to the previous body.
      // Preserve the inactive unsaved source for redo, without granting
      // its row pairs to this earlier body or treating it as saved.
      const bool leftSection = !inSource() && same && projectedDraft && pendingSection &&
          sectionSpelling && sameSnapshot(pendingSection->origins.text, markdown) &&
          page->document()->characterCount()-1 == sectionSpelling->text.size() &&
          sourceHistory.atCheckpoint(pendingSection) && draft.leaveSection(pendingSection);
      std::optional<QString> resumed;
      if (leftSection) resumed = sectionSpelling->text;
      if (serialized && held && saved.rich().isEmpty() && baselineHtml.isEmpty() &&
          sameSnapshot(saved.text(), baselineMarkdown) && sameSnapshot(saved.text(), sourceBaseline))
        resumed = draft.resumeBaseline(inSource(), page->document(), raw, saved.text());
      const bool paired = (!leftSection && resumed) || (!held && atPair && same &&
          draft.restoreBaseline(page->document(), raw, markdown));
      if (!held && atPair && !same && html.isEmpty() && baselineHtml.isEmpty() && bodyBasis->rich().isEmpty())
        draft.holdBaseline(inSource(), markdown, bodyBaseline.visible.text);
      pendingSection.reset();
      sectionSpelling.reset();
      if (paired) sourceMatchesSnapshot = true;
      else if (leftSection) sourceMatchesSnapshot = false;
      else if (!serialized || !draft.holding()) draft.invalidate();
      projectedDraft = false;
      if (inSource())
        sourceChanged = staleBody;
      contentDirty = false;
      editedFences.clear();
      if (!inSource()) {
        // A column or row drag only changes CSS. Reuse visible units
        // across that change only from the exact published starting point.
        const auto &basis = serialized && geometryBase && sameSnapshot(geometryBase->text(), markdown) &&
            sameSnapshot(geometryBase->rich(), html) ? *geometryBase : saved;
        const bool reuse = bodyBasis && sameSnapshot(basis.text(), bodyBasis->text()) &&
            sameSnapshot(basis.rich(), bodyBasis->rich()) &&
            page->document()->characterCount()-1 == bodyBaseline.visible.text.size();
        const bool exact = recorded && recorded->size()==page->document()->characterCount()-1;
        deferBodyExport(resumed ? *resumed : exact ? *recorded : reuse ? bodyBaseline.visible.text : QString(), &saved);
      } else {
        const bool reuse = sameSnapshot(saved.text(), baselineMarkdown) &&
            sameSnapshot(saved.rich(), baselineHtml) &&
            source->document()->characterCount()-1 == sourceBaseline.size();
        resetSourceEdits(reuse ? sourceBaseline : sourceUnits());
      }
      if (saved.text() == markdown && saved.rich() == html) {
        if (reverted)
          reverted();
        return;
      }
      if (!SourceEdit::Edit::restore(committed, saved)) {
        contentDirty = true;
        return;
      }
      if (edited)
        edited(serializedText(markdown), html);
    };
    connect(pages, &QStackedWidget::currentChanged, this, syncHistory);
    connect(page, &QTextEdit::currentCharFormatChanged, this,
            &Editor::syncTools);
    connect(page, &QTextEdit::cursorPositionChanged, this, &Editor::syncTools);
    connect(page, &QTextEdit::cursorPositionChanged, this, &Editor::leaveSourceLine);
    connect(page, &QTextEdit::cursorPositionChanged, this, &Editor::leaveEditedFence);
    connect(page, &QTextEdit::cursorPositionChanged, this, [this] {
      if (!loading && !projectedStop.isNull() && page->textCursor().block()!=projectedStop.block())
        QTimer::singleShot(0,this,[this]{releaseCodeStop();});
    });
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
      projectedStop={};
      // Saving, switching entries and entering source mode all flush
      // explicitly. Do not serialize the entire document on typing pauses.
      clearZoomAnchor();
      if (!contentDirty && touched)
        touched();
      contentDirty = true;
    });
    connect(source, &QMarkdownTextEdit::urlClicked, this, [this](const QString &href) {
      if (activateLink)
        activateLink(href);
    });
    sourceHighlightTimer.setSingleShot(true);
    connect(&sourceHighlightTimer, &QTimer::timeout, this, &Editor::highlightSourceSlice);
    connect(source->document(), &QTextDocument::contentsChange, this, [this](int pos, int removed, int added) {
      if ((!removed && !added) || sourceHistory.sourcePreviewOnly(pos,removed,added))
        return;
      // Qt's syntax highlighter can change revision() without editing text.
      lastSwitch.reset();
      // Mirror local projections too, even while the source widget is hidden.
      outlinePair->checkRanks();
      const auto change = source->outlineIndex.change(source->document(), pos, added);
      if (stagedSource && !source->outlineIndex.canRestart(source->document())) {
        if (source->syntaxWindow()) {
          source->setSyntaxWindow(false);
          setNextSourceLine(source->document()->begin());
          sourceHighlightTimer.start(0);
        }
      } else if (source->syntaxWindow()) {
        source->invalidateSyntax();
      } else if (stagedSource) {
        // A new checkpoint makes old propagated states irrelevant.
        sourceHighlightTimer.stop();
        nextSourceLine = {};
        source->setSyntaxWindow(true);
      }
      const bool structure = change != Logical::SourceOutline::Change::None;
      if (structure) {
        cachedSourceHeadings.reset();
        if (change != Logical::SourceOutline::Change::Local || !trackHeading(true, pos, removed, added))
          outlinePair->ready = false;
      }
      if (loading || isReadOnly() || pages->currentWidget() != source)
        return;
      sourceMatchesSnapshot = false;
      if (structure)
        outlineTimer.start(120);
      const auto gap = sourceHistory.recordInput(source->inputRange, sourceEdits, pos, removed, added);
      if (!replayingPair(true)) {
        pairedHistory = {};
        draft.note(true, gap.before, gap.removed, gap.added, [&](int n) { return sourceHistory.previousSourceLine(n); });
      }
      clearZoomAnchor();
      if (!contentDirty && touched)
        touched();
      contentDirty = true;
      if (sourceHighlightTimer.isActive())
        sourceHighlightTimer.start(60);
    });
    connect(mode, &QToolButton::toggled, this, [this, mode, sourceControls](bool raw) {
      const bool replacing = loading;
      // A keyboard toggle and a non-focusing toolbar button can change
      // views before focus-out. Settle the old owner before projection.
      if (!replacing) {
        if (raw) page->settlePreedit();
        else source->settlePreedit();
      }
      if (!replacing && raw && editingFormula() && !finishFormula(true,false,false)) {
        QSignalBlocker guard(mode);
        mode->setChecked(false);
        return;
      }
      // One progress lifetime spans the whole transition, including work
      // before import and the mapping of logical endpoints after import.
      std::optional<DocumentProgress::Scope> switching;
      if (!replacing) {
        switching.emplace(raw ? "正在切换到源码…" : "正在切换到正文…", 100, this);
        if (markdown.size() >= 4*1024*1024 &&
            (contentDirty || (raw ? !sourceLoaded : !bodyLoaded || sourceChanged)))
          switching->beginLongTask();
      }
      const bool followFocus = !replacing && (raw ? Rendering::Viewpoint::focusVisible(*page)
                                                   : Rendering::Viewpoint::focusVisible(*source));
      const auto saved = replacing ? ViewPosition{} : viewPosition();
      const auto previous = std::exchange(lastSwitch, std::nullopt);
      if (!replacing && raw && indexedSource) {
        QScopedValueRollback<bool> guard(loading, true);
        switching->phase("正在载入源码…", 100, 5);
        showSourceText(markdown);
        switching->phase("正在关联大纲…", 100, 65);
        pairOutline();
      }
      int projected = !replacing ? projectDraft(raw) : -1;
      if (!replacing && !raw && projected < 0 && contentDirty && projectSourceSection(true))
        projected = projectDraft(false);
      const bool savedSource = !replacing && !raw && projected < 0 && contentDirty;
      if (!replacing && projected < 0)
        flushContent();
      if (savedSource && !sourceChanged)
        projected = projectDraft(false);
      const bool newPair = !replacing && projected < 0 &&
          (raw ? !sourceLoaded || !sourceMatchesSnapshot || !sameSnapshot(baselineMarkdown, markdown)
               : sourceChanged || !bodyLoaded);
      sourceControls->setVisible(raw);
      loading = true;
      mode->setToolTip(raw ? "返回排版" : "源码");
      QTextCursor reading;
      qreal readingY = saved.y;
      std::optional<int> readingX;
      bool start = SwitchKernel::atOrigin(!saved.top,!saved.left);
      if (!replacing) {
        const auto sourceText = raw || sourceChanged ? markdown : sourceBaseline;
        if (raw) {
          if (projected < 0) {
            if (!sourceLoaded) switching->phase("正在载入源码…", 100, 10);
            showSourceText(sourceText);
          }
          sourceVisited = true;
          if (!nextSourceLine.isNull()) sourceHighlightTimer.start(0);
        } else if (projected < 0 && (sourceChanged || !bodyLoaded)) {
          auto stack = page->history.take(page->textCursor(), bodyLoaded);
          render(&*switching);
          page->history.resume(page, std::move(stack), false);
          sourceChanged = false;
        }
        switching->phase("正在建立位置索引…", 100, 81);
        if (newPair && page->viewpoint().windowed() && markdown.size() >= WritingPage::windowThreshold &&
            sourceMatchesSnapshot && sameSnapshot(baselineMarkdown, markdown))
          prepareDraft();
        switching->phase("正在定位光标和选区…", 100, 89);
        auto *origin = raw ? page->document() : source->document();
        auto *target = raw ? source->document() : page->document();
        const int last = target->characterCount()-1;
        auto map = [&](int pos) {
          if (pos<0 || pos>=origin->characterCount()) return -1;
          QTextCursor from(origin);
          from.setPosition(pos);
          const int paired = pairedPoint(!raw, from);
          if (paired >= 0) return qMin(last, paired);
          // The live draft may be newer than the last committed Markdown.
          // Never consult the old snapshot for a missing draft position.
          if (projected >= 0) return -1;
          const auto &nav = navigationFor(sourceText);
          const int mapped = raw ? sourcePositionForPlain(nav.map, nav.toPlain(pos), sourceText.size())
                                 : nav.toBody(plainOffsetForSource(nav.map, pos));
          return qBound(0, mapped, last);
        };
        const bool returning = previous && previous->matches(raw,page->document(),source->document());
        const bool sameCursor = returning && saved.sameCursor(previous->after);
        int focus = sameCursor ? previous->before.position : projected >= 0 ? projected : map(saved.position);
        int anchor = sameCursor ? previous->before.anchor : saved.anchor == saved.position ? focus : map(saved.anchor);
        if (!sameCursor && saved.anchor != saved.position) {
          if (!saved.anchor) anchor = 0;
          if (!saved.position) focus = 0;
          if (saved.anchor == origin->characterCount()-1) anchor = last;
          if (saved.position == origin->characterCount()-1) focus = last;
        }
        focus=qBound(0,focus,last);
        anchor=anchor<0 ? focus : qMin(last,anchor);
        if (SwitchKernel::flipped(saved.anchor<saved.position,saved.position<saved.anchor,anchor,focus))
          qSwap(anchor,focus);
        QTextCursor cursor(target);
        cursor.setPosition(anchor);
        cursor.setPosition(focus, QTextCursor::KeepAnchor);
        const bool sameLine = previous && SwitchKernel::reuseEdge(returning,
            saved.first==previous->after.first,saved.top==previous->after.top,
            saved.left==previous->after.left,saved.y==previous->after.y);
        if (sameLine) {
          readingY = previous->before.y;
          readingX = previous->before.left;
          start = SwitchKernel::atOrigin(!previous->before.top,!previous->before.left);
        }
        const int edge = sameLine ? previous->before.first : start ? 0 :
                         saved.first == saved.position ? focus : map(saved.first);
        if (edge >= 0 && edge<=last) {
          reading = QTextCursor(target);
          reading.setPosition(edge);
        }
        // The hidden widget still has its old dimensions. Defer any
        // scrolling until the destination owns the active viewport.
        const auto landing = Rendering::Landing::Preserve;
        if (raw) Rendering::Viewpoint::locate(*source, cursor, landing);
        else Rendering::Viewpoint::locate(*page, cursor, landing);
      }
      if (switching) switching->phase("正在恢复视口…", 100, 96);
      pages->setCurrentWidget(raw ? static_cast<QWidget *>(source) : page);
      office->resetSearchTarget(false);
      applyCursorOptions();
      if (!replacing) {
        updateOutline();
        if (raw) startSourceWindow();
        if (!raw && projected >= 0 && !outlinePair->ready)
          pairOutline();
      }
      clearZoomAnchor();
      wheelDelta = 0;
      pinchAccumulator = 0;
      updateZoomLabel();
      office->setPlainEditing(raw);
      updateContext();
      setFocusProxy(pages->currentWidget());
      pages->currentWidget()->setFocus();
      if (!reading.isNull()) {
        if (start) {
          if (raw) source->viewpoint().scrollTo(0);
          else page->viewpoint().scrollTo(0);
        } else {
          alignToViewportTop(reading, readingY);
        }
        if (readingX)
          (raw ? source->viewpoint() : page->viewpoint()).scrollAcross(*readingX);
        else if (raw)
          source->viewpoint().alignReadingColumn(reading,source->contentOrigin().x());
      }
      if (!replacing && (followFocus || reading.isNull())) {
        if (raw) Rendering::Viewpoint::followFocus(*source);
        else Rendering::Viewpoint::followFocus(*page);
      }
      if (!reading.isNull())
        lastSwitch = SwitchPositions{page->document(),source->document(),page->document()->revision(),
                                     source->document()->revision(),saved,viewPosition()};
      loading = replacing;
      if (switching) switching->set(100);
      office->refreshCursorStatus();
      scheduleDictionary();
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
    longFences.windowed = [this] { return page->viewpoint().windowed(); };
    longFences.refreshRows = [this](int first, int end) {
      const auto rows = page->viewpoint().visibleBlocks();
      if (rows.first < end && first < rows.end)
        page->recoverWindow();
    };
    codeHighlightTimer.setSingleShot(true);
    connect(&codeHighlightTimer, &QTimer::timeout, this, [this] {
      if (!loading && pages->currentWidget() == page && !pendingCode.isEmpty()) {
        if (!page->viewpoint().windowed()) ++highlightGeneration;
        highlightChangedCode(std::exchange(pendingCode,{}));
      }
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
      // Keep overlapping brush strokes together. A disjoint stroke gets
      // its own serialization boundary so repeated tags cannot cause the
      // diff to jump across untouched characters between selections.
      const auto selection = page->textCursor();
      if (contentDirty && office->paintingSelection() && selection.hasSelection()) {
        const int start = selection.selectionStart(), end = selection.selectionEnd();
        const auto run = bodyBaseline.visible.runs.containing(start);
        if (run.length && end <= run.start + run.length)
          flushContent();
      }
      office->applyPainterSelection();
    };
    source->selectionFinished = [this] { finishCursorMove(mouseOrigin); };
    connect(outline, &QTreeWidget::itemClicked, this, jump);
    connect(outline, &QTreeWidget::itemActivated, this, jump);
    office->openFontOptions = [this] {
      const auto previousCodeFont = codeFontFamily();
      formatting.fonts([this] { office->refreshDefaultFonts(); },
                       [this, previousCodeFont] {
        // Saving a selection can still change the global monospace family.
        if (previousCodeFont != codeFontFamily() && source->font().family() != codeFontFamily())
          office->refreshDefaultFonts();
        else
          applyCodeFont();
      }, page->pureMarkdown);
      page->reflowLayout();
    };
    office->setMarginPreset = [this](int index) {
      preferences().setValue("editorMarginPreset", index);
      applyMarginPreset();
    };
    office->editMarginPresets = [this] { customizeMarginPresets(); };
    office->setFitLargeImages = [this](bool on) { page->setFitLargeImages(on); };
    office->reflowPage = [this] {
      page->reflowLayout();
      updateContext();
    };
    office->fontDefaultsChanged = [this] {
      applyGlobal();
      applyCodeFont();
      page->reflowLayout();
      readingEdit->refreshFont();
    };
    office->paragraphDefaultsChanged = [this] {
      page->paragraphDefault = office->paragraphDefault();
      page->reflowLayout();
    };
    office->prepareInsertion=[this] {
      return withActiveView([this](auto &control)->Office::FileInsertion {
        using View=std::remove_reference_t<decltype(control)>;
        const auto target=std::make_shared<ClipboardInput::Target<View>>(&control);
        if (!target->current()) return {};
        const QPointer<Editor> self(this);
        const QPointer<View> edit(&control);
        return [self,edit,target](const QString &name,const QString &content) {
          if (!self || !edit || !target->current() || edit->document()!=self->office->activeDocument()) return;
          if constexpr (std::is_same_v<View,WritingPage>)
            edit->insertDocument(*target,name,content);
          else
            edit->insertPlainText(content);
        };
      });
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
      if (readingEdit->active()) readingEdit->cut();
      else if (inSource()) source->cutSource();
      else if (editingFormula()) formulaPanel->input->cut();
      else page->cut();
    };
    office->copySelection = [this](std::optional<bool> rich) {
      if (readingEdit->active()) readingEdit->copy();
      else if (inSource()) source->copySelection(rich.value_or(preferences().value("copyRichByDefault", true).toBool()));
      else if (editingFormula()) formulaPanel->input->copy();
      else if (!rich) page->copy();
      else if (*rich) page->copyRich();
      else page->copyPlain();
    };
    office->pasteSelection = [this](PasteMode mode) {
      if (readingEdit->active()) readingEdit->paste();
      else if (inSource()) source->pasteSelection(mode != PasteMode::Plain);
      else if (editingFormula()) formulaPanel->input->paste();
      else page->pasteMime(QApplication::clipboard()->mimeData(), mode);
    };
    office->blockCursor = [this](bool on) {
      preferences().setValue("blockCursor", on);
      applyCursorOptions();
    };
    office->activeDocument = [this]() -> QTextDocument * {
      return withActiveView([](auto &view) { return view.document(); });
    };
    office->sourceOrigins = [this] {
      return inSource() && !editingFormula() ? &sourceHistory.origins : nullptr;
    };
    // Print the active Markdown even when the rendered pane has never
    // been opened or the user has unsaved source edits. No pane switch.
    office->sourceForExport = [this]() -> std::unique_ptr<QTextDocument> {
      if (!inSource())
        return {};
      auto copy = std::make_unique<QTextDocument>();
      copy->setUndoRedoEnabled(false);
      copy->setLayoutEnabled(false);
      importBody(copy.get(), sourceUnits(), {});
      spaceParagraphs(copy.get());
      normalizeHeadings(copy.get(), headingSize(0), 1.0, page->pureMarkdown);
      applyDocumentZoom(currentZoomFactor(), copy.get());
      return copy;
    };
    office->exportText = [this](bool md) {
      if (pages->currentWidget() == source)
        return serializedText(sourceUnits());
      return serializedText(md ? Markdown::write(page->document(), page->pureMarkdown)
                               : bodySpelling(page->document()));
    };
    office->sourceNonSpace = [this](const QTextDocument *doc, int first, int end) {
      return sourceHistory.sourceNonSpace(doc, first, end);
    };
    office->activeCursor = [this]() {
      return withActiveView([](auto &view) { return view.textCursor(); });
    };
    office->setActiveCursor = [this](const QTextCursor &cursor) {
      locateActive(cursor, Rendering::Landing::Reveal);
    };
    office->jumpActive = [this](const QTextCursor &cursor) {
      locateActive(cursor, Rendering::Landing::Center);
    };
    office->selectAllActive = [this] {
      if (readingEdit->active())
        readingEdit->selectAll();
      else if (editingFormula())
        formulaPanel->input->selectAll();
      else if (inSource())
        source->selectAll();
      else
        page->selectAllInContext();
    };
    office->focusActive = [this] {
      if (readingEdit->active())
        readingEdit->setFocus();
      else
        withActiveView([](auto &view) { view.setFocus(); });
    };
    office->setPureMarkdown = [this](bool on, bool userChoice) {
      if (page->pureMarkdown == on)
        return;
      if (!loading)
        flushContent();
      if (userChoice && !page->linkPage) {
        if (standaloneFile) {
          fileMarkdownChoice = on;
        } else {
          preferences().setValue("pureMarkdown", on);
        }
      }
      page->clearImageSelection();
      page->pureMarkdown = on;
      updateContext();
      page->viewport()->update();
      if (loading || page->linkPage)
        return;
      QScopedValueRollback<bool> guard(loading, true);
      // The source widget owns its selection and undo stack. A display
      // preference must never replace its text or reset its baseline.
      if (bodyLoaded && (!html.isEmpty() || markdown.contains('<')))
        refreshBody(page->textCursor().anchor(), page->textCursor().position());
      else if (bodyLoaded) {
        page->reflowLayout();
        deferBodyExport();
      }
    };
    office->build(layout, sourceControls, tools, extra, tableTools, codeTools, inlineTools,
                  mode, bar, [this](int level) { heading(level); });
    formulaPanel = new FormulaPanel(page, office->formulaToolbar());
    formulaPanel->setLocked(isReadOnly());
    dictionaryPanel = new DictionaryPanel(page, readingEdit, formulaPanel);
    // The dictionary and reading tables load on their first actual use.
    // An ordinary editor window must not instantiate the offline lexicons.
    dictionaryPanel->escapeRequested = [this] { dismissMode(); };
    dictionaryPanel->closeRequested = [this] {
      if (office->dictionaryAction->isChecked())
        office->dictionaryAction->setChecked(false);
    };
    dictionaryTimer.setSingleShot(true);
    dictionaryTimer.setInterval(0);
    connect(&dictionaryTimer, &QTimer::timeout, this, [this] { updateDictionary(); });
    connect(page, &QTextEdit::cursorPositionChanged, this, [this] {
      if (!loading)
        scheduleDictionary();
    });
    connect(page, &QTextEdit::selectionChanged, this, [this] { scheduleDictionary(); });
    connect(page, &QTextEdit::textChanged, this, [this] { scheduleDictionary(); });
    connect(office->dictionaryAction, &QAction::toggled, this, [this](bool on) {
      const bool restoreFocus = !on && dictionaryPanel->isAncestorOf(QApplication::focusWidget());
      dictionaryPanel->setMode(on);
      if (on) {
        dictionaryPanel->showPlaceholder();
        scheduleDictionary();
      } else {
        dictionaryTimer.stop();
        if (restoreFocus)
          page->setFocus();
      }
    });
    setupReadings();
    for (auto *group : {tableTools, codeTools, inlineTools, office->formulaToolbar()})
      group->attach(tools);
    formulaPanel->input->installEventFilter(this);
    formulaPanel->input->viewport()->installEventFilter(this);
    connect(page, &QTextEdit::cursorPositionChanged, this, [this] {
      if (blockCaret || !loading)
        updateCaret(page);
    });
    connect(page, &QTextEdit::selectionChanged, this, [this] { updateCaret(page); });
    // The body cursor does not move when the source pane is active.
    const auto refreshSourceStatus = [this] {
      if (!loading && inSource()) office->refreshCursorStatus();
    };
    connect(source, &QPlainTextEdit::selectionChanged, this, refreshSourceStatus);
    connect(source, &QPlainTextEdit::textChanged, this, refreshSourceStatus);
    connect(source, &QPlainTextEdit::cursorPositionChanged, this, refreshSourceStatus);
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
      delimiter.reset();
      applyCursorOptions();
    });
    connect(formulaPanel->input, &QPlainTextEdit::undoAvailable, this, syncHistory);
    connect(formulaPanel->input, &QPlainTextEdit::redoAvailable, this, syncHistory);
    formulaPanel->syncHistory = [this, syncHistory] {
      office->setPlainEditing(editingFormula() || pages->currentWidget() == source);
      syncHistory();
    };
    connect(page, &QTextEdit::selectionChanged, this, [this] {
      if (!editingFormula() || formulaPanel->publishing() || !page->textCursor().hasSelection())
        return;
      auto selection = page->textCursor();
      if (!finishFormula(true, false, false))
        selection.clearSelection();
      page->setTextCursor(selection);
    });
    formulaPanel->input->finish = [this](bool accept, bool before, bool paired) {
      return finishFormula(accept, before, true, paired);
    };
    connect(formulaPanel->download, &QToolButton::clicked, this, &Editor::downloadFormula);
    connect(page, &QTextEdit::cursorPositionChanged, this, [this] {
      taskSeparatorPending = false;
      if (!delimiter || (page->textCursor().position() == delimiter->end && !page->textCursor().hasSelection()))
        return;
      delimiter.reset();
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
  [[nodiscard]] SourceEdit::Version fileVersion() {
    if (contentDirty || editingFormula() || readingEdit->active())
      flushContent();
    const auto text = serializedText(markdown);
    if (sameSnapshot(text, markdown))
      return SourceEdit::Edit::version(committed);
    const auto version = SourceEdit::Edit::serialized(committed, text);
    Q_ASSERT_X(version, "File version", "Line ending conversion must preserve the published spelling");
    return version.value_or(SourceEdit::Edit::version(committed));
  }
  QString currentMarkdown() {
    if (contentDirty)
      flushContent();
    return serializedText(markdown);
  }
  QString lineEndingName() const { return lineEndings->currentText(); }
  bool hasPendingEdits() const { return contentDirty; }
  bool editingFormula() const { return formulaPanel && !formulaPanel->isHidden(); }
  bool editingInlineContent() const {
    if (editingFormula() || readingEdit->active())
      return true;
    const auto block = inSource() ? source->textCursor().block() : page->textCursor().block();
    return block.isValid() && !block.layout()->preeditAreaText().isEmpty();
  }
  QTextCursor editingCursor() const { return office->activeCursor(); }
  void setEditingCursor(const QTextCursor &cursor) { office->setActiveCursor(cursor); }
  void locateActive(const QTextCursor &target, Rendering::Landing landing = Rendering::Landing::Center) {
    withActiveView([&](auto &view) { Rendering::Viewpoint::locate(view, target, landing); });
  }
  bool stepHistory(bool redo) {
    if (isReadOnly() || editingFormula())
      return false;
    if (readingEdit->stepHistory(redo))
      return true;
    if (inSource())
      return sourceHistory.step(source, redo);
    return page->stepWithCursor(redo);
  }
private:
  // Splitting a styled run must leave both outside fragments intact.
  // Close the left wrapper and reopen the right wrapper inside the edit.
  std::optional<QString> inlineReplacement(qsizetype begin, qsizetype end, int first, int last,
                                           const QTextDocument *formatted=nullptr) const {
    const auto block = (formatted ? formatted : page->document())->findBlock(first);
    if (!block.isValid() || first >= last ||
        last >= block.position() + block.length() || Markdown::code(block))
      return {};
    const auto start = begin ? markdown.lastIndexOf('\n', begin - 1) + 1 : 0;
    const auto line = QStringView(markdown).sliced(start, end - start);
    if (line.contains('\n'))
      return {};
    static const QRegularExpression tokens(R"rx(\\.|</?span\b[^>]*>|<|[*_~]+)rx",
                                            QRegularExpression::CaseInsensitiveOption);
    QString open, close, left;
    auto matches = tokens.globalMatchView(line);
    while (matches.hasNext()) {
      const auto match = matches.next();
      const auto token = match.captured();
      if (token.startsWith('\\'))
        continue;
      if (token == "<")
        return {};
      if (token.compare(close, Qt::CaseInsensitive) == 0) {
        open.clear();
        close.clear();
      } else if (!open.isEmpty() || token.startsWith("</")) {
        return {};
      } else {
        open = token;
        close = token.startsWith('<') ? QStringLiteral("</span>") : token;
      }
      if (start + match.capturedEnd() <= begin)
        left = close;
    }
    QString result = left;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto part = it.fragment();
      const int from = qMax<int>(first, part.position());
      const int to = qMin<int>(last, part.position() + part.length());
      if (from >= to)
        continue;
      const auto f = part.charFormat();
      if (Markdown::special(f) || f.hasProperty(Ruby::Reading))
        return {};
      const auto span = Markdown::span(part, block.blockFormat().headingLevel() > 0,
                                       part.text().mid(from - part.position(), to - from), true);
      if (span.isEmpty())
        return {};
      result += span;
    }
    return result + open;
  }

  static QString encodeCellText(const QTextTableCell &cell, int at,
                                QStringView value, bool styledLiteral = false) {
    // GFM cells occupy one physical row. Preserve both real paragraphs
    // and soft breaks, and keep pasted literal syntax out of the lexer.
    // The candidate still has to reproduce the edited text and styles.
    int left = 0, right = int(value.size());
    if (styledLiteral) {
      while (left < right && value.at(left) == u' ') ++left;
      while (right > left && value.at(right-1) == u' ') --right;
    }
    QString safe;
    for (int i = 0; i < value.size(); ++i) {
      const QChar ch = value.at(i);
      if (ch == u'\n' || ch == QChar::LineSeparator)
        safe += ch == QChar::LineSeparator ? "<br/>" : "&#x2029;";
      // Protect authored whitespace and tabs against GFM padding removal.
      else if (ch.isSpace() && ch != u' ')
        safe += "&#" + QString::number(ch.unicode()) + ";";
      // The normal writer and literal source splice have already failed
      // before this last, styled-fragment fallback. Markdown can treat
      // backslash escapes next to ruby as the end of an emphasis span.
      else if (styledLiteral && ch == u'|' && i && i+1 < value.size() &&
               value.at(i-1).isLetterOrNumber() && value.at(i+1).isLetterOrNumber())
        safe += "\\|";
      else if (styledLiteral && (i < left || i >= right ||
                                 QStringView(u"\\|~_*`").contains(ch)))
        safe += "&#" + QString::number(ch.unicode()) + ";";
      // A text diff can split one cell around a surviving word. Only
      // the actual cell edges need protection from GFM padding removal.
      else if (ch == u' ' && (at+i == cell.firstPosition() ||
                               at+i+1 == cell.lastPosition())) safe += "&#32;";
      else if (ch == u':' && QStringView(value).mid(i,3) == u"://") safe += "&#58;";
      else if (ch == u'$') safe += "&#36;";
      else if (ch == u'[') safe += "&#91;";
      else if (ch == u']') safe += "&#93;";
      else if (ch == u'<') safe += "&lt;";
      else if (ch == u'>') safe += "&gt;";
      else if (ch == u'&') safe += "&amp;";
      else {
        if (QStringView(u"\\|~_*`").contains(ch)) safe += u'\\';
        safe += ch;
      }
    }
    return safe;
  }
  // Resolve hidden symbols at input. The two sides of a cell separator
  // have different owners even when Qt gives them one shared text unit.
  // A new item belongs to the preceding list, never to the next table.
  using BodyGap = SourceFormat::OriginRuns::Gap;
  using Written = SourceFormat::OriginRuns::Writeback;
  // Compute literal source from the immutable input and the retained
  // pieces. Only coordinates and line ownership come from the old view.
  // The destination widget has not received this operation yet.
  bool authorText(const QTextCursor &cursor, const QString &text, const UndoHistory::ProjectText &paint) {
    const bool raw = inSource();
    if (loading || isReadOnly() || cursor.isNull() || cursor.hasComplexSelection() ||
        cursor.document()!=(raw ? source->document() : page->document())) return false;
    auto &base = raw ? sourceEdits : bodyBaseline.visible;
    const auto row = cursor.document()->findBlock(cursor.selectionStart());
    if (!raw && (!bodyBasis || !sameSnapshot(bodyBasis->text(),markdown) || page->linkPage ||
        projectedDraft || pendingSection || !Markdown::verbatim(row) || cursor.currentTable() ||
        cursor.selectionEnd()>=row.position()+row.length())) return false;
    if (cursor.isNull() || !row.isValid() ||
        base.runs.covered()!=cursor.document()->characterCount()-1) return false;
    auto value = RawCode::normalized(text);
    value.replace(QChar::ParagraphSeparator,u'\n');
    const auto plan = SourceEdit::PlannedInput::prepare(base.runs.covered(),
        cursor.anchor(),cursor.position(),value.size());
    if (!plan || (!cursor.hasSelection() && value.isEmpty())) return false;
    const auto change = plan->change();
    RawCode::Closers closers;
    auto encode = [&](SourceFormat::OriginRuns &next) {
      if (raw) return true;
      const int rowLength = row.length()-1-change.removed+change.added;
      const auto gap = next.gapAt(change.after,int(base.text.size()));
      if (!gap || gap->start<row.position() || gap->length>row.position()+rowLength-gap->start)
        return false;
      const auto owner = bodyOwners.lineAt(gap->before);
      if (!owner || bool(owner->fence)!=Markdown::code(row) ||
          gap->before+gap->removed>owner->body.last ||
          owner->raw.last-owner->raw.first!=owner->body.last-owner->body.first ||
          gap->start-row.position()!=gap->before-owner->body.first ||
          row.position()+rowLength-(gap->start+gap->length)!=owner->body.last-gap->before-gap->removed)
        return false;
      const auto original=QStringView(base.text).sliced(owner->body.first,owner->body.last-owner->body.first);
      if (QStringView(markdown).mid(owner->raw.first,original.size())!=original) return false;
      if (!gap->length && !gap->removed) return true;
      const auto inserted = next.text(gap->start,gap->length);
      if (!inserted) return false;
      qint64 width = qAbs(owner->fence);
      if (owner->fence) {
        const auto rows = next.materialize(base.text,row.position(),rowLength);
        if (!rows) return false;
        for (auto part : QStringView(*rows).tokenize(u'\n')) {
          const auto token = RawCode::FenceBoundary::read(part);
          closers.include(token);
          width = token.enclosingWidth(owner->fence<0,width);
        }
      }
      auto written=spellVerbatim(*gap,*owner,*inserted,width,0,false,closers);
      return written && next.describe(*gap,int(base.text.size()),std::move(*written));
    };
    return SourceEdit::Edit::applyText(SourceEdit::Edit::Host{}, committed,base,*plan,std::move(value),encode,
        [&](SourceFormat::OriginRuns candidate) {
          auto &history = raw ? sourceHistory : page->history;
          if (history.projectInput(base,std::move(candidate),*plan,paint) &&
              (closers.widest[0] || closers.widest[1]))
            noteFenceDependency(row,closers);
        });
  }
  // Formatting a fence is an edit of its info field, never a replacement
  // of the displayed payload. Verify the entire claimed gap against the
  // previous body so this path cannot consume simultaneous text changes.
  std::optional<Written> writeFenceEffect(const BodyGap &g, const QTextBlock &first,
                                          const Logical::BodyOwners::Line &owner) const {
    if (!owner.fence || owner.openingEnd < 0 || g.length != g.removed || !Markdown::code(first) ||
        g.start-first.position() != g.before-owner.body.first) return {};
    const auto end = markdown.indexOf(u'\n',owner.openingEnd);
    if (end < 0) return {};
    const auto info = markdown.mid(owner.openingEnd,end-owner.openingEnd);
    const auto css = Markdown::fenceCss(first);
    if (css.isEmpty() && !Markdown::FenceStyle::find(info).hasMatch()) return {};
    const auto next = Markdown::FenceStyle::write(info,css);
    if (info == next) return {};
    const auto last = first.document()->findBlock(g.start+g.length);
    if (!Markdown::sameCodeBlock(first,last) ||
        EditHistory::captureUnits(first.document(),g.start,g.length) !=
            QStringView(bodyBaseline.visible.text).mid(g.before,g.removed)) return {};
    const auto cut = SourceEdit::RangeBuilder<>::middle(info,next);
    const int at = owner.openingEnd + cut.before;
    return Written{g.before,g.removed,g.length,at,at+int(cut.removed),next.mid(cut.after,cut.added)};
  }
  // The body interval and source interval were paired before this edit.
  // Empty and nonempty payloads have the same local coordinate system.
  std::optional<Written> writeVerbatim(const BodyGap &g, const QTextBlock &first,
                                        RawCode::Closers &closers) const {
    const auto owner = bodyOwners.lineAt(g.before);
    if (owner && owner->fence)
      if (auto effect = writeFenceEffect(g,first,*owner)) return effect;
    if (!owner || g.before+g.removed > owner->body.last ||
        owner->raw.last-owner->raw.first != owner->body.last-owner->body.first ||
        g.start-first.position() != g.before-owner->body.first ||
        !Markdown::verbatim(first) || bool(owner->fence)!=Markdown::code(first)) return {};
    const auto &original = bodyBaseline.visible.text;
    const auto old = QStringView(original).mid(owner->body.first,owner->body.last-owner->body.first);
    if (QStringView(markdown).mid(owner->raw.first,old.size())!=old) return {};
    const auto last = first.document()->findBlock(g.start+g.length);
    if (!last.isValid() || last.position()+last.length()-1-g.start-g.length !=
        owner->body.last-g.before-g.removed) return {};
    int trailing = 0;
    qint64 width = qAbs(owner->fence);
    bool leavesFence = false;
    for (auto row=first; row.isValid(); row=row.next()) {
      if (owner->fence) {
        if (!Markdown::sameCodeBlock(first,row)) {
          if (row!=last || row!=first.document()->lastBlock() || row.length()!=1 ||
              !Markdown::bodyLine(row) || owner->closingEnd<0 ||
              g.before+g.removed!=original.size() || !g.length) return {};
          leavesFence=true;
          break;
        }
        const auto delimiter = RawCode::FenceBoundary::read(row.text());
        closers.include(delimiter);
        width = delimiter.enclosingWidth(owner->fence<0,width);
      } else if (!Markdown::sourceLine(row)) {
        // Return can end a literal edit with a new empty body paragraph.
        // After a completed structural owner its separator is not code.
        if (row!=last || row!=first.document()->lastBlock() || row.length()!=1 ||
            !Markdown::bodyLine(row) || owner->raw.last!=markdown.size()) return {};
        const auto edge = row.previous();
        const auto peer = blockSummary.fencePeer(edge,RawCode::FenceBoundary::read(edge.text()));
        if (peer.isValid() && peer.position()<edge.position())
          trailing = Markdown::BlockBoundary::end(Markdown::BlockKind::Code).lineFeeds(1)-1;
      }
      if (row==last) break;
    }
    return spellVerbatim(g,*owner,EditHistory::captureUnits(first.document(),g.start,g.length),
                         width,trailing,leavesFence,closers);
  }
  std::optional<Written> spellVerbatim(const BodyGap &g,
      const Logical::BodyOwners::Line &owner, QString value,
      qint64 width,int trailing,bool leavesFence,RawCode::Closers &closers) const {
    const int from=owner.raw.first+(g.before-owner.body.first);
    if (leavesFence) {
      if (!value.endsWith(u'\n')) return {};
      value.chop(1);
    }
    if (trailing) value+=QString(trailing,u'\n');
    if (EditKernel::supplyLF(owner.implicit,!value.isEmpty())) value+=u'\n';
    Written written{g.before,g.removed,g.length,from,from+g.removed,std::move(value)};
    if (leavesFence) {
      const auto end=QStringView(markdown).sliced(owner.closingEnd);
      if (!end.trimmed().isEmpty()) return {};
      const auto boundary=Markdown::BlockBoundary::end(Markdown::BlockKind::Code);
      written.appendFeeds=qMax(0,boundary.lineFeeds(1)-int(end.count(u'\n')));
    }
    if (width>qAbs(owner.fence)) {
      written.openingEnd=owner.openingEnd;
      written.closingEnd=owner.closingEnd;
      written.requiredWidth=int(width);
      closers.include({owner.fence<0 ? -int(width) : int(width), true});
    }
    return written;
  }
  static int emphasis(const QTextCharFormat &f) {
    return int(f.fontWeight() >= QFont::Bold) | (int(f.fontItalic()) << 1) |
           (int(f.fontStrikeOut()) << 2) | (int(f.fontUnderline()) << 3);
  }
  static std::optional<QString> writtenInline(const QTextBlock &block, int first, int end,
                                               const QTextTableCell &cell, int ambient,
                                               bool protectEdges = false) {
    if (first < block.position() || end >= block.position()+block.length()) return {};
    QString result, run;
    int style = -1, pos = first;
    auto close = [&] {
      if (run.isEmpty()) return;
      if (cell.isValid()) {
        // Protect the edges of a logical style run. Qt may split the
        // same style into several fragments during IME or history replay.
        run = encodeCellText(cell, pos, run, protectEdges || style || ambient);
      }
      result += Markdown::wrapEmphasis(run, style & 1, style & 2, style & 4);
      run.clear();
    };
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto part = it.fragment();
      if (part.position() >= end) break;
      const int left = qMax(first, part.position());
      const int right = qMin(end, part.position()+part.length());
      if (right <= left) continue;
      const auto f = part.charFormat();
      if (Markdown::special(f) || f.hasProperty(Ruby::Reading) ||
          f.fontOverline() || (emphasis(f) & ambient) != ambient) return {};
      const auto text = part.text().mid(left-part.position(), right-left);
      const int local = emphasis(f) & ~ambient;
      if (local & 8) return {};
      if (local != style) { close(); style = local; pos = left; }
      if (!cell.isValid())
        for (const auto c : text)
          if (!c.isLetterOrNumber() && !c.isMark() && !c.isSurrogate() && c != u' ') return {};
      run += text;
    }
    close();
    return result;
  }
  bool describeGrid(SourceFormat::OriginRuns runs, QTextTable *table, int row) {
    if (!table || !bodyBasis || !sameSnapshot(bodyBasis->text(), markdown) || !html.isEmpty() ||
        page->pureMarkdown || page->linkPage || projectedDraft || pendingSection ||
        runs.covered() != page->document()->characterCount()-1) return false;
    const int anchor = table->firstPosition()-1;
    const auto unit = runs.containing(anchor);
    if (!unit.length) return false;
    const int original = unit.original+anchor-unit.start;
    const auto grid = bodyOwners.frame(original, *table);
    if (!grid) return false;
    const auto prior = runs.annotationAt(anchor);
    if (prior && prior->last != grid->start) return false;
    const int first = prior ? prior->first : TableCss::attached(markdown, grid->start).first;
    const auto css = prior ? prior->source : markdown.mid(first, grid->start-first);
    auto next = TableCss::resize(css, grid->ordinal, table, row);
    if (!runs.annotate(markdown, anchor, original, Written{original, 0, 0, first, grid->start, std::move(next)}))
      return false;
    bodyBaseline.visible.runs = std::move(runs);
    return true;
  }
  bool describeMarkers(SourceFormat::OriginRuns runs, int first, int last) {
    auto &base = bodyBaseline.visible;
    const auto *doc = page->document();
    if (!bodyBasis || !sameSnapshot(bodyBasis->text(), markdown) || !html.isEmpty() ||
        page->linkPage || projectedDraft || pendingSection || runs.covered() != doc->characterCount()-1)
      return false;
    using Mark = QTextBlockFormat::MarkerType;
    static const QRegularExpression task(R"(^[ \t]*(?:[-+*]|\d{1,9}[.)])[ \t]+\[([ xX])\](?:[ \t]+|$))");
    auto line = doc->findBlock(first);
    if (!line.isValid()) return false;
    for (; line.isValid() && line.position() <= last; line = line.next()) {
      if (!line.textList() || line.blockFormat().marker() == Mark::NoMarker) return false;
      const int end = line.position()+line.length()-1;
      const auto after = runs.containing(end);
      const int boundary = end == runs.covered() ? int(base.text.size())
          : after.length ? after.original+end-after.start : -1;
      const auto owner = bodyOwners.item(boundary);
      if (!owner) return false;
      const auto match = task.matchView(QStringView(markdown).sliced(owner->first, owner->last-owner->first));
      if (!match.hasMatch()) return false;
      const int at = owner->first+int(match.capturedStart(1));
      const int anchor = line.position() < runs.covered() ? line.position() : end-1;
      if (anchor < 0) return false;
      const auto unit = runs.containing(anchor);
      if (!unit.length) return false;
      const int original = unit.original+anchor-unit.start;
      const auto mark = line.blockFormat().marker() == Mark::Unchecked ? u' ' :
          markdown.at(at) == u'X' ? u'X' : u'x';
      if (!runs.annotate(markdown, anchor, original, Written{original, 0, 0, at, at+1, QString(mark)})) return false;
    }
    base.runs = std::move(runs);
    return true;
  }
  std::optional<Written> writeSibling(const BodyGap &g, const QTextBlock &previous) const {
    const auto owner = bodyOwners.item(g.before);
    if (!owner || !previous.textList() || previous.position()+previous.length()-1 != g.start) return {};
    const auto line = markdown.mid(owner->first, owner->last-owner->first);
    static const QRegularExpression list(
        QStringLiteral(R"(^([ \t]*)([-+*]|)") + ListMarkers::orderedPattern() +
        QStringLiteral(R"()([ \t]+)(?:\[[xX ]\]([ \t]+))?)"));
    const auto prefix = list.match(line);
    if (!prefix.hasMatch() || buildMarkdownCursorMap(line).plain != previous.text()) return {};
    QString output;
    const int end = g.start+g.length;
    int pos = g.start;
    for (auto b = previous.next(); pos < end; b = b.next()) {
      if (!b.isValid() || b.textList() != previous.textList() ||
          b.position() != pos+1 || b.position()+b.length()-1 > end) return {};
      const auto payload = writtenInline(b, b.position(), b.position()+b.length()-1, {}, 0);
      if (!payload) return {};
      auto marker = prefix.captured(2);
      if (marker.size()>1) {
        const auto number=Markdown::BlockWriter::orderedToken(b);
        if (number.isEmpty()) return {};
        marker=number;
      }
      output += u'\n' + prefix.captured(1) + marker + prefix.captured(3);
      using Marker = QTextBlockFormat::MarkerType;
      const auto state = b.blockFormat().marker();
      if (state != Marker::NoMarker)
        output += (state == Marker::Checked ? "[x]" : "[ ]") +
                  (prefix.hasCaptured(4) ? prefix.captured(4) : QStringLiteral(" "));
      output += *payload;
      pos = b.position()+b.length()-1;
    }
    return Written{g.before, 0, g.length, owner->last, owner->last, std::move(output)};
  }
  static std::optional<QByteArray> parseCellStyles(const QString &source, QStringView expected) {
    QTextDocument parsed;
    parsed.setUndoRedoEnabled(false);
    parsed.setLayoutEnabled(false);
    Markdown::read(&parsed, QStringLiteral("| a | b |\n|---|---|\n| ") + source + " | c |");
    const auto grids = Markdown::tables(&parsed);
    if (grids.size() != 1 || grids.first()->columns() != 2 || grids.first()->rows() != 2) return {};
    const auto cell = grids.first()->cellAt(1, 0);
    const auto b = cell.firstCursorPosition().block();
    if (b != cell.lastCursorPosition().block() || b.text() != expected) return {};
    const auto styles = draftStyles(b);
    if (styles.size() != expected.size()) return {};
    return styles;
  }
  static bool stripCellStrike(MarkdownCursorMap &map, QStringView expected) {
    if (!map.plain.contains(u'~')) return false;
    MarkdownCursorMap stripped;
    stripped.compounds = map.compounds;
    int delimiter = 0;
    for (int i = 0; i < map.plain.size(); ++i) {
      if (map.plain.at(i) == u'~' && map.at(i).first == map.at(i).last) {
        int width = 1;
        while (i+width < map.plain.size() && map.plain.at(i+width) == u'~' &&
               map.sourceStart.at(i+width) == map.sourceStart.at(i)+width) ++width;
        if (width > 2 || (delimiter && delimiter != width)) return false;
        delimiter = delimiter ? 0 : width;
        i += width-1;
      } else {
        stripped.plain += map.plain.at(i);
        stripped.sourceStart.append(map.sourceStart.at(i));
      }
    }
    if (delimiter || !expected.startsWith(stripped.plain)) return false;
    map = std::move(stripped);
    return true;
  }
  std::optional<Written> writeCell(const BodyGap &g, const QTextBlock &block, QTextTable *table) const {
    const auto &base = bodyBaseline.visible;
    const auto cell = table->cellAt(g.start);
    const auto owner = bodyOwners.cell(markdown, base, *table, cell);
    if (!owner || cell.firstPosition() != block.position() ||
        cell.lastPosition() != block.position()+block.length()-1) return {};
    const int begin = base.original(cell.firstPosition()-1)+1, end = base.original(cell.lastPosition());
    if (begin <= 0 || end < begin || end > base.text.size() ||
        g.before < begin || g.before+g.removed > end) return {};
    const auto original = markdown.mid(owner->first, owner->last-owner->first);
    const auto before = QStringView(base.text).sliced(begin, end-begin);
    MarkdownCursorMap map;
    if (original == before) {
      map.plain = original;
      map.sourceStart.reserve(original.size());
      for (int i = 0; i < original.size(); ++i) map.sourceStart.append(i);
    } else {
      map = buildMarkdownCursorMap(original, false, false, true);
      if (map.plain != before && (!stripCellStrike(map, before) || map.plain != before)) return {};
    }
    const int offset = g.before-begin, limit = offset+g.removed;
    // A source token is indivisible. In particular an escaped pipe owns
    // its backslash, and both UTF-16 units of a decoded entity own one token.
    auto tokenStart = [&](int pos) {
      return pos == map.plain.size() ? int(original.size()) : map.at(pos).first;
    };
    auto tokenEnd = [&](int pos) { return pos ? map.at(pos-1).last+1 : 0; };
    if (!bodyOwners.objectColumns(map,original,begin)) return {};
    const auto cut=map.replacement(offset,g.removed,int(original.size()));
    if (!cut) return {};
    const int left=cut->low, right=cut->high, past=cut->past;
    int at=cut->first;
    int ambient = 0;
    if (original != before) {
      // The same delimiter can mean underline, emphasis or literal text
      // depending on parser context. Read the original cell's logical
      // style instead of assigning a meaning to the punctuation.
      const auto styles = parseCellStyles(original, before);
      if (!styles) return {};
      const auto inherited = [&](int i) { return i < 0 || i >= styles->size() ? 0 : int(styles->at(i)); };
      if (g.removed) {
        ambient = inherited(offset);
        for (int p = offset+1; p < limit; ++p)
          if (tokenEnd(p) != tokenStart(p) || inherited(p) != ambient) return {};
      } else {
        const int l = inherited(offset-1), r = inherited(offset);
        const auto live = draftStyles(block);
        if (live.size() != block.length()-1 || g.start >= cell.lastPosition()) return {};
        const int incoming = int(live.at(g.start-block.position()));
        if (l != r && (incoming == r || ((incoming & r) == r && (incoming & l) != l))) at = right;
        ambient = at == right && (at != left || !offset) ? r : l;
      }
    }
    auto payload = writtenInline(block, g.start, g.start+g.length, cell, ambient);
    if (!payload || (payload->isEmpty() && !g.removed)) return {};
    const int consumed = g.removed ? past-at : 0;
    // An insertion can turn *unmodified* literal punctuation into markup.
    // Check the complete local projection, including earlier authored gaps,
    // before binding the spelling. Do not consult surrounding rows.
    const bool sensitive = original.contains(u'_') || original.contains(u'*') ||
        original.contains(u'~') || original.contains(u'[') || original.contains(u'\x60');
    if (sensitive) {
      if (!g.length) return {};
      const auto live = draftStyles(block);
      auto equivalent = [&] {
        SourceEdit::RangeBuilder<> updated(original);
        int p = cell.firstPosition();
        while (p < cell.lastPosition()) {
          const auto r = base.runs.containing(p);
          if (r.length) {
            p = r.start+r.length;
            continue;
          }
          const auto part = base.runs.gapAt(p, int(base.text.size()));
          if (!part || !part->length || part->start != p || p+part->length > cell.lastPosition())
            return false;
          if (part->start == g.start) {
            if (!updated.replace(at, consumed, *payload)) return false;
          } else {
            const auto *w = base.runs.description(*part);
            if (!w || w->first < owner->first || w->last > owner->last ||
                !updated.replace(w->first-owner->first, w->last-w->first, w->source)) return false;
          }
          p += part->length;
        }
        const auto candidate = std::move(updated).commit();
        return candidate && parseCellStyles(*candidate, block.text()) == live;
      };
      if (!equivalent()) {
        payload = writtenInline(block, g.start, g.start+g.length, cell, ambient, true);
        if (!payload || !equivalent()) return {};
      }
    }
    at += owner->first;
    return Written{g.before, g.removed, g.length, at, at+consumed, std::move(*payload)};
  }
  // Delimiter roles can change when either neighbouring character changes.
  // If a splice cannot preserve them, spell the *same cell* from its logical
  // runs. Only one gap may own this spelling. Other cells, row padding,
  // formula sources and table separators never enter the replacement.
  std::optional<Written> writeCellRuns(const BodyGap &g, const QTextTable &grid,
                                       const QTextTableCell &cell) const {
    const auto &base = bodyBaseline.visible;
    const auto block = cell.firstCursorPosition().block();
    if (!page->pureMarkdown || block != cell.lastCursorPosition().block() || Markdown::code(block)) return {};
    const auto owner = bodyOwners.cell(markdown, base, grid, cell);
    if (!owner) return {};
    const int first = cell.firstPosition(), last = cell.lastPosition();
    const auto left = base.runs.containing(first-1), right = base.runs.containing(last);
    if (!left.length || !right.length || left.start+left.length < g.start || right.start > g.start+g.length ||
        left.original+g.start-left.start != g.before ||
        right.original+g.start+g.length-right.start != g.before+g.removed) return {};
    const auto live = block.text();
    const auto styles = draftStyles(block);
    if (styles.size() != live.size()) return {};
    QString next;
    for (int a = 0; a < live.size();) {
      const auto mask = styles.at(a);
      QString part;
      do {
        const QChar ch = live.at(a++);
        if (ch.isLetterOrNumber() || ch.isMark() || ch.isSurrogate()) part += ch;
        else part += "&#" + QString::number(ch.unicode()) + ";";
      } while (a < live.size() && styles.at(a) == mask);
      part = Markdown::wrapEmphasis(part, mask & 1, mask & 2, mask & 4);
      if (mask & 8) part = u'_' + part + u'_';
      // Separate crossing delimiter runs without introducing a visible
      // space. The normal Markdown writer uses this same boundary.
      if (!next.isEmpty()) next += "<!---->";
      next += part;
    }
    if (parseCellStyles(next, live) != styles) return {};
    const auto old = QStringView(markdown).sliced(owner->first, owner->last-owner->first);
    int prefix = 0, suffix = 0;
    const int limit = int(qMin(old.size(), next.size()));
    while (prefix < limit && old.at(prefix) == next.at(prefix)) ++prefix;
    if (prefix && old.at(prefix-1).isHighSurrogate()) --prefix;
    while (suffix < limit-prefix && old.at(old.size()-suffix-1) == next.at(next.size()-suffix-1)) ++suffix;
    if (suffix && old.at(old.size()-suffix).isLowSurrogate()) --suffix;
    return Written{g.before, g.removed, g.length, owner->first+prefix, owner->last-suffix,
                   next.mid(prefix, next.size()-prefix-suffix)};
  }
  // Body and list input use the same occurrence binding. The author owns
  // a run of literal characters, never the surrounding block markers. The
  // spelling is fixed before the receipt enters history. Saving a list
  // edit must not re-import every unrelated table in the file.
  std::optional<Written> writeParagraph(const BodyGap &g, const QTextBlock &block) {
    const auto &base = bodyBaseline.visible;
    if (!block.isValid() || g.start < block.position() || g.start+g.length >= block.position()+block.length() ||
        QTextCursor(block).currentFrame() != block.document()->rootFrame() || Markdown::verbatim(block)) return {};
    const int last = block.position()+block.length()-1;
    const int end = last == base.runs.covered() ? int(base.text.size()) : base.original(last);
    const int start = block.position() ? base.original(block.position()-1)+1 : 0;
    if (start < 0 || (block.position() && !start) || start > g.before || end < g.before+g.removed ||
        end > base.text.size()) return {};
    const auto line = bodyOwners.lineAt(g.before);
    // A retained offset inside a fence is a payload offset. It cannot
    // authorize the same offset in an ordinary paragraph after removal.
    if (line && line->fence) return {};
    auto owner = block.textList() ? bodyOwners.item(end) : std::optional<Logical::BodyOwners::Slice>{};
    if (!owner && line && line->body.first == start && line->body.last == end) owner = line->raw;
    if (!owner || owner->last <= owner->first) return {};
    const auto old = QStringView(base.text).sliced(start, end-start);
    const auto raw = markdown.mid(owner->first, owner->last-owner->first);
    // Typing the first payload after creating a list leaves no old
    // glyph from which to recover the marker. Its bound item still owns
    // the complete prefix and must emit it together with the payload.
    if (block.textList() && old.isEmpty() && !g.removed && g.before==start &&
        g.start==block.position() && g.length==block.length()-1 && bodyOwners.item(end))
      return Written{g.before,0,g.length,owner->first,owner->last,
                     Markdown::writeOwner(block,block,page->pureMarkdown)};
    const auto map = buildMarkdownCursorMap(raw);
    if (map.plain != old || old.isEmpty() || !bodyOwners.objectColumns(map,raw,start)) return {};
    const auto live = block.text();
    const int offset = g.before-start;
    const auto value = QStringView(live).sliced(g.start-block.position(), g.length);
    if (g.removed == g.length && old.mid(offset, g.removed) == value) return {};
    // A deletion can join unrelated markup on its two sides. A displayed
    // object occupies one column even if its source spans several rows.
    if (g.removed && !g.length && offset==g.start-block.position() &&
        old.size()-g.removed==live.size() && !live.isEmpty()) {
      const auto cut=map.replacement(offset,g.removed,int(raw.size()));
      if (cut && (cut->past-cut->first!=g.removed || raw!=old)) {
        auto next=raw;
        next.remove(cut->first,cut->past-cut->first);
        if (replaysOwner(block,block,next))
          return Written{g.before,g.removed,0,owner->first+cut->first,owner->first+cut->past,{}};
      }
    }
    if (raw.contains(u'\n')) return {};
    // A backtick can change the required quoting width of its own
    // inline unit. Locate both old boundaries in the original map.
    // The replacement never extends to the enclosing style or prose.
    if (value.contains(u'`') && raw.contains(u'`') && offset==g.start-block.position() &&
        old.size()-g.removed+g.length==live.size()) {
      for (const auto &[lo,hi] : Formatting::inlineCodeRanges(block)) {
        if (lo>g.start || hi<g.start+g.length) continue;
        const int left=lo-block.position(), stop=hi-block.position()+g.removed-g.length;
        if (left>=stop || stop>old.size()) continue;
        const auto pos=map.literalOffset(left,stop-left,raw.size());
        if (pos<0) continue;
        const int past=pos+stop-left;
        int from=pos,to=past;
        while (from && raw.at(from-1)==u'`') --from;
        while (to<raw.size() && raw.at(to)==u'`') ++to;
        if (from==pos || pos-from!=to-past) continue;
        const auto replacement=Markdown::quoteCode(live.mid(left,hi-lo));
        QTextDocument parsed;
        parsed.setLayoutEnabled(false);
        Markdown::read(&parsed,QString(raw).replace(from,to-from,replacement));
        if (parsed.blockCount()==1 && sameOwner(block,block,parsed.begin(),parsed.lastBlock()))
          return Written{g.before,g.removed,g.length,owner->first+from,owner->first+to,replacement};
      }
    }
    if (hasStyles(raw)) return {};
    auto safe = [](QStringView s) {
      for (auto ch : s)
        if (!ch.isLetterOrNumber() && !ch.isMark() && !ch.isSurrogate() && ch != u' ' &&
            !(ch.unicode() > 127 && ch.isPunct())) return false;
      return true;
    };
    if (!safe(value) || !safe(old.mid(offset, g.removed))) return {};
    const int at = map.literalOffset(offset,g.removed,raw.size());
    if (at < 0 || QStringView(raw).mid(at, g.removed) != old.mid(offset, g.removed)) return {};
    if (!page->pureMarkdown) {
      for (auto it = block.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment();
        if (f.position() >= g.start+g.length) break;
        if (f.position()+f.length() > g.start && !Markdown::span(f).isEmpty()) return {};
      }
    }
    // Verify the changed row only, including other authored runs. Literal
    // unstyled rows cannot open syntax with ordinary letters or CJK text.
    const bool plain = raw == old && Markdown::bodyLine(block) && literalParagraph(block,raw) &&
        !block.blockFormat().indent() && block.blockFormat().marker()==QTextBlockFormat::MarkerType::NoMarker &&
        !block.blockFormat().boolProperty(BlockMeta::HardBreak) &&
        block.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage).isEmpty() &&
        !old.contains(u'*') && !old.contains(u'_') && !old.contains(u'~') &&
        !old.contains(u'[') && !old.contains(u'&') && !old.contains(u'<') &&
        !old.contains(u'$') && !old.contains(QChar(96)) && !old.contains(u'\\');
    if (plain) {
      if (live.isEmpty() || live.front().isSpace() || live.back().isSpace() ||
          draftStyles(block) != QByteArray(live.size(), 0)) return {};
    } else {
      if (offset != g.start-block.position() || old.size()-g.removed+g.length != live.size() ||
          QStringView(live).first(offset) != old.first(offset) ||
          QStringView(live).mid(offset+g.length) != old.mid(offset+g.removed)) return {};
      QString next = raw;
      next.replace(at, g.removed, value.toString());
      QTextDocument check;
      check.setLayoutEnabled(false);
      check.setUndoRedoEnabled(false);
      Markdown::read(&check, next);
      if (check.blockCount()!=1 || !sameOwner(block,block,check.begin(),check.lastBlock())) return {};
    }
    return Written{g.before, g.removed, g.length, owner->first+at, owner->first+at+g.removed, value.toString()};
  }
  void describeBodyInput(const TextDiff::Change &receipt) {
    auto &base = bodyBaseline.visible;
    if (!bodyBasis || !sameSnapshot(bodyBasis->text(), markdown) ||
        page->linkPage || projectedDraft || pendingSection ||
        base.runs.covered() != page->document()->characterCount()-1) return;
    if (receipt.added<0) return;
    const auto gap = base.runs.gapAt(receipt.after, int(base.text.size()));
    if (!gap || !OwnerKernel::receives(gap->start,gap->length,receipt.after,receipt.added)) return;
    if (MarkupKernel::emptyOwner(bodyOwners.terminal()>=0,base.text.size(),
                                  gap->before,gap->start,gap->removed))
      base.runs.noteTerminal(*gap);
    if (!gap->length && !gap->removed) return;
    const auto first = page->document()->findBlock(gap->start);
    auto *grid = QTextCursor(first).currentTable();
    RawCode::Closers closers;
    auto writing = Markdown::verbatim(first) && !grid ? writeVerbatim(*gap,first,closers) : std::optional<Written>();
    if (writing && (closers.widest[0] || closers.widest[1])) noteFenceDependency(first,closers);
    // A projected stop owns an insertion even when the preceding save
    // paired the source with a rich cache. Its position comes from the
    // previous structural owner, never from the cached HTML.
    // A complete frame and its suffix take priority over a bare stop.
    if (!writing) writing=writeBreaks(*gap,first);
    if (!writing && !gap->removed) writing=writeTableInput(*gap);
    if (!writing && !gap->removed) writing=writeAtStop(*gap,first);
    if (!writing && !html.isEmpty()) return;
    if (!writing && grid) {
      const auto cell = grid->cellAt(gap->start);
      if (!cell.isValid() || gap->start+gap->length > cell.lastPosition()) return;
      if (Markdown::literalTableRow(first)) {
        writing=writeLiteralRow(*gap,*grid,cell);
      } else {
        if (page->pureMarkdown) writing = writeCell(*gap, first, grid);
        if (!writing) writing = writeCellRange(*gap, *grid, cell);
        if (!writing) writing = writeCellRuns(*gap, *grid, cell);
      }
    } else if (!writing) {
      if (!gap->removed && first.textList()) writing = writeSibling(*gap, first);
      if (!writing) writing = writeParagraph(*gap, first);
    }
    if (!writing) return;
    if (!gap->length && !base.runs.describe(*gap, int(base.text.size()), *writing)) return;
    if (!gap->length) return;
    const bool recorded = base.runs.describe(*gap, int(base.text.size()), *writing);
    Q_ASSERT_X(recorded, "Body input", "A resolved owner must belong to this exact input revision");
  }

  enum class CellSpelling { Normal, Escaped, Entity };
  // A clipped run can be adjacent to an existing closing or opening
  // delimiter in the original source. A zero-ink break keeps the two
  // independently authored runs from becoming a different delimiter.
  static bool codeSeam(QStringView source, int left, int right) {
    if (left>=right || !Markdown::InlineCode::joins(source.first(left),source.sliced(right)))
      return false;
    // Only two complete, independently owned spans can collide here.
    // Do not insert markup into literal code when erasing its contents.
    // An isolated row loses the active container, literal repairs
    // and reference declarations. Use one immutable observation for
    // both edges. This path runs only on a deletion joining two ticks.
    const auto map=buildMarkdownCursorMap(source.toString(),true);
    const auto atEdge=[&](int at, bool opener) {
      for (const auto &span:map.codeSpans)
        if ((opener ? span.first : span.past)==at) return true;
      return false;
    };
    return atEdge(left,false) && atEdge(right,true);
  }
  static QString isolateCellMarkup(QStringView source, int left, int right, QString markup) {
    if (markup.isEmpty()) {
      if (codeSeam(source,left,right)) return QStringLiteral("<!---->");
      return markup;
    }
    const auto touches = [](QChar a, QChar b) {
      return a==b && QStringView(u"\x60*_~$").contains(a);
    };
    if (left>0 && touches(source.at(left-1),markup.front())) markup.prepend("<!---->");
    if (right<source.size() && touches(markup.back(),source.at(right))) markup.append("<!---->");
    return markup;
  }
  static QString serializeCellMarkdown(QTextTable *table, int row, int column,
                                       bool pure, CellSpelling spelling = CellSpelling::Normal) {
    const auto cell = table->cellAt(row, column);
    if (Markdown::code(cell.firstCursorPosition().block())) {
      const auto markup = Markdown::codeCellSource(cell);
      if (!markup.isEmpty()) return markup;
    }
    return serializeCellSlice(table,cell,cell.firstPosition(),cell.lastPosition(),pure,spelling);
  }

  // Cell text in the position index is not a spelling. An image or
  // formula occupies one unit there, and emphasis occupies no extra
  // units. Both full fields and narrow grants must consume their actual
  // logical fragments, clipped BEFORE converting those fragments to markup.
  static QString serializeCellSlice(QTextTable *table, const QTextTableCell &cell,
                                    int from, int stop, bool pure, CellSpelling spelling) {
    const bool protect = spelling != CellSpelling::Normal;
    const auto first = table->document()->findBlock(from);
    const auto last = table->document()->findBlock(stop);
    const bool whole = from==cell.firstPosition() && stop==cell.lastPosition();
    const auto alignment = pure || !whole ? QChar() : Markdown::columnAlignment(table).at(cell.column());
    QString result;
    for (auto block = first; block.isValid(); block = block.next()) {
      if (block!=first)
        result+=!whole && Markdown::sameCodeBlock(block.previous(),block) ? "&#10;" : "&#x2029;";
      if (Markdown::code(block)) {
        if (whole) result+=Markdown::takeCellCode(block,last);
        else {
          const int left=qMax(from,block.position())-block.position();
          const int right=qMin(stop,block.position()+block.length()-1)-block.position();
          result+=Markdown::codeCellPayload(block.text().mid(left,right-left));
        }
        if (block==last) break;
        continue;
      }
      if (Markdown::sourceLine(block)) {
        const auto text = block.text();
        const int left = qMax(from,block.position())-block.position();
        const int right = qMin(stop,block.position()+block.length()-1)-block.position();
        result+=Markdown::RepairField::encode(QStringView(text).sliced(left,right-left));
        if (block==last) break;
        continue;
      }
      QTextDocument copy;
      copy.setLayoutEnabled(false);
      QTextCursor out(&copy);
      QString marker;
      QStringList literals;
      if (protect) {
        Markdown::MarkupToken reserve(Markdown::MarkupToken::Role::Cell);
        reserve.observe(block.text());
        // A formula, link target or annotation may supply characters
        // that are not in the block's object-replacement text.
        for (auto it=block.begin();!it.atEnd();++it) {
          const auto properties=it.fragment().charFormat().properties();
          for (const auto &v:properties)
            if (v.metaType().id()==QMetaType::QString) reserve.observe(v.toString());
        }
        marker=reserve.token();
      }
      for (auto it = block.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const int left = qMax(from,frag.position());
        const int right = qMin(stop,frag.position()+frag.length());
        if (left>=right) continue;
        const auto format = frag.charFormat();
        auto value = frag.text().mid(left-frag.position(),right-left);
        // Let the normal writer choose the style and keep it around the
        // literal payload. The temporary token never reaches the source.
        if (protect && !Markdown::special(format) && !format.hasProperty(Ruby::Reading)) {
          const auto safe = encodeCellText(cell, left, value,
                                           spelling == CellSpelling::Entity);
          if (safe != value) {
            value = marker + QString::number(literals.size()) + marker;
            literals.append(safe);
          }
        }
        out.insertText(value, format);
      }
      // A standalone paragraph writer cannot see the cell delimiter.
      // Escape only unprotected bars, without double escaping emphasis,
      // and keep literal breaks inside the same physical Markdown row.
      // The copy contains the selected payload, without column padding.
      // Trimming it would remove authored spaces before the field encoder.
      auto line = Markdown::write(&copy, pure, true);
      if (!pure && whole) {
        const auto style = Markdown::paragraphStyle(block,alignment);
        if (!style.isEmpty()) line = style + line + (style.startsWith("<p ") ? "</p>" : "");
      }
      for (int i = 0; i < literals.size(); ++i)
        line.replace(marker + QString::number(i) + marker, literals.at(i));
      // Use the actual row grammar. Bars in TeX and code are already
      // owned by that token and escaping them would change their meaning.
      const QString row = u'|' + line + u'|';
      const auto fields = SourceFormat::tableCells(row,1);
      for (int i = int(fields.size())-2; i >= 0; --i)
        line.insert(fields.at(i).second-1, u'\\');
      Markdown::CellField::append(result,block,line.replace(u'\n', QStringLiteral("<br/>")),whole);
      if (block == last) break;
    }
    if (whole) Markdown::CellField::finish(result,first);
    return result;
  }

  // An empty rule paragraph is one visible LF, even if the source owns
  // indentation, a container prefix and an arbitrary number of marks.
  // Use the frozen pre-edit rank. Repeated glyphs are not identifiers.
  std::optional<Written> writeRules(const BodyGap &g,const QTextBlock &first) const {
    if (!RuleKernel::deletion(g.removed,g.length,g.start,first.position(),
                              QTextCursor(first).currentTable()!=nullptr)) return {};
    const auto &base=bodyBaseline.visible;
    const int from=g.before+g.removed;
    if (from>base.text.size() || (g.start && base.original(g.start-1)!=g.before-1) ||
        (g.start==base.runs.covered() ? from!=base.text.size() : base.original(g.start)!=from)) return {};
    int begin=-1, end=-1;
    for (int i=g.before;i<from;++i) {
      if (base.text.at(i)!=u'\n') return {};
      const auto row=bodyOwners.ruleAt(i);
      if (!row || row->first<0 || row->last<=row->first || row->last>markdown.size()) return {};
      if (begin<0) begin=row->first;
      else {
        if (end>=row->first) return {};
        for (int j=end;j<row->first;++j) if (markdown.at(j)!=u'\n') return {};
      }
      end=row->last;
    }
    int low=begin, high=end;
    while (low && markdown.at(low-1)==u'\n') --low;
    while (high<markdown.size() && markdown.at(high)==u'\n') ++high;
    const bool following=high<markdown.size();
    const int left=low ? int(RuleKernel::extra(begin-low)) : begin;
    const int right=int(RuleKernel::extra(high-end));
    int terminal=0;
    if (!following) {
      // EOF is owned by the surviving block kind. A table exit and a
      // trailing rule may both have supplied implicit caret paragraphs.
      int blanks=0;
      for (auto b=first;b.isValid();b=b.next()) {
        if (b.length()!=1 || !Markdown::bodyLine(b)) return {};
        ++blanks;
      }
      auto prior=first.previous();
      while (prior.isValid() && prior.length()==1 && Markdown::bodyLine(prior)) {
        ++blanks;
        prior=prior.previous();
      }
      const bool frame=prior.isValid() && QTextCursor(prior).currentTable();
      if (frame) {
        // An explicit table continuation must not survive at EOF.
        const auto marker=SourceFormat::tableContinuation;
        if (low>marker.size() && QStringView(markdown).first(low).endsWith(marker) &&
            markdown.at(low-marker.size()-1)==u'\n')
          low-=int(marker.size())+1;
      }
      const auto kind=frame ? Markdown::BlockKind::Table :
          prior.isValid() ? Markdown::blockKind(prior) :
          low ? Markdown::BlockKind::Body : Markdown::BlockKind::Start;
      terminal=Markdown::BlockBoundary::end(kind).lineFeeds(blanks);
    }
    const auto gap=RuleKernel::separation(low>0);
    return Written{g.before,g.removed,0,low,high,QString(following ? left+right+gap : terminal,u'\n')};
  }
  // A body receipt can remove structural breaks and then grow when
  // typing continues before save. Bind both sides to retained positions.
  std::optional<Written> writeBreaks(const BodyGap &g,const QTextBlock &first) const {
    if (auto rules=writeRules(g,first)) return rules;
    if (!g.start || !g.before || first.position()!=g.start || QTextCursor(first).currentTable()) return {};
    const auto &base=bodyBaseline.visible;
    const int from=g.before+g.removed;
    if (from>base.text.size() || base.original(g.start-1)!=g.before-1) return {};
    for (int i=g.before;i<from;++i) if (base.text.at(i)!=u'\n') return {};
    auto *frame=QTextCursor(first.previous()).currentTable();
    if (!frame) {
      // A deleted empty paragraph is not a request to restyle the next
      // heading, list or quote. Keep the required structural separators.
      if (!g.removed || g.length || !first.previous().isValid() ||
          first.previous().length()!=1 || !Markdown::bodyLine(first.previous())) return {};
      const auto next=bodyOwners.lineAt(from);
      if (!next || next->body.first!=from || next->fence) return {};
      const int end=next->raw.first;
      int low=end;
      while (low && markdown.at(low-1)==u'\n') --low;
      if (end-low-g.removed<3) return {};
      return Written{g.before,g.removed,0,end-g.removed,end,{}};
    }
    if (frame->lastPosition()+1!=g.start) return {};
    const int at=bodyOwners.frameEnd(base.original(frame->firstPosition()-1),*frame);
    if (at<0 || at>=markdown.size() || markdown.at(at)!=u'\n') return {};
    int end=at;
    while (end<markdown.size() && markdown.at(end)==u'\n') ++end;
    const int feeds=end-at;
    if (end==markdown.size()) return {};
    const auto marker=SourceFormat::tableContinuation;
    const bool joined=feeds<=2 && QStringView(markdown).sliced(end).startsWith(marker) &&
                      (end+marker.size()==markdown.size() || markdown.at(end+marker.size())==u'\n');
    if (joined) {
      if (g.removed || !g.length) return {};
      end+=int(marker.size());
      if (end>=markdown.size() || markdown.at(end)!=u'\n') return {};
      while (end<markdown.size() && markdown.at(end)==u'\n') ++end;
    } else if (!g.removed) return {};
    if (!g.length && first.length()==1 && Markdown::bodyLine(first)) {
      if (feeds-g.removed<3) return {};
      return Written{g.before,g.removed,0,at,at+g.removed,{}};
    }
    if (feeds>2 && feeds-2>g.removed) return {};
    if (g.length) {
      auto start=first;
      int blanks=0;
      while (blanks<g.length && start.isValid() && start.length()==1 && Markdown::bodyLine(start)) {
        start=start.next();
        ++blanks;
      }
      if (blanks==g.length)
        return Written{g.before,g.removed,g.length,at,end,QString(qsizetype(blanks)+2,u'\n')};
      // The new break and the paragraph can belong to one coalesced
      // input. The full paragraph must still have its original right
      // boundary, and no introduced block may escape the same frame.
      const auto next=bodyOwners.lineAt(from);
      if (!next || next->body.first!=from || next->raw.first<end || next->fence) return {};
      const auto last=first.document()->findBlock(g.start+g.length);
      if (!start.isValid() || !last.isValid() || last.position()<start.position()) return {};
      const int right=last.position()+last.length()-1;
      if ((right==base.runs.covered()?base.text.size():base.original(right))!=next->body.last) return {};
      for (auto b=start;;b=b.next()) {
        if (!b.isValid() || Markdown::verbatim(b) || QTextCursor(b).currentTable()) return {};
        if (b==last) break;
      }
      auto value=Markdown::writeOwner(start,last,page->pureMarkdown);
      Written change{g.before,g.removed,g.length,next->raw.first,next->raw.last,std::move(value)};
      if (!joined || blanks) {
        auto separator=blanks ? QString(qsizetype(blanks)+2,u'\n')
                              : u'\n'+marker.toString()+QStringLiteral("\n\n");
        change.boundary=std::make_shared<Written::Boundary>(Written::Boundary{at,end,std::move(separator)});
      }
      return change;
    }
    // A bare LF cannot express the absence of the frame's closing
    // paragraph. Use the same continuation as the full block writer.
    const auto value=u'\n'+marker.toString()+QString(qMax(0,2-feeds),u'\n');
    return Written{g.before,g.removed,0,at,at+qMax(0,feeds-2),value};
  }
  // A frame seam and a projected code stop both own a zero-width
  // insertion. In particular the second frame must never supply the
  // address just because its opening marker shares this paragraph.
  std::optional<Written> writeAtStop(const BodyGap &g, const QTextBlock &first) const {
    if (!g.start || !g.before || first.position()!=g.start || !Markdown::bodyLine(first) ||
        Markdown::sourceLine(first)) return {};
    const int stop=g.start+g.length;
    const auto last=page->document()->findBlock(stop);
    if (!last.isValid() || last.position()+last.length()-1!=stop || QTextCursor(last).currentTable()) return {};
    const auto &base=bodyBaseline.visible;
    const auto prior=first.previous();
    if (!prior.isValid() || base.original(g.start-1)!=g.before-1) return {};
    auto *frame=QTextCursor(prior).currentTable();
    int at=-1;
    QString added;
    if (frame && frame->lastPosition()+1==g.start) {
      at=bodyOwners.frameEnd(base.original(frame->firstPosition()-1),*frame);
      if (at<0 || at>=markdown.size() || markdown.at(at)!=u'\n') return {};
      added=Markdown::writeAfterTable(first,last,page->pureMarkdown);
    } else if (Markdown::code(prior)) {
      const auto owner=bodyOwners.lineAt(g.before-1);
      if (!owner || !owner->fence || owner->closingEnd<0 || owner->body.last!=g.before-1) return {};
      int feeds=Markdown::BlockBoundary::end(Markdown::BlockKind::Code).separators;
      if (g.before==base.text.size()) {
        at=int(markdown.size());
        // An additional physical LF already owns the real empty
        // paragraph. Its replacement belongs to the normal line writer.
        int i=at;
        while (feeds && i && markdown.at(i-1)==u'\n') { --i; --feeds; }
        if (i && markdown.at(i-1)==u'\n') {
          // The last physical LF belongs to the terminal blank paragraph.
          // Earlier edits can shift its live position but not this source edge.
          if (bodyOwners.terminal()!=at || stop!=base.runs.covered() ||
              g.length<=last.blockNumber()-first.blockNumber()) return {};
          return Written{g.before,0,g.length,at-1,at,Markdown::writeBlocks(first,last,page->pureMarkdown)};
        }
      } else {
        at=int(markdown.indexOf(u'\n',owner->closingEnd));
        if (at<0) return {};
        // A real empty paragraph already owns the LF following the
        // structural break. Type into that row instead of projecting a
        // second exit row in front of it.
        int available=0;
        while (available<=feeds && at+available<markdown.size() &&
               markdown.at(at+available)==u'\n') ++available;
        if (available>feeds && g.length>last.blockNumber()-first.blockNumber()) {
          at+=feeds;
          feeds=0;
        }
      }
      added=QString(feeds,u'\n')+Markdown::writeBlocks(first,last,page->pureMarkdown);
    } else return {};
    // A run of empty paragraphs has no glyphs. Count its structural
    // line feeds once, sharing the source break already at the seam.
    if (g.length==last.blockNumber()-first.blockNumber()) {
      const bool terminal=g.before==base.text.size();
      const bool nextTable=last.next().isValid() && QTextCursor(last.next()).currentTable();
      const int blanks=g.length+1;
      const int wanted=terminal ? Markdown::BlockBoundary::end(Markdown::BlockKind::Code).lineFeeds(blanks)
          : blanks+int(MarkupKernel::reserved(false,frame!=nullptr,nextTable))+int(!frame);
      int existing=0;
      while (existing<wanted) {
        const int i=terminal ? at-1-existing : at+existing;
        if (i<0 || i>=markdown.size() || markdown.at(i)!=u'\n') break;
        ++existing;
      }
      added=QString(wanted-existing,u'\n');
    }
    return Written{g.before,0,g.length,at,at,std::move(added)};
  }
  std::optional<Written> writeTableInput(const BodyGap &g) const {
    const auto *doc=page->document();
    const int stop=g.start+g.length;
    int opening=g.start;
    while (opening<stop && doc->characterAt(opening)==QChar::ParagraphSeparator) ++opening;
    if (opening+1<stop && doc->characterAt(opening)==QChar(0xfdd0)) {
      auto *frame=QTextCursor(doc->findBlock(opening+1)).currentTable();
      if (frame && frame->firstPosition()==opening+1) return writeFrame(g,frame);
    }
    // When the frame already belongs to the saved version, reuse its
    // existing separators and write only the newly authored suffix.
    if (g.start<=0 || g.before!=bodyBaseline.visible.text.size() || stop!=doc->characterCount()-1 ||
        doc->characterAt(g.start-1)!=QChar(0xfdd1) || bodyOwners.terminal()<0) return {};
    const auto first=doc->findBlock(g.start);
    if (first.position()!=g.start) return {};
    auto suffix=Markdown::writeAfterTable(first,doc->lastBlock(),page->pureMarkdown);
    int shared=0;
    while (shared<suffix.size() && shared<markdown.size() &&
           suffix[shared]==u'\n' && markdown.at(markdown.size()-1-shared)==u'\n') ++shared;
    const int at=int(markdown.size());
    return Written{g.before,0,g.length,at,at,suffix.mid(shared)};
  }
  // Mint a source spelling for a newly authored frame, including the
  // paragraph seams. The following heading and every unrelated source byte
  // stay in their original pieces. No Markdown export of the parent or
  // document-wide diff participates in constructing this insertion.
  std::optional<Written> writeFrame(const BodyGap &g, QTextTable *grid) const {
    const int opening = grid->firstPosition()-1;
    const int closing = grid->lastPosition();
    const int stop=g.start+g.length;
    if (opening < g.start || closing>=stop) return {};
    const int blank = opening-g.start;
    const auto *doc = grid->document();
    for (int i = g.start; i < opening; ++i)
      if (doc->characterAt(i) != QChar::ParagraphSeparator) return {};
    int at = 0;
    bool starts = true, continues = false;
    QString prefix;
    const bool terminal = !markdown.isEmpty() && g.before == bodyBaseline.visible.text.size() &&
                          doc->findBlock(opening).length()==1;
    if (terminal) {
      at = int(markdown.size());
    } else if (!markdown.isEmpty()) {
      const auto line = bodyOwners.lineAt(g.before);
      if (!line) return {};
      const auto raw = markdown.mid(line->raw.first, line->raw.last-line->raw.first);
      const auto visible = QStringView(bodyBaseline.visible.text).sliced(
          line->body.first, line->body.last-line->body.first);
      const auto map = buildMarkdownCursorMap(raw);
      if (map.plain != visible || map.sourceStart.size() != visible.size()) return {};
      const int offset = g.before-line->body.first;
      starts = !offset;
      continues = offset < visible.size() && !blank;
      if (starts)
        at = line->raw.first;
      else if (offset == visible.size())
        at = line->raw.last;
      else {
        const int seam = map.literalOffset(offset,0,raw.size(),MarkdownCursorMap::Edges::Adjacent);
        if (seam < 0) return {};
        at = line->raw.first+seam;
        const auto tail = doc->findBlock(closing+1);
        // A prefix-only splice cannot close a styled paragraph without
        // touching its untouched suffix. Use the complete row writer.
        if (!page->pureMarkdown && !Markdown::paragraphStyle(tail).isEmpty()) return {};
        if (tail.blockFormat().headingLevel())
          prefix.prepend(QString(tail.blockFormat().headingLevel(), u'#') + u' ');
      }
    }
    const int leading = terminal ? Markdown::BlockWriter::tablePrefix(doc->findBlock(opening),markdown)
                                 : (starts ? int(at > 0) : 2) + blank;
    if (closing+1<stop) {
      if (stop!=doc->characterCount()-1 || g.before!=bodyBaseline.visible.text.size()) return {};
      const auto first=grid->firstCursorPosition().block();
      auto sequence=Markdown::writeBlocks(first,doc->lastBlock(),page->pureMarkdown);
      sequence.prepend(QString(leading,u'\n'));
      return Written{g.before,0,g.length,at,at,std::move(sequence)};
    }
    auto source=Markdown::writeOwner(grid->firstCursorPosition().block(),
                                     grid->lastCursorPosition().block(),page->pureMarkdown);
    if (source.isEmpty()) return {};
    if (continues) source+=u'\n'+SourceFormat::tableContinuation.toString();
    if (!page->pureMarkdown) TableCss::insert(source, {grid});
    source.prepend(QString(leading, u'\n'));
    if (starts || continues) source += QStringLiteral("\n\n") + prefix;
    return Written{g.before, 0, g.length, at, at, std::move(source)};
  }
  // A frame separator is not a cell paragraph. A formula is not one
  // printable object-replacement character. Retain that distinction in the
  // author's leaf at the instant of the edit, even for an initially empty
  // cell. This spelling remains valid after the viewport evicts the row.
  std::optional<Written> writeLiteralRow(const BodyGap &g,QTextTable &grid,
                                         const QTextTableCell &cell) const {
    const auto &base=bodyBaseline.visible;
    const auto owner=bodyOwners.physicalRow(base.original(grid.firstPosition()-1),grid,cell.row());
    if (!owner || cell.column()!=0 || cell.columnSpan()!=grid.columns()) return {};
    const int begin=base.original(cell.firstPosition()-1)+1;
    const int end=base.original(cell.lastPosition());
    if (begin<=0 || begin>g.before || g.before+g.removed>end || end>base.text.size() ||
        QStringView(markdown).sliced(owner->first,owner->last-owner->first)!=
        QStringView(base.text).sliced(begin,end-begin)) return {};
    const int at=owner->first+(g.before-begin);
    return Written{g.before,g.removed,g.length,at,at+g.removed,
                   EditHistory::captureUnits(grid.document(),g.start,g.length)};
  }
  std::optional<Written> writeCellRange(const BodyGap &g, QTextTable &grid,
                                        const QTextTableCell &cell) const {
    const auto &base = bodyBaseline.visible;
    const auto line = bodyOwners.cellParagraph(markdown,base,grid,cell,g.before);
    if (!line) return {};
    const auto &owner=line->raw;
    const int begin=line->body.first, end=line->body.last;
    if (g.before+g.removed>end) return {};
    const auto old = QStringView(markdown).sliced(owner.first,owner.last-owner.first);
    const auto original = QStringView(base.text).sliced(begin, end-begin);
    const int first = g.start, last = g.start+g.length;
    if (!ScopeKernel::inside(first,last,cell.firstPosition(),cell.lastPosition())) return {};
    if (Markdown::sourceLine(grid.document()->findBlock(first))) {
      // A new separator can also be exposed by deleting a quoting
      // neighbour. Encode the logical result of this grant, then limit
      // the raw edit to the changed portion of the bound field.
      if (Markdown::RepairField::decode(old)!=original) return {};
      auto next=original.toString();
      next.replace(g.before-begin,g.removed,EditHistory::captureUnits(grid.document(),first,g.length));
      const auto encoded=Markdown::RepairField::encode(next);
      const auto part=SourceEdit::RangeBuilder<>::middle(old,encoded);
      const int at=owner.first+int(part.before);
      return Written{g.before,g.removed,g.length,at,at+int(part.removed),encoded.mid(part.after,part.added)};
    }
    if (old != original || original.contains(QChar::ObjectReplacementCharacter)) return {};
    // A format-only receipt owns markup, not the unchanged visible units.
    if (g.removed == g.length && g.length &&
        EditHistory::captureUnits(grid.document(),first,g.length) == original.mid(g.before-begin,g.removed))
      return {};
    QString inserted;
    const auto *doc = grid.document();
    for (auto b = doc->findBlock(first); b.isValid() && b.position() < last; b = b.next()) {
      if (b.position() > first) inserted += "&#x2029;";
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const int a = qMax(first, frag.position()), z = qMin(last, frag.position()+frag.length());
        if (a >= z) continue;
        const auto cf = frag.charFormat();
        if (FormulaMeta::isFormula(cf)) {
          const auto tex = Markdown::formulaText(cf, b, true);
          if (tex.contains(u'\n')) return {};
          inserted += Markdown::styleSpan(page->pureMarkdown ? QStringList{} : Markdown::inlineCss(cf),
                                          tex.repeated(z-a));
        } else {
          if (Markdown::special(cf) || cf.hasProperty(Ruby::Reading)) return {};
          const auto text = frag.text().mid(a-frag.position(), z-a);
          const auto styled = page->pureMarkdown ? QString() : Markdown::span(frag, false, text);
          if (!styled.isEmpty()) inserted += styled;
          else {
            const auto part = writtenInline(b, a, z, cell, 0, true);
            if (!part) return {};
            inserted += *part;
          }
        }
      }
      if (b.position()+b.length() == last) inserted += "&#x2029;";
    }
    if (inserted.isEmpty()) return {};
    // When text is also a potential delimiter the local reader must
    // establish exact text and style before this shortcut can own it.
    const int at = g.before-begin;
    if (!old.isEmpty() && (old.contains(u'_') || old.contains(u'*') || old.contains(u'~') ||
                            old.contains(u'[') || old.contains(u'\x60'))) return {};
    return Written{g.before, g.removed, g.length, owner.first+at,
                   owner.first+at+g.removed, std::move(inserted)};
  }
  struct TableCommand {
    QPointer<QTextTable> owner;
    int opening, closing, rows, columns;
    Logical::TableProjection projection;
    bool matches(const QTextTable *grid, const SourceFormat::Origins &visible) const {
      // Undo can replace the Qt frame. Only a surviving original boundary
      // proves ownership in that case. An equal neighbour is never enough.
      if (owner) return owner == grid;
      return (opening >= 0 && visible.original(grid->firstPosition()-1) == opening) ||
             (closing >= 0 && visible.original(grid->lastPosition()) == closing);
    }
  };
  struct TableCommands {
    QString snapshot;
    QList<TableCommand> issued;
  } tableCommand;
  void beginTableCommand(QTextTable *grid,bool rows,int at,int count) {
    if (!grid || !page->pureMarkdown || !html.isEmpty()) return;
    if (!sameSnapshot(tableCommand.snapshot, markdown)) tableCommand = {markdown, {}};
    const auto &visible = bodyBaseline.visible;
    for (auto &command : tableCommand.issued)
      if (command.matches(grid, visible)) {
        if (!command.projection.fits(grid->rows(),grid->columns()) &&
            grid->rows()==command.rows && grid->columns()==command.columns) {
          // Undo may reinstate the original frame before a different
          // command. Equal dimensions alone cannot establish its origin.
          const int start=grid->firstPosition()-1;
          const auto run=visible.runs.containing(start);
          if (run.length && run.start+run.length>grid->lastPosition() &&
              run.original+start-run.start==command.opening)
            command.projection=Logical::TableProjection(command.rows,command.columns);
        }
        command.projection.resize(grid->rows(),grid->columns(),rows,at,count);
        return;
      }
    tableCommand.issued.append({grid, visible.original(grid->firstPosition()-1),
                                visible.original(grid->lastPosition()), grid->rows(), grid->columns(),
                                Logical::TableProjection(grid->rows(),grid->columns())});
    tableCommand.issued.last().projection.resize(grid->rows(),grid->columns(),rows,at,count);
  }
  struct FrameRange {
    int start, end;
    bool covers(int first, int last) const { return first >= start && last <= end; }
  };
  static bool inFrame(const QList<FrameRange> &frames, int first, int last) {
    const auto it = std::lower_bound(frames.cbegin(), frames.cend(), first,
        [](FrameRange r, int pos) { return r.end < pos; });
    return it != frames.cend() && it->covers(first,last);
  }
  // Each command owns its own table. Substitute only physical rows (no
  // surrounding line breaks), and retain independent grants for typing
  // and formatting. Never join two edits across otherwise identical text.
  bool publishTableCommand(const QString &output, const QString &live) {
    if (tableCommand.issued.isEmpty() || !page->pureMarkdown || !html.isEmpty() ||
        !sameSnapshot(tableCommand.snapshot, markdown)) return false;
    const auto tables = Markdown::tables(page->document());
    const auto &visible = bodyBaseline.visible;
    auto boundaries = [&](const QString &text, const auto &spans) {
      QList<FrameRange> ranges;
      if (spans.size() != tables.size()) return ranges;
      int pos = 0, row = 0;
      for (int i = 0; i < spans.size(); ++i) {
        const auto &part = spans[i];
        while (row < part.first) {
          pos = text.indexOf(u'\n', pos)+1;
          if (!pos) return QList<FrameRange>();
          ++row;
        }
        const int start = pos;
        for (; row <= part.first+part.rows; ++row) {
          const int end = text.indexOf(u'\n', pos);
          pos = end < 0 ? int(text.size())+1 : end+1;
        }
        ranges.append({start,pos-1});
      }
      return ranges;
    };
    const auto raw = SourceFormat::tableRows(markdown), next = SourceFormat::tableRows(output);
    if (raw.size() != tables.size() || next.size() != tables.size()) return false;
    const auto rawBounds = boundaries(markdown, raw), outBounds = boundaries(output, next);
    if (rawBounds.size() != tables.size() || outBounds.size() != tables.size()) return false;
    const auto &prior=bodyBaseline.exported;
    const auto priorBounds=boundaries(prior,SourceFormat::tableRows(prior));
    if (priorBounds.size()!=tables.size()) return false;
    QList<FrameRange> frames;
    QList<Logical::FrozenDraft::Change> changes;
    for (int i = 0; i < tables.size(); ++i) {
      const auto *grid = tables[i];
      if (grid->rows() != next[i].rows || grid->columns() != next[i].columns) return false;
      const auto &issued = tableCommand.issued;
      const auto proof = std::find_if(issued.cbegin(), issued.cend(), [&](const TableCommand &c) {
        return c.rows == raw[i].rows && c.columns == raw[i].columns && c.matches(grid, visible);
      });
      if (proof == issued.cend()) {
        if (grid->rows()==raw[i].rows && grid->columns()==raw[i].columns) continue;
        return false;
      }
      if (!proof->projection.fits(grid->rows(),grid->columns())) return false;
      const auto from = rawBounds[i], to = outBounds[i];
      const auto prev=priorBounds[i];
      if (!proof->projection.project(markdown.mid(from.start,from.end-from.start),
             prior.mid(prev.start,prev.end-prev.start),output.mid(to.start,to.end-to.start),
             raw[i].columns,[&](int at,int removed,const QString &value) {
               changes.append({from.start+at,removed,value});
             })) return false;
      frames.append({grid->firstPosition()-1, grid->lastPosition()+1});
    }
    if (frames.isEmpty()) return false;
    QList<CellOwner> owners;
    std::optional<MarkdownCursorMap> map;
    int a = 0, b = 0;
    auto gap = [&](int end, int nextPos) {
      if (end < a || nextPos < b || end > visible.text.size() || nextPos > live.size()) return false;
      if ((end == a && nextPos == b) || inFrame(frames,b,nextPos)) return true;
      if (!map) map = tableTextMap(live, owners, frames);
      if (!map) return false;
      if (auto *table = QTextCursor(page->document()->findBlock(b)).currentTable()) {
        const auto cell = table->cellAt(b);
        if (!cell.isValid() || nextPos > cell.lastPosition()) return false;
        const auto owner = std::find_if(owners.cbegin(), owners.cend(), [&](const CellOwner &o) {
          return o.table == table && o.row == cell.row() && o.column == cell.column();
        });
        if (owner == owners.cend()) return false;
        const auto value = serializeCellMarkdown(table, cell.row(), cell.column(), page->pureMarkdown);
        const auto prior = QStringView(markdown).sliced(owner->first, owner->last-owner->first);
        const auto part = SourceEdit::RangeBuilder<>::middle(prior,value);
        if (!part.removed && !part.added) return true;
        const int lower = map->at(a-1).last, upper = map->at(end).first;
        const int first = owner->first+part.before;
        if (lower < 0 || lower >= first || upper < first+part.removed) return false;
        // The removed slice is contained in the original int-sized cell.
        changes.append({first,int(part.removed),value.mid(part.after,part.added)});
        return true;
      }
      if (QStringView(visible.text).mid(a, end-a) == QStringView(live).mid(b, nextPos-b)) return true;
      if (a == map->plain.size()) return false;
      const int pos = map->literalOffset(a,end-a,markdown.size());
      if (pos < 0 ||
          QStringView(markdown).mid(pos, end-a) != QStringView(visible.text).mid(a, end-a)) return false;
      changes.append({pos, end-a, live.mid(b, nextPos-b)});
      return true;
    };
    for (const auto run : visible.runs) {
      if (!gap(run.original, run.start)) return false;
      a = run.original+run.length;
      b = run.start+run.length;
    }
    if (!gap(visible.text.size(), live.size())) return false;
    std::sort(changes.begin(), changes.end(), [](const auto &a, const auto &b) { return a.first < b.first; });
    SourceEdit::RangeBuilder<> builder(markdown);
    for (const auto &c : std::as_const(changes))
      if (!builder.replace(c.first, c.removed, c.inserted)) return false;
    const auto candidate = std::move(builder).commit();
    if (!candidate || !rendersAsEdited(*candidate, output)) return false;
    SourceFormat::Origins command;
    command.text = markdown;
    command.runs = {{0, 0, int(markdown.size())}};
    for (auto it = changes.crbegin(); it != changes.crend(); ++it)
      command.replace(it->first, it->removed, it->inserted.size());
    auto edit = SourceEdit::Edit::begin(committed, command, candidate->size(), nullptr);
    if (!edit.stage(*candidate) || !std::move(edit).commit({})) return false;
    tableCommand = {};
    return true;
  }

  // Repeated tables have indistinguishable plain text. Match the actual
  // table, row and column before proposing an edit. The index describes
  // the pre-edit spelling, including the two boundaries of an empty cell.
  // Never let a whole-document diff borrow a neighbouring table's owner.
  struct CellOwner {
    QTextTable *table;
    int row, column, first, last;
  };
  std::optional<MarkdownCursorMap> tableTextMap(const QString &live, QList<CellOwner> &owners,
                                                 const QList<FrameRange> &structural = {}) const {
    const auto &before = bodyBaseline.visible.text;
    auto edits = bodyBaseline.edits(live);
    // A formatting command can coexist with text edits in other cells.
    // A spelling diff omits that gap. Keep precisely the equal-text gaps
    // in the input record, using both original and live coordinates.
    int a = 0, b = 0;
    const int textEdits = edits.size();
    int cursor = 0;
    auto formatGap = [&](int end, int next) {
      if (a >= end || end > before.size() || next > live.size()) return;
      // Undo can merge the changes in adjacent cells into one notification.
      // Equal substrings inside this same grant still own their formatting.
      int x = a, y = b;
      auto unchanged = [&](int last, int stop) {
        if (last <= x || last-x != stop-y ||
            QStringView(before).mid(x,last-x) != QStringView(live).mid(y,stop-y)) return;
        for (int p = x; p < last;) {
          const auto row = QStringView(before).sliced(p,last-p);
          const int lf = row.indexOf(u'\n');
          const int count = lf < 0 ? last-p : lf;
          if (count) edits.append({p, count, y+(p-x), count});
          p += count+1;
        }
      };
      while (cursor < textEdits && edits.at(cursor).before < end) {
        const auto change = edits.at(cursor++);
        if (change.before < x || change.after < y) continue;
        unchanged(change.before, change.after);
        x = change.before+change.removed;
        y = change.after+change.added;
      }
      unchanged(end, next);
    };
    for (const auto run : bodyBaseline.visible.runs) {
      formatGap(run.original, run.start);
      a = run.original+run.length;
      b = run.start+run.length;
    }
    formatGap(before.size(), live.size());
    if (textEdits && textEdits < edits.size())
      std::inplace_merge(edits.begin(), edits.begin()+textEdits, edits.end(),
                         [](const auto &x, const auto &y) { return x.before < y.before; });
    if (edits.isEmpty()) return {};
    auto *doc = page->document();
    const auto tables = Markdown::tables(doc);
    QList<SourceFormat::TableRows> rows;
    QHash<const QTextTable *, int> tableNumber;
    MarkdownCursorMap map;
    int sourceLine = 0, sourceOffset = 0, mappedUntil = -1, mappedBlock = -1;
    bool mappedCell = false;
    auto advanceLine = [&](int row) {
      if (row < sourceLine) return false;
      while (sourceLine < row) {
        const auto next = markdown.indexOf(u'\n', sourceOffset);
        if (next < 0) return false;
        sourceOffset = next+1;
        ++sourceLine;
      }
      return true;
    };
    // If prose and a table changed together, constrain the prose lookup
    // to the interval between the two neighbouring source tables. A match
    // elsewhere in the document must not disambiguate a repeated run.
    int interval = -1, intervalStart = 0;
    MarkdownCursorMap prose;
    // Table frame edges are stable separators. Translate them back through
    // recorded changes so identically spelled paragraphs can be paired by
    // their ordinal inside this one interval, even after disjoint edits.
    auto originalEdge = [&](int pos) {
      const auto it = std::lower_bound(edits.cbegin(), edits.cend(), pos,
          [](const auto &edit, int p) { return edit.after < p; });
      if (it == edits.cbegin()) return pos;
      const auto &last = *std::prev(it);
      const int distance = pos - last.after - last.added;
      return distance < 0 ? -1 : last.before + last.removed + distance;
    };
    auto matchInterval = [&](int number, int at) {
      const int start = number ? originalEdge(tables[number-1]->lastPosition()+1) : 0;
      const int end = number < tables.size() ? originalEdge(tables[number]->firstPosition()-1)
                                             : int(before.size());
      if (start < 0 || start > at || at >= end || end > before.size()) return -1;
      const auto rendered = QStringView(before).left(end);
      const auto mapped = QStringView(prose.plain);
      int a = start, b = 0, matched = -1;
      for (;;) {
        while (a < end && rendered[a] == u'\n') ++a;
        while (b < mapped.size() && mapped[b] == u'\n') ++b;
        if (a == end || b == mapped.size())
          return a == end && b == mapped.size() ? matched : -1;
        if (a == at) matched = b;
        do {
          if (b >= mapped.size() || rendered[a] != mapped[b]) return -1;
          ++a;
          ++b;
        } while (a < end && rendered[a] != u'\n');
        if (b < mapped.size() && mapped[b] != u'\n') return -1;
      }
    };
    for (const auto &change : edits) {
      if (change.after < 0 || change.after+change.added > live.size() ||
          change.before < 0 || change.before+change.removed > before.size())
        return {};
      if (inFrame(structural,change.after,change.after+change.added)) continue;
      const auto block = doc->findBlock(change.after);
      if (!block.isValid()) return {};
      auto *table = QTextCursor(block).currentTable();
      const auto cell = table ? table->cellAt(change.after) : QTextTableCell();
      if (table && (!cell.isValid() || cell.columnSpan() != 1 || cell.rowSpan() != 1)) return {};
      const int owner = table ? cell.firstPosition() : block.position();
      const int last = table ? cell.lastPosition() : block.position()+block.length()-1;
      if (change.after < owner || change.after+change.added > last) return {};
      if (rows.isEmpty()) {
        rows = SourceFormat::tableRows(markdown);
        if (rows.size() != tables.size()) return {};
        for (int i = 0; i < tables.size(); ++i)
          tableNumber.insert(tables.at(i), i);
        map.plain = before;
        map.sourceStart = QList<int>(before.size(), -1);
      }
      if (owner == mappedBlock) {
        if (change.before+change.removed > mappedUntil) return {};
        continue;
      }
      if (!table) {
        const int number = int(std::lower_bound(tables.cbegin(), tables.cend(), block.position(),
            [](const QTextTable *t, int pos) { return t->firstPosition() < pos; }) - tables.cbegin());
        if (interval != number) {
          if (!advanceLine(number ? rows[number-1].first + rows[number-1].rows + 1 : 0)) return {};
          intervalStart = sourceOffset;
          if (number < rows.size() && !advanceLine(rows[number].first)) return {};
          const int end = number == rows.size() ? markdown.size() : sourceOffset;
          prose = buildMarkdownCursorMap(markdown.mid(intervalStart, end-intervalStart));
          interval = number;
        }
        const int at = change.before-(change.after-block.position());
        if (at < 0 || at >= before.size() || (at && before[at-1] != u'\n')) return {};
        int limit = before.indexOf(u'\n', at);
        if (limit < 0) limit = before.size();
        if (limit <= at || change.before+change.removed > limit) return {};
        const auto original = QStringView(before).sliced(at, limit-at);
        int hit = -1;
        for (int pos = 0; pos < prose.plain.size();) {
          int end = prose.plain.indexOf(u'\n', pos);
          if (end < 0) end = prose.plain.size();
          if (QStringView(prose.plain).sliced(pos, end-pos) == original) {
            if (hit >= 0) {
              hit = matchInterval(number, at);
              break;
            }
            hit = pos;
          }
          pos = end+1;
        }
        if (hit < 0) return {};
        map.copyColumns(at,prose,hit,limit-at,intervalStart);
        if (at) map.sourceStart[at-1] = map.at(at).first-1;
        if (limit < before.size()) map.sourceStart[limit] = map.at(limit-1).last+1;
        mappedBlock = block.position();
        mappedUntil = limit;
        continue;
      }
      const int number = tableNumber.value(table, -1);
      if (number < 0) return {};
      mappedCell = true;
      const auto &region = rows.at(number);
      if (table->rows() != region.rows || table->columns() != region.columns) return {};
      const int row = region.first + cell.row() + int(cell.row() > 0);
      if (!advanceLine(row)) return {};
      const auto end = markdown.indexOf(u'\n', sourceOffset);
      const auto line = markdown.mid(sourceOffset, end < 0 ? -1 : end-sourceOffset);
      const auto cells = SourceFormat::tableCells(line,region.columns);
      if (cells.size() != region.columns) return {};
      auto [left, right] = cells.at(cell.column());
      const int padding = left;
      SourceFormat::trimCellPadding(line, left, right);
      if (left == right && right-padding > 1) left = right = padding+(right-padding)/2;
      auto parsed = buildMarkdownCursorMap(line.mid(left, right-left), false, false, true);
      const int at = change.before - (change.after-owner);
      if (at < 0 || at > before.size()) return {};
      // Tildes may be literal. Remove only matched pairs, and only when
      // the entire old cell proves this was the rendered spelling.
      if (!QStringView(before).mid(at).startsWith(parsed.plain))
        stripCellStrike(parsed, QStringView(before).mid(at));
      const int limit = at + parsed.plain.size();
      if (at <= 0 || limit >= before.size() || change.before+change.removed > limit ||
          before.at(at-1) != u'\n' || before.at(limit) != u'\n' ||
          QStringView(before).sliced(at, limit-at) != parsed.plain)
        return {};
      if (!bodyOwners.objectColumns(parsed,QStringView(line).sliced(left,right-left),at)) return {};
      const int start = sourceOffset+left;
      map.sourceStart[at-1] = start-1;
      map.copyColumns(at,parsed,0,limit-at,start);
      map.sourceStart[limit] = sourceOffset+right;
      owners.append({table, cell.row(), cell.column(), start, sourceOffset+right});
      mappedUntil = limit;
      mappedBlock = owner;
    }
    if ((structural.isEmpty() && !mappedCell) || mappedBlock < 0) return {};
    if (bodyBasis && sameSnapshot(bodyBasis->text(),markdown))
      bodyOwners.constrainSeparators(markdown,bodyBaseline.visible.runs,map);
    return map;
  }

  // Undoing an IME composition in a table may report the entire cell and
  // the separator as replaced. Narrow each existing gap independently.
  // Never infer a new grant from a matching occurrence elsewhere.
  std::optional<SourceFormat::Origins> narrowCellEdits(const QString &live) const {
    const auto &original = bodyBaseline.visible;
    const QStringView before(original.text), after(live);
    QList<SourceFormat::Origins::Run> kept;
    int a = 0, b = 0;
    auto gap = [&](int x, int y) {
      if (x < a || y < b || x > before.size() || y > after.size()) return false;
      const auto part = SourceEdit::RangeBuilder<>::middle(before.sliced(a,x-a),after.sliced(b,y-b));
      const int left = part.before, right = x-a-left-part.removed;
      if (left) kept.append({b, a, left});
      if (right) kept.append({y-right, x-right, right});
      return true;
    };
    for (const auto run : original.runs) {
      if (!gap(run.original, run.start) || run.length < 0 ||
          run.length > before.size()-run.original || run.length > after.size()-run.start ||
          before.sliced(run.original, run.length) != after.sliced(run.start, run.length)) return {};
      kept.append(run);
      a = run.original+run.length;
      b = run.start+run.length;
    }
    if (!gap(before.size(), after.size())) return {};
    auto origins = original;
    origins.runs = SourceFormat::OriginRuns(kept);
    return origins;
  }

  std::optional<QString> literalCellSource(const MarkdownCursorMap &map, const QString &live,
                                           const QString &exported, QList<TextDiff::Change> &proposal) {
    auto changes = bodyBaseline.edits(live);
    QString replacements;
    bool escaped = false, protectWhitespace = false;
    for (auto &change : changes) {
      auto value = live.mid(change.after, change.added);
      const auto *doc = page->document();
      if (auto *table = QTextCursor(doc->findBlock(change.after)).currentTable()) {
        const auto cell = table->cellAt(change.after);
        if (!cell.isValid()) return {};
        auto safe = encodeCellText(cell, change.after, value);
        escaped |= safe != value;
        // The importer preserves authored Unicode whitespace. New whitespace-only
        // edits still need explicit entities so other GFM readers cannot trim them.
        protectWhitespace |= safe != value && value.trimmed().isEmpty();
        value = std::move(safe);
      }
      change.after = replacements.size();
      change.added = value.size();
      replacements += value;
    }
    if (escaped || changes.size() > 1) {
      // Keep an already lossless spelling, e.g. a single literal tilde.
      if (!protectWhitespace) {
        const auto original = bodyBaseline.edits(live);
        for (bool right : {false, true}) {
          auto result = bodyBaseline.splice(markdown, live, map, original, right, &proposal);
          if (result && rendersAsEdited(*result, exported)) return result;
        }
      }
      if (!escaped) return {};
      for (bool right : {false, true}) {
        auto result = bodyBaseline.splice(markdown, replacements, map, changes, right, &proposal);
        if (result && rendersAsEdited(*result, exported)) return result;
      }
    }
    return {};
  }

  // Serialize only the particular cells for which tableTextMap proved
  // an input owner. A separate prose edit must map to a contiguous literal.
  // The original grants and full semantic check still apply to the result.
  std::optional<QString> mappedCellSource(const QList<CellOwner> &owners,
                                          const MarkdownCursorMap &map, const QString &text,
                                          CellSpelling spelling, QList<TextDiff::Change> &proposal) const {
    SourceEdit::RangeBuilder<> result(markdown);
    int shift = 0;
    const auto replace = [&](int at, int removed, QStringView inserted) {
      if (!result.replace(at, removed, inserted)) return false;
      // The owner may contain unchanged ruby, links or style delimiters.
      // Propose only the changed interior, never the entire owning cell.
      const auto old = QStringView(markdown).sliced(at, removed);
      const int limit = qMin<int>(removed, inserted.size());
      int prefix = 0, suffix = 0;
      while (prefix < limit && old.at(prefix) == inserted.at(prefix)) ++prefix;
      if (prefix && old.at(prefix-1).isHighSurrogate()) --prefix;
      while (suffix < limit-prefix &&
             old.at(removed-1-suffix) == inserted.at(inserted.size()-1-suffix)) ++suffix;
      if (suffix && old.at(removed-suffix).isLowSurrogate()) --suffix;
      if (prefix+suffix < qMax<int>(removed, inserted.size()))
        proposal.append({at+prefix, removed-prefix-suffix, at+shift+prefix, int(inserted.size())-prefix-suffix});
      shift += int(inserted.size())-removed;
      return true;
    };
    auto it = owners.cbegin();
    auto emitCell = [&]() {
      const auto cell = *it++;
      const auto value = serializeCellMarkdown(cell.table, cell.row, cell.column, page->pureMarkdown, spelling);
      return replace(cell.first, cell.last-cell.first, value);
    };
    for (const auto &edit : bodyBaseline.edits(text)) {
      if (QTextCursor(page->document()->findBlock(edit.after)).currentTable()) continue;
      if (edit.before == map.plain.size()) return {};
      const int pos = map.literalOffset(edit.before,edit.removed,markdown.size());
      if (pos < 0 || QStringView(markdown).mid(pos, edit.removed) != QStringView(map.plain).mid(edit.before, edit.removed))
        return {};
      while (it != owners.cend() && it->first < pos) if (!emitCell()) return {};
      if (!replace(pos, edit.removed, QStringView(text).mid(edit.after, edit.added))) return {};
    }
    while (it != owners.cend()) if (!emitCell()) return {};
    return std::move(result).commit();
  }

  // Patch only changed table cell source slices, preserving original table
  // pipes, padding and row separators that Edit did not authorize.
  // A column separator has no visible character. Bind its format change
  // to the matching physical field, not to an arbitrary character from a
  // neighbouring cell. Formatting cannot change the frame shape or text.
  bool publishTableFormats(const QString &output) {
    const auto &prior = bodyBaseline.exported;
    if (prior == output || !bodyBasis || !sameSnapshot(bodyBasis->text(), markdown)) return false;
    const auto grids = Markdown::tables(page->document());
    const auto source = SourceFormat::blockSources(markdown);
    const auto before = SourceFormat::blockSources(prior);
    const auto after = SourceFormat::blockSources(output);
    if (source.tables.size() != grids.size() || before.tables.size() != grids.size() ||
        after.tables.size() != grids.size()) return false;
    struct Patch { int first, length; QString text; };
    QList<Patch> patches;
    for (int i = 0; i < grids.size(); ++i) {
      const auto *table = grids[i];
      const auto raw = source.tables[i], old = before.tables[i], now = after.tables[i];
      if (bodyOwners.originalFrameEdge(raw.first) != table->firstPosition()-1 ||
          raw.columns != table->columns() || raw.rows != table->rows() ||
          raw.rows != old.rows || raw.rows != now.rows ||
          raw.columns != old.columns || raw.columns != now.columns) return false;
      for (int r = 0; r <= raw.rows; ++r) {
        auto line = [&](const QString &text, const auto &index) {
          const auto n = index.tables[i].first+r;
          return text.mid(index.starts[n],index.starts[n+1]-index.starts[n]-1);
        };
        const auto previous = line(prior,before), next = line(output,after);
        if (previous == next) continue;
        const auto original = line(markdown,source);
        const auto fields = SourceFormat::tableCells(original,raw.columns);
        const auto from = SourceFormat::tableCells(previous,raw.columns), to = SourceFormat::tableCells(next,raw.columns);
        if (fields.size() != raw.columns || from.size() != raw.columns || to.size() != raw.columns) return false;
        for (int col = 0; col < raw.columns; ++col) {
          auto [a,z] = fields[col];
          SourceFormat::trimCellPadding(original,a,z);
          const auto value = original.mid(a,z-a);
          const auto left = SourceFormat::cellValue(previous,from[col]);
          const auto right = SourceFormat::cellValue(next,to[col]);
          if (left == right) continue; // including any column padding change
          QString replacement;
          if (r == 1) {
            // Keep the original column width when adding or removing colons.
            const bool l = right.startsWith(':'), h = right.endsWith(':');
            if (l == left.startsWith(':') && h == left.endsWith(':')) continue;
            replacement = QString(qMax(1,int(value.size())-int(l)-int(h)),u'-');
            if (l) replacement.prepend(':');
            if (h) replacement.append(':');
          } else {
            const auto local = SourceEdit::project(value,left,right);
            if (!local) return false;
            replacement = *local;
          }
          if (replacement != value)
            patches.append({source.starts[raw.first+r]+a,z-a,std::move(replacement)});
        }
      }
    }
    if (patches.isEmpty()) return false;
    SourceEdit::RangeBuilder<> builder(markdown);
    SourceFormat::Origins command;
    // Origins::reset may omit a plain document without a companion.
    // A formatting command must always start with every source unit kept.
    command.text = markdown;
    command.runs = {{0, 0, int(markdown.size())}};
    for (const auto &patch : std::as_const(patches))
      if (!builder.replace(patch.first,patch.length,patch.text)) return false;
    const auto result = std::move(builder).commit();
    if (!result || !rendersAsEdited(*result,output)) return false;
    for (auto it = patches.crbegin(); it != patches.crend(); ++it)
      command.replace(it->first,it->length,it->text.size());
    auto edit = SourceEdit::Edit::begin(committed,command,result->size(),nullptr);
    return edit.stage(*result) && std::move(edit).commit({});
  }

  // A diff between two Qt exports can anchor a new item after the next
  // item's indent and checkbox. Locate the split in the logical text first,
  // then take the marker spelling from the original owner. Never borrow the
  // following line's prefix, even if both tasks have identical text.
  std::optional<QString> insertedListItem(const QString &text, const MarkdownCursorMap &map) const {
    const auto &before = bodyBaseline.visible.text;
    if (text.size() <= before.size())
      return {};
    const auto edits = bodyBaseline.edits(text);
    if (edits.size() != 1 || edits.first().removed)
      return {};
    const auto &edit = edits.first();
    const auto inserted = QStringView(text).sliced(edit.after, edit.added);
    const int newline = inserted.indexOf(u'\n');
    if (newline < 0 || inserted.lastIndexOf(u'\n') != newline)
      return {};
    const auto *doc = page->document();
    // Identical separators can make the insertion appear on either side of
    // the existing newline. Only accept a complete new sibling paragraph.
    const auto block = doc->findBlock(edit.after + (newline == 0 ? 1 : 0));
    const auto previous = block.previous();
    if (!block.isValid() || !previous.isValid() || !block.textList() ||
        previous.textList() != block.textList() || block.length() != edit.added ||
        block.position() < edit.after || block.position() > edit.after+1)
      return {};
    const int split = block.position()-1;
    if (split <= 0 || split > before.size() ||
        QStringView(text).first(split) != QStringView(before).first(split) ||
        QStringView(text).sliced(split+edit.added) != QStringView(before).sliced(split))
      return {};
    const auto gaps = TextDiff::changes(before, map.plain);
    SourceEdit::SourceOffsets offsets(gaps.cbegin(), gaps.cend());
    const auto left = map.at(offsets.locate(split-1, true)).last;
    if (left < 0 || left >= markdown.size() || markdown.at(left) == '\n')
      return {};
    const int lineStart = markdown.lastIndexOf('\n', left)+1;
    const int next = markdown.indexOf('\n', left);
    const int lineEnd = next < 0 ? markdown.size() : next;
    static const QRegularExpression prefix(R"(^([ \t]*[-+*][ \t]+)(?:\[([xX ])\]([ \t]+))?)");
    const auto match = prefix.match(markdown.mid(lineStart, lineEnd-lineStart));
    if (!match.hasMatch())
      return {};
    QString marker = match.captured(1);
    using Marker = QTextBlockFormat::MarkerType;
    const auto state = block.blockFormat().marker();
    if (state != Marker::NoMarker)
      marker += (state == Marker::Checked ? "[x]" : "[ ]") +
                (match.hasCaptured(3) ? match.captured(3) : QStringLiteral(" "));
    auto proposal = markdown;
    proposal.insert(lineEnd, "\n" + marker + block.text());
    return proposal;
  }

  // Construct a proposal from aligned visible characters only. This path
  // has no document write access. Edit independently validates the result.
  std::optional<QString> formattedSource(const MarkdownCursorMap &map) const {
    const auto &before = bodyBaseline.visible;
    const auto changes = TextDiff::changes(before.text, map.plain);
    auto gap = changes.cbegin();
    int offset = 0;
    auto sourcePos = [&](int pos) {
      while (gap != changes.cend() && gap->before + gap->removed <= pos) {
        offset = gap->after + gap->added - gap->before - gap->removed;
        ++gap;
      }
      return gap != changes.cend() && gap->before <= pos ? -1 : map.sourceStart.value(pos + offset, -1);
    };
    SourceEdit::RangeBuilder<> result(markdown);
    int first = 0;
    auto append = [&](int last) {
      if (first >= last)
        return true;
      const int left = first ? map.token(sourcePos(first - 1)).last : -1;
      const int right = last < before.text.size() ? map.token(sourcePos(last)).first : int(markdown.size());
      if ((first && left < 0) || right <= left || right > markdown.size())
        return false;
      int from = left + 1;
      while (from < right && markdown.at(from) == '\n')
        ++from;
      const auto replacement = inlineReplacement(from, right, first, last);
      return !replacement || result.replace(from, right - from, *replacement);
    };
    for (const auto &run : before.runs) {
      if (run.start != run.original || !append(run.start))
        return {};
      first = run.start + run.length;
    }
    if (!append(before.text.size()))
      return {};
    auto local = std::move(result).commit();
    if (!local || *local == markdown)
      return {};
    return local;
  }

  bool sameOwner(const QTextBlock &a, const QTextBlock &last,
                 const QTextBlock &b, const QTextBlock &end) const {
    return sameRows(page->pureMarkdown,a,last,b,end);
  }
  // Bind one mode to the comparison, including each nested table and
  // row. Later accesses to the editor cannot change it mid-traversal.
  static bool sameRows(bool pure, QTextBlock a, const QTextBlock &last,
                       QTextBlock b, const QTextBlock &end) {
    while (a.isValid() && b.isValid()) {
      if (!Markdown::OwnerComparison::sameRow(a,b,pure)) return false;
      if (a==last || b==end) return a==last && b==end;
      a=a.next();
      b=b.next();
    }
    return false;
  }
  // Parse the final combined spelling once per affected owner. Never
  // use a reconstructed source offset from the exported document.
  bool replaysOwner(const QTextBlock &first, const QTextBlock &last, const QString &wire) {
    const bool pure=page->pureMarkdown;
    QTextDocument parsed;
    parsed.setLayoutEnabled(false);
    importBody(&parsed,bodyOwners.contextual(wire),{},Formula::ReadMode::Metadata);
    const auto grids=Markdown::tables(&parsed);
    auto *table=QTextCursor(first).currentTable();
    if (!table) return grids.isEmpty() && sameRows(pure,first,last,parsed.begin(),parsed.lastBlock());
    if (grids.size()!=1) return false;
    auto *other=grids.first();
    if (other->rows()!=table->rows() || other->columns()!=table->columns() ||
        Markdown::columnAlignment(other)!=Markdown::columnAlignment(table) ||
        (!pure && !TableCss::sameLayout(other,table))) return false;
    if (parsed.begin().length()!=1 || parsed.lastBlock().length()!=1 ||
        other->firstPosition()!=1 || other->lastPosition()!=parsed.characterCount()-2) return false;
    return sameRows(pure,first,last,other->firstCursorPosition().block(),other->lastCursorPosition().block());
  }
  static bool sameDocumentLayout(const QTextDocument *live, const QTextDocument *parsed, bool pure) {
    return DocumentViewProperties::same(live,parsed) &&
           Markdown::OwnerComparison::sameGrids(live,parsed,pure);
  }
  bool sameDocument(const QTextDocument *live, const QTextDocument &parsed) const {
    const bool pure=page->pureMarkdown;
    if (parsed.toRawText() != live->toRawText())
      return false;
    if (parsed.blockCount()!=live->blockCount()) return false;
    if (!sameDocumentLayout(live,&parsed,pure))
      return false;
    return sameRows(pure,live->begin(),live->lastBlock(),parsed.begin(),parsed.lastBlock());
  }
  // Defined only by the verifier's separate entry unit. The production
  // class definition and all compiled application methods are shared.
  GuidanceObservation::Wire codecPublish(QTextDocument *displayed);
  QTextDocument *codecDisplay(const GuidanceObservation::Wire &wire);
  bool codecRoundTrip();
  bool rendersAsEdited(const QString &candidate, const QString &) {
    QTextDocument parsed;
    parsed.setLayoutEnabled(false);
    DocumentViewProperties::copy(page->document(), &parsed);
    // Save verification compares authored formula metadata, never its pixels.
    importBody(&parsed, candidate, {}, Formula::ReadMode::Metadata);
    return sameDocument(page->document(), parsed);
  }
  QString exportBody(QTextDocument *doc, const SourceFormat::Origins &origins, QString *rich = nullptr) {
    auto value = Markdown::write(doc, page->pureMarkdown);
    if (page->pureMarkdown && !page->linkPage) {
      const auto restored = retainedStyles(value, origins);
      if (rich)
        *rich = restored;
    } else if (rich) {
      *rich = RichDocument::write(doc);
    }
    return value;
  }
  QString retainedStyles(QString &value, const SourceFormat::Origins &origins) {
    if (origins.rich.isEmpty() || origins.runs.isEmpty())
      return {};
    QTextDocument old, original, current;
    for (auto *doc : {&old, &original, &current}) {
      doc->setUndoRedoEnabled(false);
      doc->setLayoutEnabled(false);
      doc->setBaseUrl(page->document()->baseUrl());
      auto font = page->document()->defaultFont();
      font.setPointSizeF(headingSize(0));
      doc->setDefaultFont(font);
    }
    if (!RichDocument::read(&old, origins.rich))
      return {};
    parseSource(&original, origins.text);
    parseSource(&current, value);
    spaceParagraphs(&original);
    spaceParagraphs(&current);
    // Body edits already use rendered UTF-16 offsets. Do not match by word:
    // two identical paragraphs can have entirely different formatting.
    const bool restored = SourceStyles::restoreMapped(&current, old, &original, [&](int pos) {
      const int previous = origins.original(pos);
      if (previous < 0 || previous >= old.characterCount() || previous >= original.characterCount())
        return SourceStyles::Position{};
      return SourceStyles::Position{previous, previous};
    });
    if (!restored)
      return {};
    value = Markdown::write(&current, false);
    return RichDocument::write(&current);
  }
  void refreshBody(int anchor, int position) {
    QScopedValueRollback<bool> guard(loading, true);
    auto stack = page->history.take(page->textCursor());
    const int scroll = page->verticalScrollBar()->value();
    render();
    page->history.resume(page, std::move(stack), false);
    QTextCursor cursor(page->document());
    const int last = cursor.document()->characterCount() - 1;
    cursor.setPosition(qBound(0, anchor, last));
    cursor.setPosition(qBound(0, position, last), QTextCursor::KeepAnchor);
    Rendering::Viewpoint::locate(*page, cursor, Rendering::Landing::Preserve);
    page->viewpoint().scrollTo(scroll);
  }
  bool replaceBody(const UndoHistory::Version &version, int anchor, int position) {
    if (!SourceEdit::Edit::restore(committed, version))
      return false;
    contentDirty = sourceChanged = false;
    refreshBody(anchor, position);
    if (edited)
      edited(serializedText(markdown), html);
    return true;
  }
  void convertBody(bool whole) {
    const auto cursor = page->textCursor();
    if (isReadOnly() || editingFormula() || (!whole && !cursor.hasSelection()))
      return;
    flushContent();
    whole |= cursor.selectionStart() == 0 &&
             cursor.selectionEnd() == page->document()->characterCount() - 1;
    struct { QString markdown, html; } next;
    if (whole) {
      next.markdown = page->pureMarkdown ? viewMarkdown() : Markdown::write(page->document(), true);
    } else {
      QTextDocument styled;
      styled.setBaseUrl(page->document()->baseUrl());
      styled.setUndoRedoEnabled(false);
      styled.setLayoutEnabled(false);
      auto font = page->document()->defaultFont();
      font.setPointSizeF(headingSize(0));
      styled.setDefaultFont(font);
      auto rich = page->pureMarkdown ? html : RichDocument::write(page->document());
      if (page->pureMarkdown && !page->linkPage && rich.isEmpty())
        portableMarkdown(markdown, &rich);
      if (rich.isEmpty() || !RichDocument::read(&styled, rich) ||
          styled.toRawText() != page->document()->toRawText())
        return;
      QTextCursor range(&styled);
      range.setPosition(cursor.anchor());
      range.setPosition(cursor.position(), QTextCursor::KeepAnchor);
      Formatting::stripLayout(range);
      // Converting part of a styled run owns only its selected text.
      // Reuse the local wrapper split so unselected CSS is not rewritten
      // by the writer's default Markdown emphasis convention.
      const auto map = buildMarkdownCursorMap(markdown,true);
      const int first=range.selectionStart(), last=range.selectionEnd();
      if (map.plain==bodySpelling(&styled) && first>0 && last<map.sourceStart.size()) {
        const int from=map.at(first-1).last+1, to=map.at(last).first;
        if (from>0 && from<=to && to<=markdown.size()) {
          if (auto local=inlineReplacement(from,to,first,last,&styled))
            next.markdown=QString(markdown).replace(from,to-from,*local);
        }
      }
      if (next.markdown.isNull()) next.markdown = Markdown::write(&styled, false);
      next.html = RichDocument::write(&styled);
    }
    if (next.markdown == markdown && next.html == html)
      return;
    SourceFormat::Origins selected;
    selected.text = bodySpelling(page->document());
    selected.runs = {{0, 0, int(selected.text.size())}};
    if (whole)
      selected.runs.clear();
    else
      selected.replace(cursor.selectionStart(), cursor.selectionEnd() - cursor.selectionStart(),
                       cursor.selectionEnd() - cursor.selectionStart());
    const auto map = buildMarkdownCursorMap(markdown, true);
    auto edit = SourceEdit::Edit::begin(committed, selected, selected.text.size(), &map);
    if (!edit.stage(next.markdown))
      return;
    page->history.checkpoint(SourceEdit::Edit::version(committed), cursor);
    if (std::move(edit).commit(next.html)) {
      contentDirty = sourceChanged = false;
      refreshBody(cursor.anchor(), cursor.position());
      if (edited)
        edited(serializedText(markdown), html);
    }
  }
  void parseSource(QTextDocument *doc, const QString &text) {
    Formula::readMarkdown(doc, text, [&](const QString &src, bool display, double size) {
      return Formula::makeFormat(src, display, size > 0 ? size : headingSize(0), 1, doc,
                                 Formula::ReadMode::Metadata);
    }, {}, Formula::ReadMode::Metadata);
    Markdown::flattenNestedTables(doc);
  }
public:
  QString sourceCache(const QString &sourceText, const SourceFormat::Origins &origins) {
    if (origins.rich.isEmpty() || origins.runs.isEmpty())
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
private:
  // An owner must fit the receipt as a whole. When either boundary
  // is inside the same fence, the existing delimiters already own it.
  static QTextBlock completeCode(QTextBlock first,int start,int stop) {
    if (!Markdown::code(first) || first.position()<start ||
        Markdown::sameCodeBlock(first,first.previous())) return {};
    auto end=first;
    while (Markdown::sameCodeBlock(first,end.next())) {
      if (end.next().position()>stop) return {};
      end=end.next();
    }
    return end.position()+end.length()-1<=stop ? end : QTextBlock();
  }
  // The structural owner is a frame, even if a notification clipped
  // its invisible edge. A previously bound frame keeps its raw outer
  // pipes when a replacement owns only the cells inside it.
  bool ownsGrid(const QTextTable &grid, int start, int stop) const {
    if (start>grid.firstPosition() || stop<grid.lastPosition()) return false;
    if (start<grid.firstPosition() && stop>grid.lastPosition()) return true;
    const auto edge=bodyBaseline.visible.original(grid.firstPosition()-1);
    return edge<0 || !bodyOwners.frame(edge,grid);
  }
  // A partial frame owns its intervening separators too. Each cut cell
  // is serialized once, with paragraph boundaries inside its field. No
  // value produced here may supply the edit's raw source endpoints.
  static QString gridInterval(QTextTable *table,int start,int stop,bool pure) {
    const int a=qMax(start,table->firstPosition());
    const int z=qMin(stop,table->lastPosition());
    const auto begin=table->cellAt(a), end=table->cellAt(z);
    if (!begin.isValid() || !end.isValid()) return {};
    QString out;
    if (start<table->firstPosition()) out+=u"| ";
    for (int r=begin.row();r<=end.row();++r) {
      if (r!=begin.row()) {
        out+=u" |\n";
        if (r==1) {
          const auto header=SourceFormat::formatTable({QStringList(table->columns())},
                                                      Markdown::columnAlignment(table));
          out+=header.sliced(header.indexOf(u'\n')+1)+u'\n';
        }
        out+=u"| ";
      }
      const int first=r==begin.row() ? begin.column() : 0;
      const int last=r==end.row() ? end.column() : table->columns()-1;
      for (int c=first;c<=last;++c) {
        if (c!=first) out+=u" | ";
        const auto slot=table->cellAt(r,c);
        if (slot.row()!=r || slot.column()!=c) continue;
        out+=serializeCellSlice(table,slot,qMax(a,slot.firstPosition()),
                                qMin(z,slot.lastPosition()),pure,CellSpelling::Entity);
      }
    }
    if (stop>table->lastPosition()) out+=u" |";
    return out;
  }
  // The retained source owns the fence. Only the interior code line
  // breaks are literal here. BlockWriter handles both outer neighbours.
  static QString codeInterval(QTextBlock first,const QTextBlock &last,int start,int stop) {
    QString out;
    for (auto b=first;b.isValid();b=b.next()) {
      if (b!=first) out+=u'\n';
      const auto a=qMax(start,b.position()), z=qMin(stop,b.position()+b.length()-1);
      out+=b.text().mid(a-b.position(),z-a);
      if (b==last) break;
    }
    return out;
  }
  // Read only the receipt's interval. A visible position is never used
  // as a Markdown payload. In particular a format-only edit has to visit
  // the same fragments as a text replacement of identical length.
  QString liveGapSource(QTextBlock first, const QTextBlock &last, int start, int stop,
                        int left, int right) const {
    const bool pure=page->pureMarkdown;
    const bool ownsPrefix=start==first.position() && (left==0 || markdown.at(left-1)==u'\n');
    const bool ownsSuffix=stop==last.position()+last.length()-1 &&
                          (right==markdown.size() || markdown.at(right)==u'\n');
    auto *head=QTextCursor(first).currentTable();
    if (first==last && !head) {
      // An empty owner can carry a marker without any visible payload.
      if (ownsPrefix && ownsSuffix && !Markdown::verbatim(first) && !Markdown::bodyLine(first))
        return Markdown::writeOwner(first,first,pure);
      const auto old=bodyOwners.sourceLineAt(left);
      if (Markdown::verbatim(first) &&
          (Markdown::sourceLine(first) || (old && old->fence) || !completeCode(first,start,stop).isValid()))
        return first.text().mid(start-first.position(),stop-start);
      if (!Markdown::code(first))
        return isolateCellMarkup(markdown,left,right,Markdown::writeInlineSlice(first,start,stop,pure));
    }

    // Remove at most two partial owners. A frame or code group may
    // occupy both ends. Consume that interval once, even at zero width.
    Markdown::CutSequence cuts;
    auto begin=first, end=last;
    auto consumeHead=[&](QTextBlock through,QString value) {
      cuts.before={first,std::move(value)};
      begin=through.position()>=last.position() ? QTextBlock{} : through.next();
    };
    if (head) {
      if (!ownsGrid(*head,start,stop))
        consumeHead(head->lastCursorPosition().block(),gridInterval(head,start,stop,pure));
    } else if (Markdown::code(first)) {
      if (!completeCode(first,start,stop).isValid()) {
        auto through=first;
        while (through!=last && Markdown::sameCodeBlock(first,through.next())) through=through.next();
        consumeHead(through,codeInterval(first,through,start,stop));
      }
    } else if (!ownsPrefix) {
      consumeHead(first,Markdown::writeInlineSlice(first,start,first.position()+first.length()-1,pure));
    }
    if (begin.isValid()) {
      auto consumeTail=[&](const QTextBlock &from,QString value,bool withPrefix=false) {
        cuts.after={last,std::move(value),withPrefix};
        if (from.position()<=begin.position()) begin={};
        else end=from.previous();
      };
      if (auto *tail=QTextCursor(last).currentTable()) {
        if (!ownsGrid(*tail,start,stop))
          consumeTail(tail->firstCursorPosition().block(),gridInterval(tail,start,stop,pure));
      } else if (Markdown::code(last)) {
        if (stop<last.position()+last.length()-1 || Markdown::sameCodeBlock(last,last.next())) {
          auto from=last;
          while (from!=begin && Markdown::sameCodeBlock(last,from.previous())) from=from.previous();
          consumeTail(from,codeInterval(from,last,start,stop));
        }
      } else if (stop<last.position()+last.length()-1) {
        consumeTail(last,Markdown::writeInlineSlice(last,last.position(),stop,pure),true);
      }
    }
    return isolateCellMarkup(markdown,left,right,Markdown::writeInterval(begin,end,pure,cuts));
  }

  // Only the recorded input gaps are writable. The surrounding rows are
  // read-only context for pairing delimiters, even on the last attempt.
  QString bodyGapSpelling(const SourceEdit::Edit::Input &input, const QString &text,
                          const QList<CellOwner> &owners) {
    const auto grant = input.grant;
    const auto [before, removed, after, added] = input.change;
    const auto source = QStringView(markdown);
    const auto original = source.sliced(grant.first, grant.last-grant.first);
    auto splice = [&](int first, int last, const QString &value) {
      return original.toString().replace(first-grant.first, last-first, value);
    };
    const auto &base = bodyBaseline.visible;
    auto *doc = page->document();
    const auto first = doc->findBlock(after), last = doc->findBlock(after+added);
    const auto cell = QTextCursor(first).currentTable();
    const auto current = cell ? cell->cellAt(after) : QTextTableCell{};
    // A retained first cell cannot represent the rest of a multi-cell
    // replacement. Both cell shortcuts require the same live extent.
    const bool singleCell = current.isValid() &&
        ScopeKernel::inside(after, after+added, current.firstPosition(), current.lastPosition()) &&
        !ownsGrid(*cell,after,after+added);
    if (singleCell) {
      for (const auto &owner : owners) {
        if (owner.table != cell || current.row() != owner.row || current.column() != owner.column ||
            !grant.permits(owner.first, owner.last-owner.first)) continue;
        return splice(owner.first, owner.last, serializeCellMarkdown(
            cell, owner.row, owner.column, page->pureMarkdown, CellSpelling::Entity));
      }
    }
    // Leave the original block separators in their original pieces. They
    // can be hidden between a visible line break and the next glyph.
    auto previous = [&](int at) { return at ? int(source.lastIndexOf(u'\n', at-1))+1 : 0; };
    auto next = [&](int at) {
      const int lf = int(source.indexOf(u'\n', at));
      return lf < 0 ? int(source.size()) : lf;
    };
    int a = int(grant.first), z = int(grant.last);
    if (removed && input.first >= a && input.first < z)
      a = qMax(a, previous(input.first));
    if (removed && input.last >= a && input.last < z)
      z = qMin(z, next(input.last+1));
    while (a < z && source[a] == u'\n' && a != input.first) ++a;
    while (z > a && source[z-1] == u'\n' && z-1 != input.last) --z;
    const int left = qBound(a, input.first < 0 ? a : input.first, z);
    const int right = removed ? qBound(left, input.last < 0 ? z : input.last+1, z) : left;
    if (singleCell) {
      auto value = serializeCellSlice(cell,current,after,after+added,page->pureMarkdown,CellSpelling::Entity);
      if (!Markdown::verbatim(first))
        value = isolateCellMarkup(source,left,right,std::move(value));
      return splice(left,right,value);
    }
    const auto payload = text.mid(after, added);

    // Serialize only the live blocks intersecting this input. They provide
    // syntax, never source positions. Start with the selected glyphs, then
    // consider the adjacent opening and closing delimiters independently.
    const auto rows = Markdown::writeBlocks(first, last, page->pureMarkdown);
    const auto live = QStringView(text).sliced(first.position(),
        last.position()+last.length()-1-first.position());
    const auto map = buildMarkdownCursorMap(rows);
    const auto differences = TextDiff::changes(live, map.plain);
    auto position = [&](int at, int fallback) {
      const int pos = at-first.position();
      if (pos < 0 || pos >= live.size()) return fallback;
      int offset = 0;
      for (const auto &c : differences) {
        if (pos < c.before) break;
        if (pos < c.before+c.removed) return fallback;
        offset = c.after+c.added-c.before-c.removed;
      }
      return map.sourceStart.value(pos+offset, fallback);
    };
    const int start = map.token(position(after-1, -1)).last+1;
    int end = map.token(position(after+added, int(rows.size()))).first;
    while (end > start && rows.at(end-1) == u'\n') --end;
    const int from = map.token(position(after, -1)).first;
    const int to = map.token(position(after+added-1, -1)).last+1;
    const bool exact = added && start <= from && from < to && to <= end;
    const auto core = exact ? rows.mid(from, to-from) :
        liveGapSource(first,last,after,after+added,left,right);
    QList<QString> proposals;
    auto propose = [&](int x, int y, const QString &value) {
      auto spelling = splice(x, y, value);
      if (!proposals.contains(spelling)) proposals.append(std::move(spelling));
    };
    if (const auto gap=base.runs.gapAt(after,int(base.text.size()))) {
      if (const auto *saved=base.runs.description(*gap);
          saved && saved->body==before && saved->consumed==removed && saved->units==added &&
          a<=saved->first && saved->first<=saved->last && saved->last<=z)
        propose(saved->first,saved->last,saved->source);
    }
    propose(left, right, core);
    if (!removed && added && a<z && first==last && !Markdown::verbatim(first)) {
      // The two sides of an invisible formatting boundary can have
      // different insertion styles. Check both against the live runs.
      propose(a,a,payload);
      propose(z,z,payload);
      for (const auto &[lo,hi] : Formatting::inlineCodeRanges(first)) {
        const int from=qMax(lo,after), stop=qMin(hi,after+added);
        if (from>=stop) continue;
        const auto quoted=Markdown::quoteCode(text.mid(from,stop-from));
        auto inserted=payload;
        inserted.replace(from-after,stop-from,quoted);
        propose(a,a,inserted);
        propose(z,z,inserted);
        const auto edge=source.sliced(a,z-a);
        propose(a,z,inserted+edge.toString()+"<!---->");
        propose(a,z,"<!---->"+edge.toString()+inserted);
      }
    }
    if (exact) {
      propose(a, right, rows.mid(start, to-start));
      propose(left, z, rows.mid(from, end-from));
    }
    if (end >= start && (end > start || !added))
      propose(a, z, rows.mid(start, end-start));
    if (!added) {
      propose(left, z, {});
      propose(a, right, {});
      // Deleting up to retained whitespace can leave an emphasis delimiter
      // next to a space. An empty inline element separates them without
      // consuming or re-encoding the space on the other side of the grant.
      if (z < source.size() && source[z].isSpace() && left > a)
        propose(left, z, QStringLiteral("<span></span>"));
      if (a && source[a-1].isSpace() && right < z)
        propose(a, right, QStringLiteral("<span></span>"));
    }
    // An enclosing mark can span untouched neighbours on both sides.
    // An explicit reset on a complete code unit leaves those marks and
    // their adjacent whitespace at the original source positions.
    if (added && first == last && !Markdown::verbatim(first)) {
      for (const auto &[lo,hi] : Formatting::inlineCodeRanges(first)) {
        if (lo != after || hi != after+added) continue;
        QTextCursor run(doc);
        run.setPosition(lo);
        run.setPosition(hi,QTextCursor::KeepAnchor);
        const auto f = run.charFormat();
        const auto owned = source.sliced(a,z-a);
        const auto tick = owned.indexOf(u'`'), finish = owned.lastIndexOf(u'`');
        if (tick<0 || finish<=tick) continue;
        const auto literal = owned.sliced(tick,finish+1-tick).toString();
        const auto edges = [&](int pos) {
          if (pos<first.position() || pos>=first.position()+first.length()-1) return 0;
          QTextCursor sibling(doc);
          sibling.setPosition(pos+1);
          return emphasis(sibling.charFormat()) & 7;
        };
        const auto delimit = [](int mask,bool close) {
          const auto stars = QString((mask & 1)*2+((mask & 2)>>1),u'*');
          const auto strike = mask & 4 ? QStringLiteral("~~") : QString();
          if (!mask) return QString();
          return close ? "<!---->"+stars+strike : strike+stars+"<!---->";
        };
        const auto leftMarks = edges(lo-1);
        const auto rightMarks = edges(hi);
        const auto value = Markdown::wrapEmphasis(literal,f.fontWeight()>=QFont::Bold,
                                                  f.fontItalic(),f.fontStrikeOut());
        const auto close = delimit(leftMarks,true), reopen = delimit(rightMarks,false);
        // The adjacent spaces remain inside their original scopes. An
        // empty comment supplies a legal delimiter edge without a glyph.
        propose(a,z,close + (leftMarks ? "<!---->" : "") + value +
                    (rightMarks ? "<!---->" : "") + reopen);
        if (!page->pureMarkdown) {
          auto css = Markdown::inlineCss(f);
          if (f.fontWeight()<QFont::Bold && ((leftMarks|rightMarks)&1)) css << "font-weight:normal";
          if (!f.fontItalic() && ((leftMarks|rightMarks)&2)) css << "font-style:normal";
          if (!f.fontStrikeOut() && !f.fontUnderline() && ((leftMarks|rightMarks)&4)) css << "text-decoration:none";
          propose(a+tick,a+finish+1,Markdown::styleSpan(css,literal));
        }
      }
    }
    if (auto styled = inlineReplacement(a, z, after, after+added))
      propose(a, z, *styled);
    // An incomplete punctuation run may otherwise make the parser expose
    // *other* tokens (for example, a neighbouring space entity) as source.
    // Only the new text can be quoted. The same row check below decides
    // whether the resulting spelling actually reproduces the input.
    if (added && first==last && !Markdown::verbatim(first) &&
        !payload.contains(QChar::ObjectReplacementCharacter)) {
      QString literal;
      for (const auto ch : payload) {
        if (MarkupKernel::punctuation(ch.unicode()) || ch==u' ')
          literal += "&#" + QString::number(ch.unicode()) + ";";
        else literal += ch;
      }
      if (literal != payload) propose(left,right,literal);
    }

    // A physical row can be only part of a paragraph. Grow the read window
    // geometrically up to its surrounding blank lines. Neither endpoint
    // of the original grant depends on this loop or on the exported rows.
    // Other gaps in the same paragraph are still in their original form
    // in this candidate. Compare it against this input in isolation.
    const int row = before ? int(base.text.lastIndexOf(u'\n', before-1))+1 : 0;
    const int lf = int(base.text.indexOf(u'\n', before+removed));
    const auto isolated = base.text.mid(row, lf < 0 ? -1 : lf-row).replace(before-row, removed, payload);
    int lo = previous(a), hi = next(z);
    for (int radius = 1;; radius *= 2) {
      for (const auto &proposal : proposals) {
        const auto value = proposal.mid(a-grant.first, proposal.size()-(a-grant.first)-(grant.last-z));
        auto context = markdown.mid(lo, hi-lo);
        context.replace(a-lo, z-a, value);
        QTextDocument parsed;
        parsed.setLayoutEnabled(false);
        importBody(&parsed, bodyOwners.contextual(context), {}, Formula::ReadMode::Metadata);
        const auto visible = bodySpelling(&parsed);
        if (visible==isolated && visible==live && sameOwner(first,last,parsed.begin(),parsed.lastBlock()))
          return proposal;
      }
      const int begin = lo, stop = hi;
      for (int i = 0; i < radius; ++i) {
        if (lo > 1 && source[lo-2] != u'\n') lo = previous(lo-1);
        if (hi+1 < source.size() && source[hi+1] != u'\n') hi = next(hi+1);
        if ((lo <= 1 || source[lo-2] == u'\n') &&
            (hi+1 >= source.size() || source[hi+1] == u'\n')) break;
      }
      if (begin == lo && stop == hi) break;
    }
    // The input may be one of several changes in the same block. No
    // isolated proposal matched. Consume live runs at the receipt's
    // actual positions, never the first rejected spelling or a U+FFFC
    // copied out of the plain-text projection.
    return splice(left,right,liveGapSource(first,last,after,after+added,left,right));
  }

  // An empty paragraph can change structure without changing a single
  // visible unit. Its input receipt owns one pre-bound insertion point.
  // The exported delta may supply syntax, never either endpoint.
  bool publishTerminal(const QString &text, const QString &exported, const QString &rich) {
    const auto &base = bodyBaseline.visible;
    const int point = bodyOwners.terminal();
    if (!base.runs.terminalEdited() || point<0 || point>markdown.size() ||
        !bodyBasis || !sameSnapshot(bodyBasis->text(),markdown) ||
        !text.startsWith(base.text) || !exported.startsWith(bodyBaseline.exported) ||
        exported.size()==bodyBaseline.exported.size()) return false;
    // A structural block at EOF can supply an implicit paragraph even
    // when the raw source omits the canonically exported separators.
    auto feeds = [](QStringView s) {
      qsizetype count = 0, i = s.size();
      while (i && s[i-1]==u'\n') {
        --i;
        ++count;
        while (i && s[i-1]==u' ') --i;
      }
      return count;
    };
    const auto padding = qMax<qsizetype>(0, feeds(bodyBaseline.exported) -
                                             feeds(QStringView(markdown).first(point)));
    const auto added = QString(padding,u'\n') + exported.mid(bodyBaseline.exported.size());
    const auto candidate = QString(markdown).insert(point,added);
    if (!rendersAsEdited(candidate,exported)) return false;
    return publishSlice(point,point,added,rich);
  }
  // Complete owners share the same renderer. The old interval was fixed
  // by the input, before reading a single glyph from the current version.
  static bool completeRange(const QTextBlock &first,const QTextBlock &last,int start,int stop) {
    if (!first.isValid() || !last.isValid()) return false;
    // Both endpoint blocks must be complete, including inside a frame.
    if (!ColumnKernel::whole(start,stop,first.position(),last.position()+last.length()-1,
                             Markdown::sameCodeBlock(first.previous(),first),
                             Markdown::sameCodeBlock(last,last.next()))) return false;
    auto *left=QTextCursor(first).currentTable();
    auto *right=QTextCursor(last).currentTable();
    if (!left && !right) return true;
    return left==right && ColumnKernel::whole(start,stop,left->firstPosition(),left->lastPosition(),false,false);
  }
  // A paragraph separator outside a frame has no source glyph in any
  // cell. Bind the complete run between the table and its next owner
  // once, including the continuation marker when the run was empty.
  struct FrameSpace { int prior, current; };
  using FrameSpaces = QHash<SourceFormat::CursorMap::Interval,FrameSpace>;
  QString frameSpacing(const FrameSpace &space,int first,int last) const {
    if (space.prior==space.current) return markdown.mid(first,last-first);
    if (!space.current)
      return u'\n'+SourceFormat::tableContinuation.toString()+QStringLiteral("\n\n");
    return QString(space.current==1 ? 2 : qsizetype(space.current)+2,u'\n');
  }
  void bindFrameSpaces(const QString &text, MarkdownCursorMap &map, FrameSpaces &spaces) const {
    const auto &base=bodyBaseline.visible;
    if (!bodyBasis || !sameSnapshot(bodyBasis->text(),markdown) ||
        base.runs.covered()!=text.size() || map.plain!=base.text) return;
    int x=0,y=0;
    auto bind=[&](int end,int next) {
      if ((x==end && y==next) || x<0 || y<0 || end<x || next<y ||
          x>=base.text.size() || y>=text.size() ||
          end>base.text.size() || next>text.size()) return;
      for (int n=x;n<end;++n) if (base.text.at(n)!=u'\n') return;
      for (int n=y;n<next;++n) if (text.at(n)!=u'\n') return;
      auto b=page->document()->findBlock(y);
      if (!b.isValid() || b.position()!=y || QTextCursor(b).currentTable()) return;
      const auto empty=[](const QTextBlock &row) {
        return row.isValid() && row.length()==1 && Markdown::bodyLine(row) &&
               !Markdown::sourceLine(row) && !QTextCursor(row).currentTable();
      };
      while (empty(b.previous())) b=b.previous();
      if (!b.previous().isValid()) return;
      const auto *frame=QTextCursor(b.previous()).currentTable();
      if (!frame || frame->lastPosition()+1!=b.position()) return;
      const int start=b.position(), original=x-(y-start);
      if (original<=0 || base.original(start-1)!=original-1) return;
      while (empty(b)) b=b.next();
      if (!b.isValid() || b.position()<next || QTextCursor(b).currentTable()) return;
      int oldStop=original;
      while (oldStop<base.text.size() && base.text.at(oldStop)==u'\n') ++oldStop;
      if (oldStop<end || oldStop==base.text.size() || base.original(b.position())!=oldStop) return;
      const int at=bodyOwners.frameEnd(base.original(frame->firstPosition()-1),*frame);
      if (at<0 || at>=markdown.size() || markdown.at(at)!=u'\n') return;
      int past=at;
      while (past<markdown.size() && markdown.at(past)==u'\n') ++past;
      const auto marker=SourceFormat::tableContinuation;
      const int feeds=past-at;
      const bool joined=feeds<=2 && QStringView(markdown).sliced(past).startsWith(marker);
      if (joined) {
        past+=int(marker.size());
        if (past>=markdown.size() || markdown.at(past)!=u'\n') return;
        while (past<markdown.size() && markdown.at(past)==u'\n') ++past;
      }
      // The closing Qt paragraph is visible unless a continuation
      // reuses it. The reader reserves the other two source breaks.
      if (past==markdown.size() || oldStop-original!=(joined ? 0 : qMax(1,feeds-2))) return;
      map.bindOwner(x,end,at,past,markdown.size());
      spaces.insert({x,end},{oldStop-original,b.position()-start});
    };
    for (const auto run:base.runs) {
      bind(run.original,run.start);
      x=run.original+run.length;
      y=run.start+run.length;
    }
    bind(int(base.text.size()),int(text.size()));
  }
  QString finishGap(const SourceEdit::Edit::Input &input,const MarkdownCursorMap &map,
                    const QString &text,const QList<CellOwner> &owners,const FrameSpaces &spaces) {
    const int at=input.change.before;
    const auto owner=map.ownerAt(at,at+input.change.removed);
    if (owner && owner->first==input.grant.first && owner->second==input.grant.last) {
      const int start=input.change.after, stop=start+input.change.added;
      const auto first=page->document()->findBlock(start), last=page->document()->findBlock(stop);
      const auto gap=spaces.constFind({at,at+input.change.removed});
      if (gap!=spaces.cend() && (start==stop || first.length()==1))
        return frameSpacing(gap.value(),owner->first,owner->second);
      if (completeRange(first,last,start,stop))
        return Markdown::writeOwner(first,last,page->pureMarkdown);
    }
    auto value=bodyGapSpelling(input,text,owners);
    // A virtual landing has no physical LF after the closing group.
    if (at<=0 || input.grant.first!=markdown.size() || value.isEmpty() || value.startsWith(u'\n'))
      return value;
    const auto prior=bodyOwners.lineAt(at-1);
    if (prior && prior->finalRow && prior->body.last==at-1 &&
        prior->enclosure.last==markdown.size() && bodyBaseline.visible.text.at(at-1)==u'\n')
      value.prepend(QString(Markdown::BlockBoundary::end(Markdown::BlockKind::Code).separators,u'\n'));
    return value;
  }
  [[nodiscard]] bool publishOwnedBody(const QList<CellOwner> &owners, const QString &text,
                        const MarkdownCursorMap &basis, const QString &rich) {
    auto map=basis;
    FrameSpaces spaces;
    bindFrameSpaces(text,map,spaces);
    return SourceEdit::Edit::publishGaps(SourceEdit::Edit::Host{}, committed, bodyBaseline.visible, text.size(), &map, rich,
        [&](const auto &input) { return finishGap(input,map,text,owners,spaces); });
  }

  [[nodiscard]] bool publishSourceGaps(const SourceFormat::Origins &origins, const QString &current, const QString &rich) {
    // The source widget can have a different spelling from the file.
    // Transfer only the logical change inside each issued interval. A
    // selection may include unchanged, projected units at either edge.
    const auto basis = committed.text();
    const bool projected = basis != origins.text;
    return SourceEdit::Edit::publishGaps(SourceEdit::Edit::Host{}, committed, origins, current.size(), nullptr, rich,
        [&](const auto &input) {
          const auto &change = input.change;
          const auto value = current.mid(change.after,change.added);
          if (projected) {
            const auto original = basis.mid(input.grant.first,input.grant.last-input.grant.first);
            const auto before = origins.text.mid(change.before,change.removed);
            if (const auto spelled = SourceEdit::project(original,before,value)) return *spelled;
          }
          return value;
        });
  }
  // Only a complete sequence is publishable here. It contains the raw
  // ranges signed at input and their spelling. No Qt text, Markdown export,
  // diff or heuristic search participates in the write.
  Frozen freezeWrittenBody(const SourceFormat::OriginRuns &runs, QString *visible=nullptr) const {
    const auto &base=bodyBaseline.visible.text;
    return recordedSpelling(markdown,int(base.size()),runs,base,visible);
  }
  static Frozen recordedSpelling(const QString &markdown, int originalLength,
                                  const SourceFormat::OriginRuns &runs,
                                  QStringView original={}, QString *visible=nullptr) {
    auto snapshot = std::shared_ptr<Logical::FrozenDraft>(new Logical::FrozenDraft);
    snapshot->origins.text = markdown;
    SourceEdit::RangeBuilder<> body(original);
    QList<SourceFormat::Origins::Run> retained;
    QMap<int,int> widen;
    int terminalFeeds = 0;
    int x = 0, y = 0;
    auto put = [&](const Written *writing) {
      if (!writing || writing->first<0 || writing->last<writing->first || writing->last>markdown.size()) return false;
      if (const auto &edge=writing->boundary) {
        if (edge->first<0 || edge->last<edge->first || edge->last>writing->first) return false;
        snapshot->changes.append({edge->first,edge->last-edge->first,edge->source});
      }
      const int removed = writing->last-writing->first;
      snapshot->changes.append({writing->first, removed, writing->source});
      terminalFeeds=qMax(terminalFeeds,writing->appendFeeds);
      if (writing->requiredWidth) {
        for (int at : {writing->openingEnd,writing->closingEnd}) {
          if (at<=0 || at>markdown.size()) return false;
          widen[at]=qMax(widen.value(at),writing->requiredWidth);
        }
      }
      return true;
    };
    auto append = [&](int end, int next) {
      if (end == x && next == y) return true;
      const auto gap = runs.gapAt(y, originalLength);
      if (!gap || gap->before != x || x+gap->removed != end || gap->start != y ||
          y+gap->length != next || !put(runs.description(*gap))) return false;
      if (!visible) return true;
      auto input = runs.text(y, next-y);
      if (!input) return false;
      return body.replace(x, end-x, EditHistory::textUnits(std::move(*input), EditHistory::TextSpace::BodyIndex));
    };
    for (auto it = runs.begin(); it != nullptr; ++it) {
      const auto run = *it;
      if (!append(run.original, run.start)) return {};
      if (const auto note = it.annotation(); note && !put(note.get())) return {};
      x = run.original+run.length;
      y = run.start+run.length;
    }
    if (!append(originalLength, runs.covered()) || snapshot->changes.isEmpty()) return {};
    if (!widen.isEmpty()) {
      for (auto it=widen.cbegin(); it!=widen.cend(); ++it) {
        const int at=it.key();
        const QChar marker=markdown.at(at-1);
        int start=at-1;
        while (start && markdown.at(start-1)==marker) --start;
        const int extra=it.value()-(at-start);
        if (extra<=0) continue;
        snapshot->changes.append({at,0,QString(extra,marker)});
      }
      std::stable_sort(snapshot->changes.begin(),snapshot->changes.end(),
                       [](const auto &a,const auto &b) {return a.first<b.first;});
    }
    // Content, then closing syntax, then paragraphs outside the owner.
    // Stable sorting by offset alone cannot order all three at EOF.
    constexpr int limit=(std::numeric_limits<int>::max)()-1;
    if (markdown.size()>limit) return {};
    if (terminalFeeds)
      snapshot->changes.append({int(markdown.size()),0,QString(terminalFeeds,u'\n')});
    int copied=0, emitted=0;
    for (const auto &change:std::as_const(snapshot->changes)) {
      if (!EditKernel::permits(copied,markdown.size(),change.first,change.removed)) return {};
      const int keep=change.first-copied;
      if (keep>limit-emitted || change.inserted.size()>limit-emitted-keep) return {};
      if (keep) retained.append({emitted,copied,keep});
      emitted+=keep+int(change.inserted.size());
      copied=change.first+change.removed;
    }
    const int tail=int(markdown.size())-copied;
    if (tail>limit-emitted) return {};
    if (tail) retained.append({emitted,copied,tail});
    snapshot->size=emitted+tail;
    snapshot->origins.runs = SourceFormat::OriginRuns(retained);
    if (!visible) return snapshot;
    auto text = std::move(body).commit();
    Q_ASSERT(text && text->size() == runs.covered());
    if (!text || text->size() != runs.covered()) return {};
    *visible=std::move(*text);
    return snapshot;
  }
  // The current Qt owner is exported once. When two Markdown spellings
  // have the same local interpretation, keep the original separators
  // and token spelling. A failed compaction never chooses a wider range.
  std::optional<QString> exportEditedBlock(const Logical::EditedBlocks::Block &block) {
    const bool pure=page->pureMarkdown;
    // Canonical and compact encodings have identical replay obligations.
    // A miss here delegates to the structural writer with the same input.
    auto checked=[&](const QString &wire)->std::optional<QString> {
      if (replaysOwner(block.first,block.last,wire)) return wire;
      return {};
    };
    if (block.replacesParagraph) {
      // A table supplies its closing root paragraph. Preserve the next
      // paragraph by adding its separating break inside the replacement.
      auto value=Markdown::writeInsertedFrames(block.first,block.last,pure);
      if (block.now.last<page->document()->characterCount()-1) value+=u'\n';
      return checked(value);
    }
    const auto written=Markdown::writeOwner(block.first,block.last,pure);
    const auto old=markdown.mid(block.raw.first,block.raw.last-block.raw.first);
    if (written==old) return checked(written);
    // A local check cannot borrow a paragraph from an adjacent owner.
    // Read the old spelling without asking the live document to lay out.
    const bool table=QTextCursor(block.first).currentTable()!=nullptr;
    auto canonical=[&](const QString &wire)->std::optional<QString> {
      QTextDocument parsed;
      parsed.setLayoutEnabled(false);
      importBody(&parsed,wire,{},Formula::ReadMode::Metadata);
      auto a=parsed.begin(), z=parsed.lastBlock();
      if (table) {
        const auto grids=Markdown::tables(&parsed);
        if (grids.size()!=1) return {};
        a=grids.first()->firstCursorPosition().block();
        z=grids.first()->lastCursorPosition().block();
      }
      return Markdown::writeOwner(a,z,pure);
    };
    const auto prior=canonical(old);
    if (!prior) return checked(written);
    if (*prior==written && replaysOwner(block.first,block.last,old)) return old;
    const auto compact=table ? Logical::EditedBlocks::retainGrid(old,*prior,written)
                             : SourceEdit::project(old,*prior,written);
    if (compact && *compact!=written && canonical(*compact)==written &&
        replaysOwner(block.first,block.last,*compact)) return *compact;
    return checked(written);
  }
  // Freeze all old grants before calling the writer. Each edited owner
  // contributes one value. Its neighbours, including their separators,
  // remain slices of the original source. No full export or text diff.
  Frozen freezeEditedBlocks() {
    // Explicit shape commands own a row/column identity map. A legacy
    // positional record also has its own dependent write at the footer.
    if ((!tableCommand.issued.isEmpty() && sameSnapshot(tableCommand.snapshot,markdown)) ||
        SourceFormat::LegacyFooter::find(markdown) ||
        markdown.contains(SourceFormat::tableContinuation)) return {};
    const auto &base=bodyBaseline.visible;
    auto *doc=page->document();
    if (page->pureMarkdown && (hasStyles(markdown) || !page->history.origins.rich.isEmpty())) return {};
    const auto plan=Logical::EditedBlocks::plan(base,bodyOwners,doc,int(markdown.size()));
    if (!plan) return {};
    return freezePlan(*plan,{},doc,doc->revision());
  }
  // Values are indexed by the already bound owners. A missing or stale
  // spelling cannot supply an address or serve as a replacement.
  Frozen freezePlan(const Logical::EditedBlocks &plan, const QVector<QString> &values,
                    QTextDocument *doc, int revision) {
    auto snapshot=std::shared_ptr<Logical::FrozenDraft>(new Logical::FrozenDraft);
    snapshot->origins.text=markdown;
    QList<SourceFormat::Origins::Run> retained;
    constexpr int limit=(std::numeric_limits<int>::max)()-1;
    int copied=0, emitted=0;
    for (const auto &block:plan.blocks()) {
      const int start=block.raw.first, stop=block.raw.last;
      const auto fresh=values.isEmpty() ? exportEditedBlock(block) : std::optional<QString>{};
      if (values.isEmpty() && !fresh) return {};
      const auto &value=values.isEmpty() ? *fresh : values.at(snapshot->changes.size());
      const int keep=start-copied;
      if (!BlockWriteKernel::room(limit,emitted,keep,value.size())) return {};
      if (keep) retained.append({emitted,copied,keep});
      snapshot->changes.append({start,stop-start,value});
      emitted+=keep+int(value.size());
      copied=stop;
    }
    const int tail=int(markdown.size())-copied;
    if (!BlockWriteKernel::room(limit,emitted,tail,0) || doc!=page->document() ||
        revision!=doc->revision() || !sameSnapshot(snapshot->origins.text,markdown)) return {};
    if (tail) retained.append({emitted,copied,tail});
    snapshot->origins.runs=SourceFormat::OriginRuns(retained);
    snapshot->size=emitted+tail;
    return snapshot;
  }
  // An independently valid receipt can interact with another receipt
  // through a delimiter. Rebuild each complete local candidate from the
  // old immutable spelling and every change, in original coordinates.
  // Structural commands crossing owners retain their dedicated writer.
  Frozen reconcileWritten(const Frozen &recorded) {
    if (!recorded || recorded->changes.isEmpty() ||
        !sameSnapshot(recorded->origins.text,markdown)) return {};
    auto *doc=page->document();
    const auto revision=doc->revision();
    const auto plan=Logical::EditedBlocks::plan(bodyBaseline.visible,bodyOwners,doc,int(markdown.size()));
    if (!plan) return {};
    const auto &changes=recorded->changes;
    QVector<QString> values;
    values.reserve(plan->blocks().size());
    qsizetype i=0;
    // A missing partition yields no fast-path certificate. The caller
    // can still re-export the edited owners or use the structural path.
    // No partial partition can authorize a recorded snapshot.
    for (const auto &block:plan->blocks()) {
      if (block.replacesParagraph || i==changes.size()) return {};
      const int a=block.raw.first, z=block.raw.last;
      const auto old=QStringView(markdown).sliced(a,z-a);
      SourceEdit::RangeBuilder<> merged(old);
      const auto begin=i;
      while (i<changes.size() && changes.at(i).first<=z) {
        const auto &change=changes.at(i);
        if (change.first==z && change.removed) break;
        if (!EditKernel::permits(a,z,change.first,change.removed) ||
            !merged.replace(change.first-a,change.removed,change.inserted)) return {};
        ++i;
      }
      if (i==begin) return {};
      const auto wire=std::move(merged).commit();
      if (!wire) return {};
      values.append(*wire);
    }
    if (i!=changes.size()) return {};
    bool different=false;
    for (qsizetype j=0; j<values.size(); ++j) {
      const auto &block=plan->blocks().at(j);
      auto &value=values[j];
      const bool replayed=replaysOwner(block.first,block.last,value);
      if (OwnerKernel::spelling(true,replayed)==OwnerKernel::Spelling::Export) {
        // Replace this owner only. Never retry the compacted spelling
        // that has just failed or fall back to the old frozen transaction.
        value=Markdown::writeOwner(block.first,block.last,page->pureMarkdown);
        if (!replaysOwner(block.first,block.last,value)) return {};
        different=true;
      }
    }
    if (different) return freezePlan(*plan,values,doc,revision);
    // The unchanged transaction bypasses freezePlan, but not its binding
    // to the observed document, revision and source.
    if (doc!=page->document() || revision!=doc->revision() ||
        !sameSnapshot(recorded->origins.text,markdown)) return {};
    return recorded;
  }
  // The general writer already has the final Qt projection. A draft
  // outside the fast owner's domain is just one proposal here. Re-read
  // it before passing it to Edit, without granting its computed offsets.
  std::optional<QString> structuralSpelling(const QString &exported) {
    const auto &base=bodyBaseline.visible;
    if (!bodyBasis || !sameSnapshot(bodyBasis->text(),markdown) ||
        base.runs.covered()!=page->document()->characterCount()-1) return {};
    const auto draft=freezeWrittenBody(base.runs);
    if (!draft) return {};
    const auto candidate=spelling(draft);
    if (candidate && rendersAsEdited(*candidate,exported)) return candidate;
    return {};
  }
  bool saveWrittenBody() {
    const auto &base = bodyBaseline.visible;
    if (inSource() || !bodyLoaded || !bodyBasis || !sameSnapshot(bodyBasis->text(), markdown) ||
        (!html.isEmpty() && page->pureMarkdown) || page->linkPage || projectedDraft || pendingSection ||
        base.runs.covered() != page->document()->characterCount()-1) return false;
    QString text;
    auto snapshot=reconcileWritten(freezeWrittenBody(base.runs,&text));
    if (!snapshot) {
      snapshot=freezeEditedBlocks();
      if (!snapshot) return false;
      text=bodySpelling(page->document());
    }
    // Cached rich text may accompany the same owned source edit, but can
    // neither choose the offsets nor prevent the literal edit being used.
    std::optional<QString> companion;
    if (!html.isEmpty()) companion = RichDocument::write(page->document());
    const bool published = publishFrozen(committed, snapshot, companion);
    Q_ASSERT_X(published, "Body writeback", "Every accepted input has its own authorized source spelling");
    if (!published) return false;
    draft.invalidate();
    sourceMatchesSnapshot = false;
    deferBodyExport(text,nullptr,&snapshot->origins.runs);
    // A native import can enter the windowed view after loading. Give
    // that first save the same read-only draft as a windowed import,
    // without replacing a live source view or its undo history.
    if (!sourceVisited && !indexedSource && page->viewpoint().windowed() &&
        markdown.size() >= WritingPage::windowThreshold) {
      QScopedValueRollback<bool> guard(loading, true);
      prepareSource(markdown);
      prepareDraft();
    }
    return true;
  }
public:
  // The source pane need never exist for a body save. Reconcile verified
  // line patches with independent input gaps, in order. In particular a
  // repeated paragraph must match both its rank and its live UTF-16 offset.
  // Only then may the raw spelling and the visible baseline advance together.
  bool saveIndexedDraft() {
    if (!editedFences.isEmpty() || inSource() || sourceLoaded || sourceVisited || !indexedSource || !bodyLoaded ||
        page->linkPage || !sourceMatchesSnapshot || sourceChanged || projectedDraft || pendingSection ||
        !html.isEmpty() || !baselineHtml.isEmpty() || !page->history.origins.rich.isEmpty() ||
        !sameSnapshot(sourceEdits.text, markdown) || !sameSnapshot(baselineMarkdown, markdown) ||
        !sameSnapshot(sourceBaseline, markdown) || !sourceEdits.intact() ||
        !draft.prepared(page->document()) || !draft.changed() || !indexedSource->plainRoundTrip())
      return false;
    const auto patches = planDraft(false);
    if (patches.isEmpty()) return false;
    const auto &base = bodyBaseline.visible;
    SourceEdit::RangeBuilder<> visible(base.text);
    auto snapshot = std::shared_ptr<Logical::FrozenDraft>(new Logical::FrozenDraft);
    snapshot->origins = sourceEdits;
    snapshot->size = markdown.size();
    auto it = patches.crbegin();
    int x = 0, y = 0;
    const int total = page->document()->characterCount()-1;
    auto gap = [&](int end, int next) {
      if (end < x || next < y || end > base.text.size() || next > total) return false;
      if (end == x && next == y) return true;
      if (it == patches.crend() || it->liveStart != y || it->removed != end-x ||
          it->inserted.size() != next-y) return false;
      const int at = indexedSource->position(it->peerRow)+it->offset;
      if (at < 0 || at+it->removed > markdown.size() ||
          QStringView(markdown).sliced(at, it->removed) != QStringView(base.text).sliced(x, end-x) ||
          !visible.replace(x, it->removed, it->inserted)) return false;
      snapshot->changes.append({at, it->removed, it->inserted});
      snapshot->size += next-y-(end-x);
      ++it;
      return true;
    };
    for (const auto run : base.runs) {
      if (!gap(run.original, run.start)) return false;
      x = run.original+run.length;
      y = run.start+run.length;
    }
    if (!gap(base.text.size(), total) || it != patches.crend()) return false;
    const auto spelling = std::move(visible).commit();
    if (!spelling || spelling->size() != total) return false;
    for (auto change = snapshot->changes.crbegin(); change != snapshot->changes.crend(); ++change)
      snapshot->origins.runs.replace(change->first, change->removed, change->inserted);
    const QString prior = markdown;
    if (!publishFrozen(committed, snapshot)) return false;

    for (const auto &patch : patches) {
      const int at = indexedSource->position(patch.peerRow)+patch.offset;
      if (!indexedSource->replace(at, patch.removed, patch.inserted)) {
        indexedSource->reset(markdown);
        indexedOutline.reset(*indexedSource);
        break;
      }
      indexedOutline.change(*indexedSource, patch.peerRow, 1, 1);
    }
    cachedSourceHeadings.reset();
    outlinePair->ready = false;
    navigation = {};
    draft.accept();
    if (!draft.rebasePrepared(prior, markdown)) draft.invalidate();
    acceptSource(markdown, markdown);
    deferBodyExport(*spelling);
    return true;
  }

  // A legal edit already owns its content. Publishing it is total. Do not
  // reintroduce a rejection channel for individual node kinds, history,
  // source switches or renderer availability. Only the storage layer can
  // report a failed physical write or a conflicting external version.
  void flushContent(bool commitFormula = true) {
    if (readingEdit->active())
      readingEdit->finish();
    if (commitFormula)
      finishFormula(true, false, false);
    if (!contentDirty)
      return;
    if (pendingFences && !inSource())
      page->history.preservePrevious([&](const auto &runs) { return freezeWrittenBody(runs); });
    DocumentProgress::Scope progress("正在整理文档更改…", 5, this);
    // Keep local view switches free of serialization. At a real save,
    // prefer the exact raw draft if the paired body still agrees with it.
    pairedHistory = {};
    const bool previousSection = bool(pendingSection);
    // Advance a current paired view first. Publishing a detached spelling
    // first would invalidate the other pane and discard its undo endpoint.
    const bool indexed = saveIndexedDraft();
    if (!indexed && !inSource() && draft.changed() && (pendingSection ||
        (sourceLoaded && sourceVisited && sameSnapshot(baselineMarkdown, markdown) &&
         sameSnapshot(sourceEdits.text, markdown) && baselineHtml.isEmpty() &&
         page->history.origins.rich.isEmpty() && sourceHistory.origins.rich.isEmpty())))
      projectDraft(true);
    const bool indexedSave = indexed || saveWrittenBody();
    const bool pairedBody = !inSource() && projectedDraft &&
        (pendingSection || (html.isEmpty() && sameSnapshot(sourceEdits.text, markdown) &&
                            sameSnapshot(baselineMarkdown, markdown))) &&
        draft.current(page->document(), source->document()) && !draft.changed();
    if (pendingSection && !inSource() && !pairedBody) {
      // A later edit may have changed structure in the body. Recover the
      // exact source and the pre-edit visible basis before reconciling it.
      Q_ASSERT(uneditedBody);
      if (!publishFrozen(committed, pendingSection)) {
        const auto exact = spelling(pendingSection);
        Q_ASSERT(exact);
        if (!publishSourceGaps(pendingSection->origins, exact ? *exact : sourceUnits(), {})) return;
      }
      auto original = uneditedBody();
      bodyBasis.reset();
      bodyBaseline.visible.text = bodySpelling(original.get());
      bodyBaseline.exported = exportBody(original.get(), uneditedOrigins);
      uneditedBody = {};
      uneditedOrigins = {};
      pendingSection.reset();
      sectionSpelling.reset();
      draft.invalidate();
      projectedDraft = false;
      sourceMatchesSnapshot = false;
    }
    if (indexedSave) {
      progress.set(3);
    } else if (inSource() || pairedBody) {
      const bool tracking = !page->linkPage && html.isEmpty() && baselineHtml.isEmpty() &&
          sameSnapshot(sourceEdits.text, markdown) && sameSnapshot(baselineMarkdown, markdown) &&
          draft.changed() && draft.current(page->document(), source->document());
      const bool rawMatches = sameSnapshot(sourceEdits.text, markdown);
      const auto local = rawMatches && (tracking || pairedBody || previousSection || projectedDraft ||
                                       sourceEdits.runs.covered() == source->document()->characterCount()-1)
          ? spelling(freezeChanges(source->document(), sourceEdits)) : std::optional<QString>();
      const auto current = local ? *local : sourceUnits();
      progress.set(1);
      const auto &origins = sourceHistory.origins;
      sourceChanged = current != sourceBaseline || !origins.intact() || (!hasStyles(sourceBaseline) && origins.rich != baselineHtml);
      const auto projected = rawMatches ? std::optional<QString>(current)
                                        : SourceEdit::project(markdown, sourceEdits.text, current);
      progress.set(2);
      const QString body = projected.value_or(current);
      const QString rich = sourceChanged ? sourceCache(body, origins) : baselineHtml;
      progress.set(3);
      auto edit = SourceEdit::Edit::begin(committed, sourceEdits, current.size(), nullptr);
      if ((!edit.stage(body) || !std::move(edit).commit(rich)) &&
          !publishSourceGaps(sourceEdits,current,rich)) return;
      pendingSection.reset();
      if (pairedBody)
        sourceHistory.markSerialized(SourceEdit::Edit::version(committed));
      resetSourceEdits(markdown == current ? markdown : current);
      const bool paired = projectedDraft && draft.current(page->document(), source->document()) && !draft.changed();
      if (markdown == current && html.isEmpty() && (page->pureMarkdown || paired || tracking) &&
          page->viewpoint().windowed()) {
        sourceBaseline = baselineMarkdown = markdown;
        baselineHtml = html;
        sourceMatchesSnapshot = true;
      }
      // A save from the source tab may precede the next view switch. Keep
      // the hidden body in step using the same verified patches as a switch.
      if (sourceMatchesSnapshot && draft.changed() && projectDraft(false) < 0 && projectSourceSection())
        projectedDraft = true;
      if (projectedDraft && draft.current(page->document(), source->document()) && !draft.changed() &&
          sourceMatchesSnapshot && sameSnapshot(baselineMarkdown, markdown)) {
        sourceChanged = false;
        const auto visible = previousSection && sectionSpelling
            ? spelling(freezeChanges(page->document(), *sectionSpelling))
            : bodyBasis && !previousSection
            ? spelling(freezeChanges(page->document(), bodyBaseline.visible)) : std::optional<QString>();
        deferBodyExport(visible ? *visible : QString());
        page->history.markSerialized(SourceEdit::Edit::version(committed));
      } else {
        if (previousSection || (inSource() && !bodyRepresents(markdown, html))) sourceChanged = true;
        draft.invalidate();
      }
      sectionSpelling.reset();
    } else {
      const auto text = bodySpelling(page->document());
      const bool noTables = Markdown::tables(page->document()).isEmpty();
      QList<CellOwner> owners;
      const auto cells = noTables ? std::optional<MarkdownCursorMap>() : tableTextMap(text, owners);
      const auto map = cells ? *cells : documentCursorMap();
      progress.set(1);
      if (uneditedBody) {
        bodyBaseline.exported = exportBody(uneditedBody().get(), uneditedOrigins);
        uneditedBody = {};
        uneditedOrigins = {};
      }
      QString nextHtml;
      progress.set(2);
      const auto exported = exportBody(page->document(), page->history.origins, &nextHtml);
      progress.set(3);
      const auto sibling = insertedListItem(text, map);
      QList<TextDiff::Change> cellProposal;
      const auto literalCells = cells ? literalCellSource(map, text, exported, cellProposal) : std::optional<QString>();
      const auto structural=literalCells ? std::optional<QString>{} : structuralSpelling(exported);
      const auto projected = literalCells ? SourceEdit::Projection{*literalCells, true}
          : structural ? SourceEdit::Projection{*structural,true}
          : sibling && rendersAsEdited(*sibling, exported)
          ? SourceEdit::Projection{*sibling, true}
          : bodyBaseline.exported == exported && rendersAsEdited(markdown,exported)
          ? SourceEdit::Projection{markdown, true}
          : bodyBaseline.apply(markdown, text, exported,
            [&map](const QString &) { return map; },
            [this, &exported](const QString &candidate) {
              // importBody already applies the current view mode. Check
              // the precise wire being staged, never a restyled copy.
              return rendersAsEdited(candidate, exported);
            });
      auto saveBody = [&]() {
        // A zero-width command precedes ordinary gap projection. The
        // surrounding padding is not payload, even if it has no glyph.
        if (noTables && publishTerminal(text,exported,nextHtml)) return true;
        if (!noTables && nextHtml.isEmpty() && publishTableCommand(exported, text)) return true;
        if (!noTables && text == bodyBaseline.visible.text && publishTableFormats(exported)) return true;
        // Every exact route has already replayed the proposed source.
        // A changed table still needs a real delta from the stored wire.
        if (projected.exact && (noTables || text == bodyBaseline.visible.text || projected.source != markdown)) {
          // Only supply proposed positions, never grants. A second diff
          // can shift identical spaces across cell boundaries. stage() still
          // checks every replacement against the original body input grants
          // and every untouched interval against the original source.
          auto stage = [&](SourceEdit::Edit &edit) {
            if (literalCells) return edit.stageMapped(SourceEdit::Edit::Host{},projected.source,cellProposal);
            return edit.stage(projected.source);
          };
          auto edit = SourceEdit::Edit::begin(committed, bodyBaseline.visible, text.size(), &map);
          if (stage(edit)) {
            QString rich = nextHtml;
            if (projected.source != exported && hasStyles(projected.source))
              rich.clear();
            if (std::move(edit).commit(rich))
              return true;
          }
          if (cells && projected.source != exported) {
            if (const auto narrowed = narrowCellEdits(text)) {
              auto retry = SourceEdit::Edit::begin(committed, *narrowed, text.size(), &map);
              if (stage(retry) &&
                  std::move(retry).commit(hasStyles(projected.source) ? QString() : nextHtml))
                return true;
            }
          }
          if (page->pureMarkdown && !page->linkPage && noTables &&
              html.isEmpty() && nextHtml.isEmpty() && !hasStyles(markdown)) {
            if (const auto precise = literalGrantMap(text)) {
              auto retry = SourceEdit::Edit::begin(committed, bodyBaseline.visible, text.size(), &*precise);
              if (retry.stage(projected.source) && std::move(retry).commit({})) return true;
            }
          }
        }
        if (cells) {
          for (const auto spelling : {CellSpelling::Normal, CellSpelling::Escaped, CellSpelling::Entity}) {
            QList<TextDiff::Change> proposal;
            const auto local = mappedCellSource(owners, map, text, spelling, proposal);
            if (!local || *local == markdown || !SourceFormat::balancedStyles(*local) ||
                !rendersAsEdited(*local, exported)) continue;
            auto edit = SourceEdit::Edit::begin(committed, bodyBaseline.visible, text.size(), &map);
            const bool staged = spelling==CellSpelling::Normal ? edit.stage(*local)
                : edit.stageMapped(SourceEdit::Edit::Host{},*local,proposal);
            if (staged && std::move(edit).commit(hasStyles(*local) ? QString() : nextHtml)) return true;
          }
        }
        if (text == bodyBaseline.visible.text && !page->pureMarkdown) {
          // A prior local split can leave different source and export
          // spellings. Accept the new spelling only if it fits the original
          // grants exactly and the resulting document still round-trips.
          if (!projected.exact && bodyBaseline.exported != markdown) {
            auto aligned = SourceEdit::Edit::begin(committed, bodyBaseline.visible, text.size(), &map);
            if (aligned.stage(exported) && SourceFormat::balancedStyles(exported) &&
                rendersAsEdited(exported, exported) &&
                std::move(aligned).commit(nextHtml))
              return true;
          }
          // Adjacent emphasis can switch between Markdown and CSS when
          // a neighbouring format changes. Never rewrite its untouched owner.
          auto retry = SourceEdit::Edit::begin(committed, bodyBaseline.visible, text.size(), &map);
          auto local = formattedSource(map);
          if (local) {
            // Project simultaneous structural edits against the same representation.
            QTextDocument parsed;
            parsed.setLayoutEnabled(false);
            importBody(&parsed, *local, {}, Formula::ReadMode::Metadata);
            local = SourceEdit::project(*local, Markdown::write(&parsed), exported);
          }
          if (local && *local != markdown && SourceFormat::balancedStyles(*local) &&
              rendersAsEdited(*local, exported) && retry.stage(*local) &&
              std::move(retry).commit({}))
            return true;
        }
        // Both representations describe the same owned edit. Preserve
        // literal source outside its owners even when the Qt export uses
        // different syntax or has a different number of frame separators.
        return publishOwnedBody(owners, text, map, nextHtml);
      };
      // A reentrant reload owns the newer state. Never mark a stale
      // publication as the clean baseline of that document.
      if (!saveBody()) return;
      bodyBaseline.reset(text, exported);
      bindBodyOwners(markdown);
      bodyBasis = SourceEdit::Edit::version(committed);
      if (markdown.size() >= WritingPage::windowThreshold && page->viewpoint().windowed()) {
        // Rebuild the read-only navigation index at the serialization
        // boundary. Never invent undo checkpoints for an unvisited view.
        QScopedValueRollback<bool> guard(loading, true);
        if (!sourceVisited)
          prepareSource(markdown);
        if (projectedDraft && draft.current(page->document(), source->document()) && !draft.changed() &&
            sourceUnits() == markdown && html.isEmpty()) {
          sourceBaseline = baselineMarkdown = markdown;
          baselineHtml = html;
          sourceMatchesSnapshot = true;
          resetSourceEdits(markdown);
          sourceHistory.markSerialized(SourceEdit::Edit::version(committed));
        }
        prepareDraft();
      } else {
        draft.invalidate();
      }
    }
    // Only a published source and its matching persistent root may
    // advance the clean baseline, regardless of the active pane.
    if (!inSource() && !editedFences.isEmpty()) finishFenceWidths();
    if (pendingFences) reconcileFences();
    contentDirty = false;
    progress.set(4);
    projectedDraft = false;
    (inSource() ? sourceHistory : page->history).markSerialized(SourceEdit::Edit::version(committed));
    if (edited)
      edited(serializedText(markdown), html);
  }
  void setAssetDirectory(const QString &dir, bool relocate = false) {
    const auto oldBase = page->document()->baseUrl();
    page->document()->setBaseUrl(QUrl::fromLocalFile(dir + "/"));
    if (relocate)
      page->imageFiles.relocate(oldBase, page->document()->baseUrl());
  }
  QString assetDirectory() const { return page->document()->baseUrl().toLocalFile(); }
  void setNotebookDirectory(const QString &dir) {
    setAssetDirectory(QDir(dir).filePath("main"));
  }
  QString linkDirectory() const { return assetDirectory(); }
private:
  QJsonArray columnContext(const QByteArray &revision) const {
    const auto &font = page->document()->defaultFont();
    const auto scripts = ScriptFonts::defaults(font);
    return {1, QString::fromLatin1(revision), page->viewpoint().displayZoom(), page->viewport()->logicalDpiY(),
            page->viewport()->devicePixelRatioF(), font.toString(), QJsonArray::fromStringList(scripts.primary),
            scripts.english, codeFont().toString(), page->pureMarkdown, Formula::fullHeightInline(page->document()),
            preferences().value("fitLargeImages", true).toBool(), preferences().value("fitLargeTables", true).toBool()};
  }
public:
  QByteArray columnSnapshot(const QByteArray &revision) const {
    if (revision.isEmpty() || inSource() || hasPendingEdits()) return {};
    const auto grids = page->viewpoint().learnedColumns();
    if (grids.isEmpty()) return {};
    return QJsonDocument(QJsonArray{columnContext(revision), grids}).toJson(QJsonDocument::Compact);
  }
  void restoreColumns(const QByteArray &revision, const QByteArray &snapshot) {
    if (revision.isEmpty() || snapshot.isEmpty() || inSource() || hasPendingEdits()) return;
    const auto saved = QJsonDocument::fromJson(snapshot).array();
    if (saved.size() == 2 && saved.first().toArray() == columnContext(revision))
      page->restoreColumns(saved.last().toArray());
  }
  ViewPosition viewPosition() const {
    const bool raw = inSource();
    const auto cursor = raw ? source->textCursor() : page->textCursor();
    const auto edge = viewportStart();
    auto *view = raw ? static_cast<QAbstractScrollArea *>(source) : page;
    return {raw, cursor.anchor(), cursor.position(), view->verticalScrollBar()->value(),
            view->horizontalScrollBar()->value(), edge.position(),
            (raw ? source->viewpoint() : page->viewpoint()).lineTop(edge).value_or(0)};
  }
  // Regenerating a list can move or remove the old cursor's row. Preserve
  // the viewport in pixels, without following a stale character offset.
  void reloadListing(const QString &body) {
    const auto saved = viewPosition();
    load(body, {});
    showSource(false);
    if (!saved.raw) {
      page->viewpoint().scrollAcross(saved.left);
      page->viewpoint().scrollTo(saved.top);
    }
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
      Rendering::Viewpoint::locate(*view, cursor, Rendering::Landing::Preserve);
      if (saved.top > 0 && !saved.raw && page->wantsWindow() && !page->viewpoint().windowed())
        page->enterReadWindow();
      if (saved.top > 0 && !saved.raw && page->viewpoint().windowed()) {
        // The prefix estimate can change between visits. Restore the
        // exact character and its saved thumb position in a single frame.
        cursor.setPosition(qBound(0, saved.first, end));
        page->alignToViewportTop(cursor, saved.y, saved.top);
      } else {
        view->viewpoint().scrollTo(saved.top);
        if (saved.top > 0 || (saved.raw && saved.left > 0)) {
          cursor.setPosition(qBound(0, saved.first, end));
          alignToViewportTop(cursor, saved.y);
        }
      }
      // Pinning the target can publish the first wide table or source
      // line in the viewport. An earlier pan would be clamped to zero.
      view->viewpoint().scrollAcross(saved.left);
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
      if (raw && RawCode::fencedLine(line, fence))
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
        saved->sourceText = sourceUnits();
    }
    if (saved->body.empty() && saved->source.empty())
      return {};
    return saved;
  }
  void loadFile(const QString &body, const QString &rich, const QString &ending = {},
                bool startInSource = false) {
    // The old document has already been saved or discarded by the caller.
    // Do not render it when changing the initial view of a different file.
    loading = true;
    fileMarkdownChoice.reset();
    if (startInSource) showSource(true);
    setPureMarkdownMode(fileMarkdownMode(body, rich));
    load(body, rich, ending);
  }
private:
  void beginLoad() {
    mouseOrigin.reset();
    keyOrigin.reset();
    pressedReading = {};
    readingEdit->finish();
    clearZoomAnchor();
    preeditSelection = nullptr;
    office->showLinkLocation({});
    delimiter.reset();
    if (!formulaPanel->isHidden())
      formulaPanel->dismiss();
    page->clearImageSelection();
    uneditedBody = {};
    uneditedOrigins = {};
    contentDirty = false;
    loading = true;
  }
  void loadSnapshot(const QString &body, const QString &rich, const QString &ending,
                    const QString &normalized, bool external, const SourceEdit::Version *saved) {
    const auto pairs = body.count("\r\n");
    const auto singles = body.count('\n') + body.count('\r') - 2 * pairs;
    const bool firstIsPair = pairs && pairs == singles && body.indexOf('\r') == body.indexOf('\n') - 1;
    const bool crlf = EditorInput::preferCrlf(pairs, singles, firstIsPair, ending == "CRLF");
    lineEndings->setCurrentIndex(crlf ? 1 : 0);
    if (external)
      SourceEdit::Edit::reload(SourceEdit::Edit::Host{}, committed, normalized, rich, saved, body.contains('\r') && singles);
    else
      SourceEdit::Edit::load(committed, normalized, rich);
    originalEndings = normalizedOriginal = QString();
    originalEndingIndex = lineEndings->currentIndex();
    if (body.contains('\r') && singles) {
      originalEndings = body;
      normalizedOriginal = markdown;
    }
    Q_ASSERT_X(serializedText(markdown) == body, "Editor::load", "opening rewrote the source");
  }
  void finishLoad() {
    applyCursorOptions();
    syncTools();
    office->resetSearchTarget();
    loading = false;
    office->refreshCursorStatus();
    scheduleDictionary();
  }
  static void relocateView(ViewPosition &saved,int base,QStringView before,QStringView after) {
    Logical::ReloadMapping::move(saved.anchor,saved.position,saved.first,base,before,after);
  }
  bool sameReload(const QString &body,const QString &rich,const QString &ending,bool file,bool sameOwner) const {
    if (!sameOwner || loading || page->linkPage || contentDirty || editingInlineContent() || rich!=html)
      return false;
    return ReloadKernel::reuse(sameOwner,true,!file || page->pureMarkdown==fileMarkdownMode(body,rich),
        ending.isEmpty() || ending==lineEndingName(),rich==html,serializedText(markdown)==body);
  }
  // A clean disk snapshot is a load, never a user edit. The two live
  // documents keep their layouts and the same Viewpoint in both access modes.
  bool reloadRows(const QString &body, const QString &rich, const QString &ending, bool file,
                  ViewPosition &saved, const SourceEdit::Version *version) {
    auto *doc = page->document(), *raw = source->document();
    if (loading || contentDirty || projectedDraft || pendingSection || sourceChanged || editingInlineContent() ||
        page->linkPage || !rich.isEmpty() || !html.isEmpty() || (file && page->pureMarkdown != fileMarkdownMode(body, rich)) ||
        !bodyLoaded || bodyBaseline.visible.text.size() != doc->characterCount()-1)
      return false;
    // A small page may not have needed its source view yet. Bind its
    // immutable row index without creating or switching to the widget.
    if (!sourceLoaded && !indexedSource && !sourceVisited && !saved.raw && bodyRepresents(markdown,html)) {
      QScopedValueRollback<bool> guard(loading,true);
      prepareSource(markdown);
      prepareDraft();
    }
    if ((!sourceLoaded && !indexedSource) || !sourceMatchesSnapshot || !sameSnapshot(sourceBaseline, markdown) ||
        !sameSnapshot(baselineMarkdown, markdown) || (saved.raw && indexedSource) ||
        !(indexedSource ? draft.prepared(doc) : draft.current(doc, raw)) || draft.changed())
      return false;
    const QString normalized = version ? version->text() : RawCode::normalized(body);
    const auto before = QStringView(markdown).split(u'\n'), after = QStringView(normalized).split(u'\n');
    const auto changes = Logical::ExternalRows::closedChanges(before, after, [&](int a, int b) {
      return independentCodeRow(a, before[a], after[b]);
    });
    if (!changes || before.size() != (indexedSource ? indexedSource->rows() : raw->blockCount()))
      return false;
    auto lines = [](const auto &rows, int start, int count) {
      QStringList result;
      for (int i = 0; i < count; ++i) result.append(rows.at(start+i).toString());
      return result;
    };
    struct Update {
      Logical::DraftLines::Section change;
      SectionReplacement part;
      QString text;
    };
    QVector<Update> plan;
    QString visible;
    const auto &prior = bodyBaseline.visible.text;
    int copied = 0;
    // Preflight all hunks against the same snapshot before mutating either surface.
    for (const auto &h : *changes) {
      Logical::DraftLines::Section change{h.before, h.added, lines(before, h.before, h.removed)};
      const auto next = lines(after, h.after, h.added);
      auto part = prepareSection(change, next, true);
      if (!part || (!plan.isEmpty() && part->start <= plan.last().part.last)) return false;
      const int start = doc->findBlockByNumber(part->start).position();
      const auto last = doc->findBlockByNumber(part->last);
      visible += QStringView(prior).mid(copied, start-copied);
      visible += part->text();
      copied = last.position()+last.length()-1;
      plan.append({std::move(change), std::move(*part), next.join('\n')});
    }
    visible += QStringView(prior).mid(copied);
    beginLoad();
    pairedHistory = {};
    if (!plan.isEmpty()) {
      // Loading suppresses user edit notifications. Never retain diagnostics
      // at an old offset when a disk patch keeps the same QTextDocument.
      const auto bodyGuard = page->history.refresh();
      const auto rawGuard = sourceHistory.refresh();
      bool rebuilt = false;
      // Applying from the end preserves earlier ranks and saved UTF-16 offsets.
      for (auto it = plan.crbegin(); it != plan.crend(); ++it) {
        const auto &change = it->change;
        const auto &part = it->part;
        if (indexedSource && !rebuilt) {
          const int at = indexedSource->position(change.first);
          const int size = indexedSource->position(change.first+change.before.size()-1) +
                           change.before.last().size()-at;
          if (indexedSource->replace(at, size, it->text))
            indexedOutline.change(*indexedSource, change.first, change.before.size(), change.count);
          else {
            // Do not publish a partially updated index. The incoming snapshot
            // is authoritative even when a raw separator cannot be indexed.
            indexedSource->reset(normalized);
            indexedOutline.reset(*indexedSource);
            rebuilt = true;
          }
        } else if (!indexedSource) {
          QTextCursor range(raw->findBlockByNumber(change.first));
          const auto last = raw->findBlockByNumber(change.first+change.before.size()-1);
          range.setPosition(last.position()+last.length()-1, QTextCursor::KeepAnchor);
          if (saved.raw)
            relocateView(saved, range.selectionStart(), change.before.join('\n'), it->text);
          range.insertText(it->text);
        }
        if (!saved.raw) {
          const int at = doc->findBlockByNumber(part.start).position();
          const auto end = doc->findBlockByNumber(part.last);
          relocateView(saved, at, prior.mid(at, end.position()+end.length()-1-at), part.text());
        }
        replaceSection(part);
        draft.splice(change, part.after, part.start, part.last-part.start+1, part.count(),
                     part.leading, part.trailing);
      }
      doc->clearUndoRedoStacks();
      if (!indexedSource) raw->clearUndoRedoStacks();
      navigation = {};
    }
    if (indexedSource && !draft.rebasePrepared(markdown, normalized))
      draft.invalidate();
    loadSnapshot(body, rich, ending, normalized, true, version);
    acceptSource(markdown, markdown);
    page->history.markSerialized(SourceEdit::Edit::version(committed));
    deferBodyExport(visible);
    updateOutline();
    finishLoad();
    return true;
  }
  // Both panes share a single immutable spelling, including mixed line
  // endings. A replay uses the same bounded import and font resolution as
  // a live refresh, even if it was requested from the other pane.
  UndoHistory::External reloadPoint(bool file) {
    return std::make_shared<const UndoHistory::Reload>(
        UndoHistory::Reload{SourceEdit::Edit::version(committed), serializedText(markdown), lineEndingName(), viewPosition(), file});
  }
  void installReload(const QString &body, const QString &rich, const QString &ending, bool file,
                     const SourceEdit::Version *version = nullptr, const ViewPosition *exact = nullptr,
                     bool sameOwner = true) {
    const bool visible=inSource() ? Rendering::Viewpoint::focusVisible(*source)
                                  : Rendering::Viewpoint::focusVisible(*page);
    auto saved=viewPosition();
    lastSwitch.reset();
    if (!sameOwner || !reloadRows(body,rich,ending,file,saved,version)) {
      DocumentProgress::Scope progress("正在重新加载文档…",3,this);
      progress.set(1);
      // Keep frame markers distinct. A Qt paragraph break is one LF in
      // the text diff, as it is for unchanged row and piece reuse.
      auto contents=[&] { return EditHistory::captureUnits(saved.raw ? source->document() : page->document()); };
      const auto before=contents();
      if (file) {
        loading=true;
        setPureMarkdownMode(fileMarkdownMode(body,rich));
      }
      loadDocument(body,rich,ending,{},true,version);
      progress.set(2);
      relocateView(saved,0,before,contents());
    }
    if (exact && exact->raw==inSource()) {
      restoreView(*exact);
      return;
    }
    restoreView(saved);
    // A reader may have deliberately scrolled away from the caret.
    if (visible) {
      if (saved.raw) Rendering::Viewpoint::followFocus(*source);
      else Rendering::Viewpoint::followFocus(*page);
    }
  }
  void resumeReload(UndoHistory::Stack body, UndoHistory::Stack raw) {
    page->history.resume(page, std::move(body), false);
    sourceHistory.resume(source, std::move(raw), false);
  }
  bool replayReload(const UndoHistory::External &target, bool redo) {
    if (loading || isReadOnly() || editingInlineContent() || contentDirty) return false;
    const auto inverse = reloadPoint(target->file);
    auto body = page->history.take(page->textCursor());
    auto raw = sourceHistory.take(source->textCursor());
    const bool bodyMoved = body.transferReload(redo, target, inverse);
    const bool rawMoved = raw.transferReload(redo, target, inverse);
    if (!bodyMoved) body = {};
    if (!rawMoved) raw = {};
    installReload(target->raw.get(), target->version.rich(), target->ending, target->file,
                  &target->version, &target->view);
    resumeReload(std::move(body), std::move(raw));
    if (edited) edited(target->raw.get(), target->version.rich());
    return true;
  }
public:
  // Windows share only an immutable, published spelling. The receiving
  // window resolves it in its own cursor domain and keeps its own layout.
  bool followPublished(const Editor &writer, bool file) {
    if (!isReadOnly() || loading || contentDirty || editingInlineContent() ||
        writer.isReadOnly() || writer.loading || writer.contentDirty || writer.editingInlineContent())
      return false;
    const auto version=SourceEdit::Edit::version(writer.committed);
    const auto ending=writer.lineEndingName();
    if (sameSnapshot(version.text(),markdown) && sameSnapshot(version.rich(),html) &&
        ending==lineEndingName() && sameSnapshot(writer.originalEndings,originalEndings)) return true;
    const auto wire=writer.serializedText(version.text());
    if (sameReload(wire,version.rich(),ending,file,true)) {
      SourceEdit::Edit::reload(SourceEdit::Edit::Host{}, committed,version.text(),version.rich(),&version,!originalEndings.isNull());
      return true;
    }
    installReload(wire,version.rich(),ending,file,&version);
    return true;
  }
  void reloadView(const QString &body, const QString &rich, const QString &ending, bool file = false,
                  bool remember = true, bool sameOwner = true) {
    if (sameReload(body,rich,ending,file,sameOwner)) return;
    if (!sameOwner || !remember || page->linkPage || contentDirty || editingInlineContent()) {
      installReload(body,rich,ending,file,nullptr,nullptr,sameOwner);
      return;
    }
    const auto previous = reloadPoint(file);
    auto rendered = page->history.take(page->textCursor());
    auto raw = sourceHistory.take(source->textCursor());
    rendered.checkpointReload(previous);
    raw.checkpointReload(previous);
    installReload(body, rich, ending, file);
    resumeReload(std::move(rendered), std::move(raw));
  }
  void load(const QString &body, const QString &rich, const QString &ending = {},
            std::unique_ptr<EntryHistory> saved = {}) {
    loadDocument(body, rich, ending, std::move(saved), false, nullptr);
  }
private:
  void loadDocument(const QString &body, const QString &rich, const QString &ending,
                    std::unique_ptr<EntryHistory> saved, bool external, const SourceEdit::Version *version) {
    DocumentProgress::Scope progress("正在打开文档…", 4, this);
    beginLoad();
    sourceHighlightTimer.stop();
    outlineTimer.stop();
    outline->clear();
    outlinePair = std::make_shared<OutlinePair>();
    page->paragraphDefault = office->paragraphDefault();
    loadSnapshot(body, rich, ending, version ? version->text() : RawCode::normalized(body), external, version);
    progress.set(1);
    pairedHistory = {};
    draft.invalidate();
    projectedDraft = false;
    pendingSection.reset();
    sectionSpelling.reset();
    sourceLoaded = bodyLoaded = sourceChanged = sourceMatchesSnapshot = sourceVisited = false;
    indexedSource.reset();
    indexedOutline.clear();
    navigation = {};
    cachedSourceHeadings.reset();
    sourceBaseline.clear();
    sourceTitles.clear();
    sourceReferences.clear();
    baselineMarkdown.clear();
    baselineHtml.clear();
    const bool raw = pages->currentWidget() == source;
    // Discard dormant peer checkpoints when opening a different document.
    if (raw) {
      sourceHistory.detach();
      page->history.detach();
    }
    if (!raw || (saved && !saved->body.empty()) || !rich.isEmpty()) {
      render();
      if (saved)
        page->history.resume(page, std::move(saved->body));
    }
    progress.set(2);
    if (saved && !saved->source.empty()) {
      sourceVisited = true;
      showSourceText(saved->sourceText.get());
      sourceHistory.resume(source, std::move(saved->source));
    }
    if (raw) {
      sourceVisited = true;
      showSourceText(markdown, &progress);
      progress.phase("正在建立大纲索引…", 4, 3);
      updateOutline();
      startSourceWindow();
    } else if (!sourceLoaded) {
      if (markdown.size() >= WritingPage::windowThreshold && page->wantsWindow()) {
        prepareSource(markdown);
        prepareDraft();
      } else {
        releaseSourceView();
      }
    }
    progress.set(3);
    finishLoad();
    progress.set(4);
  }
};
static_assert(std::is_same_v<decltype(std::declval<Editor &>().flushContent()), void> &&
              std::is_same_v<decltype(std::declval<Editor &>().fileVersion()), SourceEdit::Version>,
              "Publishing an edit must always yield a concrete version");
