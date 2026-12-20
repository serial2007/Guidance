#pragma once
#include "document/markdown.h"
#include <QtWidgets>
#include <optional>
#include <type_traits>

// contentsChange reports the affected range after the edit. Keep its previous
// contents in a mirror, so normal typing copies only the affected paragraph.
class UndoHistory : public QObject {
public:
  struct Version { QString markdown, html; };
  std::function<Version(const Version &, int, int)> swapVersion;
private:
  struct State {
    int block; // -1 for a whole document (frames, lists, checkpoints)
    int count, replaceCount;
    QTextDocumentFragment content;
    QTextBlockFormat format;
    QTextCharFormat initial;
    int anchor, position;
    Markdown::LeadingList leadingList;
    SourceFormat::Origins origins;
    std::optional<QTextCharFormat> typingFormat;
    int literalStart = -1, delimiterWidth = 0;
    std::optional<Version> version;
    std::optional<Version> serialized;

    static QTextCursor range(QTextDocument *doc, int block, int count) {
      QTextCursor c(doc);
      if (block < 0)
        c.select(QTextCursor::Document);
      else {
        c = QTextCursor(doc->findBlockByNumber(block));
        const auto last = doc->findBlockByNumber(block + count - 1);
        c.setPosition(last.position() + last.length() - 1, QTextCursor::KeepAnchor);
      }
      return c;
    }
    static State capture(QTextDocument *doc, int block, int anchor, int pos,
                         int count = 1, int replaceCount = 1) {
      const auto c = range(doc, block, count);
      const QTextCursor first(doc->findBlock(c.selectionStart()));
      return {block, count, replaceCount, QTextDocumentFragment(c), first.blockFormat(),
              first.blockCharFormat(), anchor, pos, Markdown::LeadingList::capture(first.block())};
    }
    void restore(QTextDocument *doc) const {
      auto c = range(doc, block, replaceCount);
      c.beginEditBlock();
      c.removeSelectedText();
      if (block < 0 && c.currentList())
        c.setBlockFormat(QTextBlockFormat());
      if (!content.isEmpty())
        c.insertFragment(content);
      QTextCursor first(block < 0 ? doc->begin() : doc->findBlockByNumber(block));
      // Lists acquire a fresh object index when their fragment is inserted.
      auto bf = format;
      bf.setObjectIndex(first.blockFormat().objectIndex());
      first.setBlockFormat(bf);
      leadingList.restore(doc);
      if (!first.currentTable())
        first.setBlockCharFormat(initial);
      // Undoing automatic conversion means the user chose literal syntax.
      // Mark only the restored delimiters, leaving the enclosed runs intact.
      if (literalStart >= 0 && position > literalStart && position < doc->characterCount()) {
        QTextCharFormat literal;
        literal.setProperty(InlineMeta::Escaped, true);
        auto escape = [&](int from, int to) {
          c.setPosition(from);
          c.setPosition(to, QTextCursor::KeepAnchor);
          c.mergeCharFormat(literal);
        };
        if (delimiterWidth) {
          escape(literalStart, literalStart + delimiterWidth);
          escape(position - delimiterWidth, position);
        } else {
          escape(literalStart, position);
        }
      }
      c.endEditBlock();
    }
  };

  // Share the original source only at serialization boundaries. This
  // travels with its own history state, independent of stack depth.
  std::optional<Version> serialized;
  QPointer<QTextDocument> doc;
  std::shared_ptr<QTextDocument> mirror;
  QStringList sourceLines;
  QList<State> past, future;
  int undoLimit = 50, redoLimit = 50;
  bool newCommand = true, restoring = false;
  bool resizing = false, resizeRecorded = false;

  void sync() {
    if (!sourceLines.isEmpty()) {
      sourceLines = doc->toRawText().split(QChar::ParagraphSeparator);
      return;
    }
    mirror = Markdown::cloneDocument(doc);
    mirror->setProperty("guidanceZoomFactor", doc->property("guidanceZoomFactor"));
  }
  void syncSource(int block, int before, int after) {
    if (before > after)
      sourceLines.remove(block + after, before - after);
    else if (before < after)
      sourceLines.insert(block + before, after - before, QString());
    auto b = doc->findBlockByNumber(block);
    for (int i = 0; i < after; ++i, b = b.next())
      sourceLines[block + i] = b.text();
  }
  void record(int pos, int removed, int added) {
    const bool source = !sourceLines.isEmpty();
    if (restoring || (!mirror && !source))
      return;
    if (!doc->isUndoRedoEnabled() || (!automatic && !doc->isUndoAvailable())) {
      if (!automatic)
        serialized.reset();
      origins.replace(pos, removed, added);
      past.clear();
      future.clear();
      sync();
      notify();
      return;
    }
    const auto before = source ? QTextBlock() : mirror->findBlock(pos);
    const auto after = doc->findBlock(pos);
    // A split, join or paste replaces a contiguous run of paragraphs.
    // Keep the old and new extents separately so undo and redo also work
    // when the first or last paragraph is empty.
    auto extent = [](QTextBlock first, int end) {
      int count = 0;
      for (auto b = first; b.isValid(); b = b.next()) {
        if (b.textList() || QTextCursor(b).currentFrame() != b.document()->rootFrame())
          break;
        ++count;
        if (end < b.position() + b.length())
          return count;
      }
      return 0;
    };
    const int newCount = extent(after, pos + added);
    const int oldCount = source ? int(sourceLines.size()) - doc->blockCount() + newCount
                                : extent(before, pos + removed);
    const bool local = !resizing && oldCount && newCount &&
        (source || (before.blockNumber() == after.blockNumber() &&
        before.position() == after.position() &&
        mirror->blockCount() - oldCount == doc->blockCount() - newCount));
    const int block = local ? after.blockNumber() : -1;
    if (!automatic) {
      // Qt coalesces consecutive keystrokes without another undoCommandAdded.
      if (resizing ? !resizeRecorded :
           (newCommand || past.isEmpty() || past.last().block != block ||
            (local && (oldCount != 1 || newCount != 1 || past.last().replaceCount != 1)))) {
        if (source) {
          const auto lines = local ? sourceLines.mid(block, oldCount) : sourceLines;
          past.append({block, oldCount, newCount,
                       QTextDocumentFragment::fromPlainText(lines.join('\n')),
                       {}, {}, pos + removed, pos, {}, origins});
        } else {
          past.append(State::capture(mirror.get(), block, pos + removed, pos, oldCount, newCount));
          past.last().origins = origins;
        }
        past.last().serialized = serialized;
        resizeRecorded = resizing;
        if (past.size() > undoLimit)
          past.removeFirst();
      }
      serialized.reset();
      future.clear();
    }
    newCommand = automatic;
    if (source || !automatic)
      origins.replace(pos, removed, added);
    if (local && source)
      syncSource(block, oldCount, newCount);
    else if (local && mirror.use_count() == 1)
      State::capture(doc, block, 0, 0, newCount, oldCount).restore(mirror.get());
    else
      sync();
    notify();
    // Native commands supply grouping signals only; release them in batches.
    if (doc->availableUndoSteps() > 256 && !cleanup.isActive())
      cleanup.start(0);
  }
  QTimer cleanup;
  void notify() {
    if (changed)
      changed();
  }

public:
  SourceFormat::Origins origins;
  void markSerialized(Version value) {
    serialized = std::move(value);
    newCommand = true;
  }
  std::function<void(const Version &)> restored;
  // Only the commands travel with an entry. The live document, timer and
  // mirror belong to the editor and are never shared between entries.
  struct Stack {
    QList<State> past, future;
    int anchor = 0, position = 0;
    bool empty() const { return past.isEmpty() && future.isEmpty(); }
  };
  Stack snapshot() const { return {past, future}; }
  Stack take(const QTextCursor &cursor, bool checkpoint = false) {
    if (checkpoint) {
      future.clear();
      if (undoLimit > 0) {
        past.append(State::capture(doc, -1, cursor.anchor(), cursor.position()));
        past.last().origins = origins;
        past.last().serialized = serialized;
        if (past.size() > undoLimit)
          past.removeFirst();
      }
    }
    return {std::exchange(past, {}), std::exchange(future, {}),
            cursor.anchor(), cursor.position()};
  }
  template<class Edit> void resume(Edit *edit, Stack stack, bool selection = true) {
    past = std::move(stack.past);
    future = std::move(stack.future);
    newCommand = true;
    setLimits(undoLimit, redoLimit);
    if (selection && (canUndo() || canRedo())) {
      QTextCursor c(doc);
      const int last = doc->characterCount() - 1;
      c.setPosition(qBound(0, stack.anchor, last));
      c.setPosition(qBound(0, stack.position, last), QTextCursor::KeepAnchor);
      edit->setTextCursor(c);
    }
  }
  // While the editor retains this snapshot, sync() builds a fresh mirror
  // instead of overwriting the original paragraphs with a local edit.
  std::shared_ptr<QTextDocument> beforeEdit() const { return mirror; }
  bool automatic = false;
  // The view's contentsChange handler runs before record() updates the mirror.
  QTextBlock previousBlock(int pos) const {
    return mirror && !restoring ? mirror->findBlock(pos) : QTextBlock();
  }
  std::function<void()> changed;
  UndoHistory() {
    cleanup.setSingleShot(true);
    connect(&cleanup, &QTimer::timeout, this, [this] {
      if (doc && !restoring)
        doc->clearUndoRedoStacks();
    });
  }
  void setResizing(bool active) {
    resizing = active;
    resizeRecorded = false;
    newCommand = true;
  }
  void detach() {
    if (doc)
      disconnect(doc, nullptr, this, nullptr);
    cleanup.stop();
    doc.clear();
    mirror.reset();
    sourceLines.clear();
    origins = {};
    serialized.reset();
  }
  void bind(QTextDocument *document, const QString *plainText = nullptr) {
    detach();
    doc = document;
    past.clear();
    future.clear();
    setResizing(false);
    doc->clearUndoRedoStacks();
    if (plainText) {
      // Source highlighting lives on QTextLayout. Store just the original
      // lines and materialize a fragment only when a command needs it.
      sourceLines = plainText->split('\n');
      if (sourceLines.size() != doc->blockCount())
        sync();
    } else {
      sync();
    }
    connect(doc, &QTextDocument::undoCommandAdded, this,
            [this] { newCommand = true; });
    connect(doc, &QTextDocument::contentsChange, this, &UndoHistory::record);
    notify();
  }
  void setLimits(int undo, int redo) {
    undoLimit = qMax(0, undo);
    redoLimit = qMax(0, redo);
    while (past.size() > undoLimit)
      past.removeFirst();
    while (future.size() > redoLimit)
      future.removeFirst();
    notify();
  }
  bool canUndo() const { return !past.isEmpty(); }
  bool canRedo() const { return !future.isEmpty(); }
  // A conversion can change only the hidden companion, with no character
  // change for Qt to record. Keep both representations in one undo step.
  void checkpoint(Version version, const QTextCursor &cursor) {
    future.clear();
    if (undoLimit > 0) {
      State state{};
      state.block = -1;
      state.anchor = cursor.anchor();
      state.position = cursor.position();
      state.version = std::move(version);
      past.append(std::move(state));
      if (past.size() > undoLimit)
        past.removeFirst();
    }
    newCommand = true;
    notify();
  }
  void setUndoSelection(int anchor, int pos) {
    if (!past.isEmpty()) {
      past.last().anchor = anchor;
      past.last().position = pos;
    }
  }
  void setUndoMarkup(int start, int end, int width = 0) {
    if (past.isEmpty())
      return;
    setUndoSelection(end, end);
    past.last().serialized.reset();
    past.last().literalStart = start;
    past.last().delimiterWidth = width;
  }
  template<class Edit> bool step(Edit *edit, bool redo) {
    auto &from = redo ? future : past;
    auto &to = redo ? past : future;
    if (restoring || resizing || from.isEmpty() || doc != edit->document())
      return false;
    if (from.last().block >= 0 && from.last().block + from.last().replaceCount > doc->blockCount())
      return false;
    QScopedValueRollback<bool> guard(restoring, true);
    const auto state = from.takeLast();
    const auto cursor = edit->textCursor();
    if (state.version) {
      State inverse{};
      inverse.block = -1;
      inverse.anchor = cursor.anchor();
      inverse.position = cursor.position();
      inverse.version = swapVersion(*state.version, state.anchor, state.position);
      to.append(std::move(inverse));
      setLimits(undoLimit, redoLimit);
      return true;
    }
    to.append(State::capture(doc, state.block, cursor.anchor(), cursor.position(),
                             state.replaceCount, state.count));
    to.last().origins = origins;
    to.last().serialized = serialized;
    serialized = state.serialized;
    // A collapsed cursor may have left a styled run without typing the
    // next character yet. Redo must restore that insertion style as well.
    if constexpr (std::is_base_of_v<QTextEdit, Edit>) {
      if (!cursor.hasSelection()) {
        QTextCursor adjacent(doc);
        adjacent.setPosition(cursor.position());
        if (edit->currentCharFormat() != adjacent.charFormat())
          to.last().typingFormat = edit->currentCharFormat();
      }
    }
    origins = state.origins;
    if (to.size() > (redo ? undoLimit : redoLimit))
      to.removeFirst();
    state.restore(doc);
    if (state.block < 0 || mirror.use_count() > 1)
      sync();
    else if (!sourceLines.isEmpty())
      syncSource(state.block, state.replaceCount, state.count);
    else
      state.restore(mirror.get());
    newCommand = true;
    QTextCursor c(doc);
    const int last = doc->characterCount() - 1;
    c.setPosition(qBound(0, state.anchor, last));
    c.setPosition(qBound(0, state.position, last), QTextCursor::KeepAnchor);
    edit->setTextCursor(c);
    if constexpr (std::is_base_of_v<QTextEdit, Edit>) {
      if (!c.hasSelection() && (state.typingFormat || state.literalStart >= 0)) {
        auto typing = state.typingFormat.value_or(c.charFormat());
        typing.clearProperty(InlineMeta::Escaped);
        edit->setCurrentCharFormat(typing);
      }
    }
    edit->ensureCursorVisible();
    if (serialized && restored)
      restored(*serialized);
    notify();
    return true;
  }
};

struct EntryHistory {
  UndoHistory::Stack body, source;
  QString sourceText;
};
