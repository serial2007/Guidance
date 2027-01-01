#pragma once
#include "document/markdown.h"
#include "document/edit.h"
#include "document/editversion.h"
#include "editor/semanticlines.h"
#include "editor/textunits.h"
#include "editor/cellcuts.h"
#include "editor/cursorhost.h"
#include <QtWidgets>
#include <algorithm>
#include <deque>
#include <optional>
#include <type_traits>
#include <vector>
#include <variant>
namespace Logical {
struct FrozenDraft final {
private:
  friend class ::Editor;
  FrozenDraft() = default;
  FrozenDraft(const FrozenDraft &) = delete;
  FrozenDraft &operator=(const FrozenDraft &) = delete;
  struct Change { int first, removed; QString inserted; };
  SourceFormat::Origins origins;
  int size;
  QVector<Change> changes;
  struct Payload {
    SessionCache::Text source, rich;
    QList<SessionCache::Text> inserted;
  };
  std::shared_ptr<const Payload> cold;
  std::shared_ptr<const FrozenDraft> restore() const {
    auto out = std::shared_ptr<FrozenDraft>(new FrozenDraft);
    out->size = size;
    out->origins = origins;
    out->origins.text = cold->source.get();
    out->origins.rich = cold->rich.get();
    out->changes = changes;
    for (int i=0; i<out->changes.size(); ++i)
      out->changes[i].inserted = cold->inserted.at(i).get();
    return out;
  }
public:
  void measure(SessionCache::Usage &usage) const {
    if (cold || !usage.first(this)) return;
    usage.add(origins.text);
    usage.add(origins.rich);
    origins.runs.measure(usage);
    for (const auto &change : changes) usage.add(change.inserted);
  }
  static std::shared_ptr<const FrozenDraft> park(const std::shared_ptr<const FrozenDraft> &original,
                                                SessionCache::Writer &writer) {
    if (!original || original->cold) return original;
    const auto found = writer.pages.constFind(original.get());
    if (found != writer.pages.cend()) return std::static_pointer_cast<const FrozenDraft>(*found);
    auto out = std::shared_ptr<FrozenDraft>(new FrozenDraft);
    writer.pages.insert(original.get(),out);
    out->size = original->size;
    out->origins.runs = original->origins.runs;
    out->origins.runs.park(writer);
    auto payload = std::make_shared<Payload>();
    payload->source = original->origins.text;
    payload->rich = original->origins.rich;
    payload->source.park(writer);
    payload->rich.park(writer);
    for (const auto &change : original->changes) {
      out->changes.append({change.first,change.removed,{}});
      payload->inserted.append(SessionCache::Text(change.inserted));
      payload->inserted.last().park(writer);
    }
    out->cold = std::move(payload);
    return out;
  }
};
static_assert(!std::is_default_constructible_v<FrozenDraft> && !std::is_copy_constructible_v<FrozenDraft>);
} // namespace Logical

namespace EditHistory {
// Source history is independent of highlighting. Inserting a newline near
// the start must not shift every line in the unchanged suffix.
class SourceLines {
  std::unique_ptr<Logical::SemanticLines> lines;
public:
  bool isEmpty() const { return !lines; }
  // An IME layout can notify a whole paragraph, including its separator,
  // without changing the source. Equal counts alone are not evidence:
  // compare the complete affected row to the old immutable projection.
  bool unchanged(const QTextDocument *doc, int pos, int removed, int added) const {
    if (!lines || !doc || removed!=added || removed<0 || pos<0 ||
        lines->rows()!=doc->blockCount() || lines->length()!=doc->characterCount()-1) return false;
    const auto row = doc->findBlock(pos);
    return row.isValid() && removed<=row.length()-(pos-row.position()) &&
           lines->position(row.blockNumber())==row.position() &&
           lines->line(row.blockNumber())==row.text();
  }
  bool literalFenceRow(int row, QStringView before, QStringView after, QStringView language) const {
    return lines && lines->literalFenceRow(row, before, after, language);
  }
  std::optional<RawCode::FenceRange> fenceAt(const QTextBlock &block) const {
    if (!lines || !block.isValid() || lines->rows() != block.document()->blockCount() ||
        lines->length() != block.document()->characterCount()-1 ||
        lines->position(block.blockNumber()) != block.position() ||
        lines->line(block.blockNumber()) != block.text()) return {};
    return lines->fenceAt(block.blockNumber());
  }
  int size() const { return lines ? lines->rows() : 0; }
  std::optional<int> nonSpace(const QTextDocument *doc, int first, int end) const {
    if (!lines || lines->length() != doc->characterCount()-1 || size() != doc->blockCount()) return {};
    return lines->nonSpace(first, end);
  }
  void clear() { lines.reset(); }
  void adopt(std::unique_ptr<Logical::SemanticLines> prepared) { lines = std::move(prepared); }
  void reset(const QString &text) {
    if (LayoutTrace::current) ++LayoutTrace::current->sourceResets;
    lines = std::make_unique<Logical::SemanticLines>();
    lines->reset(text);
  }
  void reset(const QStringList &rows) { reset(rows.join('\n')); }
  QString text(int first, int length) const {
    Q_ASSERT(first >= 0 && length >= 0 && first+length <= size());
    return lines ? lines->text(first,first+length) : QString();
  }
  bool replace(int index, int removed, QTextBlock b, int added) {
    if (!lines || index < 0 || removed < 1 || index > size()-removed || added < 1)
      return false;
    QString next;
    for (int i = 0; i < added; ++i, b = b.next()) {
      if (!b.isValid()) return false;
      if (i) next += '\n';
      next += b.text();
    }
    const int start = lines->position(index);
    const int last = index+removed-1;
    return lines->replace(start,lines->position(last)+int(lines->line(last).size())-start,next);
  }
};

// Both complete and borrowed lists use the same text/format runs.
// A replacement character by itself says nothing about external ownership.
inline bool inlineRuns(const QTextBlock &block) {
  if (block.text().contains(QChar::ObjectReplacementCharacter)) {
    for (auto it=block.begin(); !it.atEnd(); ++it) {
      const auto f=it.fragment().charFormat();
      if (f.objectIndex()>=0 || (f.objectType()!=QTextFormat::NoObject && !f.isImageFormat()))
        return false;
    }
  }
  return true;
}

// Only splice a contiguous run inside the same logical list. Qt's object
// indices are local to each document, so never compare or copy those indices.
inline int extent(QTextBlock first, int end) {
  if (!first.isValid())
    return 0;
  const auto *list = first.textList();
  // A display formula can split a cell paragraph. Keep the complete
  // edit inside that cell and never include an adjacent frame marker.
  if (const auto *table = QTextCursor(first).currentTable()) {
    const auto cell = table->cellAt(first.position());
    if (!cell.isValid() || end > cell.lastPosition()) return 0;
    int count = 0;
    for (auto b = first; b.isValid() && b.position() <= end; b = b.next()) {
      if (b.textList() || QTextCursor(b).currentFrame() != table) return 0;
      ++count;
    }
    return count;
  }
  int count = 0;
  for (auto b = first; b.isValid(); b = b.next()) {
    if (b.textList() != list || QTextCursor(b).currentFrame() != b.document()->rootFrame() ||
        (list && !inlineRuns(b)))
      break;
    ++count;
    if (end < b.position() + b.length())
      return count;
  }
  return 0;
}
inline bool sameCellFormat(QTextCharFormat a, QTextCharFormat b) {
  // Each document allocates its own frame index, even for identical cells.
  a.setObjectIndex(-1);
  b.setObjectIndex(-1);
  return a == b;
}
inline bool sameGroup(QTextBlock old, int before, QTextBlock now, int after) {
  if (!before || !after || old.blockNumber() != now.blockNumber() ||
      old.position() != now.position() ||
      old.document()->blockCount() - before != now.document()->blockCount() - after)
    return false;
  const auto *left = QTextCursor(old).currentTable();
  const auto *right = QTextCursor(now).currentTable();
  if (left || right) {
    if (!left || !right ||
        left->firstPosition() != right->firstPosition() || left->rows() != right->rows() ||
        left->columns() != right->columns() || left->format() != right->format())
      return false;
    const auto a = left->cellAt(old.position()), b = right->cellAt(now.position());
    return a.isValid() && b.isValid() && a.row() == b.row() && a.column() == b.column() &&
           a.rowSpan() == b.rowSpan() && a.columnSpan() == b.columnSpan() &&
           old.blockNumber()+before <= a.lastCursorPosition().blockNumber()+1 &&
           now.blockNumber()+after <= b.lastCursorPosition().blockNumber()+1 &&
           sameCellFormat(a.format(), b.format());
  }
  const auto *a = old.textList(), *b = now.textList();
  if (!a || !b)
    return a == b;
  const int index = ListMarkers::rank(a, old);
  return index >= 0 && a->format() == b->format() && index == ListMarkers::rank(b, now) &&
         a->count() - before == b->count() - after;
}

// A list created or removed in its entirety has no external siblings to
// reconnect. Inline images (including rendered formulas) store their
// complete payload in the character format. A frame or indexed object
// would instead require an owner outside the captured runs.
inline bool closedRun(QTextBlock first, int count) {
  if (!first.isValid() || count <= 0) return false;
  const auto *root = first.document()->rootFrame();
  const int start = first.blockNumber();
  QSet<const QTextList *> owners;
  for (int i = 0; i < count; ++i, first = first.next()) {
    if (!first.isValid() || QTextCursor(first).currentFrame() != root) return false;
    if (!inlineRuns(first)) return false;
    const auto *list = first.textList();
    if (list) {
      // Child lists and continuation paragraphs interleave a parent's
      // items. Check the two boundaries once for each distinct owner.
      if (owners.contains(list)) continue;
      if (list->item(0) != first || list->item(list->count()-1).blockNumber()-start >= count)
        return false;
      owners.insert(list);
    } else if (first.blockFormat().objectIndex() >= 0) {
      return false;
    }
  }
  return true;
}

// A list item's implicit character format lives on the preceding separator.
// Qt can include the whole preceding item when that separator starts a nested
// list. Restore the two rows independently only for a format-only change.
inline bool listSeparator(QTextBlock old, QTextBlock now, int end) {
  auto stable = [](QTextBlock left, QTextBlock right) {
    if (!left.isValid() || !right.isValid() ||
        QTextCursor(left).currentFrame() != left.document()->rootFrame() ||
        QTextCursor(right).currentFrame() != right.document()->rootFrame() ||
        !sameGroup(left, 1, right, 1) ||
        (!left.textList() && (left.blockFormat().objectIndex() >= 0 ||
                              right.blockFormat().objectIndex() >= 0))) return false;
    const auto text = left.text();
    return !text.contains(QChar::ObjectReplacementCharacter) && text == right.text();
  };
  if (!stable(old, now)) return false;
  const auto a = old.next(), b = now.next();
  return a.isValid() && a.position() == end && a.textList() && stable(a, b);
}

// Qt's format damage can extend to the beginning of the next paragraph,
// including either edge of a list. Keep that neighbour out of the edit only
// when its root membership, style and implicit character format still match.
inline void normalizeExtent(QTextBlock old, int &oldEnd, QTextBlock now, int &newEnd) {
  // Format damage can include Qt's unselectable final sentinel. A range
  // ending there still belongs to the last paragraph on each side.
  if (old.isValid() && oldEnd == old.document()->characterCount())
    --oldEnd;
  if (now.isValid() && newEnd == now.document()->characterCount())
    --newEnd;
  if (!old.isValid() || !now.isValid() ||
      oldEnd < old.position()+old.length() || newEnd < now.position()+now.length())
    return;
  const auto a = old.document()->findBlock(oldEnd), b = now.document()->findBlock(newEnd);
  if (!a.isValid() || !b.isValid() || a.position() != oldEnd || b.position() != newEnd ||
      a.previous().textList() != old.textList() || b.previous().textList() != now.textList() ||
      bool(old.textList()) != bool(now.textList()))
    return;
  auto left = a.blockFormat(), right = b.blockFormat();
  // Qt includes a cell separator in the damage from setBlockFormat().
  // Drop only the untouched leading edge of the adjacent cell.
  if (const auto *table = QTextCursor(old).currentTable();
      table && oldEnd == newEnd && QTextCursor(a).currentTable() == table &&
      QTextCursor(b).currentTable() == QTextCursor(now).currentTable() &&
      table->cellAt(a.position()).firstPosition() == oldEnd &&
      sameGroup(old, 1, now, 1) && sameGroup(a, 1, b, 1) && left == right &&
      sameCellFormat(QTextCursor(a).blockCharFormat(), QTextCursor(b).blockCharFormat())) {
    --oldEnd;
    --newEnd;
    return;
  }
  if (old.textList()) {
    if (a.textList() || b.textList()) return;
  } else {
    // A heading split can announce both headings plus the separator before
    // a task list. Never drop an actual list edit or a nested continuation.
    const auto *x = a.textList(), *y = b.textList();
    if (!x || !y || x->item(0) != a || y->item(0) != b ||
        x->count() != y->count() || x->format() != y->format())
      return;
    // Object indices are local to the live and mirror documents.
    left.setObjectIndex(-1);
    right.setObjectIndex(-1);
  }
  if (left == right && a.text() == b.text() &&
      QTextCursor(a).currentFrame() == old.document()->rootFrame() &&
      QTextCursor(b).currentFrame() == now.document()->rootFrame() &&
      QTextCursor(a).blockCharFormat() == QTextCursor(b).blockCharFormat()) {
    --oldEnd;
    --newEnd;
  }
}

constexpr bool needsMirror(bool displayOnly, bool automatic, bool sameLength) {
  return EditKernel::mirror(displayOnly, automatic, sameLength);
}
static_assert(!needsMirror(true, true, true) && needsMirror(false, true, true) &&
              needsMirror(true, false, true) && needsMirror(true, true, false),
              "Only transient display changes can skip history synchronization");

// Prepare the complete inverse before moving either stack. Both directions
// use this operation, including edits which changed only the hidden cache.
template<class Stack, class Prepare>
constexpr bool transfer(Stack &from, Stack &to, Prepare prepare) {
  if (!EditKernel::historyStep(from.isEmpty(), &from == &to))
    return false;
  const auto target = from.constLast();
  typename Stack::value_type inverse{};
  if (!prepare(target, inverse))
    return false;
  from.removeLast();
  to.append(std::move(inverse));
  return true;
}

static_assert([] {
  struct Stack {
    using value_type = const int *;
    value_type frames[3]{};
    int count = 0;
    constexpr bool isEmpty() const { return !count; }
    constexpr value_type constLast() const { return frames[count - 1]; }
    constexpr void removeLast() { --count; }
    constexpr void append(value_type frame) { frames[count++] = frame; }
  };
  // Distinct identities even when two versions have equal visible text.
  int versions[3]{};
  Stack past{{versions, versions + 1}, 2}, future{};
  const int *live = versions + 2;
  auto step = [&](const int *target, const int *&inverse) {
    inverse = live;
    live = target;
    return true;
  };
  if (transfer(future, past, step) ||
      transfer(past, future, [](auto, auto &) { return false; }) ||
      past.count != 2 || future.count || past.constLast() != versions + 1)
    return false;
  for (int i = 1; i >= 0; --i)
    if (!transfer(past, future, step) || live != versions + i ||
        past.count != i || future.count != 2 - i || future.constLast() != versions + i + 1)
      return false;
  for (int i = 1; i <= 2; ++i)
    if (!transfer(future, past, step) || live != versions + i ||
        past.count != i || future.count != 2 - i || past.constLast() != versions + i - 1)
      return false;
  return true;
}(), "Undo and redo must move exactly one complete edit and invert each other");
} // namespace EditHistory

// contentsChange reports the affected range after the edit. Keep its previous
// contents in a mirror, so normal typing copies only the affected paragraph.
class UndoHistory : public QObject {
public:
  using Version = SourceEdit::Version;
  struct ViewPosition {
    bool raw;
    int anchor, position, top, left, first;
    qreal y;
    bool sameCursor(const ViewPosition &other) const {
      return raw == other.raw && anchor == other.anchor && position == other.position;
    }
    bool sameView(const ViewPosition &other) const {
      return sameCursor(other) && top == other.top && left == other.left;
    }
  };
  struct Reload {
    Version version;
    SessionCache::Text raw;
    QString ending;
    ViewPosition view;
    bool file;
  };
  using External = std::shared_ptr<const Reload>;
  std::function<bool(External, bool)> replayReload;
  std::function<void()> branchChanged;
  void discardReloadRedo() {
    for (int i = int(future.size())-1; i >= 0; --i) {
      if (!future.at(i).reload) continue;
      future.remove(0, i+1);
      notify();
      break;
    }
  }

  // A frozen source checkpoint is opaque to history. Only Editor can
  // validate its grants or recover the original spelling.
  using Frozen = std::shared_ptr<const Logical::FrozenDraft>;
  using Endpoint = std::variant<Version, Frozen>;
  struct InputBasis {
    Version source;
    SessionCache::Text visible;
  };
  // A view can recognise the exact local projection being replayed. The
  // history entry owns neither widgets nor callbacks into a previous editor.
  struct ProjectionId final {};
  using Projection = std::shared_ptr<const ProjectionId>;
  std::function<std::optional<Version>(const Version &, int, int)> swapVersion;
private:
  // Dragging a divider changes table properties, never the cell text.
  // Capture just the affected properties. Object numbers belong to the
  // destination document, so resolve every table by its first cell.
  struct GridTarget {
    int block = -1, row = -1, rows = 0, columns = 0;
    QTextTable *resolve(QTextDocument *document) const {
      if (!document || block < 0 || block >= document->blockCount()) return nullptr;
      const auto first = document->findBlockByNumber(block);
      auto *table = QTextCursor(first).currentTable();
      return table && table->firstPosition() == first.position() &&
             table->rows() == rows && table->columns() == columns && row < rows ? table : nullptr;
    }
  } grid;
  struct GridState {
    GridTarget target;
    QTextTableFormat format;
    QList<QPair<int,QTextTableCellFormat>> cells;
    GridState(GridTarget where, QTextTable *table) : target(where) {
      if (target.row < 0) {
        format = table->format();
        return;
      }
      for (int col = 0; col < target.columns; ++col) {
        const auto cell = table->cellAt(target.row, col);
        if (cell.column() == col && cell.rowSpan() == 1)
          cells.append({col, cell.format().toTableCellFormat()});
      }
    }
    // Re-adding a missing property can change QTextFormat equality even
    // when all property values agree. Reuse the saved order only when
    // the fields we do not own agree, keeping the current object index.
    static QTextTableCellFormat restorePadding(QTextTableCellFormat current, QTextTableCellFormat old) {
      old.setObjectIndex(current.objectIndex());
      auto base = current, prior = old;
      for (int prop : {QTextFormat::TableCellTopPadding, QTextFormat::TableCellBottomPadding}) {
        base.clearProperty(prop);
        prior.clearProperty(prop);
        if (old.hasProperty(prop)) current.setProperty(prop, old.property(prop));
        else current.clearProperty(prop);
      }
      return base == prior ? old : current;
    }
    void restore(QTextDocument *document) const {
      auto *table = target.resolve(document);
      Q_ASSERT(table);
      if (!table) return;
      if (target.row < 0) {
        auto f = format;
        f.setObjectIndex(table->format().objectIndex());
        table->setFormat(f);
        return;
      }
      auto cursor = table->firstCursorPosition();
      cursor.beginEditBlock();
      for (const auto &[col, old] : cells) {
        auto cell = table->cellAt(target.row, col);
        const auto f = restorePadding(cell.format().toTableCellFormat(), old);
        if (f != cell.format()) cell.setFormat(f);
      }
      cursor.endEditBlock();
    }
  };
  // An undo fragment may contain an entire cell or document even when
  // the user changed one character. Replay damage must never become the
  // next save's input grant. Keep just the immutable run root, scoped to
  // the exact serialization generation. Never carry a view into history.
  // The weak token admits a view rejoin only within one projection.
  // A spelling survives a save independently of that short-lived token.
  struct InputEpoch {};
  struct InputState {
    std::weak_ptr<const InputEpoch> epoch;
    SourceFormat::OriginRuns runs;
    std::optional<TextDiff::Change> receipt;
    std::optional<InputBasis> basis;
    QList<TextDiff::Change> extra;
  };
  // A serialization can fall between an operation and its undo. In that
  // case the old baseline is invalid. Replay only that step's approved
  // holes against the new baseline, in either direction. Coalesced typing
  // has a single gap regardless of the number of input notifications.
  struct StepRanges {
    SourceFormat::OriginRuns kept;
    int before = -1, after = -1;
    void record(const std::optional<TextDiff::Change> &receipt, int length) {
      if (!receipt || before == -2) { before = -2; return; }
      const auto c = *receipt;
      if (before == -1) {
        before = after = length-c.added+c.removed;
        if (before > 0) kept = {{0,0,before}};
      }
      if (c.before < 0 || c.before+c.removed > after || after-c.removed+c.added != length) {
        before = -2;
        return;
      }
      kept.replace(c.before, c.removed, c.added);
      after = length;
    }
    std::optional<TextDiff::Change> single(bool redo) const {
      if (before < 0) return {};
      std::optional<TextDiff::Change> only;
      int x = 0, y = 0;
      auto gap = [&](int end, int next) {
        if (x == end && y == next) return true;
        if (only || x != y) return false;
        only = redo ? TextDiff::Change{x,end-x,y,next-y} : TextDiff::Change{y,next-y,x,end-x};
        return true;
      };
      for (const auto run : kept) {
        if (!gap(run.original,run.start)) return {};
        x = run.original+run.length;
        y = run.start+run.length;
      }
      if (!gap(before, after)) return {};
      return only;
    }
    bool replay(SourceFormat::OriginRuns &ranges, int length, const QTextDocument *doc, bool redo) const {
      const int target = doc->characterCount()-1;
      if (before < 0 || length != (redo ? before : after) || target != (redo ? after : before))
        return false;
      int x = 0, y = 0;
      auto gap = [&](int end, int next) {
        if (x == end && y == next) return;
        const int at = redo ? y : x;
        const int inserted = redo ? next-y : end-x;
        auto value = EditHistory::captureUnits(doc, at, inserted);
        Q_ASSERT(value.size() == inserted);
        ranges.replace(at, redo ? end-x : next-y, std::move(value));
      };
      for (const auto run : kept) {
        gap(run.original, run.start);
        x = run.original+run.length;
        y = run.start+run.length;
      }
      gap(before, after);
      return true;
    }
  };
  std::shared_ptr<const InputEpoch> inputEpoch = std::make_shared<InputEpoch>();
  InputState beforeInput;
  const EditHistory::CellCuts *cellCuts = nullptr;
  struct ProjectionInput {
    const SourceFormat::Origins *destination;
    SourceEdit::PlannedInput plan;
    InputState prior;
    SourceFormat::OriginRuns candidate;
    bool accepted = false;
    bool matches(const SourceFormat::OriginRuns &before, const SourceFormat::OriginRuns &observed,
                 const TextDiff::Change &actual) const {
      const auto expected = plan.change();
      if (!before.sameRoot(prior.runs) || actual.before != expected.before ||
          actual.removed != expected.removed || actual.after != expected.after ||
          actual.added != expected.added || observed.covered() != candidate.covered())
        return false;
      const auto payload = observed.text(actual.after,actual.added);
      return payload && candidate.text(actual.after,actual.added) == payload;
    }
  };
  ProjectionInput *issuedInput = nullptr;
  std::optional<TextDiff::Change> replayRange;
  StepRanges *restoringRanges = nullptr;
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
    int readingBase = -1;
    std::optional<Version> version;
    External reload;
    std::optional<Endpoint> serialized;
    struct Item {
      QTextBlockFormat format;
      QTextCharFormat initial;
      QList<QPair<SessionCache::Text, QTextCharFormat>> runs;
      std::optional<QTextListFormat> beginList;
    };
    QList<Item> items;
    bool closed = false;
    // A document swap, native restyle or change of projection invalidates
    // the applicability of the old display defaults. Never retain a layout.
    QPointer<QAbstractTextDocumentLayout> view;
    // A synchronized editing session may touch non-adjacent paragraphs.
    // They share a history boundary, but not a contiguous Qt edit block.
    std::shared_ptr<const std::vector<State>> siblings;
    std::shared_ptr<const GridState> geometry;
    std::weak_ptr<const ProjectionId> projection;
    InputState input;
    StepRanges recorded;
    struct Parked {
      SessionCache::Text text, rich;
    };
    std::shared_ptr<const Parked> parked;
    // A text fragment has no stable byte serialization in Qt. For text
    // runs retain the exact formatting objects and page just their text.
    // Never round-trip an opaque frame or resource through HTML.
    std::shared_ptr<const QList<Item>> parkedFragment;
    int fragmentUnits = 0;
    // Of the three coordinate systems (before typing, after typing,
    // after projection), count and replaceCount name the two endpoints.
    // Dependent blocks are captured from the middle one.
    int projectionWidth = 0;
    // The editable stop after a fence is not a source paragraph. A
    // fragment is meaningful only in the projection in which it was
    // captured. Both positions are UTF-16 offsets of the preceding LF.
    int restoredStop = -1, requiredStop = -1;
    void swapFragment(State &other) {
      // The head owns the command's directed selection, source version,
      // view, input grant and history metadata, regardless of which
      // fragment happens to have the lowest physical rank.
      using std::swap;
      swap(block,other.block);
      swap(count,other.count);
      swap(replaceCount,other.replaceCount);
      swap(projectionWidth,other.projectionWidth);
      swap(content,other.content);
      swap(format,other.format);
      swap(initial,other.initial);
      swap(leadingList,other.leadingList);
      swap(items,other.items);
      swap(closed,other.closed);
      swap(parkedFragment,other.parkedFragment);
      swap(fragmentUnits,other.fragmentUnits);
    }
    void measure(SessionCache::Usage &usage) const {
      usage.add(origins.text);
      usage.add(origins.rich);
      origins.runs.measure(usage);
      input.runs.measure(usage);
      if (input.basis) {
        input.basis->source.measure(usage);
        input.basis->visible.measure(usage);
      }
      recorded.kept.measure(usage);
      if (!parkedFragment) usage.bytes += 2LL*fragmentUnits;
      if (version) version->measure(usage);
      if (serialized) {
        if (const auto *v = std::get_if<Version>(&*serialized)) v->measure(usage);
        else if (const auto &draft = std::get<Frozen>(*serialized)) draft->measure(usage);
      }
      if (reload && usage.first(reload.get())) {
        reload->version.measure(usage);
        reload->raw.measure(usage);
      }
      if (siblings && usage.first(siblings.get()))
        for (const auto &s : *siblings) s.measure(usage);
      for (const auto &item : items)
        for (const auto &run : item.runs) run.first.measure(usage);
    }
    void park(SessionCache::Writer &writer) {
      if (!parked && (!origins.text.isEmpty() || !origins.rich.isEmpty())) {
        auto payload = std::make_shared<Parked>(Parked{origins.text, origins.rich});
        payload->text.park(writer);
        payload->rich.park(writer);
        parked = std::move(payload);
        origins.text.clear();
        origins.rich.clear();
      }
      origins.runs.park(writer);
      input.runs.park(writer);
      if (input.basis) {
        input.basis->source.park(writer);
        input.basis->visible.park(writer);
      }
      recorded.kept.park(writer);
      if (version) version->park(writer);
      if (serialized) {
        if (auto *snapshot = std::get_if<Version>(&*serialized)) snapshot->park(writer);
        else *serialized = Logical::FrozenDraft::park(std::get<Frozen>(*serialized), writer);
      }
      if (reload) {
        // Both panes must resume the very same external refresh.
        const auto found = writer.pages.constFind(reload.get());
        if (found != writer.pages.cend()) reload = std::static_pointer_cast<const Reload>(*found);
        else {
          auto copy = std::make_shared<Reload>(*reload);
          writer.pages.insert(reload.get(), copy);
          copy->version.park(writer);
          copy->raw.park(writer);
          reload = std::move(copy);
        }
      }
      if (siblings) {
        auto copy = std::make_shared<std::vector<State>>(*siblings);
        for (auto &part : *copy) part.park(writer);
        siblings = std::move(copy);
      }
      for (auto &item : items)
        for (auto &run : item.runs) run.first.park(writer);
      if (content.isEmpty() || parkedFragment) return;
      QTextDocument copy;
      copy.setLayoutEnabled(false);
      copy.setUndoRedoEnabled(false);
      QTextCursor(&copy).insertFragment(content);
      if (!copy.rootFrame()->childFrames().isEmpty()) return;
      auto blocks = std::make_shared<QList<Item>>();
      for (auto b=copy.begin(); b.isValid(); b=b.next()) {
        if (b.textList()) return;
        Item item{b.blockFormat(), QTextCursor(b).blockCharFormat(), {}};
        for (auto i=b.begin(); !i.atEnd(); ++i) {
          const auto run=i.fragment();
          if (run.charFormat().objectType()!=QTextFormat::NoObject) return;
          item.runs.append({run.text(),run.charFormat()});
        }
        blocks->append(std::move(item));
      }
      for (auto &item : *blocks)
        for (auto &run : item.runs) run.first.park(writer);
      parkedFragment = std::move(blocks);
      content = {};
    }
    QTextDocumentFragment fragment() const {
      if (!parkedFragment) return content;
      QTextDocument copy;
      copy.setLayoutEnabled(false);
      copy.setUndoRedoEnabled(false);
      QTextCursor out(&copy);
      for (const auto &item : *parkedFragment) {
        if (&item == &parkedFragment->first()) {
          out.setBlockFormat(item.format);
          out.setBlockCharFormat(item.initial);
        } else out.insertBlock(item.format,item.initial);
        for (const auto &run : item.runs) out.insertText(run.first.get(),run.second);
      }
      return QTextDocumentFragment(&copy);
    }

    static State shape(GridTarget target, QTextTable *table, int anchor, int pos) {
      State result{target.block, 1, 1, {}, {}, {}, anchor, pos};
      result.geometry = std::make_shared<GridState>(target, table);
      return result;
    }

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
                         int count = 1, int replaceCount = 1, bool closed = false) {
      if (block < 0 && LayoutTrace::current) ++LayoutTrace::current->fullFragments;
      const auto c = range(doc, block, count);
      const QTextCursor first(doc->findBlock(c.selectionStart()));
      if (block >= 0 && (closed || first.currentList())) {
        State state{block, count, replaceCount, {}, {}, {}, anchor, pos};
        state.closed = closed;
        auto b = first.block();
        for (int i = 0; i < count; ++i, b = b.next()) {
          Item item{b.blockFormat(), QTextCursor(b).blockCharFormat(), {}};
          if (closed) {
            if (const auto *list = b.textList(); list && list->item(0) == b)
              item.beginList = list->format();
          }
          for (auto it = b.begin(); !it.atEnd(); ++it)
            item.runs.append({it.fragment().text(), it.fragment().charFormat()});
          state.items.append(std::move(item));
        }
        return state;
      }
      State result{block, count, replaceCount, QTextDocumentFragment(c), first.blockFormat(),
                   first.blockCharFormat(), anchor, pos, Markdown::LeadingList::capture(first.block())};
      result.fragmentUnits = c.selectionEnd()-c.selectionStart();
      return result;
    }
    // Only the first paragraph starts on a cell marker. A later block
    // owns the format of its ordinary preceding paragraph separator.
    static bool ownsInitial(const QTextCursor &first) {
      const auto *table = first.currentTable();
      if (!table) return true;
      const auto cell = table->cellAt(first.position());
      return cell.isValid() && cell.firstPosition() < first.position();
    }
    // A closed run rebuilds every list it owns. A partial list borrows
    // the live host, so every replaced block must still belong to it.
    // Check every part against the unmodified document before transfer.
    bool canReplace(const QTextDocument *doc, int firstRank) const {
      if (firstRank < 0) return block < 0 && items.isEmpty();
      if (count <= 0 || replaceCount <= 0 || firstRank > doc->blockCount()-replaceCount)
        return false;
      if (items.isEmpty()) return true;
      const auto first = doc->findBlockByNumber(firstRank);
      if (closed) return EditHistory::closedRun(first, replaceCount);
      const auto last = doc->findBlockByNumber(firstRank+replaceCount-1);
      return first.textList() && EditHistory::extent(first, last.position()) == replaceCount;
    }
    // Only a one-row edit with the same ownership mode can continue
    // a local typing command. A folded command owns additional positions.
    bool continues(int rank, bool local, int before, int after, bool sealed) const {
      if (block != rank || siblings || geometry || version || reload || projectionWidth) return false;
      return !local || (before == 1 && after == 1 && replaceCount == 1 && closed == sealed);
    }
    void restore(QTextDocument *doc) const {
      if (geometry)
        return geometry->restore(doc);
      auto c = range(doc, block, replaceCount);
      const int index = c.blockFormat().objectIndex();
      c.beginEditBlock();
      c.removeSelectedText();
      if (!items.isEmpty()) {
        // A closed fragment creates one new local object per source
        // list. Returning from a child must resume the parent even when
        // both have the same formatting. A partial edit still uses the
        // surviving host list; its siblings are outside the edit.
        QHash<int,int> groups;
        for (const auto &item : items) {
          auto bf = item.format;
          const int owner = bf.objectIndex();
          bf.setObjectIndex(closed ? groups.value(owner,-1) : index);
          if (&item == &items.first()) {
            c.setBlockFormat(bf);
            c.setBlockCharFormat(item.initial);
          } else {
            c.insertBlock(bf, item.initial);
          }
          if (item.beginList)
            groups.insert(owner, c.createList(*item.beginList)->objectIndex());
          for (const auto &run : item.runs)
            c.insertText(run.first.get(), run.second);
        }
      } else {
        if (block < 0 && c.currentList())
          c.setBlockFormat(QTextBlockFormat());
        const auto saved = fragment();
        if (!saved.isEmpty()) c.insertFragment(saved);
        QTextCursor first(block < 0 ? doc->begin() : doc->findBlockByNumber(block));
        auto bf = format;
        bf.setObjectIndex(first.blockFormat().objectIndex());
        first.setBlockFormat(bf);
        leadingList.restore(doc);
        if (ownsInitial(first))
          first.setBlockCharFormat(initial);
      }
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
  std::optional<Endpoint> serialized;
  Projection replay;
  QPointer<QTextDocument> doc;
  std::shared_ptr<QTextDocument> mirror;
  // The baseline and the live history mirror initially share a document.
  // Replay inverses in reverse order, so split/join positions always name
  // the right paragraphs. External readers still own immutable snapshots.
  struct Deferred {
    std::shared_ptr<QTextDocument> original;
    std::deque<State> inverse;
    // The export baseline must outlive the user undo stack. Record the
    // first image of each changed row until a splice can renumber rows.
    // Advancing a generation avoids clearing the entire sparse index.
    QMap<int, quint64> captured;
    quint64 generation = 1;
    size_t proseTail = 0;
    void remember(int block, int before, int after, bool closed) {
      if (!closed && before == 1 && after == 1) {
        auto &stamp = captured[block];
        if (stamp == generation)
          return;
        stamp = generation;
      } else {
        ++generation;
      }
      // A deferred export needs the original paragraphs, not every step
      // through splits and joins. Extend the newest plain run only at its
      // untouched edges. A separate grid or list snapshot ends that run.
      auto capture = [&](int start, int count, int replacement, bool complete) {
        if (LayoutTrace::current) LayoutTrace::current->deferredRows += count;
        return State::capture(original.get(), start, 0, 0, count, replacement, complete);
      };
      const auto first = original->findBlockByNumber(block);
      const bool prose = !closed && !first.textList() && EditHistory::closedRun(first, before);
      if (prose && proseTail && proseTail == inverse.size()) {
        auto &last = inverse.back();
        const int end = block + before, previousEnd = last.block + last.replaceCount;
        if (block <= previousEnd && last.block <= end) {
          if (block < last.block) {
            auto head = capture(block, last.block - block, 0, true).items;
            for (auto it = head.rbegin(); it != head.rend(); ++it)
              last.items.prepend(std::move(*it));
          }
          if (end > previousEnd)
            last.items.append(capture(previousEnd, end - previousEnd, 0, true).items);
          last.block = qMin(block, last.block);
          last.count = int(last.items.size());
          last.replaceCount = qMax(end, previousEnd) - last.block + after - before;
          return;
        }
      }
      inverse.push_back(capture(block, before, after, closed || prose));
      if (prose) proseTail = inverse.size();
    }
    std::shared_ptr<QTextDocument> materialize() const {
      if (inverse.empty())
        return original;
      std::shared_ptr<QTextDocument> copy = Markdown::snapshotDocument(original.get());
      for (auto it = inverse.crbegin(); it != inverse.crend(); ++it)
        it->restore(copy.get());
      return copy;
    }
  };
  std::weak_ptr<Deferred> pending;
  bool writableMirror(int block, int before, int after, const State *prior = nullptr, bool closed = false) {
    if (mirror.use_count() == 1)
      return true;
    const auto snapshot = pending.lock();
    if (!snapshot || snapshot->original != mirror || mirror.use_count() != 2 ||
        block < 0)
      return false;
    if (prior && prior->geometry) {
      // Repeated positions of one drag share the same original dimensions.
      auto &log = snapshot->inverse;
      if (log.empty() || !log.back().geometry || log.back().block != block ||
          log.back().geometry->target.row != prior->geometry->target.row)
        log.push_back(*prior);
    } else {
      snapshot->remember(block, before, after, closed);
    }
    return true;
  }
  EditHistory::SourceLines sourceLines;
  QList<State> past, future;
  int undoLimit = 50, redoLimit = 50;
  int activeStop = -1;
  bool newCommand = true, restoring = false;
  bool resizing = false, resizeRecorded = false;
  int resizeAnchor = -1, resizePosition = -1;
  bool viewZoom = false, preediting = false, swappingLayout = false, projecting = false;
  struct Directed {
    QPointer<QTextDocument> document;
    int anchor=0,focus=0;
    quint64 initial=0;
  } intended;
  quint64 issued=0;
  struct Typing {
    int first = -1, erased = 0;
    // Text replacement can legitimately add several paragraphs. A broad
    // layout notification must not become the undo cursor's location.
    bool replacement = false;
    int anchor=0,focus=0;
  };
  Typing typing;
  struct ListRestore {
    int start = -1, removed = 0, characters = 0, expectedBlocks = 0;
  } listRestore;
  struct FormatRange { int first = -1, end = -1; };
  FormatRange formatRange, markerRange;
  struct Section {
    const QTextDocument *replacement = nullptr;
    int start = 0, removed = 0, characters = 0, blocks = 0;
  } section;

  void sync() {
    LayoutTrace::Timer mirrorTime(&LayoutTrace::Sample::history);
    if (!sourceLines.isEmpty()) {
      sourceLines.reset(doc->toRawText().split(QChar::ParagraphSeparator));
      return;
    }
    mirror = Markdown::snapshotDocument(doc);
  }
  void syncSource(int block, int before, int after) {
    if (!sourceLines.replace(block, before, doc->findBlockByNumber(block), after)) sync();
  }
  // A Version shares its immutable text and persistent root. Resolve
  // uncommitted intermediate spelling only when actually replaying it.
  void retainBasis(State &state) const {
    if (!inputBasis || state.input.epoch.expired()) return;
    const auto *published = state.serialized ? std::get_if<Version>(&*state.serialized) : nullptr;
    if (!state.serialized || published) state.input.basis=inputBasis(published);
  }
  void record(int pos, int removed, int added) {
    const auto input = std::exchange(beforeInput, InputState{});
    const bool source = !sourceLines.isEmpty();
    if (restoring || swappingLayout || (!mirror && !source))
      return;
    narrowSection(pos, removed, added);
    narrowFormat(pos, removed, added);
    narrowTyping(pos, removed, added);
    // The mirror stores logical content. Replaying an old fragment already
    // reapplies the current zoom in afterUndoRedo. Keep native cleanup live.
    if (doc->availableUndoSteps() > 256 && !cleanup.isActive())
      cleanup.start(0);
    if (displayChange(removed, added) || sourcePreviewOnly(pos,removed,added))
      return;
    if (!automatic && !projecting && !future.isEmpty() && branchChanged) branchChanged();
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
    if (!projecting && gridChange(removed, added)) {
      auto *old = grid.resolve(mirror.get());
      auto *now = grid.resolve(doc);
      if (old && now) {
        // Qt invalidates the whole table or row. Its first character is
        // unrelated to the selection at the start of the gesture.
        auto prior = State::shape(grid, old, resizeAnchor, resizePosition);
        if (!automatic && !resizeRecorded) {
          prior.origins = origins;
          prior.input = input;
          prior.serialized = serialized;
          retainBasis(prior);
          prior.view = doc->documentLayout();
          past.append(prior);
          if (past.size() > undoLimit) past.removeFirst();
          resizeRecorded = true;
        }
        if (!automatic) {
          serialized.reset();
          future.clear();
        }
        if (writableMirror(grid.block, 1, 1, &prior))
          GridState(grid, now).restore(mirror.get());
        else
          sync();
        notify();
        return;
      }
    }
    const auto before = source ? QTextBlock() : mirror->findBlock(pos);
    const auto after = doc->findBlock(pos);
    // A split, join or paste replaces a contiguous run of paragraphs.
    // Keep the old and new extents separately so undo and redo also work
    // when the first or last paragraph is empty.
    int oldEnd = pos + removed, newEnd = pos + added;
    EditHistory::normalizeExtent(before, oldEnd, after, newEnd);
    int newCount = EditHistory::extent(after, newEnd);
    int oldCount = source ? int(sourceLines.size()) - doc->blockCount() + newCount
                          : EditHistory::extent(before, oldEnd);
    bool local = (!resizing || grid.block < 0) && oldCount > 0 && newCount > 0 &&
        (source || EditHistory::sameGroup(before, oldCount, after, newCount));
    bool closed = false;
    if (!local && !source && !resizing && before.isValid() && after.isValid() &&
        before.blockNumber() == after.blockNumber() && before.position() == after.position()) {
      const auto lastOld = mirror->findBlock(oldEnd), lastNew = doc->findBlock(newEnd);
      if (lastOld.isValid() && lastNew.isValid() &&
          mirror->blockCount()-lastOld.blockNumber() == doc->blockCount()-lastNew.blockNumber() &&
          lastOld.position()+lastOld.length()-oldEnd == lastNew.position()+lastNew.length()-newEnd) {
        oldCount = lastOld.blockNumber()-before.blockNumber()+1;
        newCount = lastNew.blockNumber()-after.blockNumber()+1;
        local = closed = EditHistory::closedRun(before, oldCount) && EditHistory::closedRun(after, newCount);
      }
    }
    const int block = local ? after.blockNumber() : -1;
    if (!automatic && !projecting) {
      // Qt coalesces consecutive keystrokes without another undoCommandAdded.
      if (resizing ? !resizeRecorded :
           (newCommand || past.isEmpty() ||
            !past.last().continues(block, local, oldCount, newCount, closed))) {
        if (source) {
          const auto lines = local ? sourceLines.text(block, oldCount)
                                   : sourceLines.text(0, sourceLines.size());
          past.append({block, oldCount, newCount,
                       QTextDocumentFragment::fromPlainText(lines),
                       {}, {}, pos, pos, {}, origins});
        } else {
          past.append(State::capture(mirror.get(), block, pos, pos, oldCount, newCount, closed));
          past.last().origins = origins;
          past.last().view = doc->documentLayout();
        }
        // An unbound notification supplies only a fallback point. It
        // never authorizes a selection of the entire damaged interval.
        if (intended.document==doc) {
          past.last().anchor=intended.anchor;
          past.last().position=intended.focus;
        } else if (typing.replacement && (typing.first<0 ||
                   (pos<=typing.first && pos+removed>=typing.first+typing.erased))) {
          past.last().anchor=typing.anchor;
          past.last().position=typing.focus;
        }
        past.last().serialized = serialized;
        past.last().restoredStop = std::exchange(activeStop, -1);
        past.last().input = input;
        retainBasis(past.last());
        ++issued;
        resizeRecorded = resizing;
        if (past.size() > undoLimit)
          past.removeFirst();
      }
      if (!past.isEmpty()) {
        auto &recorded = past.last().recorded;
        int length = doc->characterCount()-1;
        // Each receipt observes the length immediately after its own
        // replacement. Later holes have not been removed at that point.
        for (const auto &item:input.extra) length+=item.removed-item.added;
        recorded.record(input.receipt,length);
        for (const auto &item:input.extra) {
          length+=item.added-item.removed;
          recorded.record(item,length);
        }
      }
      serialized.reset();
      future.clear();
    }
    newCommand = automatic || projecting;
    if (source || !automatic) {
      if (input.receipt) {
        origins.replace(input.receipt->before,input.receipt->removed,input.receipt->added);
        for (const auto &cut:input.extra) origins.replace(cut.before,cut.removed,cut.added);
      } else origins.replace(pos,removed,added);
    }
    if (local && source)
      syncSource(block, oldCount, newCount);
    else if (local && writableMirror(block, oldCount, newCount, nullptr, closed))
      State::capture(doc, block, 0, 0, newCount, oldCount, closed).restore(mirror.get());
    else if (!source && !local && automatic && !resizing && removed > 0 && removed == added &&
             EditHistory::listSeparator(before, after, pos+removed) &&
             writableMirror(after.blockNumber(), 1, 1) && writableMirror(after.blockNumber()+1, 1, 1)) {
      for (int row : {after.blockNumber(), after.blockNumber()+1})
        State::capture(doc, row, 0, 0).restore(mirror.get());
    } else
      sync();
    notify();
  }
  QTimer cleanup;
  void notify() {
    if (changed)
      changed();
  }

public:
  // Store positions, not a moving QTextCursor. Nested helpers inherit
  // the initiating cursor even when they widen a structural replacement.
  class SelectionScope final {
    QPointer<UndoHistory> owner;
    Directed previous;
  public:
    SelectionScope(UndoHistory *history,const QTextCursor &cursor) {
      if (!history || cursor.isNull() || cursor.document()!=history->doc ||
          history->intended.document==history->doc) return;
      owner=history;
      previous=history->intended;
      history->intended={cursor.document(),cursor.anchor(),cursor.position(),history->issued};
    }
    SelectionScope(const SelectionScope &)=delete;
    ~SelectionScope() { if (owner) owner->intended=previous; }
  };
  SourceFormat::Origins origins;
  std::function<SourceFormat::OriginRuns()> inputRuns;
  std::function<void(const TextDiff::Change &)> inputRecorded;
  using ProjectText = std::function<void()>;
  std::function<bool(const QTextCursor &,const QString &,const ProjectText &)> authorText;
  void applyText(const QTextCursor &target,const QString &value,const ProjectText &paint) {
    if (acceptsInput() && authorText && authorText(target,value,paint)) return;
    paint();
  }
  bool projectInput(const SourceFormat::Origins &target, SourceFormat::OriginRuns candidate,
                    SourceEdit::PlannedInput plan, const ProjectText &paint) {
    ProjectionInput active{&target,plan,{inputEpoch,target.runs,plan.change()},std::move(candidate)};
    QScopedValueRollback<ProjectionInput *> dispatch(issuedInput,&active);
    paint();
    return active.accepted;
  }
  std::function<bool(SourceFormat::OriginRuns, int, int)> markersRecorded;
  std::function<bool(SourceFormat::OriginRuns, QTextTable *, int)> gridRecorded;
  std::function<void(const SourceFormat::OriginRuns &)> restoreInput;
  std::function<std::optional<InputBasis>(const Version *)> inputBasis;
  std::function<std::optional<Version>(const InputBasis &, const SourceFormat::OriginRuns &,
                                       std::optional<QString> &)> resolveInput;
  // History restores a whole fragment. Re-pair only the actual changed
  // characters when that fragment represents one verified input gap.
  TextDiff::Change draftChange(int pos, int removed, int added) const {
    if (restoring && replayRange) {
      const auto &c = *replayRange;
      if (c.before >= pos && c.before+c.removed <= pos+removed && c.added-c.removed == added-removed)
        return c;
    }
    return {pos,removed,pos,added};
  }
  std::optional<QString> previousInput(const SourceFormat::Origins &base, int at, int count) const {
    if (mirror) return EditHistory::captureUnits(mirror.get(),at,count);
    return base.runs.materialize(base.text,at,count);
  }
  TextDiff::Change recordInput(SourceEdit::InputRange &range, SourceFormat::Origins &base,
                               int pos, int removed, int added) {
    // One opportunity per projection. Even a mismatched first signal
    // retires the candidate before any callback can issue a second one.
    auto *delivery = std::exchange(issuedInput,nullptr);
    if (restoringRanges && !range.bound()) {
      // A fragment restore can notify all frames. Record its extents only.
      // The immutable endpoint or the approved step supplies actual units.
      restoringRanges->record(TextDiff::Change{pos, removed, pos, added}, doc->characterCount()-1);
      return draftChange(pos, removed, added);
    }
    const auto runs = base.runs;
    // A resize changes geometry only. Qt may invalidate the entire frame.
    // Preserve every text unit and bind the CSS to its opening separator.
    const bool authored = acceptsInput();
    if (authored && gridChange(removed, added) &&
        gridRecorded && gridRecorded(runs, grid.resolve(doc), grid.row)) {
      beforeInput = {inputEpoch, runs, {}};
      return {pos, 0, pos, 0};
    }
    if (cellCuts && authored && !range.bound()) {
      const auto *plan=std::exchange(cellCuts,nullptr);
      auto changes=plan->observe(mirror.get(),doc,runs.covered(),pos,removed,added);
      if (!changes.isEmpty()) {
        // All coordinates are now in the evolving document. Keep each
        // cell marker between cuts, even with identical neighbouring text.
        for (const auto &cut:std::as_const(changes))
          base.runs.replace(cut.before,cut.removed,QString{});
        const auto first=changes.takeFirst();
        beforeInput={inputEpoch,runs,first,{},changes};
        if (inputRecorded) {
          inputRecorded(first);
          for (const auto &cut:std::as_const(changes)) inputRecorded(cut);
        }
        return draftChange(pos,removed,added);
      }
    }
    QList<TextDiff::Change> extra;
    const auto receipt = range.recordNotification(base,doc->characterCount()-1,pos,removed,added,[this](int at, int count) {
      return EditHistory::captureUnits(doc, at, count);
    },[&](int at,int count) {
      return previousInput(base,at,count);
    },extra);
    // The normal receipt is authoritative, including its updated binding
    // after a split. Reuse a prepared spelling only for the very same cut
    // and exact UTF-16 payload. Never apply a mismatch on a speculative root.
    if (delivery && receipt && authored && extra.isEmpty() && delivery->destination == &base &&
        delivery->prior.epoch.lock() == inputEpoch &&
        delivery->plan.acknowledges(doc->characterCount()-1,pos,removed,added) &&
        delivery->matches(runs,base.runs,*receipt)) {
      base.runs = std::move(delivery->candidate);
      beforeInput = std::move(delivery->prior);
      delivery->accepted = true;
      return *receipt;
    }
    if (authored) {
      beforeInput = {inputEpoch, runs, receipt, {}, extra};
      // Qt reports a paragraph format edit as text replacement, sometimes
      // including the next separator. A task command owns only its marker.
      const bool marker = receipt && markerRange.first >= 0 && receipt->removed == receipt->added &&
          markersRecorded && markersRecorded(runs, markerRange.first, markerRange.end);
      if (receipt && !marker && inputRecorded) inputRecorded(*receipt);
      if (inputRecorded) for (const auto &item : extra) inputRecorded(item);
    }
    if (!extra.isEmpty()) return draftChange(pos,removed,added);
    return !restoring && receipt ? *receipt : draftChange(pos, removed, added);
  }
  void markSerialized(Endpoint value) {
    inputEpoch = std::make_shared<InputEpoch>();
    beforeInput = {};
    serialized = std::move(value);
    newCommand = true;
  }
  // Rejoin an unpublished section only when the other view still owns
  // this very checkpoint. Its input epoch must survive the round trip.
  bool atCheckpoint(const Frozen &target) const {
    const auto *value = serialized ? std::get_if<Frozen>(&*serialized) : nullptr;
    return value && target && *value == target;
  }
  std::function<void(const Frozen &)> rejoined;
  // All replay, including an exact local rejoin, must pass this gate
  // before transferring commands, changing the selection or editing text.
  std::function<std::optional<Endpoint>(const Frozen &, bool)> resolveCheckpoint;
  // A pure divider replay between two published endpoints preserves the
  // displayed text of its starting version. Other replays offer no proof.
  std::function<void(const Version &, const std::optional<Version> &, const std::optional<QString> &)> restored;
  // Only the commands travel with an entry. The live document, timer and
  // mirror belong to the editor and are never shared between entries.
  struct Stack {
    QList<State> past, future;
    int anchor = 0, position = 0;
    bool empty() const { return past.isEmpty() && future.isEmpty(); }
    void measure(SessionCache::Usage &usage) const {
      for (const auto &state : past) state.measure(usage);
      for (const auto &state : future) state.measure(usage);
    }
    void park(SessionCache::Writer &writer) {
      for (auto &state : past) state.park(writer);
      for (auto &state : future) state.park(writer);
    }
    void checkpointReload(const External &previous) {
      future.clear();
      State entry{};
      entry.block = -1;
      entry.reload = previous;
      past.append(std::move(entry));
    }
    bool transferReload(bool redo, const External &target, const External &inverse) {
      return EditHistory::transfer(redo ? future : past, redo ? past : future,
          [&](const State &entry, State &out) {
            if (entry.reload != target) return false;
            out.block = -1;
            out.reload = inverse;
            return true;
          });
    }
  };
  // A delimiter can be consumed by a single structural action even
  // when an autosave happened between its characters. History must
  // resume at the original source endpoint, not only at the old glyphs.
  struct Suspended {
    Stack commands;
    std::optional<Endpoint> endpoint;
    int stop = -1;
  };
  Stack snapshot() const { return {past,future}; }
  Suspended suspend() const { return {snapshot(),serialized,activeStop}; }
  template<class Edit> void resumeInput(Edit *edit, Suspended value) {
    activeStop = value.stop;
    serialized = std::move(value.endpoint);
    resume(edit, std::move(value.commands), false);
  }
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
    static_assert(std::is_base_of_v<Rendering::CursorHost, Edit>,
                  "History requires a Viewpoint host. Qt base pointers bypass cursor routing.");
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
  // An external reader always receives a stable snapshot. The editor alone
  // can defer materializing the original until it actually needs an export.
  std::function<std::shared_ptr<QTextDocument>()> deferredBaseline() {
    if (!mirror)
      return {};
    auto value = std::make_shared<Deferred>();
    value->original = mirror;
    pending = value;
    return [value] { return value->materialize(); };
  }
  std::optional<int> sourceNonSpace(const QTextDocument *view, int first, int end) const {
    if (!doc || doc != view) return {};
    return sourceLines.nonSpace(view, first, end);
  }
  std::shared_ptr<QTextDocument> beforeEdit() const { return mirror; }
  bool automatic = false;
  struct RestoredBlocks { int first = -1, count = 0; bool geometry = false; };
  QVector<RestoredBlocks> restoredBlocks;
  [[nodiscard]] auto zoomScope() { return QScopedValueRollback<bool>(viewZoom, true); }
  bool zooming() const { return viewZoom; }
  [[nodiscard]] auto preeditScope(bool transient) {
    return QScopedValueRollback<bool>(preediting, transient);
  }
  bool displayChange(int removed, int added) const {
    return !EditHistory::needsMirror(viewZoom || preediting, automatic, removed == added);
  }
  std::function<bool()> sourcePreedit;
  bool sourcePreviewOnly(int pos, int removed, int added) const {
    // Identical text can be a real replacement with new style ownership.
    // Only a preedit delivery can claim a transient notification.
    return sourcePreedit && sourcePreedit() && sourceLines.unchanged(doc,pos,removed,added);
  }
  // The source view has already verified both complete paragraph runs.
  // A QTextLayout update can be folded into the next contentsChange. Check
  // the real splice before attributing that unrelated damage to the edit.
  [[nodiscard]] auto expectSection(const QTextCursor &range, const QTextDocument &replacement) {
    Section expected;
    if (range.document() == doc && range.hasSelection() && !range.hasComplexSelection()) {
      const auto first = doc->findBlock(range.selectionStart()), last = doc->findBlock(range.selectionEnd());
      if (first.position() == range.selectionStart() && last.position()+last.length()-1 == range.selectionEnd())
        expected = {&replacement, first.position(), range.selectionEnd()-first.position(),
                    doc->characterCount(), doc->blockCount()-(last.blockNumber()-first.blockNumber()+1)};
    }
    return QScopedValueRollback<Section>(section, expected);
  }
  void narrowSection(int &pos, int &removed, int &added) const {
    const auto *next = section.replacement;
    if (!next || restoring || automatic || !doc || pos > section.start ||
        pos+removed < section.start+section.removed)
      return;
    const int length = next->characterCount()-1;
    if (added-removed != length-section.removed ||
        doc->characterCount() != section.characters+length-section.removed ||
        doc->blockCount() != section.blocks+next->blockCount())
      return;
    // Before the viewport invalidates old glyphs only read logical blocks.
    auto live = doc->findBlock(section.start);
    if (live.position() != section.start)
      return;
    for (auto b = next->begin(); b.isValid(); b = b.next(), live = live.next())
      if (!live.isValid() || live.text() != b.text())
        return;
    pos = section.start;
    removed = section.removed;
    added = length;
  }
  // Reading and emphasis commands change only character formats inside their selection.
  // The projection may have dirtied unrelated QTextLayout ranges since the
  // last edit. Never include that display damage in the undo fragment.
  [[nodiscard]] auto expectFormat(const QTextCursor &range) {
    const bool valid = range.document() == doc && range.hasSelection() && !range.hasComplexSelection();
    return QScopedValueRollback<FormatRange>(formatRange, valid
        ? FormatRange{range.selectionStart(), range.selectionEnd()} : FormatRange{});
  }
  [[nodiscard]] auto expectMarkers(int first, int last) {
    return QScopedValueRollback<FormatRange>(markerRange, FormatRange{first, last});
  }
  [[nodiscard]] auto expectReading(const QTextCursor &range) { return expectFormat(range); }
  void narrowFormat(int &pos, int &removed, int &added) const {
    if (formatRange.first < 0 || removed != added || restoring || automatic)
      return;
    const int first = qMax(pos, formatRange.first);
    const int end = qMin(pos + removed, formatRange.end);
    if (first < end) {
      pos = first;
      removed = added = end - first;
    }
  }
  [[nodiscard]] auto expectTyping(int at, int erased = 0) {
    return QScopedValueRollback<Typing>(typing, Typing{at, erased});
  }
  [[nodiscard]] auto expectReplacement(const QTextCursor &range) {
    const bool valid=!range.isNull() && range.document()==doc;
    return QScopedValueRollback<Typing>(typing,valid
        ? Typing{range.hasComplexSelection() ? -1 : range.selectionStart(),
                 range.selectionEnd()-range.selectionStart(),true,range.anchor(),range.position()}
        : Typing{});
  }
  // Qt may coalesce the last setFormats() damage with the next keystroke.
  // Restrict an insertion, erasure or single-row replacement only after
  // verifying both unchanged sides against the pre-edit logical paragraph.
  void narrowTyping(int &pos, int &removed, int &added) const {
    // Qt dirties every sibling when a list item is split, joined or
    // reformatted. State::restore owns one contiguous edit block. Only
    // accept that smaller range when both document deltas match it.
    if (restoring && listRestore.start >= 0) {
      const auto &r = listRestore;
      const int delta = doc->characterCount() - r.characters;
      if (pos <= r.start && pos+removed >= r.start+r.removed &&
          added-removed == delta && r.removed+delta >= 0 && doc->blockCount() == r.expectedBlocks) {
        pos = r.start;
        removed = r.removed;
        added = r.removed+delta;
      }
      return;
    }
    const int at = typing.first, erased = typing.erased, length = added-removed;
    if (at < 0 || at < pos || at+erased > pos+removed || !removed ||
        (erased ? length < -erased : length <= 0) ||
        !doc || !mirror || restoring || automatic || doc->characterCount()-mirror->characterCount() != length)
      return;
    const auto old = mirror->findBlock(at), tail = mirror->findBlock(at+erased);
    const auto first = doc->findBlock(at), last = doc->findBlock(at+erased+length);
    if (!old.isValid() || !tail.isValid() || !first.isValid() || !last.isValid() ||
        first.position() != old.position() || first.blockNumber() != old.blockNumber())
      return;
    // Selection replacement must preserve both paragraph boundaries.
    // Joins across lists still require the specific erase proof below.
    if (!typing.replacement && erased && length != -erased && (old != tail || first != last))
      return;
    // List renumbering can report damage beyond the final sentinel. A
    // separator deletion must join exactly two items of the same list.
    if (!typing.replacement && old != tail && (erased != 1 || old.next() != tail || at != old.position()+old.length()-1 ||
        !old.textList() || old.textList() != tail.textList() || !first.textList()))
      return;
    if (doc->blockCount()-mirror->blockCount() !=
            (last.blockNumber()-first.blockNumber())-(tail.blockNumber()-old.blockNumber()) ||
        last.position()+last.length() != tail.position()+tail.length()+length)
      return;
    const auto original = old.text(), suffix = old == tail ? original : tail.text();
    const auto left = first.text(), right = first == last ? left : last.text();
    const int k = at-old.position();
    if (QStringView(original).first(k) != QStringView(left).first(k) ||
        QStringView(suffix).sliced(at+erased-tail.position()) !=
            QStringView(right).sliced(at+erased+length-last.position()))
      return;
    pos = at;
    removed = erased;
    added = length+erased;
  }
  // setDocumentLayout announces the existing contents to the new layout
  // as a full insertion. No characters have been added to the document.
  [[nodiscard]] auto layoutSwap() { return QScopedValueRollback<bool>(swappingLayout, true); }
  // The view's contentsChange handler runs before record() updates the mirror.
  bool literalFenceRow(int row, QStringView before, QStringView after, QStringView language) const {
    return doc && sourceLines.size() == doc->blockCount() &&
           sourceLines.literalFenceRow(row, before, after, language);
  }
  std::optional<RawCode::FenceRange> sourceFence(const QTextBlock &block) const {
    if (!doc || block.document() != doc || restoring || projecting) return {};
    return sourceLines.fenceAt(block);
  }
  QString previousSourceLine(int row) const {
    return row >= 0 && row < sourceLines.size() ? sourceLines.text(row, 1) : QString();
  }
  // Snapshot each verified target once. A single Qt edit block enclosing
  // all of them would announce the entire interval as replaced.
  bool replaying(const Projection &id) const { return id && replay == id; }
  std::function<void(bool)> projectionReplayed;
  [[nodiscard]] auto refresh() {
    Q_ASSERT(!projecting);
    past.clear();
    future.clear();
    serialized.reset();
    activeStop = -1;
    newCommand = true;
    return QScopedValueRollback<bool>(projecting, true);
  }
  struct ProjectionSpan { int first, before = 1, after = 1; };
  [[nodiscard]] auto projection(const QVector<ProjectionSpan> &rows, const QTextCursor &cursor, bool visited,
                                const Projection &id = {}) {
    Q_ASSERT(!rows.isEmpty() && !projecting && cursor.document() == doc);
    if (!visited)
      return refresh();
    if (undoLimit > 0) {
      // Store ranks in the snapshot being captured. A heading or fence can
      // consume generated blank paragraphs on either side of a source edit.
      auto capture = [&](ProjectionSpan span, int anchor, int position) {
        // A single paragraph can gain or lose a complete list without
        // changing its row count. Inspect ownership before any replacement.
        const bool closed = sourceLines.isEmpty() &&
            EditHistory::closedRun(doc->findBlockByNumber(span.first), span.before);
        return State::capture(doc, span.first, anchor, position, span.before, span.after, closed);
      };
      auto state = capture(rows.first(), cursor.anchor(), cursor.position());
      if (rows.size() > 1) {
        auto others = std::make_shared<std::vector<State>>();
        others->reserve(rows.size()-1);
        for (int i = 1; i < rows.size(); ++i)
          others->push_back(capture(rows.at(i), 0, 0));
        state.siblings = std::move(others);
      }
      state.view = doc->documentLayout();
      state.projection = id;
      state.restoredStop = std::exchange(activeStop, -1);
      state.serialized = serialized;
      state.origins = origins;
      past.append(std::move(state));
      if (past.size() > undoLimit)
        past.removeFirst();
    }
    future.clear();
    serialized.reset();
    newCommand = true;
    return QScopedValueRollback<bool>(projecting, true);
  }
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
  [[nodiscard]] auto expectClear(const EditHistory::CellCuts &plan) {
    return QScopedValueRollback<const EditHistory::CellCuts *>(cellCuts,&plan);
  }
  [[nodiscard]] auto expectGrid(QTextTable *table, int row) {
    GridTarget target;
    if (table && table->document() == doc && (resizing || automatic))
      target = {table->firstCursorPosition().blockNumber(), row, table->rows(), table->columns()};
    return QScopedValueRollback<GridTarget>(grid, target);
  }
  bool gridChange(int removed, int added) const {
    return grid.block >= 0 && removed == added && (resizing || restoring || automatic);
  }
  void setResizing(bool active, const QTextCursor &at = {}) {
    resizing = active;
    resizeRecorded = false;
    resizeAnchor = at.isNull() ? -1 : at.anchor();
    resizePosition = at.isNull() ? -1 : at.position();
    newCommand = true;
  }
  void detach() {
    if (doc)
      disconnect(doc, nullptr, this, nullptr);
    cleanup.stop();
    doc.clear();
    activeStop = -1;
    past.clear();
    future.clear();
    mirror.reset();
    pending.reset();
    inputEpoch = std::make_shared<InputEpoch>();
    beforeInput = {};
    sourceLines.clear();
    origins = {};
    serialized.reset();
  }
  void bind(QTextDocument *document, const QString *plainText = nullptr,
            std::unique_ptr<Logical::SemanticLines> prepared = {}) {
    detach();
    doc = document;
    setResizing(false);
    doc->clearUndoRedoStacks();
    if (plainText) {
      // Source highlighting lives on QTextLayout. Store just the original
      // lines and materialize a fragment only when a command needs it.
      if (prepared && prepared->length() == plainText->size() && prepared->rows() == doc->blockCount())
        sourceLines.adopt(std::move(prepared));
      else
        sourceLines.reset(*plainText);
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
  int currentStop() const { return activeStop; }
  void noteStop(int at, bool insert) {
    activeStop = insert ? at : -1;
    newCommand = true;
  }
  int requiredStop(bool redo) const {
    const auto &from = redo ? future : past;
    return from.isEmpty() ? activeStop : from.constLast().requiredStop;
  }
  bool canUndo() const { return !past.isEmpty(); }
  bool acceptsInput() const { return EditKernel::author(restoring, projecting, automatic); }
  template<class Freeze> void preservePrevious(Freeze freeze) {
    if (!acceptsInput() || past.isEmpty()) return;
    auto &step=past.last();
    if (step.serialized || step.input.epoch.lock()!=inputEpoch) return;
    if (auto snapshot=freeze(step.input.runs)) step.serialized=std::move(snapshot);
  }
  bool canRedo() const { return !future.isEmpty(); }
  // The last keystroke can complete a multi-row construct. Attach the
  // previous projection of that interval to the same command. Neither
  // the visual conversion nor its undo needs a second history entry.
  void foldProjection(int first, int count, int nextCount, bool closed) {
    if (!doc || past.isEmpty() || count < 1 || (count==1 && !closed) || restoring) return;
    auto &prior = past.last();
    if (prior.block < 0 || prior.block >= first+count || prior.block+prior.replaceCount <= first ||
        prior.geometry || prior.version || prior.reload || prior.siblings) return;
    // Enter can put a new paragraph just outside the reinterpreted
    // interval. Capture the union in pre-projection block coordinates.
    const int start = qMin(first,prior.block);
    const int stop = qMax(first+count,prior.block+prior.replaceCount);
    if (stop > doc->blockCount()) return;
    // A literal row can become the first item of a newly constructed
    // list. Redo cannot borrow that list from the old E row. Capture
    // both complete owners, including any paragraph added by Return.
    closed = closed && EditHistory::closedRun(doc->findBlockByNumber(start),stop-start);
    nextCount += stop-start-count;
    count = stop-start;
    first = start;
    QTextDocument part;
    part.setLayoutEnabled(false);
    part.setUndoRedoEnabled(false);
    // The temporary document has no external list to borrow. Preserve
    // the verified ownership graph through both captures.
    auto range = State::capture(doc,first,0,0,count,1,closed);
    range.block = 0;
    range.replaceCount = 1;
    range.restore(&part);
    auto old = prior;
    old.block -= first;
    old.restore(&part);
    auto expanded = State::capture(&part,0,prior.anchor,prior.position,part.blockCount(),nextCount,
                                   closed && EditHistory::closedRun(part.begin(),part.blockCount()));
    expanded.block = first;
    expanded.origins = prior.origins;
    expanded.serialized = prior.serialized;
    expanded.restoredStop = prior.restoredStop;
    expanded.requiredStop = prior.requiredStop;
    expanded.input = prior.input;
    expanded.view = prior.view;
    prior = std::move(expanded);
    prior.projectionWidth = count;
  }
  // A closed reference group may become a list. QTextDocumentFragment
  // inserts an extra paragraph before an initial list, so install the
  // same exact block sequence used by undo and redo.
  bool projectClosed(int first,int count,QTextDocument *next) {
    if (!EditHistory::closedRun(next->begin(),next->blockCount()) ||
        !EditHistory::closedRun(doc->findBlockByNumber(first),count)) return false;
    auto part=State::capture(next,0,0,0,next->blockCount(),count,true);
    part.block=first;
    part.restore(doc);
    return true;
  }
  // The original input notification can cover the first paragraph of a
  // dependent. Expand only overlapping spans, never the gaps between them.
  void foldDefinition(int first, int count, const QVector<ProjectionSpan> &rows) {
    if (!doc || past.isEmpty() || restoring) return;
    const auto &prior=past.last();
    if (prior.block<0) return;
    int start=qMin(first,prior.block), stop=qMax(first+count,prior.block+prior.replaceCount);
    int growth=0;
    for (const auto &row : rows) {
      if (row.first>=stop || row.first+row.before<=start) continue;
      start=qMin(start,row.first);
      stop=qMax(stop,row.first+row.before);
      growth+=row.after-row.before;
    }
    foldProjection(start,stop-start,1+growth+(stop-start-count),
                   EditHistory::closedRun(doc->findBlockByNumber(start),stop-start));
    foldDependents(rows);
  }
  // Call directly after foldProjection, before replacing any live block.
  // Capture nonoverlapping reference groups. An inline label can join
  // multiple physical rows without touching the intervening document.
  void foldDependents(const QVector<ProjectionSpan> &rows) {
    if (rows.isEmpty() || !doc || past.isEmpty() || restoring) return;
    auto &prior=past.last();
    if (prior.block<0 || prior.geometry || prior.version || prior.reload) return;
    auto at=rows.cbegin();
    const auto last=rows.cend();
    auto parts=std::make_shared<std::vector<State>>();
    const auto existing=prior.siblings ? prior.siblings->size() : 0;
    parts->reserve(existing+1+rows.size());
    int shift=0;
    auto before=[&](int limit) {
      while (at!=last && at->first<limit) {
        const auto span=*at++;
        auto extra=State::capture(doc,span.first,0,0,span.before,span.after,
            EditHistory::closedRun(doc->findBlockByNumber(span.first),span.before));
        extra.block=span.first-shift;
        parts->push_back(std::move(extra));
      }
    };
    auto covered=[&](const State &part) {
      const int width=part.projectionWidth ? part.projectionWidth : part.replaceCount;
      const int stop=part.block+shift+width;
      while (at!=last && at->first<stop) ++at;
      shift=stop-(part.block+part.count);
    };
    before(prior.block);
    const auto primary=parts->size();
    parts->emplace_back(); // reserve the head's position, without copying its metadata
    covered(prior);
    if (prior.siblings) {
      for (const auto &part : *prior.siblings) {
        before(part.block+shift);
        parts->push_back(part);
        covered(part);
      }
    }
    before(doc->blockCount());
    if (parts->size()==existing+1) return;
    if (primary) {
      prior.swapFragment(parts->at(primary));
      prior.swapFragment(parts->front());
    }
    parts->erase(parts->begin());
    prior.siblings=std::move(parts);
  }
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
  int readingBase(bool redo) const {
    const auto &stack = redo ? future : past;
    return stack.isEmpty() ? -1 : stack.constLast().readingBase;
  }
  void setUndoSelection(int anchor, int pos, int readingBase = -1) {
    if (!past.isEmpty() && (intended.document!=doc || intended.initial!=issued)) {
      past.last().anchor = anchor;
      past.last().position = pos;
      past.last().readingBase = readingBase;
    }
  }
  void setUndoMarkup(int start, int end, int width = 0) {
    if (past.isEmpty())
      return;
    past.last().anchor=end;
    past.last().position=end;
    past.last().readingBase=-1;
    past.last().serialized.reset();
    past.last().literalStart = start;
    past.last().delimiterWidth = width;
  }
  // 【定位权限】历史只给出逻辑目标。禁止把 Qt 重绘范围当成用户选区，
  // 禁止从撤销层写滚动条或按旧行框定位。唯一的视口定位入口是 Viewpoint。
  template<class Edit> bool step(Edit *edit, bool redo) {
    static_assert(std::is_base_of_v<Rendering::CursorHost, Edit>,
                  "History requires a Viewpoint host. Qt base pointers bypass cursor routing.");
    auto &from = redo ? future : past;
    auto &to = redo ? past : future;
    if (restoring || resizing || from.isEmpty() || doc != edit->document() ||
        from.constLast().requiredStop != activeStop)
      return false;
    // A disk snapshot can replace either Qt document. Transfer the detached
    // stacks together, never retain a reference into a stack across bind().
    if (from.constLast().reload)
      return replayReload && replayReload(from.constLast().reload, redo);
    if (from.last().block >= 0 && from.last().replaceCount > doc->blockCount()-from.last().block)
      return false;
    QScopedValueRollback<bool> guard(restoring, true);
    restoredBlocks = {};
    const auto state = from.constLast();
    const int originalLength = doc->characterCount()-1;
    const auto activeRuns = inputRuns ? inputRuns() : SourceFormat::OriginRuns();
    std::optional<Version> version;
    std::optional<QString> visible;
    bool rejoin = false;
    if (state.serialized && restored) {
      if (const auto *saved = std::get_if<Version>(&*state.serialized)) {
        version = *saved;
        if (state.input.basis) visible=state.input.basis->visible.copy();
      } else {
        const auto &target = std::get<Frozen>(*state.serialized);
        if (!target || !resolveCheckpoint) return false;
        const bool eligible = rejoined && state.view && state.view == doc->documentLayout() &&
                              state.input.epoch.lock() == inputEpoch && state.projection.expired();
        const auto decision = resolveCheckpoint(target, eligible);
        if (!decision) return false;
        if (const auto *published = std::get_if<Version>(&*decision))
          version = *published;
        else if (eligible && std::get<Frozen>(*decision) == target)
          rejoin = true;
        else
          return false;
      }
    } else if (state.input.basis && state.input.epoch.lock()!=inputEpoch && resolveInput && restored) {
      version=resolveInput(*state.input.basis,state.input.runs,visible);
    }
    const auto cursor = edit->textCursor();
    if (!EditHistory::transfer(from, to, [&](const State &target, State &inverse) {
      if (target.version) {
        inverse.block = -1;
        inverse.anchor = cursor.anchor();
        inverse.position = cursor.position();
        inverse.version = swapVersion(*target.version, target.anchor, target.position);
        return inverse.version.has_value();
      }
      if (!target.canReplace(doc, target.block)) return false;
      if (target.geometry) {
        auto *table = target.geometry->target.resolve(doc);
        if (!table) return false;
        inverse = State::shape(target.geometry->target, table, cursor.anchor(), cursor.position());
      } else {
        inverse = State::capture(doc, target.block, cursor.anchor(), cursor.position(),
                                 target.replaceCount, target.count, target.closed);
      }
      if (target.siblings) {
        auto others = std::make_shared<std::vector<State>>();
        others->reserve(target.siblings->size());
        // Capture every inverse before changing the document. Only the
        // inverse needs a shifted rank. Replay is ascending, so all earlier
        // spans are already back to their captured lengths at each restore.
        qint64 savedEnd = qint64(target.block)+target.count;
        qint64 liveEnd = qint64(target.block)+target.replaceCount;
        for (const auto &part : *target.siblings) {
          if (part.block < savedEnd) return false;
          const auto first = liveEnd + (part.block-savedEnd);
          if (first < 0 || first >= doc->blockCount() || !part.canReplace(doc, int(first)))
            return false;
          others->push_back(State::capture(doc, int(first), 0, 0, part.replaceCount, part.count, part.closed));
          savedEnd = qint64(part.block)+part.count;
          liveEnd = first+part.replaceCount;
        }
        inverse.siblings = std::move(others);
      }
      if (inputRuns) inverse.input = {inputEpoch, activeRuns, {}};
      inverse.requiredStop = target.restoredStop;
      inverse.restoredStop = target.requiredStop;
      inverse.recorded = target.recorded;
      inverse.projection = target.projection;
      inverse.readingBase = target.readingBase;
      inverse.origins = origins;
      inverse.view = doc->documentLayout();
      inverse.serialized = serialized;
      retainBasis(inverse);
      return true;
    }))
      return false;
    if (state.version) {
      setLimits(undoLimit, redoLimit);
      return true;
    }
    const bool sameView = state.view && state.view == doc->documentLayout();
    QScopedValueRollback<Projection> current(replay, sameView ? state.projection.lock() : Projection{});
    std::optional<Version> geometryBase;
    if (sameView && state.geometry && !state.siblings && serialized && state.serialized &&
        std::holds_alternative<Version>(*state.serialized)) {
      if (const auto *base = std::get_if<Version>(&*serialized)) geometryBase = *base;
    }
    serialized = state.serialized;
    if (!serialized && version) serialized=*version;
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
    activeStop = state.restoredStop;
    origins = state.origins;
    if (state.parked) {
      origins.text = state.parked->text.get();
      origins.rich = state.parked->rich.get();
    }
    auto restore = [&](const State &part) {
      QScopedValueRollback<GridTarget> scope(grid, part.geometry ? part.geometry->target : GridTarget{});
      ListRestore range;
      if (!part.items.isEmpty()) {
        const auto c = State::range(doc, part.block, part.replaceCount);
        range = {c.selectionStart(), c.selectionEnd()-c.selectionStart(), doc->characterCount(),
                 doc->blockCount()-part.replaceCount+part.count};
      }
      QScopedValueRollback<ListRestore> replay(listRestore, range);
      QScopedValueRollback<std::optional<TextDiff::Change>> logical(replayRange,
          sameView && part.block >= 0 && !state.siblings ? part.recorded.single(redo) : std::nullopt);
      part.restore(doc);
      if (part.block < 0)
        sync();
      else if (!sourceLines.isEmpty())
        syncSource(part.block, part.replaceCount, part.count);
      else if ((!part.geometry || grid.resolve(mirror.get())) &&
               writableMirror(part.block, part.replaceCount, part.count, part.geometry ? &to.last() : nullptr,
                              part.closed))
        part.restore(mirror.get());
      else
        sync();
      if (part.block >= 0 && sameView)
        restoredBlocks.append(RestoredBlocks{part.block, part.count, bool(part.geometry)});
    };
    const bool sameEpoch = state.input.epoch.lock() == inputEpoch;
    const bool restoreRuns = restoreInput && !version && !replay;
    const bool hasReceipt = sameView && inputRuns && state.recorded.before >= 0 &&
                            originalLength == (redo ? state.recorded.before : state.recorded.after);
    const bool hasEndpoint = (version && restored) || (restoreRuns && (sameEpoch || hasReceipt));
    StepRanges notified;
    {
      QScopedValueRollback<StepRanges *> capture(restoringRanges, hasEndpoint ? &notified : nullptr);
      // transfer has already captured the inverse. Native replay would
      // retain a second copy of every restored fragment outside our limits.
      const auto target = doc;
      const bool native = target->isUndoRedoEnabled();
      if (native) target->setUndoRedoEnabled(false);
      const auto resume = qScopeGuard([&] { if (native && target) target->setUndoRedoEnabled(true); });
      restore(state);
      if (state.siblings)
        for (const auto &part : *state.siblings)
          restore(part);
    }
    if (to.size() > (redo ? undoLimit : redoLimit))
      to.removeFirst();
    newCommand = true;
    QTextCursor c(doc);
    const int last = doc->characterCount() - 1;
    c.setPosition(qBound(0,state.anchor,last));
    c.setPosition(qBound(0,state.position,last),QTextCursor::KeepAnchor);
    edit->setTextCursor(c);
    if constexpr (std::is_base_of_v<QTextEdit, Edit>) {
      if (!c.hasSelection() && (state.typingFormat || state.literalStart >= 0)) {
        auto typing = state.typingFormat.value_or(c.charFormat());
        typing.clearProperty(InlineMeta::Escaped);
        edit->setCurrentCharFormat(typing);
      }
    }
    edit->ensureCursorVisible();
    if (restoreRuns) {
      if (sameEpoch)
        restoreInput(state.input.runs);
      else if (sameView && inputRuns) {
        auto rebased = activeRuns;
        if (state.recorded.replay(rebased, originalLength, doc, redo)) {
          restoreInput(rebased);
          if (inputRecorded)
            if (const auto receipt = state.recorded.single(redo)) inputRecorded(*receipt);
        } else if (hasEndpoint && notified.replay(rebased, originalLength, doc, true)) {
          restoreInput(rebased);
        }
      }
    }
    if (rejoin)
      rejoined(std::get<Frozen>(*state.serialized));
    else if (version && restored)
      restored(*version, geometryBase, visible);
    else if (replay && projectionReplayed)
      projectionReplayed(redo);
    notify();
    return true;
  }
};

struct EntryHistory {
  UndoHistory::Stack body, source;
  SessionCache::Text sourceText;
  void park(SessionCache::Writer &writer) {
    sourceText.park(writer);
    body.park(writer);
    source.park(writer);
  }
};
