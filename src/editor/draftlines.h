#pragma once
#include "document/edit.h"
#include "editor/switchmapping.h"
#include "document/markdown.h"
#include "editor/ranktree.h"
#include "editor/semanticlines.h"
#include <algorithm>
#include <utility>
#include <QMap>
#include <QPointer>
#include <QVector>
#include <QTextCursor>
#include <QTextBlock>
#include <QTextDocument>
#include <QTextTable>
#include <optional>

namespace Logical {
struct FrozenDraft;
// A pair identifies occurrences by rank, never by a search for equal text.
// Qt tracks the current prefix lengths on both sides. An edit inside one
// paragraph therefore does not move any other entry of this index.
class DraftLines {
public:
  using Map = SourceFormat::CursorMap;
  struct Range {
    int start, removed, added;
    static constexpr int limit = (std::numeric_limits<int>::max)();
    constexpr std::int64_t end() const { return std::int64_t(start) + removed; }
    constexpr std::int64_t next() const { return std::int64_t(start) + added; }
    constexpr bool valid() const {
      return start >= 0 && removed >= 0 && added >= 0 && end() <= limit && next() <= limit;
    }
    constexpr bool extend(Range b) {
      // Compare only in the intermediate version. Rebase the right
      // edge to each endpoint before narrowing. See formal/Adjacent.v.
      if (!valid() || !b.valid() || b.start > next() || b.end() < start)
        return false;
      const int left = qMin(start, b.start);
      const auto right = qMax(next(), b.end());
      const auto oldEnd = right-added+removed;
      const auto newEnd = right-b.removed+b.added;
      if (oldEnd > limit || newEnd > limit) return false;
      *this = {left, int(oldEnd-left), int(newEnd-left)};
      return true;
    }
  };
  struct Patch {
    QTextBlock target;
    int offset;
    int removed;
    QString inserted;
    int peerRow = -1;
    int liveStart = -1;
  };
  struct Section {
    int first, count;
    QStringList before;
  };
  // Delimiters have no body characters. They can locate a caret on the
  // neighbouring code line but must never own that line's edit rights.
  enum class Row { Blank, Start, Continuation, Table, TableFirst, FenceOpen, FenceClose };
  static bool inGrid(Row row) { return row == Row::TableFirst || row == Row::Table; }
private:
  // Match nonempty paragraphs by ordinal. Inserting a paragraph changes
  // only the two local subtrees, never the row numbers of a stored suffix.
  struct Weight {
    int starts = 0;
    Row kind = Row::Blank;
    int occupied = 0, tables = 0;
    constexpr Weight operator+(Weight other) const {
      return {starts+other.starts, Row::Blank, occupied+other.occupied, tables+other.tables};
    }
  };
  class Side : private RankTree<Weight> {
  public:
    QPointer<QTextDocument> doc;
    bool current() const { return doc && size() == doc->blockCount(); }
    int size() const { return count(tree); }
    Row kind(int row) const {
      for (auto *n = tree.get(); n;) {
        const int k = count(n->left);
        if (row == k) return n->value.kind;
        if (row < k) n = n->left.get();
        else { row -= k+1; n = n->right.get(); }
      }
      return Row::Blank;
    }
    int ordinal(int row) const {
      const auto k = kind(row);
      return k == Row::Start || k == Row::Continuation ? query(tree, 0, row+1).starts : 0;
    }
    int locate(int ordinal) const {
      return ordinal ? lowerBound([&](Weight w) { return w.starts >= ordinal; }) : -1;
    }
    int tableNumber(int row) const {
      return inGrid(kind(row)) ? query(tree, 0, row+1).tables : 0;
    }
    int tableHeader(int ordinal) const {
      return ordinal ? lowerBound([&](Weight w) { return w.tables >= ordinal; }) : -1;
    }
    int gap(int edge, bool before) const {
      const int n = query(tree, 0, edge).occupied + int(!before);
      const int other = n ? lowerBound([&](Weight w) { return w.occupied >= n; }) : -1;
      return before ? edge-other-1 : (other < 0 ? size() : other)-edge;
    }
    int following(int row) const {
      const int prior=query(tree,0,row).occupied;
      return lowerBound([&](Weight w) { return w.occupied>prior; });
    }
    using RankTree<Weight>::acceptsRanks;
    [[nodiscard]] bool replace(int row, int oldCount, const QVector<Row> &values) {
      if (!acceptsRanks(row,oldCount,values.size())) return false;
      int i = 0;
      auto replacement = buildRange(values.size(), [&] {
        const auto kind = values.at(i++);
        return Weight{int(kind == Row::Start), kind, int(kind != Row::Blank), int(kind == Row::TableFirst)};
      });
      return spliceRanks(row,oldCount,std::move(replacement));
    }
  } body, source;
  static_assert(!std::is_convertible_v<Side *, RankTree<Weight> *>,
                "Pairing exposes ranks, never the mutable index");
  std::optional<Section> section;
  struct Pending {
    bool raw;
    int row;
    QString before;
    Range change;
    std::optional<SourceFormat::OriginRuns> survivors;
    void record(Range r) {
      if (!survivors) {
        if (change.extend(r))
          return;
        // Keep the ordinary typing case allocation-free. Once edits are
        // disjoint, retain the exact surviving gaps, even for repeated text.
        survivors = SourceFormat::OriginRuns{{0, 0, int(before.size())}};
        survivors->replace(change.start, change.removed, change.added);
      }
      survivors->replace(r.start, r.removed, r.added);
    }
    QVector<Range> ranges(int length) const {
      if (!survivors)
        return {change};
      QVector<Range> result;
      int x = 0, y = 0;
      auto gap = [&](int end, int next) {
        if (x != end || y != next)
          result.append({x, end-x, next-y});
      };
      for (const auto run : *survivors) {
        gap(run.original, run.start);
        x = run.original + run.length;
        y = run.start + run.length;
      }
      gap(before.size(), length);
      return result;
    }
  };
  QMap<int,Pending> edits;
  bool ready = false, suspended = false;
  // A serialized undo can move only one of the two views away from
  // the paired version. Keep one immutable endpoint with the rank trees.
  // Never answer a mapping query until the same side returns to it.
  struct Parked {
    QString snapshot, visible;
    bool raw;
    int peerRevision;
  };
  std::optional<Parked> parked;
  struct SectionEndpoint {
    std::weak_ptr<const FrozenDraft> checkpoint;
    SourceFormat::Origins spelling;
    bool away = false;
  };
  std::optional<SectionEndpoint> endpoint;
  // An unpaired edit may make the current ranks unusable, but cannot
  // mutate them. Keep them for a proven undo to the paired baseline.
  void suspend() { suspended = ready; ready = false; accept(); }
  std::optional<QString> preparedSource;
  const Side &side(bool raw) const { return raw ? source : body; }
  int partner(bool raw, int row) const { return side(!raw).locate(side(raw).ordinal(row)); }
public:
  void invalidate() {
    suspended = ready = false;
    parked.reset();
    endpoint.reset();
    preparedSource.reset();
    accept();
  }
  // Keep at most the last projection. Its exact source peer and input
  // epoch are checked by the history owner before it can become live.
  void rememberSection(const std::shared_ptr<const FrozenDraft> &value,
                       const SourceFormat::Origins &spelling) {
    endpoint = SectionEndpoint{value, spelling};
  }
  bool leaveSection(const std::shared_ptr<const FrozenDraft> &value) {
    if (!value || !endpoint || endpoint->checkpoint.lock() != value ||
        (!ready && !suspended) || parked || !source.current()) return false;
    if (ready) suspend();
    endpoint->away = true;
    return true;
  }
  bool returningTo(const std::shared_ptr<const FrozenDraft> &value,
                   QTextDocument *rich, QTextDocument *raw) const {
    return endpoint && endpoint->away && value && endpoint->checkpoint.lock() == value &&
           body.doc == rich && source.doc == raw && source.current();
  }
  SourceFormat::Origins returnSection() {
    Q_ASSERT(endpoint && endpoint->away);
    endpoint->away = false;
    return endpoint->spelling;
  }
  bool holdBaseline(bool raw, const QString &snapshot, const QString &visible) {
    if (parked || (!ready && !suspended)) return false;
    const auto &peer = side(!raw);
    if (!peer.current() && (raw || !preparedSource)) return false;
    parked = Parked{snapshot, visible, raw, peer.doc ? peer.doc->revision() : -1};
    ready = false;
    suspended = true;
    accept();
    return true;
  }
  bool holding() const { return parked.has_value(); }
  std::optional<QString> resumeBaseline(bool raw, QTextDocument *rich, QTextDocument *plain,
                                        const QString &snapshot) {
    if (!parked || parked->raw != raw || parked->snapshot.constData() != snapshot.constData() ||
        parked->snapshot.size() != snapshot.size() || rich->characterCount()-1 != parked->visible.size() ||
        (plain && plain->characterCount()-1 != snapshot.size())) return {};
    const auto &peer = side(!raw);
    if ((peer.doc ? peer.doc->revision() : -1) != parked->peerRevision) return {};
    auto state = std::exchange(parked, std::nullopt);
    if (!restoreBaseline(rich, plain, snapshot)) {
      invalidate();
      return {};
    }
    return std::move(state->visible);
  }
  bool restoreBaseline(QTextDocument *rich, QTextDocument *raw, const QString &baseline) {
    if (parked || (endpoint && endpoint->away) || (!ready && !suspended) ||
        body.doc != rich || !body.current()) return false;
    if (preparedSource) {
      if (raw || preparedSource->constData() != baseline.constData() ||
          preparedSource->size() != baseline.size()) return false;
    } else if (!raw || source.doc != raw || !source.current()) return false;
    suspended = false;
    ready = true;
    accept();
    return true;
  }
  bool prepared(QTextDocument *rich) const {
    return ready && preparedSource && body.doc == rich && body.current();
  }
  // A verified external reload has already spliced the paired row trees.
  // Advance their baseline without constructing the unvisited source pane.
  bool rebasePrepared(const QString &before, const QString &after) {
    if (!prepared(body.doc) || changed() || *preparedSource != before)
      return false;
    preparedSource = after;
    return true;
  }
  // Attach only the raw document just loaded from the same immutable
  // snapshot. Pending edits belong to the body and must survive this step.
  bool attach(QTextDocument *raw, const QString &snapshot) {
    if (!prepared(body.doc) || !raw || raw->blockCount() != source.size() ||
        raw->characterCount()-1 != snapshot.size() || *preparedSource != snapshot)
      return false;
    source.doc = raw;
    preparedSource.reset();
    return true;
  }
  bool current(QTextDocument *rich, QTextDocument *raw) const {
    return ready && !section && body.doc == rich && source.doc == raw && body.current() && source.current();
  }
  bool changed() const { return section || !edits.isEmpty(); }
  bool changingRow(int row) const { return edits.contains(row); }
  void accept() { edits.clear(); section.reset(); }
  bool bind(QTextDocument *rich, QTextDocument *raw, const Map &map, const QString &snapshot) {
    invalidate();
    if (!raw) return false;
    QVector<int> starts;
    starts.reserve(raw->blockCount()+1);
    for (auto b = raw->begin(); b.isValid(); b = b.next())
      starts.append(b.position());
    starts.append(raw->characterCount());
    source.doc = raw;
    return bindRows(rich, starts, map, snapshot);
  }
  bool bind(QTextDocument *rich, const SemanticLines &lines, const Map &map, const QString &snapshot) {
    invalidate();
    source.doc.clear();
    if (lines.length() != snapshot.size()) return false;
    QVector<int> starts;
    starts.reserve(lines.rows()+1);
    int pos = 0;
    bool matches = true;
    lines.forEachLine([&](int, QStringView line) {
      starts.append(pos);
      if (line.data() != snapshot.constData()+pos && line != QStringView(snapshot).sliced(pos, line.size()))
        matches = false;
      pos += int(line.size())+1;
      if (pos <= snapshot.size() && snapshot.at(pos-1) != u'\n') matches = false;
    });
    starts.append(pos); // Include Qt's virtual separator after the final row.
    if (!matches || !bindRows(rich, starts, map, snapshot)) return false;
    preparedSource = snapshot;
    return true;
  }
private:
  bool bindRows(QTextDocument *rich, const QVector<int> &starts, const Map &map, const QString &snapshot) {
    if (!rich || map.sourceStart.size() != map.plain.size()) return false;
    body.doc = rich;
    QVector<Row> richRows(rich->blockCount(), Row::Blank), rawRows(starts.size()-1, Row::Blank);
    // A table is one opaque interval on each side. Its cell paragraphs
    // must never be paired with adjacent prose or used as edit grants.
    // Verify the independent parser and Qt frame extents once on load.
    const auto frames = rich->rootFrame()->childFrames();
    const auto tables = frames.isEmpty() ? QList<SourceFormat::TableRows>{}
                                         : SourceFormat::tableRows(snapshot);
    if (frames.size() != tables.size()) return false;
    int table = 0;
    int line = 0;
    int i = 0;
    for (auto b = rich->begin(); b.isValid(); b = b.next()) {
      if (table < frames.size() && b.position() >= frames.at(table)->firstPosition()) {
        const auto *grid = qobject_cast<QTextTable *>(frames.at(table));
        const auto region = tables.at(table++);
        const int end = region.first + region.rows + 1; // includes the separator
        if (!grid || grid->firstPosition() != b.position() || grid->rows() != region.rows ||
            grid->columns() != region.columns || region.first < 0 || end > rawRows.size() ||
            rawRows.at(region.first) != Row::Blank) return false;
        while (i < map.plain.size() && map.plain.at(i) == '\n') ++i;
        const int limit = starts.at(end);
        if (i == map.plain.size() || map.sourceStart.at(i) < starts.at(region.first) ||
            map.sourceStart.at(i) >= starts.at(region.first+1)-1) return false;
        while (i < map.plain.size() && map.sourceStart.at(i) < limit) ++i;
        for (int n = region.first; n < end; ++n) rawRows[n] = Row::Table;
        const auto last = grid->lastCursorPosition().block();
        if (!last.isValid() || last.blockNumber() < b.blockNumber()) return false;
        for (int n = b.blockNumber(); n <= last.blockNumber(); ++n) richRows[n] = Row::Table;
        // Both ordinal counters advance exactly once per independently
        // verified frame, including consecutive and identical tables.
        rawRows[region.first] = richRows[b.blockNumber()] = Row::TableFirst;
        b = last;
        continue;
      }
      if (b.length() == 1)
        continue;
      while (i < map.plain.size() && map.plain.at(i) == '\n') ++i;
      const int n = b.length()-1;
      if (i+n > map.plain.size() || (i+n < map.plain.size() && map.plain.at(i+n) != '\n'))
        return false;
      const int start = map.sourceStart.at(i), end = map.sourceStart.at(i+n-1);
      while (line < rawRows.size() && starts.at(line+1) <= start)
        ++line;
      if (line >= rawRows.size() || starts.at(line) > start || end < start || rawRows.at(line) != Row::Blank)
        return false;
      richRows[b.blockNumber()] = rawRows[line] = Row::Start;
      if (Markdown::code(b)) {
        // Identify only real delimiters next to an imported code block.
        auto rawLine = [&](int rank) {
          return QStringView(snapshot).sliced(starts[rank], starts[rank+1]-starts[rank]-1);
        };
        if (line && !Markdown::sameCodeBlock(b.previous(), b) && rawRows[line-1] == Row::Blank) {
          QString fence;
          if (RawCode::fencedLine(rawLine(line-1), fence)) rawRows[line-1] = Row::FenceOpen;
        }
        if (line+1 < rawRows.size() && !Markdown::sameCodeBlock(b, b.next())) {
          const auto closing = rawLine(line+1).trimmed();
          QString fence;
          if (RawCode::fencedLine(closing, fence) && closing == fence) rawRows[line+1] = Row::FenceClose;
        }
      }
      const auto visible = QStringView(map.plain).sliced(i,n);
      const auto text = b.text();
      int edge = starts.at(line+1)-1;
      if (end < edge) {
        if (visible != text) return false;
      } else {
        // A soft break occupies one space in the same body paragraph.
        // Follow consecutive source blocks only, never a matching later row.
        int previous = start-1;
        for (int j = 0; j < n; ++j) {
          const int at = map.sourceStart.at(i+j);
          if (at <= previous || at > edge) return false;
          previous = at;
          if (at < edge) {
            if (visible.at(j) != text.at(j)) return false;
            continue;
          }
          if (!j || j+1 == n || visible.at(j-1) == '\n' || visible.at(j) != '\n' || text.at(j) != ' ')
            return false;
          if (++line >= rawRows.size() || rawRows.at(line) != Row::Blank) return false;
          rawRows[line] = Row::Continuation;
          edge = starts.at(line+1)-1;
        }
      }
      i += n;
    }
    while (i < map.plain.size() && map.plain.at(i) == '\n') ++i;
    ready = table == tables.size() && i == map.plain.size();
    if (ready) {
      ready = body.replace(0, body.size(), richRows) && source.replace(0, source.size(), rawRows);
    }
    return ready;
  }
public:
  template<class Previous>
  void note(bool raw, int pos, int removed, int added, Previous previous) {
    if (!ready) return;
    const auto &active = side(raw);
    if (!active.doc || removed < 0 ||
        !EditKernel::permits(0,active.doc->characterCount(),pos,added)) return suspend();
    const auto row = active.doc->findBlock(pos);
    if (!row.isValid()) return suspend();
    const int rank = row.blockNumber();
    if (raw && (section || !active.current() || active.kind(rank) != Row::Start ||
                active.kind(rank+1) == Row::Continuation || pos+added >= row.position()+row.length())) {
      const auto last = active.doc->findBlock(pos+added);
      if (!last.isValid()) return suspend();
      const int delta = active.doc->blockCount()-active.size();
      if (section) {
        const int count = section->before.size()+delta;
        if (rank < section->first || rank >= section->first+section->count ||
            last.blockNumber() >= section->first+count)
          return suspend();
        section->count = count;
        return;
      }
      int first = rank, stop = last.blockNumber()+1-delta;
      if (stop <= first || stop > active.size()) return suspend();
      // Include a neighbour only when the edit removes its separating
      // blank line, or when it belongs to an existing soft-wrapped paragraph.
      if (first > 0 && active.kind(first) == Row::Blank) --first;
      while (first > 0 && active.kind(first) == Row::Continuation) --first;
      if (stop < active.size() && active.kind(stop-1) == Row::Blank) ++stop;
      while (stop < active.size() && active.kind(stop) == Row::Continuation) ++stop;
      if (!edits.isEmpty() && (edits.firstKey() < first || edits.lastKey() >= stop))
        return suspend();
      Section pending{first, stop-first+delta, {}};
      for (int i = first; i < stop; ++i) {
        if (inGrid(active.kind(i))) return suspend();
        const auto it = edits.constFind(i);
        if (it != edits.cend() && !it->raw) return suspend();
        pending.before.append(it == edits.cend() ? previous(i) : it->before);
      }
      edits.clear();
      section = std::move(pending);
      return;
    }
    const bool cell = !raw && inGrid(active.kind(rank));
    if (!active.current() || (!cell && active.kind(rank) != Row::Start) || pos+added >= row.position()+row.length())
      return suspend();
    const Range range{pos-row.position(), removed, added};
    if (!range.valid() || !EditKernel::spliceable(row.length()-1,range.start,added,removed,Range::limit))
      return suspend();
    auto existing = edits.find(row.blockNumber());
    if (existing != edits.end()) {
      if (existing->raw != raw)
        return suspend();
      existing->record(range);
      return;
    }
    auto text = previous(row.blockNumber());
    if (text.isNull() || text.size()-removed+added != row.length()-1)
      return suspend();
    edits.insert(row.blockNumber(), Pending{raw, row.blockNumber(), std::move(text), range, {}});
  }
private:
  // The importer already classified the host. Literal fence payload must
  // retain raw stars, hashes, pipes and other apparent Markdown syntax.
  // The verifier checks both fence boundaries before accepting any edit.
  template<class Mapper>
  static Map rowMap(const QTextBlock &body, const QString &text, Mapper mapLine) {
    if (!Markdown::code(body)) return mapLine(text);
    Map literal;
    literal.plain = text;
    literal.sourceStart.reserve(text.size());
    for (int i = 0; i < text.size(); ++i) literal.sourceStart.append(i);
    return literal;
  }
  template<class Mapper, class Verify>
  bool prepare(const Pending &pending, bool raw, Mapper mapLine, Verify verify, QVector<Patch> &out,
               const SemanticLines *indexed) const {
    if (pending.raw != raw)
      return false;
    const auto &from = side(raw);
    const auto &to = side(!raw);
    const auto b = from.doc->findBlockByNumber(pending.row);
    const int peerRow = partner(raw, pending.row);
    if (!b.isValid() || peerRow < 0 || peerRow >= to.size()) return false;
    const auto peer = indexed ? QTextBlock{} : to.doc->findBlockByNumber(peerRow);
    if (!indexed && !peer.isValid()) return false;
    const auto &old = pending.before;
    const auto now = b.text(), other = indexed ? indexed->line(peerRow).toString() : peer.text();
    const auto &md = raw ? old : other;
    const auto &plain = raw ? other : old;
    const auto rich = raw ? peer : b;
    const auto map = rowMap(rich, md, mapLine);
    if (map.plain != plain || old == now)
      return false;
    SourceEdit::RangeBuilder<> markdown(md), bodyText(plain);
    const auto first = out.size();
    const auto changes = pending.ranges(now.size());
    QVector<Range> visible;
    std::int64_t shift = 0;
    for (const auto r : changes) {
      if (r.start < 0 || r.removed < 0 || r.added < 0 || r.end() > old.size() ||
          r.start+shift < 0 || r.next()+shift > now.size())
        return false;
      const int p = raw ? int(std::lower_bound(map.sourceStart.cbegin(), map.sourceStart.cend(), r.start)
                                - map.sourceStart.cbegin()) : r.start;
      const int at = map.literalOffset(p, r.removed, md.size(), Map::Edges::Adjacent);
      if (at < 0 || (raw && at != r.start) ||
          QStringView(plain).sliced(p,r.removed) != QStringView(md).sliced(at,r.removed))
        return false;
      const auto inserted = now.mid(r.start+shift, r.added);
      if (!markdown.replace(at, r.removed, inserted) || !bodyText.replace(p, r.removed, inserted))
        return false;
      visible.append({p, r.removed, r.added});
      out.append({peer, raw ? p : at, r.removed, inserted, peerRow, b.position()+int(r.start+shift)});
      shift += r.added-r.removed;
    }
    const auto updated = std::move(markdown).commit(), text = std::move(bodyText).commit();
    if (!updated || !text || (raw ? *updated : *text) != now)
      return false;
    const auto next = rowMap(rich, *updated, mapLine);
    if (next.plain != *text)
      return false;
    shift = 0;
    for (int i = 0; i < visible.size(); ++i) {
      const auto r = visible.at(i);
      const auto at = raw ? changes.at(i).start : out.at(first+i).offset;
      if (r.start+shift < 0 || r.start+shift > next.plain.size()) return false;
      const int updatedAt = next.literalOffset(int(r.start+shift), r.added, updated->size(), Map::Edges::Adjacent);
      if (updatedAt < 0 || updatedAt != at+shift)
        return false;
      shift += r.added-r.removed;
    }
    // Apply right-to-left so the offsets and the inherited formats still
    // refer to the verified original. Snapshot the whole row only once.
    std::reverse(out.begin()+first, out.end());
    return verify(rich, raw ? pending.row : peerRow, md, *updated, plain, *text, visible);
  }
public:
  // Invert the exact recorded gaps, never a diff of equal-looking rows.
  // Patches were applied right-to-left. Undoing the left one first puts
  // every subsequent offset back in its original coordinate system.
  class Inverse {
    friend class DraftLines;
    QMap<int,Pending> rows;
  };
  static Inverse inverse(bool raw, const QVector<Patch> &applied) {
    Inverse result;
    for (auto it = applied.crbegin(); it != applied.crend(); ++it) {
      const int row = it->target.blockNumber();
      const Range r{it->offset, int(it->inserted.size()), it->removed};
      auto found = result.rows.find(row);
      if (found == result.rows.end())
        result.rows.insert(row, Pending{raw,row,it->target.text(),r,{}});
      else
        found->record(r);
    }
    return result;
  }
  void reverse(const Inverse &inverse) {
    Q_ASSERT(ready && !changed());
    edits = inverse.rows;
  }
  // Validate every patch before mutating either surface. Work depends on
  // the edited paragraphs, never the distance between the first and last.
  template<class Mapper, class Verify, class Cell = std::nullptr_t>
  QVector<Patch> plan(bool raw, Mapper mapLine, Verify verify, const SemanticLines *indexed = nullptr,
                      Cell cell = nullptr) const {
    QVector<Patch> result;
    if (!ready || section || !body.current()) return result;
    if (indexed ? (raw || !preparedSource || indexed->rows() != source.size()) : !source.current())
      return result;
    result.reserve(edits.size());
    for (auto it = edits.cend(); it != edits.cbegin();) {
      --it;
      if constexpr (!std::is_same_v<Cell, std::nullptr_t>) {
        if (indexed && !it->raw && inGrid(body.kind(it->row))) {
          const int number = body.tableNumber(it->row);
          const int header = source.tableHeader(number);
          const auto block = body.doc->findBlockByNumber(it->row);
          if (header < 0 || !block.isValid()) return {};
          const auto proposed = cell(block, it->before, it->ranges(block.length()-1), header);
          if (!proposed || source.tableNumber(proposed->peerRow) != number) return {};
          result.append(*proposed);
          continue;
        }
      }
      if (!prepare(*it, raw, mapLine, verify, result, indexed)) return {};
    }
    return result;
  }
  template<class Format>
  std::optional<Patch> formatPatch(Format format) const {
    if (!ready || !source.doc || section || edits.size() != 1)
      return {};
    const auto &edit = edits.first();
    const auto r = edit.change;
    if (edit.raw || edit.survivors || !r.removed || r.removed != r.added ||
        r.start < 0 || r.end() > edit.before.size())
      return {};
    const auto live = body.doc->findBlockByNumber(edit.row);
    const int peer = partner(false, edit.row);
    if (peer < 0 || live.text() != edit.before) return {};
    return format(live, source.doc->findBlockByNumber(peer), r);
  }
  QVector<Section> sourceSections(QTextDocument *rich, QTextDocument *raw) const {
    if (!ready || !raw || body.doc != rich || source.doc != raw || !body.current())
      return {};
    QVector<Section> result;
    if (section) {
      result.append(*section);
    } else {
      result.reserve(edits.size());
      for (auto it = edits.cbegin(); it != edits.cend(); ++it) {
        if (!it->raw) return {};
        result.append(Section{it.key(), 1, {it->before}});
      }
    }
    // Prose requires independent blank boundaries. Literal code rows
    // instead require proof of the same fence owner on both sides in
    // prepareSection. Never merge distant edits into one source grant.
    for (const auto &local : std::as_const(result)) {
      if (local.count < 1 || local.before.isEmpty() ||
          source.size()+local.count-local.before.size() != raw->blockCount())
        return {};
      const int start = local.first, end = start+local.count;
      if ((source.kind(start) != Row::Start && source.kind(start) != Row::FenceOpen) ||
          source.kind(start+local.before.size()-1) == Row::Blank)
        return {};
      const int first = bodyRow(start);
      if (first >= 0 && Markdown::code(rich->findBlockByNumber(first))) continue;
      if ((start > 0 && raw->findBlockByNumber(start-1).length() != 1) ||
          (end < raw->blockCount() && raw->findBlockByNumber(end).length() != 1))
        return {};
    }
    return result;
  }
  int bodyRow(int raw) const { return partner(true, raw); }
  int sourceRow(int rich) const { return partner(false, rich); }
  // Return the paired first blocks only, never edit rights to a cell.
  std::pair<int,int> tableHeaders(bool raw, int row) const {
    const int table = ready ? side(raw).tableNumber(row) : 0;
    return {body.tableHeader(table), source.tableHeader(table)};
  }
  // Empty body paragraphs belong to separators, not to either source
  // paragraph. Prefix counts locate both edges even for a long blank run.
  struct Gap { int raw, visible; bool terminal; };
  Gap gap(int sourceEdge, int bodyEdge, bool before) const {
    const int raw = source.gap(sourceEdge, before);
    return {raw, body.gap(bodyEdge, before), before ? sourceEdge == raw : sourceEdge+raw == source.size()};
  }
  void splice(const Section &change, const QVector<Row> &rows, int firstBody, int oldCount, int newCount,
              int leading = 0, int trailing = 0) {
    if (leading < 0 || trailing < 0 || newCount < leading || trailing > newCount-leading ||
        !source.acceptsRanks(change.first,change.before.size(),rows.size()) ||
        !body.acceptsRanks(firstBody,oldCount,newCount)) return suspend();
    QVector<Row> bodyRows(newCount, Row::Start);
    std::fill_n(bodyRows.begin(), leading, Row::Blank);
    std::fill_n(bodyRows.end()-trailing, trailing, Row::Blank);
    if (!source.replace(change.first,change.before.size(),rows) ||
        !body.replace(firstBody,oldCount,bodyRows)) return suspend();
    accept();
  }
  // A blank row has no text ordinal. Map it within the corresponding
  // gap using the live rank trees, independently of the caret and edits.
  // No document-wide scan and no reuse of the saved source are needed.
  int blankPoint(bool raw, const QTextCursor &cursor) const {
    const auto &from=side(raw);
    const auto &to=side(!raw);
    if (!ready || changed() || !from.current() || !to.current() ||
        cursor.document()!=from.doc || from.kind(cursor.blockNumber())!=Row::Blank) return -1;
    const int row=cursor.blockNumber();
    const int next=from.following(row);
    int stop=to.size();
    if (next>=0) {
      const auto kind=from.kind(next);
      if (kind==Row::TableFirst) stop=to.tableHeader(from.tableNumber(next));
      else if (kind==Row::FenceOpen) stop=partner(raw,next+1);
      else stop=partner(raw,next);
      if (stop<0 || stop>=to.size()) return -1;
    }
    const int distance=(next<0 ? from.size() : next)-row;
    const int available=to.gap(stop,true);
    const int peer=int(SwitchKernel::blank(stop,available,distance));
    if (peer==to.size()) return to.doc->characterCount()-1;
    const auto block=to.doc->findBlockByNumber(peer);
    return block.isValid() ? block.position() : -1;
  }
  enum class CaretUse { Projection, Navigation };
  template<class Mapper>
  int caret(bool raw, const QTextCursor &cursor, Mapper mapLine, CaretUse use = CaretUse::Projection) const {
    if (!ready || !source.doc) return -1;
    const auto &to = side(!raw);
    if (raw) {
      const auto kind = source.kind(cursor.blockNumber());
      if (kind == Row::FenceOpen || kind == Row::FenceClose) {
        const bool open = kind == Row::FenceOpen;
        const int row = partner(true, cursor.blockNumber()+(open ? 1 : -1));
        if (row < 0) return -1;
        const auto peer = to.doc->findBlockByNumber(row);
        if (!Markdown::code(peer)) return -1;
        return peer.position()+(open ? 0 : peer.length()-1);
      }
    }
    const int rank = partner(raw, cursor.blockNumber());
    if (rank < 0)
      return -1;
    const auto peer = to.doc->findBlockByNumber(rank);
    const auto line = raw ? source.doc->findBlockByNumber(partner(false, rank)) : peer;
    if (!peer.isValid() || !line.isValid()) return -1;
    auto md = line.text();
    for (auto b = line.next(); b.isValid() && source.kind(b.blockNumber()) == Row::Continuation; b = b.next())
      md += '\n' + b.text();
    const auto rich = raw ? peer : cursor.block();
    const auto visible = rich.text();
    auto map = rowMap(rich, md, mapLine);
    // Keep projection's literal check. Navigation also covers other
    // live endpoints within the paired row, never the committed draft.
    if (use == CaretUse::Projection) {
      map.plain.replace('\n', ' ');
      if (map.plain != visible) return -1;
    }
    const int p = raw ? cursor.position()-line.position() : cursor.positionInBlock();
    const int offset = SwitchMapping::column(raw,p,int(md.size()),map,visible);
    return offset < 0 ? -1 : peer.position()+offset;
  }
};
static_assert([] {
  DraftLines::Range a{10, 3, 1};
  return a.extend({11, 0, 2}) && a.extend({9, 2, 0}) && a.start == 9 &&
         a.removed == 4 && a.added == 2 && !a.extend({12, 0, 1});
}(), "Coalescing replacements must never consume an untouched gap");
static_assert([] {
  constexpr auto limit = DraftLines::Range::limit;
  DraftLines::Range a{0,limit,limit};
  return a.extend({0,limit,limit}) && a.removed == limit && a.added == limit &&
         !a.extend({limit,0,1}) && !a.extend({-1,1,0}) &&
         a.start == 0 && a.removed == limit && a.added == limit;
}(), "An invalid notification cannot partially move the prior input range");
} // namespace Logical
