#pragma once
#include "document/sourceformat.h"
#include <algorithm>
#include <QMap>
#include <QPointer>
#include <QVector>
#include <QTextCursor>
#include <QTextBlock>
#include <QTextDocument>
#include <optional>

namespace Logical {
// A pair identifies occurrences by rank, never by a search for equal text.
// Qt tracks the current prefix lengths on both sides. An edit inside one
// paragraph therefore does not move any other entry of this index.
class DraftLines {
public:
  using Map = SourceFormat::CursorMap;
  struct Range {
    int start, removed, added;
    constexpr int end() const { return start + removed; }
    constexpr int next() const { return start + added; }
    constexpr bool extend(Range b) {
      if (b.start > next() || b.end() < start)
        return false;
      const int left = qMin(start, b.start);
      const int right = qMax(next(), b.end());
      *this = {left, right-left+removed-added, right-left+b.added-b.removed};
      return true;
    }
  };
  struct Patch {
    QTextBlock target;
    int offset;
    int removed;
    QString inserted;
  };
private:
  struct Side {
    QPointer<QTextDocument> doc;
    QVector<int> partner;
    bool current() const { return doc && partner.size() == doc->blockCount(); }
  } body, source;
  struct Pending {
    bool raw;
    int row;
    QString before;
    Range change;
  };
  QMap<int,Pending> edits;
  bool ready = false;
  const Side &side(bool raw) const { return raw ? source : body; }
  // An insertion at a syntax boundary cannot choose between the two
  // styles. Only contiguous literal positions are usable for editing.
  static int literal(const Map &map, int p, int n) {
    if (p < 0 || p+n > map.plain.size() || map.plain.isEmpty())
      return -1;
    const int start = p ? map.sourceStart.at(p-1)+1 : map.sourceStart.first();
    for (int i = p; i < p+n; ++i)
      if (map.sourceStart.at(i) != start+i-p)
        return -1;
    if (p+n < map.plain.size() && map.sourceStart.at(p+n) != start+n)
      return -1;
    return start;
  }
public:
  void invalidate() { ready = false; edits.clear(); }
  bool current(QTextDocument *rich, QTextDocument *raw) const {
    return ready && body.doc == rich && source.doc == raw && body.current() && source.current();
  }
  bool changed() const { return !edits.isEmpty(); }
  bool changingRow(int row) const { return edits.contains(row); }
  void accept() { edits.clear(); }
  bool bind(QTextDocument *rich, QTextDocument *raw, const Map &map) {
    invalidate();
    body.doc = rich;
    source.doc = raw;
    body.partner.fill(-1, rich->blockCount());
    source.partner.fill(-1, raw->blockCount());
    auto line = raw->begin();
    int i = 0;
    for (auto b = rich->begin(); b.isValid(); b = b.next()) {
      if (b.length() == 1)
        continue;
      while (i < map.plain.size() && map.plain.at(i) == '\n') ++i;
      const int n = b.length()-1;
      if (i+n > map.plain.size() || QStringView(map.plain).sliced(i,n) != b.text() ||
          (i+n < map.plain.size() && map.plain.at(i+n) != '\n'))
        return false;
      const int start = map.sourceStart.at(i), end = map.sourceStart.at(i+n-1);
      while (line.isValid() && line.position()+line.length() <= start)
        line = line.next();
      if (!line.isValid() || line.position() > start || end < start ||
          end >= line.position()+line.length()-1 || source.partner.at(line.blockNumber()) >= 0)
        return false;
      body.partner[b.blockNumber()] = line.blockNumber();
      source.partner[line.blockNumber()] = b.blockNumber();
      i += n;
    }
    while (i < map.plain.size() && map.plain.at(i) == '\n') ++i;
    ready = i == map.plain.size();
    return ready;
  }
  template<class Previous>
  void note(bool raw, int pos, int removed, int added, Previous previous) {
    if (!ready) return;
    const auto &active = side(raw);
    if (!active.current()) return invalidate();
    const auto row = active.doc->findBlock(pos);
    if (!row.isValid() || active.partner.at(row.blockNumber()) < 0 ||
        pos+added >= row.position()+row.length())
      return invalidate();
    const Range range{pos-row.position(), removed, added};
    auto existing = edits.find(row.blockNumber());
    if (existing != edits.end()) {
      if (existing->raw != raw || !existing->change.extend(range))
        invalidate();
      return;
    }
    auto text = previous(row.blockNumber());
    if (text.isNull() || text.size()-removed+added != row.length()-1)
      return invalidate();
    edits.insert(row.blockNumber(), Pending{raw, row.blockNumber(), std::move(text), range});
  }
private:
  template<class Mapper, class Verify>
  std::optional<Patch> prepare(const Pending &pending, bool raw, Mapper mapLine, Verify verify) const {
    if (pending.raw != raw)
      return {};
    const auto &from = side(raw);
    const auto &to = side(!raw);
    const auto b = from.doc->findBlockByNumber(pending.row);
    const auto peer = to.doc->findBlockByNumber(from.partner.at(pending.row));
    const auto &old = pending.before;
    const auto now = b.text(), other = peer.text();
    const auto r = pending.change;
    if (r.start < 0 || r.end() > old.size() || r.next() > now.size() ||
        QStringView(old).first(r.start) != QStringView(now).first(r.start) ||
        QStringView(old).sliced(r.end()) != QStringView(now).sliced(r.next()) || old == now)
      return {};
    const auto &md = raw ? old : other;
    const auto &plain = raw ? other : old;
    const auto map = mapLine(md);
    if (map.plain != plain)
      return {};
    const int p = raw ? int(std::lower_bound(map.sourceStart.cbegin(), map.sourceStart.cend(), r.start)
                              - map.sourceStart.cbegin()) : r.start;
    const int at = literal(map, p, r.removed);
    if (at < 0 || (raw && at != r.start) || at+r.removed > md.size() ||
        QStringView(plain).sliced(p,r.removed) != QStringView(md).sliced(at,r.removed))
      return {};
    const auto inserted = now.mid(r.start, r.added);
    const auto updated = QString(md).replace(at, r.removed, inserted);
    const auto visible = QString(plain).replace(p, r.removed, inserted);
    const auto next = mapLine(updated);
    if (next.plain != visible || literal(next, p, r.added) != at ||
        !verify(raw ? peer : b, md, updated, plain, visible, p, r.removed, r.added))
      return {};
    return Patch{peer, raw ? p : at, r.removed, inserted};
  }
public:
  // Validate every patch before mutating either surface. Work depends on
  // the edited paragraphs, never the distance between the first and last.
  template<class Mapper, class Verify>
  QVector<Patch> plan(bool raw, Mapper mapLine, Verify verify) const {
    QVector<Patch> result;
    if (!ready) return result;
    result.reserve(edits.size());
    for (auto it = edits.cend(); it != edits.cbegin();) {
      const auto patch = prepare(*--it, raw, mapLine, verify);
      if (!patch) return {};
      result.append(*patch);
    }
    return result;
  }
  template<class Mapper>
  int caret(bool raw, const QTextCursor &cursor, Mapper mapLine) const {
    const auto &from = side(raw);
    const auto &to = side(!raw);
    const int partner = from.partner.at(cursor.blockNumber());
    if (partner < 0)
      return -1;
    const auto peer = to.doc->findBlockByNumber(partner);
    const auto line = raw ? cursor.block() : peer;
    const auto map = mapLine(line.text());
    if (map.plain != (raw ? peer : cursor.block()).text())
      return -1;
    const int p = cursor.positionInBlock();
    const int offset = raw ? int(std::lower_bound(map.sourceStart.cbegin(), map.sourceStart.cend(), p)
                                 - map.sourceStart.cbegin())
                           : map.sourceStart.value(p, line.length()-1);
    return peer.position()+offset;
  }
};
static_assert([] {
  DraftLines::Range a{10, 3, 1};
  return a.extend({11, 0, 2}) && a.extend({9, 2, 0}) && a.start == 9 &&
         a.removed == 4 && a.added == 2 && !a.extend({12, 0, 1});
}(), "Coalescing replacements must never consume an untouched gap");
} // namespace Logical
