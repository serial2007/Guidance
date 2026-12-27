#include "document/sourceformat.h"
#include "document/textdiff.h"
#include "document/fenceboundary.h"
#include <algorithm>
#include <limits>
#include "editor/monometrics.h"
#include <QRegularExpression>
#include <QTextDocumentFragment>
#include <QHash>

namespace SourceFormat {
QString cursorEntity(QStringView name, bool inlineCell) {
  if (name == u"amp") return QStringLiteral("&");
  if (name == u"lt") return QStringLiteral("<");
  if (name == u"gt") return QStringLiteral(">");
  if (name == u"quot") return QString(QChar(34));
  if (name == u"apos") return QStringLiteral("'");
  if (name == u"nbsp") return QString(inlineCell ? QChar(QChar::Nbsp) : QChar(u' '));
  if (name.startsWith(u'#')) {
    const bool hex = name.startsWith(u"#x", Qt::CaseInsensitive);
    const auto digits = name.mid(hex ? 2 : 1);
    // The Markdown tokenizer accepts at most six hex or seven decimal digits.
    if (digits.isEmpty() || digits.size() > (hex ? 6 : 7) ||
        digits.trimmed() != digits || digits.startsWith(u'+')) return {};
    bool ok = false;
    const char32_t v = digits.toUInt(&ok, hex ? 16 : 10);
    if (!ok || !v || v > 0x10ffff || QChar::isSurrogate(v)) return {};
    return QString::fromUcs4(&v, 1);
  }
  // Less common names must agree with the actual Markdown reader. Ask
  // about a single bounded token, never the owning cell or document.
  if (!inlineCell || name.isEmpty() || name.size()+2 > entityLimit) return {};
  for (auto c : name)
    if (c.unicode() > 127 || !c.isLetterOrNumber()) return {};
  static thread_local QHash<QString, QString> names;
  const auto key = name.toString();
  const auto found = names.constFind(key);
  if (found != names.cend()) return *found;
  const auto token = u'&' + key + u';';
  const auto text = QTextDocumentFragment::fromMarkdown(token).toRawText();
  const auto decoded = text != token && text.size() <= 4 ? text : QString{};
  if (names.size() >= 256) names.clear();
  names.insert(key, decoded);
  return decoded;
}
void Origins::reset(const QString &source, const QString &html) {
  *this = {};
  if (html.isEmpty() && !source.contains("<!--guidance-"))
    return;
  text = source;
  rich = html;
  runs = {{0, 0, int(text.size())}};
}

struct OriginRuns::Page {
  // Branches have children and no text, leaves have no children.
  QVector<Tree> children;
  QVector<Piece> entries;
  int height = 0, first = 0, end = 0, units = 0, originals = 0;
};

void OriginRuns::Piece::slice(int skip, int count) {
  Q_ASSERT(skip >= 0 && count > 0 && skip <= length-count);
  if (!skip && count == length) return;
  start += skip;
  original += skip;
  length = count;
  writing.reset();
  // A tiny survivor must not pin an entire paste after undo evicts it.
  // Copy only the cut edge, and only after geometric shrinkage. Old roots
  // continue to share their original owner, including its logical offsets.
  constexpr int smallBuffer = 4096 / sizeof(QChar);
  if (buffer.size() > smallBuffer && length <= buffer.size()/8) {
    buffer = QStringView(buffer).sliced(offset(), length).toString();
    bufferStart = original;
  }
}

int OriginRuns::Tree::first() const { return node->first+shift; }
int OriginRuns::Tree::end() const { return node->end+shift; }
int OriginRuns::Tree::count() const {
  return int(node->height ? node->children.size() : node->entries.size());
}
OriginRuns::Tree OriginRuns::Tree::child(int index) const {
  auto next = node->children.at(index);
  next.shift += shift;
  return next;
}
OriginRuns::Piece OriginRuns::Tree::piece(int index) const {
  auto item = node->entries.at(index);
  item.start += shift;
  return item;
}
// First entry whose exclusive upper bound is greater than pos. Sparse
// legacy format maps can have holes. Complete versions have none.
int OriginRuns::Tree::lower(int pos) const {
  int a = 0, b = count();
  while (a < b) {
    const int i = a+(b-a)/2;
    const int past = node->height ? node->children.at(i).end() : node->entries.at(i).end();
    if (past+shift <= pos) a = i+1;
    else b = i;
  }
  return a;
}
OriginRuns::Tree OriginRuns::leaf(QVector<Piece> entries) {
  if (entries.isEmpty()) return {};
  Q_ASSERT(entries.size() <= fanout);
  auto page = std::make_shared<Page>();
  page->first = page->end = entries.first().start;
  for (const auto &item : std::as_const(entries)) {
    Q_ASSERT(item.start >= page->end && item.length > 0);
    page->end = item.end();
    page->units += item.length;
    page->originals += item.retained();
  }
  page->entries = std::move(entries);
  return {std::move(page)};
}
OriginRuns::Tree OriginRuns::branch(QVector<Tree> children) {
  if (children.isEmpty()) return {};
  if (children.size() == 1) return children.first();
  Q_ASSERT(children.size() <= fanout);
  auto page = std::make_shared<Page>();
  page->first = page->end = children.first().first();
  page->height = children.first().node->height+1;
  for (const auto &child : std::as_const(children)) {
    Q_ASSERT(child.count() >= minimum && child.count() <= fanout);
    Q_ASSERT(child.node->height+1 == page->height && child.first() >= page->end);
    page->end = child.end();
    page->units += child.node->units;
    page->originals += child.node->originals;
  }
  page->children = std::move(children);
  return {std::move(page)};
}
// Bulk loading spreads each level evenly, including the final page.
OriginRuns::Tree OriginRuns::build(const Run *runs, qsizetype size) {
  if (!size || (size == 1 && !runs->length)) return {};
  auto pages = [](qsizetype count) { return (count+fanout-1)/fanout; };
  QVector<Tree> level;
  for (auto n = pages(size); n; --n) {
    const auto count = size/n;
    QVector<Piece> entries;
    entries.reserve(count);
    for (int i = 0; i < count; ++i) entries.append(Piece{*runs++, 0, {}, {}});
    level.append(leaf(std::move(entries)));
    size -= count;
  }
  while (level.size() > 1) {
    QVector<Tree> next;
    qsizetype first = 0;
    for (auto n = pages(level.size()); n; --n) {
      const auto count = (level.size()-first)/n;
      next.append(branch(level.mid(first, count)));
      first += count;
    }
    level = std::move(next);
  }
  return level.first();
}

// Join adjacent roots by opening only the touching spines. At equal
// height redistribute at most two pages. At different heights the taller
// root contributes a non-root child (at least half full), so the returned
// children always satisfy minimum occupancy. A short root may collapse.
QVector<OriginRuns::Tree> OriginRuns::stitch(Tree a, Tree b) {
  Q_ASSERT(a.node && b.node && a.end() <= b.first());
  const int ha = a.node->height, hb = b.node->height;
  if (!ha && !hb) {
    QVector<Piece> values;
    values.reserve(a.count()+b.count());
    for (int i = 0; i < a.count(); ++i) values.append(a.piece(i));
    for (int i = 0; i < b.count(); ++i) values.append(b.piece(i));
    return pack(std::move(values), leaf);
  }
  QVector<Tree> children;
  children.reserve(ha == hb ? a.count()+b.count() : fanout+1);
  if (ha >= hb)
    for (int i = 0; i < a.count()-int(ha>hb); ++i) children.append(a.child(i));
  if (ha > hb) children += stitch(a.child(a.count()-1), b);
  if (ha < hb) children += stitch(a, b.child(0));
  if (hb >= ha)
    for (int i = int(hb>ha); i < b.count(); ++i) children.append(b.child(i));
  return pack(std::move(children), branch);
}
OriginRuns::Tree OriginRuns::join(Tree a, Tree b) {
  if (!a.node) return b;
  if (!b.node) return a;
  return branch(stitch(a, b));
}
// Split a range at a logical UTF-16 offset. Drop fully covered pages
// without enumerating them. Only an edge piece can need a new slice.
OriginRuns::Tree OriginRuns::clip(Tree t, int pos, bool prefix) {
  if (!t.node) return {};
  if (pos <= t.first()) return prefix ? Tree{} : t;
  if (pos >= t.end()) return prefix ? t : Tree{};
  const int i = t.lower(pos);
  Q_ASSERT(i < t.count());
  if (!t.node->height) {
    QVector<Piece> entries;
    entries.reserve(t.count());
    if (prefix) {
      for (int n = 0; n < i; ++n) entries.append(t.piece(n));
      auto last = t.piece(i);
      if (last.start < pos) {
        last.slice(0, pos-last.start);
        entries.append(last);
      }
    } else {
      auto first = t.piece(i);
      const int skip = qMax(0, pos-first.start);
      first.slice(skip, first.length-skip);
      entries.append(first);
      for (int n = i+1; n < t.count(); ++n) entries.append(t.piece(n));
    }
    return leaf(std::move(entries));
  }
  auto part = clip(t.child(i), pos, prefix);
  QVector<Tree> kept;
  kept.reserve(t.count());
  const bool direct = part.node && part.node->height+1 == t.node->height && part.count() >= minimum;
  if (direct && !prefix) kept.append(part);
  for (int n = prefix ? 0 : i+1; n < (prefix ? i : t.count()); ++n) kept.append(t.child(n));
  if (direct && prefix) kept.append(part);
  if (direct) return branch(std::move(kept));
  auto whole = branch(std::move(kept));
  return prefix ? join(whole, part) : join(part, whole);
}
OriginRuns::Piece OriginRuns::edge(Tree t, bool last) {
  while (t.node->height) t = t.child(last ? t.count()-1 : 0);
  return t.piece(last ? t.count()-1 : 0);
}
OriginRuns::Tree OriginRuns::splice(Tree t, int pos, int removed, int added, const QString &buffer,
                                    const std::shared_ptr<const Writeback> &writing) {
  if ((!removed && !added) || (!t.node && buffer.isEmpty())) return t;
  const int end = pos+removed, shift = added-removed;
  // Descend once to the lowest page owning both seams. A deletion also
  // needs both neighbours, since a split original may become contiguous.
  if (!t.node || !t.node->height) {
    QVector<Piece> items;
    const int count = t.node ? t.count() : 0;
    items.reserve(count+2);
    const int first = count ? t.lower(pos) : 0;
    for (int n = 0; n < first; ++n) items.append(t.piece(n));
    if (first < count) {
      auto a = t.piece(first);
      if (a.start < pos) {
        a.slice(0, pos-a.start);
        items.append(a);
      }
    }
    if (!buffer.isEmpty()) items.append(Piece{{pos, 0, added}, 0, buffer, writing});
    for (int n = count ? t.lower(end) : 0; n < count; ++n) {
      auto b = t.piece(n);
      const int skip = qMax(0, end-b.start);
      b.slice(skip, b.length-skip);
      b.start += shift;
      if (!added && !items.isEmpty() && items.last().adjacent(b)) items.last().length += b.length;
      else items.append(b);
    }
    if (items.size() <= fanout) return leaf(std::move(items));
    return branch(pack(std::move(items), leaf));
  }
  const int i = qMin(t.lower(pos), t.count()-1);
  const auto child = t.child(i);
  if ((added && (i == t.count()-1 || end <= child.end())) ||
      (!added && pos > child.first() && end < child.end())) {
    auto part = splice(child, pos, removed, added, buffer, writing);
    if (part.node && part.node->height == child.node->height && part.count() >= minimum) {
      auto children = t.node->children;
      part.shift -= t.shift;
      children[i] = std::move(part);
      if (shift)
        for (int n = i+1; n < children.size(); ++n) children[n].shift += shift;
      auto result = branch(std::move(children));
      result.shift = t.shift;
      return result;
    }
    // A split returns a new two-child root. Absorb it into the parent.
    if (part.node && part.node->height == t.node->height) {
      QVector<Tree> children;
      children.reserve(t.count()+part.count()-1);
      for (int n = 0; n < i; ++n) children.append(t.child(n));
      for (int n = 0; n < part.count(); ++n) children.append(part.child(n));
      for (int n = i+1; n < t.count(); ++n) {
        auto next = t.child(n);
        next.shift += shift;
        children.append(next);
      }
      return branch(pack(std::move(children), branch));
    }
    // A deficient child borrows or merges through the same join as a
    // range spanning several children. Reuse all untouched siblings.
    QVector<Tree> left, right;
    for (int n = 0; n < i; ++n) left.append(t.child(n));
    for (int n = i+1; n < t.count(); ++n) {
      auto next = t.child(n);
      next.shift += shift;
      right.append(next);
    }
    return join(join(branch(std::move(left)), part), branch(std::move(right)));
  }
  auto left = clip(t, pos, true);
  auto right = clip(t, end, false);
  if (right.node) right.shift += added-removed;
  Tree middle;
  if (!buffer.isEmpty()) {
    Q_ASSERT(buffer.size() == added);
    middle = leaf({Piece{{pos, 0, added}, 0, buffer, writing}});
  } else if (!added && left.node && right.node) {
    auto a = edge(left, true);
    const auto b = edge(right, false);
    // Never coalesce equal-looking text from different owners.
    if (a.adjacent(b)) {
      left = clip(left, a.start, true);
      right = clip(right, b.end(), false);
      a.length += b.length;
      middle = leaf({std::move(a)});
    }
  }
  return join(join(left, middle), right);
}
void OriginRuns::replace(int pos, int removed, int added) {
  root = splice(root, pos, removed, added, {});
}
void OriginRuns::replace(int pos, int removed, QString inserted) {
  const int size = int(inserted.size());
  root = splice(root, pos, removed, size, ownedText(std::move(inserted)));
}
bool OriginRuns::read(Tree t, int &at, int end, QString &out, const QString *basis) {
  if (!t.node || at == end) return true;
  for (int i = t.lower(at); i < t.count() && at < end; ++i) {
    if (t.node->height) {
      if (!read(t.child(i), at, end, out, basis)) return false;
    } else {
      const auto r = t.piece(i);
      if (at < r.start || (!basis && r.retained())) return false;
      const int past = qMin(end, r.end());
      const auto &buffer = r.retained() ? *basis : r.buffer;
      out += QStringView(buffer).sliced(r.offset()+at-r.start, past-at);
      at = past;
    }
  }
  return true;
}
std::optional<QString> OriginRuns::text(int first, int length) const {
  if (first < 0 || length < 0 || length > (std::numeric_limits<int>::max)()-first) return {};
  QString result;
  const int end = first+length;
  if (!read(root, first, end, result, nullptr) || first != end) return {};
  return result;
}
int OriginRuns::covered() const { return root.node ? root.node->units : 0; }
bool OriginRuns::isEmpty() const { return !root.node || !root.node->originals; }
std::optional<OriginRuns::Piece> OriginRuns::lookup(Tree t, int pos) {
  if (!t.node || pos < t.first() || pos >= t.end()) return {};
  while (t.node->height) t = t.child(t.lower(pos));
  const auto part = t.piece(t.lower(pos));
  if (pos < part.start) return {};
  return part;
}
OriginRuns::Run OriginRuns::containing(int pos) const {
  const auto r = lookup(root, pos);
  if (r && r->retained()) return *r;
  return {0, -1, 0};
}
// Nearest surviving original on each side of a caret. Skip entire
// input-only subtrees using their summaries, even after a very long paste.
std::optional<OriginRuns::Run> OriginRuns::neighbour(Tree t, int at, bool previous) {
  if (!t.node || !t.node->originals || (previous ? t.first() >= at : t.end() <= at)) return {};
  const int i = previous ? qMin(t.lower(at-1), t.count()-1) : t.lower(at);
  for (int n = i; n >= 0 && n < t.count(); n += previous ? -1 : 1) {
    if (t.node->height) {
      if (auto r = neighbour(t.child(n), at, previous)) return r;
    } else {
      const auto piece = t.piece(n);
      if (piece.retained() && (previous ? piece.start < at : piece.end() > at)) return piece;
    }
  }
  return {};
}

std::optional<OriginRuns::Gap> OriginRuns::gapAt(int at, int originalLength) const {
  if (at < 0 || at > covered() || (root.node && (root.first() || root.end() != covered()))) return {};
  const auto a = neighbour(root, at, true), b = neighbour(root, at, false);
  const int start = a ? a->start+a->length : 0;
  const int end = b ? b->start : covered();
  const int left = a ? a->original+a->length : 0;
  const int right = b ? b->original : originalLength;
  if (start > at || end < at || left > right || right > originalLength) return {};
  return Gap{root.node, left, right-left, start, end-start};
}

bool OriginRuns::describe(Gap g, int originalLength, Writeback writing) {
  const auto actual = gapAt(g.start, originalLength);
  if (g.revision.lock() != root.node || !actual || actual->start != g.start || actual->length != g.length || (!g.length && !g.removed) ||
      actual->before != g.before || actual->removed != g.removed || writing.body != g.before ||
      writing.consumed != g.removed || writing.units != g.length ||
      writing.first < 0 || writing.last < writing.first || !writing.source.isValidUtf16()) return false;
  if (!g.length) {
    // A deletion spells an empty input. Its right seam is the surviving
    // source unit, and therefore travels with that unit through rebasing.
    const auto next = lookup(root, g.start);
    if (!next || !next->retained() || next->original != g.before+g.removed || next->writing) return false;
    auto seam = *next;
    seam.slice(0, 1);
    writing.source = ownedText(std::move(writing.source));
    seam.writing = std::make_shared<const Writeback>(std::move(writing));
    root = join(join(clip(root, g.start, true), leaf({seam})), clip(root, g.start+1, false));
    return true;
  }
  auto value = text(g.start, g.length);
  if (!value) return false;
  writing.source = ownedText(std::move(writing.source));
  root = splice(root, g.start, g.length, g.length, *value,
                std::make_shared<const Writeback>(std::move(writing)));
  return true;
}
const OriginRuns::Writeback *OriginRuns::description(Gap g) const {
  if (g.revision.lock() != root.node) return nullptr;
  const auto r = lookup(root, g.start);
  if (!r || r->start != g.start || !r->writing) return nullptr;
  if (g.length ? r->retained() || r->length != g.length || r->original
               : !r->retained() || r->original != g.before+g.removed) return nullptr;
  const auto &w = *r->writing;
  return w.body == g.before && w.consumed == g.removed && w.units == g.length ? &w : nullptr;
}

std::shared_ptr<const OriginRuns::Writeback> OriginRuns::annotationAt(int pos) const {
  const auto unit = lookup(root, pos);
  return unit && unit->retained() && unit->start == pos && unit->writing && !unit->writing->consumed
      ? unit->writing : nullptr;
}
bool OriginRuns::annotate(int position, int original, Writeback writing) {
  const auto owner = lookup(root, position);
  if (!owner || !owner->retained() || owner->original+position-owner->start != original ||
      writing.units || writing.consumed || writing.body != original || writing.first < 0 ||
      writing.last < writing.first || !writing.source.isValidUtf16()) return false;
  auto unit = *owner;
  unit.slice(position-unit.start, 1);
  writing.source = ownedText(std::move(writing.source));
  unit.writing = std::make_shared<const Writeback>(std::move(writing));
  root = join(join(clip(root, position, true), leaf({unit})), clip(root, position+1, false));
  return true;
}

bool OriginRuns::intact(int length) const {
  if (!length) return true;
  if (!root.node || root.node->originals != 1) return false;
  const auto r = containing(0);
  return !r.original && r.length == length && !edge(root, false).writing;
}
OriginRuns::Iterator::Iterator(Tree tree, bool all) : includeInput(all) {
  if (tree.node) path.append(Level{tree, 0});
  advance();
}
void OriginRuns::Iterator::advance() {
  while (!path.isEmpty()) {
    auto &level = path.last();
    if (level.index == level.tree.count()) {
      path.removeLast();
    } else if (level.tree.node->height) {
      auto child = level.tree.child(level.index++);
      if (includeInput || child.node->originals) path.append(Level{std::move(child), 0});
    } else if (includeInput || level.tree.piece(level.index).retained()) {
      break;
    } else ++level.index;
  }
}

PieceText::PieceText(QString text) : basis(ownedText(std::move(text))), length(int(basis.size())) {
  pieces = {{0, 0, length}};
}
bool PieceText::boundary(int at) const {
  if (!at || at == length) return true;
  auto unit = [&](int i) -> QChar {
    const auto r = OriginRuns::lookup(pieces.root, i);
    Q_ASSERT(r);
    return (r->retained() ? basis : r->buffer).at(r->offset() + i-r->start);
  };
  const auto a = unit(at-1);
  if (a.isHighSurrogate()) return !unit(at).isLowSurrogate();
  return a != u'\r' || unit(at) != u'\n';
}
std::optional<QString> PieceText::text(int first, int size) const {
  if (first < 0 || size < 0 || first > length || size > length-first ||
      !boundary(first) || !boundary(first+size)) return {};
  QString result;
  result.reserve(size);
  const int end = first+size;
  if (!OriginRuns::read(pieces.root, first, end, result, &basis) || first != end) return {};
  return result;
}
bool PieceText::replace(int at, int removed, QString value) {
  if (at < 0 || removed < 0 || at > length || removed > length-at ||
      value.size() > (std::numeric_limits<int>::max)()-(length-removed) ||
      !boundary(at) || (removed && !boundary(at+removed)) || !value.isValidUtf16()) return false;
  const int next = length-removed+int(value.size());
  pieces.replace(at, removed, std::move(value));
  length = next;
  Q_ASSERT_X(length == pieces.covered(), "PieceText", "Each UTF-16 unit must have exactly one owner");
  return true;
}

// A splice must be ordered in both snapshots and leave the same number
// of untouched units on either side. Subtract lengths before adding offsets.
static constexpr bool validSplice(TextDiff::Change c, int oldAt, int newAt, int before, int after) {
  return c.before >= oldAt && c.after >= newAt && c.removed >= 0 && c.added >= 0 &&
         c.before <= before-c.removed && c.after <= after-c.added &&
         c.before-oldAt == c.after-newAt;
}
static_assert(validSplice({3, 0, 4, 1}, 2, 3, 3, 5) &&
              !validSplice({1, 0, 4, 1}, 2, 3, 3, 5) &&
              !validSplice({3, 0, 3, 1}, 2, 3, 3, 5) &&
              !validSplice({3, 1, 4, 1}, 2, 3, 3, 5));

bool PieceText::applyChanges(QStringView before, QStringView after,
                             const QList<TextDiff::Change> &changes) {
  if (before.size() != length || after.size() > (std::numeric_limits<int>::max)()) return false;
  auto next = *this;
  int oldAt = 0, newAt = 0;
  for (const auto &c : changes) {
    if (!validSplice(c, oldAt, newAt, length, int(after.size())) ||
        before.sliced(oldAt, c.before-oldAt) != after.sliced(newAt, c.after-newAt)) return false;
    const auto replacement = after.sliced(c.after, c.added);
    // Earlier splices already moved this seam to its destination rank.
    // replace() validates both UTF-16 boundaries before copying a path.
    if (before.sliced(c.before, c.removed) != replacement &&
        !next.replace(c.after, c.removed, replacement.toString())) return false;
    oldAt = c.before+c.removed;
    newAt = c.after+c.added;
  }
  if (before.sliced(oldAt) != after.sliced(newAt)) return false;
  *this = std::move(next);
  return true;
}

bool PieceText::sharesLeafWith(int at, const PieceText &other, int there) const {
  if (at < 0 || at >= length || there < 0 || there >= other.length) return false;
  auto page = [](OriginRuns::Tree tree, int pos) {
    while (tree.node->height) tree = tree.child(tree.lower(pos));
    return tree.node;
  };
  return page(pieces.root, at) == page(other.pieces.root, there);
}

void Origins::replace(int pos, int removed, int added) { runs.replace(pos, removed, added); }
int Origins::original(int pos) const {
  const auto r = runs.containing(pos);
  return r.length ? r.original + pos - r.start : -1;
}
bool Origins::intact() const { return runs.intact(text.size()); }

// Format All rewrites the whole selection as one Qt edit, even when
// only formula whitespace and table padding/separators changed.
void Origins::reformat(const QString &before, const QString &after) {
  if (runs.isEmpty())
    return;
  QList<Run> next;
  auto padding = [](QChar ch) { return ch.isSpace() || ch == '|' || ch == '-'; };
  int i = 0, j = 0;
  while (i < before.size() && j < after.size()) {
    if (before[i] != after[j]) {
      if (padding(after[j]))
        ++j;
      else if (padding(before[i]))
        ++i;
      else
        break;
      continue;
    }
    const int old = original(i);
    if (old >= 0) {
      if (!next.isEmpty() && next.last().start + next.last().length == j &&
          next.last().original + next.last().length == old)
        ++next.last().length;
      else
        next.append({j, old, 1});
    }
    ++i;
    ++j;
  }
  runs = std::move(next);
}

bool proseLine(QStringView s) {
  // Preserve a physical newline between prose lines. Structural Markdown
  // (including setext headings and indented code) keeps its own rules.
  static const QRegularExpression structural(
      R"(^((    |\t)| {0,3}(#{1,6}(\s|$)|>|[-+*]\s|\d+[.)]\s|`{3,}|~{3,}|[-=*_]{2,}\s*$|<(?!(?:span|a)\b)|\[[^\]]+\]:)))");
  return !s.trimmed().isEmpty() && !structural.matchView(s).hasMatch();
}

namespace {
int width(const QString &text) {
  int cells = 0;
  for (const auto cp : text.toUcs4()) {
    if (QChar::combiningClass(cp) || QChar::category(cp) == QChar::Other_Format)
      continue;
    cells += MonoMetrics::isWideCodePoint(cp) ? 2 : 1;
  }
  return cells;
}

// Parsing, editing and formatting must agree on the original cell edges.
// Preserve indentation and optional outer pipes as absolute row offsets.
template<class Emit> void visitCells(const QString &line, Emit emitCell) {
  const auto text = QStringView(line).trimmed();
  if (!text.contains('|') || line.startsWith("    ") || line.startsWith('\t')) return;
  const int offset = int(text.data()-line.constData());
  int start = text.startsWith('|') ? 1 : 0;
  for (int i = start; i < text.size(); ++i) {
    if (text[i] == '\\') {
      ++i;
    } else if (text[i] == '`' || text[i] == '$') {
      const int from = i;
      while (i + 1 < text.size() && text[i + 1] == text[from]) ++i;
      const auto delim = text.mid(from, i - from + 1);
      const int end = text.indexOf(delim, i + 1);
      if (end > i) i = end + delim.size() - 1;
    } else if (text[i] == '|') {
      emitCell(offset+start, offset+i);
      start = i + 1;
    }
  }
  if (start < text.size()) emitCell(offset+start, offset+int(text.size()));
}
QStringList row(const QString &line) {
  QStringList cells;
  visitCells(line, [&](int first, int end) {
    cells.append(QStringView(line).sliced(first, end-first).trimmed().toString());
  });
  return cells;
}

QString separator(const QStringList &cells, bool exported) {
  static const QRegularExpression rule("^:?-+:?$");
  QString result;
  for (const auto &cell : cells) {
    if (!(exported && cell.isEmpty()) && !rule.match(cell).hasMatch())
      return {};
    result += cell.startsWith(':') ? (cell.endsWith(':') ? 'C' : 'L')
                                  : (cell.endsWith(':') ? 'R' : '-');
  }
  return result;
}

QString formatTable(const QList<QStringList> &rows, const QString &alignment,
                    const QString &indent) {
  QList<int> widths(alignment.size(), 3);
  for (const auto &cells : rows)
    for (int col = 0; col < cells.size(); ++col)
      widths[col] = qMax(widths[col], width(cells[col]));
  QStringList result;
  for (int r = 0; r < rows.size(); ++r) {
    QString line = indent + '|';
    for (int c = 0; c < widths.size(); ++c) {
      const auto a = alignment[c];
      const auto &cell = rows[r][c];
      const int gap = widths[c] - width(cell);
      const int left = a == 'R' ? gap : a == 'C' ? gap / 2 : 0;
      line += ' ' + QString(left, ' ') + cell + QString(gap - left, ' ') + " |";
    }
    result << line;
    if (r == 0) {
      line = indent + '|';
      for (int c = 0; c < widths.size(); ++c) {
        QString bar(widths[c] + 2, '-');
        if (alignment[c] == 'L' || alignment[c] == 'C')
          bar.front() = ':';
        if (alignment[c] == 'R' || alignment[c] == 'C')
          bar.back() = ':';
        line += bar + '|';
      }
      result << line;
    }
  }
  return result.join('\n');
}

QString transform(const QString &text, bool formulas, const Columns &alignments,
                  int first, int last, const QString &marker, const QString &lineBreak = {},
                  QList<TableRows> *tables = nullptr, BlockSources *index = nullptr,
                  Columns *columns = nullptr) {
  const bool tabs = !marker.isEmpty() && text.contains('\t');
  const auto tab = tabToken(marker);
  const bool tasks = !marker.isEmpty() && text.contains('[');
  if (!index && !tabs && !tasks && !text.contains('|') && !formulas && (lineBreak.isEmpty() || !text.contains('\n')))
    return text;
  const auto lines = text.split('\n');
  if (index) {
    index->starts.reserve(lines.size()+1);
    int pos = 0;
    for (const auto &line : lines) {
      index->starts.append(pos);
      pos += int(line.size())+1;
    }
    index->starts.append(pos);
  }
  if (last < 0)
    last = lines.size() - 1;
  QStringList output;
  static const QRegularExpression item(R"(^(\t*)(?:[-+*]|(\d{1,9})[.)])(?:[ \t]+|$))");
  static const QRegularExpression emptyItem(R"(^ {0,3}(?:[-+*]|[0-9]{1,9}[.)])[ \t]*$)");
  static const QRegularExpression headingOrQuote(R"(^(\t*)((?:> *)+(?:#{1,6} +)?|#{1,6} +)(\t*))");
  auto prose = [tabs](const QString &s) {
    if (tabs && s.startsWith('\t'))
      return !item.match(s).hasMatch() && !headingOrQuote.match(s).hasMatch();
    return proseLine(s);
  };
  int delimiter = 0;
  int listDepth = -1;
  int table = 0;
  for (int i = 0; i < lines.size(); ++i) {
    auto line = lines[i];
    const auto trimmed = line.trimmed();
    if (RawCode::FenceBoundary::read(line).consume(delimiter)) {
      output << line;
      continue;
    }
    if (index && !trimmed.isEmpty() && item.match(trimmed).hasMatch())
      index->items.append(i);
    // Qt skips an empty item between siblings. Keep the marker in the
    // parser input only, and don't reinterpret a Setext heading underline.
    if (!marker.isEmpty() && emptyItem.match(line).hasMatch() &&
        (!i || lines[i - 1].trimmed().isEmpty() || item.match(lines[i - 1].trimmed()).hasMatch())) {
      line.truncate(line.indexOf(trimmed) + trimmed.size());
      line += " " + marker + "empty";
    }
    if (tasks && trimmed.endsWith(']')) {
      static const QRegularExpression emptyTask(R"(^[ \t]*(?:[-+*]|\d{1,9}[.)])\h+\[[ xX]\]\h*$)");
      if (emptyTask.match(line).hasMatch())
        line += " " + marker + "empty";
    }
    if (tabs && !line.isEmpty()) {
      // Qt drops trailing whitespace and consumes whitespace following
      // heading/quote markers. Hide literal tabs only in the parser input.
      if (line.back().isSpace() && !trimmed.isEmpty()) {
        int end = line.size();
        while (end && line.at(end - 1).isSpace())
          --end;
        if (end >= item.match(line).capturedEnd())
          line.replace(end, line.size() - end, line.mid(end).replace('\t', tab));
      }
      if (line.contains('\t')) {
        const auto prefix = headingOrQuote.match(line);
        if (prefix.hasMatch()) {
          const int count = prefix.capturedLength(1) + prefix.capturedLength(3);
          if (count)
            line.replace(0, prefix.capturedEnd(), prefix.captured(2) + tab.repeated(count));
        }
      }
      const auto m = item.match(line);
      const int depth = m.hasMatch() ? m.capturedLength(1) : -1;
      // Without a parent Qt parses a leading tab as indented code. Supply
      // missing levels only to the parser; Markdown::read removes them.
      if (depth > 0 && depth <= 32) {
        for (int level = listDepth + 1; level < depth; ++level)
          output << QString(level, '\t') + "- " + marker + "parent";
        // A number other than 1 cannot interrupt a Markdown paragraph.
        // Separate the first nested item from its parent for Qt only.
        if (depth > listDepth && m.hasCaptured(2) && m.captured(2).toInt() != 1)
          output << QString();
        output << (m.capturedEnd() == line.size() ? line + " " + marker + "empty" : line);
        listDepth = depth;
        continue;
      }
      listDepth = depth;
      // Guidance uses literal tabs for body indentation. Qt would otherwise
      // expand them into spaces or treat the whole paragraph as code.
      if (depth < 0 && line.startsWith('\t')) {
        int n = 1;
        while (n < line.size() && line.at(n) == '\t')
          ++n;
        line.replace(0, n, tab.repeated(n));
      }
    }
    if (trimmed.startsWith("$$") || trimmed.startsWith("\\[")) {
      const auto open = trimmed.left(2);
      const QString close = open == "$$" ? "$$" : "\\]";
      int end = i;
      while (end < lines.size() && lines[end].indexOf(close, end == i ? line.indexOf(open) + 2 : 0) < 0)
        ++end;
      if (end < lines.size() && lines[end].trimmed().endsWith(close)) {
        const auto block = lines.mid(i, end - i + 1).join('\n');
        if (formulas && i >= first && end <= last && !line.startsWith("    ")) {
          const auto body = block.trimmed().mid(2).chopped(2).trimmed();
          if (!body.isEmpty() && !body.contains(close)) {
            const auto indent = line.left(line.indexOf(open));
            output << indent + open << body << indent + close;
          } else
            output << block;
        } else
          output << block;
        i = end;
        continue;
      }
    }
    const auto header = i >= first && i < last ? row(line) : QStringList();
    auto alignment = header.isEmpty() ? QString() : separator(row(lines[i+1]), !alignments.isEmpty());
    if (alignment.isEmpty() || alignment.size() != header.size()) {
      if (!lineBreak.isEmpty() && prose(line) && i+2 <= last && lines[i+1].isEmpty()) {
        int next = i+2;
        while (next <= last && lines[next].isEmpty())
          ++next;
        // Markdown collapses repeated blank lines. Carry the extra body
        // lines through Qt as empty hard breaks, never inside a fence/table.
        if (next > last || (next > i+2 && prose(lines[next]) &&
            !(next < last && lines[next].contains('|') &&
              !separator(row(lines[next+1]), false).isEmpty()))) {
          output << line + lineBreak + "  ";
          if (next > last) {
            // At EOF every additional LF is one trailing empty paragraph.
            for (++i; i < next; ++i)
              output << (i == last ? lineBreak : lineBreak + "  ");
            --i;
          } else {
            // Between prose paragraphs, "\n\n" is the ordinary separator
            // and each extra LF is one empty paragraph.
            for (int n = next - i - 2; n > 0; --n)
              output << lineBreak + "  ";
            i = next - 1;
          }
          continue;
        }
      }
      if (!lineBreak.isEmpty() && i < last && !line.endsWith('\\') &&
          prose(line) && prose(lines[i+1]) &&
          !(i + 2 <= last && lines[i+1].contains('|') &&
            !separator(row(lines[i+2]), false).isEmpty())) {
        // Only Qt's in-memory parser input needs a hard-break suffix.
        auto body = line;
        while (body.endsWith(' '))
          body.chop(1);
        output << body + lineBreak + "  ";
      } else
        output << line;
      continue;
    }
    const int firstRow = i;
    const auto indent = line.left(line.indexOf(trimmed));
    if (!marker.isEmpty()) {
      // One empty line separates Markdown blocks. Preserve additional
      // editable paragraphs through Qt's whitespace collapsing.
      if (!lineBreak.isEmpty()) {
        int start = i;
        while (start > 0 && lines[start - 1].trimmed().isEmpty())
          --start;
        // Qt needs a block boundary before a GFM header. Without it the
        // synthetic header can become literal text at the end of prose.
        if (start == i && i > 0 && prose(lines.at(i-1)))
          output << QString();
        for (int n = start + 1; n < i; ++n)
          output << lineBreak << QString();
      }
      // Qt forces bold on the first row, losing explicit **...** boundaries.
      // Parse every user row as body data and discard this sentinel afterwards.
      // Qt coalesces consecutive empty cells in individual rows. Give
      // each a nonempty parser token, including in the discarded header.
      // Preserve explicit edge spaces through the same parser-only path.
      // Neither these tokens nor the header ever enter the saved source.
      const auto parserRow = [&](const QString &input) {
        QString result;
        int copied = 0;
        visitCells(input, [&](int first, int end) {
          int left = first, right = end;
          trimCellPadding(input, left, right);
          const auto value = QStringView(input).sliced(left, right-left);
          if (value.isEmpty()) {
            result += QStringView(input).sliced(copied, first-copied);
            result += marker + "empty";
            copied = end;
            return;
          }
          // Qt drops whitespace entities even inside styled inline text.
          // Qt can also end emphasis early at a punctuation entity. Protect
          // the literal writer's escapes, skipping code spans and link URLs.
          if (!value.contains(u'&')) return;
          const int start = int(value.data()-input.constData());
          for (int p = 0; p < value.size(); ++p) {
            const auto ch = value.at(p);
            if (ch == u'\\') { ++p; continue; }
            if (ch == QChar(96) || ch == u'$') {
              const int at = p;
              while (p+1 < value.size() && value.at(p+1) == ch) ++p;
              const auto token = value.sliced(at, p-at+1);
              const auto close = value.indexOf(token, p+1);
              if (close >= 0) p = int(close+token.size()-1);
              continue;
            }
            if (ch == u'<' || (ch == u'(' && p && value.at(p-1) == u']')) {
              const auto close = value.indexOf(ch == u'<' ? u'>' : u')', p+1);
              if (close >= 0) p = int(close);
              continue;
            }
            if (ch != u'&') continue;
            const auto entity = value.mid(p, entityLimit);
            const int semi = int(entity.indexOf(u';'));
            if (semi < 3) continue;
            const auto decoded = cursorEntity(entity.sliced(1, semi-1), true);
            if (decoded.isEmpty() || decoded.contains(u'\r') || decoded.contains(u'\n') ||
                decoded.contains(QChar::ParagraphSeparator) || decoded.contains(QChar::LineSeparator) ||
                decoded.contains(QChar::ObjectReplacementCharacter)) continue;
            result += QStringView(input).sliced(copied, start+p-copied);
            result += marker + "ws";
            for (auto unit : decoded) result += QString::number(unit.unicode(), 16).rightJustified(4, u'0');
            result += marker;
            copied = start+p+semi+1;
            p += semi;
          }
        });
        if (!copied) return input;
        result += QStringView(input).mid(copied);
        return result;
      };
      output << indent + '|' + (marker + '|').repeated(header.size())
             << lines[i+1] << parserRow(line);
      ++i;
      while (i < last && !row(lines[i+1]).isEmpty())
        output << parserRow(lines[++i]);
      const bool joins = columns && i < last && QStringView(lines[i+1]) == tableContinuation;
      if (columns) columns->append({alignment, 0, joins});
      if (joins) {
        ++i;
        // Spaces on the far side of an inline frame are content, not
        // indentation. Retain them before the Markdown reader can trim
        // them or interpret four of them as a new indented code block.
        int tail = i+1;
        while (tail <= last && lines.at(tail).isEmpty()) ++tail;
        if (tail <= last && (lines.at(tail).startsWith(u' ') || lines.at(tail).startsWith(u'\t'))) {
          while (++i < tail) output << QString();
          const auto &text = lines.at(i);
          int length = 0;
          QString literal;
          while (length < text.size() && (text.at(length) == u' ' || text.at(length) == u'\t')) {
            literal += marker + (text.at(length) == u' ' ? "ws0020" : "ws0009") + marker;
            ++length;
          }
          output << literal + text.mid(length);
        }
      } else if (!lineBreak.isEmpty()) {
        // Qt already creates one empty block at the closing frame edge.
        // Preserve additional blank paragraphs before the following prose.
        int next = i + 1;
        while (next <= last && lines.at(next).isEmpty())
          ++next;
        if (next <= last && prose(lines.at(next)) &&
            !(next < last && !separator(row(lines.at(next+1)), false).isEmpty()))
          for (int n = i + 4; n <= next; ++n)
            output << QString() << lineBreak;
      }
      continue;
    }
    if (table < alignments.size() && alignments[table].alignment.size() == alignment.size()) {
      const auto &layout = alignments[table];
      alignment = layout.alignment;
      // Qt emits the same whitespace for a frame boundary and an empty
      // paragraph before a table. Use the actual document's paragraph count.
      while (!output.isEmpty() && output.last().isEmpty())
        output.removeLast();
      const int count = layout.blankLines + int(!output.isEmpty());
      for (int n = 0; n < count; ++n)
        output << QString();
    }
    ++table;
    QList<QStringList> rows{header};
    ++i;
    while (i < last) {
      auto cells = row(lines[i+1]);
      // In an open-sided GFM row, Qt still creates a final empty cell.
      // Only the structural index needs it. Never change the source row.
      if (tables && cells.size()+1 == header.size() && trailingEmptyCell(lines[i+1]))
        cells.append(QString());
      if (cells.size() != header.size())
        break;
      rows << cells;
      ++i;
    }
    if (tables)
      tables->append({firstRow, int(rows.size()), int(header.size())});
    else {
      output << formatTable(rows, alignment, indent);
      if (table <= alignments.size() && alignments.at(table-1).joinsNext)
        output << tableContinuation.toString();
    }
  }
  return tables ? QString() : output.join('\n');
}
}

BlockSources blockSources(const QString &text) {
  BlockSources index;
  transform(text, false, {}, 0, -1, {}, {}, &index.tables, &index);
  return index;
}

QList<QPair<int, int>> tableCells(const QString &line) {
  QList<QPair<int, int>> cells;
  visitCells(line, [&](int first, int end) { cells.append({first, end}); });
  return cells;
}

QList<TableRows> tableRows(const QString &text) {
  QList<TableRows> spans;
  transform(text, false, {}, 0, -1, {}, {}, &spans);
  return spans;
}
QList<int> tableStarts(const QString &text) {
  QList<int> result;
  int line = 0, pos = 0;
  for (auto table : tableRows(text)) {
    while (line < table.first) {
      pos = text.indexOf('\n', pos) + 1;
      ++line;
    }
    result.append(pos);
  }
  return result;
}

// CSS strings and functions can contain literal semicolons.
static QStringList declarations(QString css) {
  QStringList rules;
  int start = 0, depth = 0;
  QChar quote;
  css += ';';
  for (int i = 0; i < css.size(); ++i) {
    const auto ch = css.at(i);
    if (ch == '\\')
      ++i;
    else if (!quote.isNull()) {
      if (ch == quote)
        quote = {};
    } else if (ch == '"' || ch == '\'')
      quote = ch;
    else if (ch == '(')
      ++depth;
    else if (ch == ')' && depth)
      --depth;
    else if (ch == ';' && !depth) {
      const QString rule = css.mid(start, i - start).trimmed();
      if (!rule.isEmpty())
        rules << rule;
      start = i + 1;
    }
  }
  return rules;
}

QString withoutProperty(const QString &css, const QString &property) {
  auto rules = declarations(css);
  rules.removeIf([&](const QString &rule) {
    return rule.section(':', 0, 0).trimmed().compare(property, Qt::CaseInsensitive) == 0;
  });
  return rules.join(';');
}

// Keep declarations the Markdown writer does not generate.
static QString extraCss(QString &tag, bool preserveSpaces) {
  static const QRegularExpression attribute(R"rx(\sstyle\s*=\s*(["'])(.*?)\1)rx",
                                            QRegularExpression::CaseInsensitiveOption);
  const auto attr = attribute.match(tag);
  auto css = attr.captured(2);
  css.replace("&quot;", "\"").replace("&#39;", "'").replace("&lt;", "<")
     .replace("&gt;", ">").replace("&amp;", "&");
  static const QRegularExpression native(
      R"(^(?:font-family:\s*.+|font-size:\s*[\d.]+pt|font-weight:\s*(?:700|bold)|font-style:\s*italic|(?:background-)?color:\s*(?:#[\da-f]{3,8}|[a-z]+)|vertical-align:\s*(?:sub|super)|text-decoration:\s*(?:none|underline|line-through|underline line-through))$)",
      QRegularExpression::CaseInsensitiveOption);
  QStringList keep, render;
  for (const auto &rule : declarations(css)) {
    // Qt rejects the entire style attribute on a CSS variable.
    const bool variable = rule.startsWith("--") || rule.contains("var(", Qt::CaseInsensitive);
    if (!variable)
      render << rule;
    if (variable || !native.match(rule).hasMatch())
      keep << rule;
  }
  // Only the parser copy gets this rule. Qt would otherwise drop a
  // leading space and collapse repeated spaces inside each HTML fragment.
  if (preserveSpaces) {
    if (!attr.hasMatch()) {
      tag.insert(tag.size() - 1, " style=\"white-space:pre-wrap\"");
      return {};
    }
    render << "white-space:pre-wrap";
  }
  if (preserveSpaces || !keep.isEmpty())
    tag.replace(attr.capturedStart(2), attr.capturedLength(2),
                render.join(';').toHtmlEscaped().replace('\'', "&#39;"));
  return keep.join(';');
}

QString anchorId(const QString &tag) {
  static const QRegularExpression anchor(
      R"rx(^<(?:a|span)\s+(?:id|name)\s*=\s*(?:"([^"]+)"|'([^']+)'|([^\s>]+))\s*>)rx",
      QRegularExpression::CaseInsensitiveOption);
  const auto match = anchor.match(tag);
  return (match.captured(1) + match.captured(2) + match.captured(3))
      .replace("&quot;", "\"").replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&");
}

// Qt buffers inline HTML until the closing tag. A Markdown hard break
// inside that buffer moves ahead of the text, and an orphan opener can
// swallow the rest of the document. Balance each physical line for Qt
// only; leave the editable source and code samples untouched.
static QString processStyles(const QString &text, const QString &marker, QStringList *extra, QStringList *anchors,
                             const QString &tab, QStringList *paragraphs, bool *balanced) {
  if (!text.contains('<') || (!balanced && !text.contains("style", Qt::CaseInsensitive) &&
      !text.contains("</span", Qt::CaseInsensitive) && !text.contains("</a>", Qt::CaseInsensitive)))
    return text;
  static const QRegularExpression token(
      R"rx((^ {0,3}(`{3,}|~{3,})[^\n]*)|\\.|(`+)[^\n]*?\3|<(/?)(span|a)\b(?:[^>"'\n]|"[^"\n]*"|'[^'\n]*')*>)rx",
      QRegularExpression::MultilineOption | QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression style(R"(\sstyle\s*=)", QRegularExpression::CaseInsensitiveOption);
  QString fence;
  QList<QRegularExpressionMatch> stack;
  QRegularExpressionMatch lastCode;
  struct Edit { int start, length; QString replacement; };
  QList<Edit> edits;
  auto discardOpeners = [&] {
    if (balanced) {
      *balanced &= stack.isEmpty();
      stack.clear();
      return;
    }
    for (const auto &open : std::as_const(stack))
      if (style.match(open.captured()).hasMatch())
        edits.append(Edit{int(open.capturedStart()), int(open.capturedLength()), {}});
    stack.clear();
  };
  for (const auto &m : token.globalMatch(text)) {
    if (m.hasCaptured(2)) {
      if (fence.isEmpty()) {
        discardOpeners();
        fence = m.captured(2);
      } else if (m.captured(2).startsWith(fence) && m.captured().trimmed() == m.captured(2))
        fence.clear();
      continue;
    }
    if (m.hasCaptured(3)) lastCode = m;
    if (!fence.isEmpty() || !m.hasCaptured(5))
      continue;
    if (m.captured(4).isEmpty()) {
      stack.append(m);
      continue;
    }
    if (stack.isEmpty() || stack.last().captured(5).compare(m.captured(5), Qt::CaseInsensitive)) {
      if (balanced) {
        *balanced = false;
        return text;
      }
      if (stack.isEmpty())
        edits.append(Edit{int(m.capturedStart()), int(m.capturedLength()), {}});
      continue;
    }
    const auto open = stack.takeLast();
    if (balanced)
      continue;
    // Qt drops empty HTML anchors. Pass their IDs through the Markdown
    // importer without interpreting code samples as destinations.
    if (anchors && open.capturedEnd() == m.capturedStart()) {
      if (paragraphs && open.captured().startsWith("<span data-guidance-block style=\"")) {
        const auto css = open.captured().section('"', 1, 1);
        edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()),
                      marker + "p" + QString::number(paragraphs->size()) + marker});
        paragraphs->append(css);
        continue;
      }
      const auto id = anchorId(open.captured());
      if (!id.isEmpty()) {
        edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()),
                      marker + "a" + QString::number(anchors->size()) + marker});
        anchors->append(id);
        continue;
      }
    }
    const auto body = text.mid(open.capturedEnd(), m.capturedStart() - open.capturedEnd());
    // Qt resets the char format inside a Markdown code fence. Parse
    // the wrapper on a temporary text marker, leaving the literal to Qt.
    if (extra && lastCode.hasMatch() && lastCode.capturedStart() == open.capturedEnd() &&
        lastCode.capturedEnd() == m.capturedStart() && open.captured(5) == "span" &&
        style.match(open.captured()).hasMatch()) {
      const auto token = marker + QString::number(extra->size()) + marker;
      extra->append(QString()); // Null marks a native code span, not additional CSS.
      edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()),
                    open.captured() + token + m.captured() + body + token});
      continue;
    }
    // Qt's inline HTML importer collapses tabs to spaces, including inside links.
    const bool protectTabs = !tab.isEmpty() && body.contains('\t');
    // A shared style can move full-width spaces from the start of a
    // span into its interior. Qt collapses them there as well.
    const bool protectSpaces = extra && (body.startsWith(' ') || body.contains("  ") ||
                                         body.contains("\n ") || body.contains(u'\u3000'));
    if (!protectSpaces && !protectTabs && !style.match(open.captured()).hasMatch())
      continue;
    auto tag = open.captured();
    const auto css = extra ? extraCss(tag, protectSpaces) : QString();
    if ((!protectSpaces && !protectTabs && css.isEmpty() && !body.isEmpty() && !body.contains('\n')) || body.contains('<'))
      continue;
    auto lines = body.split('\n');
    for (auto &line : lines) {
      if (line.isEmpty())
        continue;
      if (protectTabs)
        line.replace('\t', tab);
      if (!css.isEmpty()) {
        const auto token = marker + QString::number(extra->size()) + marker;
        extra->append(css);
        line = token + line + token;
      }
      line = tag + line + m.captured();
    }
    edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()), lines.join('\n')});
  }
  discardOpeners();
  std::sort(edits.begin(), edits.end(), [](const Edit &a, const Edit &b) { return a.start > b.start; });
  auto result = text;
  for (const auto &edit : std::as_const(edits))
    result.replace(edit.start, edit.length, edit.replacement);
  return result;
}

QString splitStyles(const QString &text, const QString &marker, QStringList *extra, QStringList *anchors,
                    const QString &tab, QStringList *paragraphs) {
  return processStyles(text, marker, extra, anchors, tab, paragraphs, nullptr);
}

bool balancedStyles(const QString &text) {
  bool balanced = true;
  processStyles(text, {}, nullptr, nullptr, {}, nullptr, &balanced);
  return balanced;
}

QString format(const QString &text, bool formulas, const Columns &alignments,
               int first, int last) {
  return transform(text, formulas, alignments, first, last, {});
}

QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak, Columns *columns) {
  return transform(text, false, {}, 0, -1, marker, lineBreak, nullptr, nullptr, columns);
}
}
