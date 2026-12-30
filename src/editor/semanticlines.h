#pragma once
#include "editor/ranktree.h"
#include "document/rawcode.h"
#include <QString>
#include <QStringView>
#include <algorithm>
#include <QVector>
#include <array>
#include <limits>
#include <vector>

namespace Logical {
namespace SemanticDetail {
// Positive widths denote backticks, negative widths tildes.
struct Path {
  int marker = 0, opener = -1;
  static constexpr int Unknown = -2;
  constexpr bool known() const { return opener != Unknown; }
};
struct Lines {
  QString storage;
  quint64 id = 0;
  int offset = 0;
  int units = 0, blanks = 0, nonSpace = 0;
  bool specialSeparators = false;
  int marker = 0;  // Marker of a single row. For an aggregate, zero iff marker-free.
  std::array<int,2> widest{}, firstBare{};
  bool closes(int incoming) const {
    return incoming && EditKernel::closerHere(widest[incoming<0],qAbs(incoming));
  }
  Path consume(Path incoming, int row) const {
    if (!incoming.marker) return marker ? Path{marker,row} : Path{};
    return closes(incoming.marker) ? Path{} : incoming;
  }
  Lines operator+(const Lines &b) const {
    Lines out;
    out.units = units+b.units;
    out.blanks = blanks+b.blanks;
    out.nonSpace = nonSpace+b.nonSpace;
    out.specialSeparators = specialSeparators || b.specialSeparators;
    out.marker = marker ? marker : b.marker;
    for (int i=0; i<2; ++i) {
      out.widest[i] = int(EditKernel::longestCloser(widest[i],b.widest[i]));
      out.firstBare[i] = firstBare[i] ? firstBare[i] : b.firstBare[i];
    }
    return out;
  }
  QStringView view() const { return QStringView(storage).sliced(offset, units-1); }
  // Lexical top-level fences. Container, HTML and other Markdown context
  // must still be verified by the importer before projecting a section.
  void classify() {
    const auto s = view();
    nonSpace = 0;
    for (const auto ch : s) nonSpace += !ch.isSpace();
    // Only structural markers can change row coordinates on attachment.
    specialSeparators = s.contains(u'\u2029') || s.contains(QChar(0xfdd0)) || s.contains(QChar(0xfdd1));
    blanks = nonSpace == 0;
    // Only the shared lexer decides whether indentation permits a fence.
    const auto fence = RawCode::FenceBoundary::read(s);
    if (!fence.marker) return;
    marker = fence.marker;
    if (fence.bare) firstBare[marker<0] = widest[marker<0] = qAbs(marker);
  }
};

// Entries describe the lexical state on exit, never row identities or
// absolute coordinates. All widths consuming the first eligible bare row
// share one entry. A later hit must match its signed width exactly.
struct Transitions {
  struct Exit { int input = 0; Path result; };
  Path idle{0,Path::Unknown};
  Path leading[2]{{0,Path::Unknown},{0,Path::Unknown}};
  std::array<Exit,2> active{};

  static bool equivalent(const Lines &a, const Lines &b) {
    return a.marker == b.marker && a.firstBare == b.firstBare;
  }

  Path lookup(const Lines &s, Path in, int first) const {
    if (!s.marker || (in.marker && !s.closes(in.marker))) return in;
    const int kind = in.marker < 0;
    Path out = in.marker ? leading[kind] : idle;
    if (qAbs(in.marker) > s.firstBare[kind]) {
      if (active[kind].input != in.marker) return {0,Path::Unknown};
      out = active[kind].result;
    }
    if (out.opener >= 0) out.opener += first;
    return out;
  }
  void remember(const Lines &s, Path in, int first, Path out) {
    if (out.opener >= 0) out.opener -= first;
    const int kind = in.marker < 0;
    if (!in.marker) idle = out;
    else if (qAbs(in.marker) <= s.firstBare[kind]) leading[kind] = out;
    else active[kind] = {in.marker,out};
  }

  // A pull may read only the two child summaries. Even a genuine change
  // of delimiter must never trigger a recursive prefix scan on update.
  // Unknown is distinct from a proven idle exit. See Prefix.v, rebuild.
  template<class Node> void rebuild(const Node &n) {
    *this = {};
    if (!n.total.marker) return;
    const int row = n.left ? n.left->size : 0;
    auto combine = [&](Path in) -> Path {
      const auto before = n.left ? n.left->memo.lookup(n.left->total,in,0) : in;
      if (!before.known()) return before;
      const auto next = n.value.consume(before,row);
      return n.right ? n.right->memo.lookup(n.right->total,next,row+1) : next;
    };
    idle = combine({});
    for (int i=0; i<2; ++i) {
      const int width = n.total.firstBare[i];
      if (width) leading[i] = combine({i ? -width : width});
    }
  }
};
} // namespace SemanticDetail

// A private draft index over LF-normalized UTF-16 text. It grants no
// authority over a Document. Views refer to storage owned by the rows.
class SemanticLines final : private RankTree<SemanticDetail::Lines, SemanticDetail::Transitions> {
  using Lines = SemanticDetail::Lines;
  quint64 serial = 0;
  static int units(const Tree &t) { return t ? t->total.units : 0; }
  Tree build(const QString &text) {
    // QString::fromRawData borrows its backing buffer. Snapshot that buffer
    // once, and let every slice of an owning QString share its allocation.
    const QString owned = text.capacity() ? text : QString(text.constData(), text.size());
    std::vector<int> ends;
    int start = 0;
    while (true) {
      const int end = int(owned.indexOf(u'\n', start));
      if (end < 0) break;
      ends.push_back(end);
      start = end+1;
    }
    ends.push_back(int(owned.size()));
    int row = 0;
    return buildRange(int(ends.size()), [&] {
      const int from = row ? ends[row-1]+1 : 0;
      Lines item;
      item.storage = owned;
      item.id = ++serial;
      item.offset = from;
      item.units = ends[row++]-from+1; // Includes a virtual LF on the last row.
      item.classify();
      return item;
    });
  }
  const Lines *atRow(int row) const {
    for (auto *n = tree.get(); n;) {
      const int middle = count(n->left);
      if (row == middle) return &n->value;
      if (row < middle) n = n->left.get();
      else { row -= middle+1; n = n->right.get(); }
    }
    return nullptr;
  }
  static void append(const Tree &t, int first, int end, QString &out) {
    if (!t || end <= 0 || first >= t->size || end <= first) return;
    const int i = count(t->left);
    append(t->left, first, end, out);
    if (first <= i && i < end) {
      if (i > first) out += u'\n';
      out += t->value.view();
    }
    append(t->right, first-i-1, end-i-1, out);
  }
  using Path = SemanticDetail::Path;
  // A consumed incoming marker cannot influence the exit opener. Store
  // ranks relative to this subtree so insertion before it needs no edits.
  // See relative_exit and empty_entry in formal/IndexedRows.v.
  static Path advance(const Tree &t, Path in, int first, int &visited) {
    if (!t) return in;
    ++visited;
    const auto cached = t->memo.lookup(t->total,in,first);
    if (cached.known()) return cached;
    const int row=first+count(t->left);
    const auto before=advance(t->left,in,first,visited);
    const auto next=t->value.consume(before,row);
    const auto out=advance(t->right,next,row+1,visited);
    t->memo.remember(t->total,in,first,out);
    return out;
  }
  // Prime both parities while constructing a fresh run. An earlier
  // opener may turn every later opener into a closer in one edit.
  static void prepare(const Tree &t) {
    if (!t || !t->total.marker) return;
    prepare(t->left);
    prepare(t->right);
    int visited = 0;
    advance(t,{},0,visited);
    for (int i=0; i<2; ++i) {
      const int width=t->total.firstBare[i];
      if (width) {
        visited = 0;
        advance(t,{i ? -width : width},0,visited);
      }
    }
  }
  Path prefixState(int end, int &visited) const {
    Path state;
    int first = 0;
    for (auto *node = tree.get(); node && first < end;) {
      ++visited;
      const int row = first + count(node->left);
      if (end <= row) {
        node = node->left.get();
        continue;
      }
      state = advance(node->left, state, first, visited);
      state = node->value.consume(state, row);
      first = row+1;
      node = node->right.get();
    }
    return state;
  }
  template<class Visit>
  static void slice(const Tree &t, int start, int first, int end, Visit &visit) {
    if (!t || start >= end || start+t->size <= first) return;
    const int row = start+count(t->left);
    slice(t->left, start, first, end, visit);
    if (row >= first && row < end) visit(row, t->value);
    slice(t->right, row+1, first, end, visit);
  }
public:
  struct Fence {
    int opener = -1;
    QChar marker;
    int width = 0;
    bool active() const { return opener >= 0; }
  };
  SemanticLines() { reset({}); }
  void reset(const QString &text) {
    Q_ASSERT(text.size() < std::numeric_limits<int>::max());
    tree = build(text);
    prepare(tree);
  }
  int rows() const { return count(tree); }
  int nonSpace(int first, int end) const { return query(tree, first, end).nonSpace; }
  int length() const { return units(tree)-1; }
  bool plainRoundTrip() const { return tree && !tree->total.specialSeparators; }
  // The reader and its views borrow this index until the next mutation.
  // In-order traversal visits every row once, without materializing slices.
  auto reader(int first = 0) const & {
    return [node = tree.get(), skip = first, stack = std::vector<const Node *>{}]() mutable -> QStringView {
      while (node) {
        if (skip > count(node->left)) {
          skip -= count(node->left)+1;
          node = node->right.get();
        } else {
          stack.push_back(node);
          node = node->left.get();
        }
      }
      if (stack.empty()) return {};
      const auto *current = stack.back();
      stack.pop_back();
      node = current->right.get();
      return current->value.view();
    };
  }
  template<class Visit> void forEachLine(Visit visit) const {
    auto next = reader();
    for (int i = 0; i < rows(); ++i) visit(i, next());
  }
  int position(int row) const {
    if (row < 0 || row > rows()) return -1;
    if (row == rows()) return length();
    int offset = 0;
    for (auto *n = tree.get(); n;) {
      const int i = count(n->left);
      if (row == i) return offset+units(n->left);
      if (row < i) n = n->left.get();
      else {
        offset += units(n->left)+n->value.units;
        row -= i+1;
        n = n->right.get();
      }
    }
    return -1;
  }
  int rowAt(int pos) const {
    if (pos < 0 || pos > length()) return -1;
    int rank = 0;
    for (auto *n = tree.get(); n;) {
      const int offset = units(n->left);
      if (pos < offset) n = n->left.get();
      else {
        rank += count(n->left);
        pos -= offset;
        if (pos < n->value.units) return rank;
        ++rank;
        pos -= n->value.units;
        n = n->right.get();
      }
    }
    return -1;
  }
  QStringView line(int row) const {
    const auto *v = atRow(row);
    return v ? v->view() : QStringView{};
  }
  quint64 id(int row) const {
    const auto *v = atRow(row);
    return v ? v->id : 0;
  }
  bool blank(int row) const {
    const auto *v = atRow(row);
    return v && v->blanks;
  }
  QString text(int first, int end) const {
    if (first < 0 || end > rows() || end <= first) return {};
    QString out;
    out.reserve(position(end)-position(first));
    append(tree, first, end, out);
    return out;
  }
  int previousBlank(int row) const {
    const int target = query(tree, 0, row).blanks;
    return target ? lowerBound([target](const Lines &v) { return v.blanks >= target; }) : -1;
  }
  int nextBlank(int row) const {
    const int prior = query(tree, 0, row).blanks;
    const int index = lowerBound([prior](const Lines &v) { return v.blanks > prior; });
    return index < 0 ? rows() : index;
  }
  int nextClose(int from, Fence state) const {
    if (!state.active() || state.width < 3 || (state.marker != u'`' && state.marker != u'~')) return rows();
    if (state.opener >= rows()) return rows();
    const int marker = state.marker == u'`' ? state.width : -state.width;
    const int hit = firstMatching(tree,0,qMax(from,state.opener+1),
                                  [marker](const Lines &s) { return s.closes(marker); });
    return hit < 0 ? rows() : hit;
  }
  static Fence describe(Path path) {
    if (!path.marker) return {};
    return {path.opener, path.marker > 0 ? QChar(96) : QChar(u'~'), qAbs(path.marker)};
  }
  Fence entryState(int row) const {
    int visited = 0;
    return describe(prefixState(row, visited));
  }
  enum class Role { Prose, Open, Code, Close };
  struct FenceRow {
    Role role;
    int opener;
    quint64 id, owner;
  };
  struct FenceWindow {
    Fence entry, exit;
    QVector<FenceRow> rows;
    int prefixNodes = 0, visited = 0;
  };
  // No inline spans, QTextBlocks or syntax highlighting participate in
  // this decision. Recover the entry once and stream just [first,end).
  FenceWindow fenceWindow(int first, int end) const {
    FenceWindow result;
    if (first < 0 || end < first || end > rows()) return result;
    auto state = prefixState(first, result.prefixNodes);
    result.entry = describe(state);
    quint64 owner = state.marker ? id(state.opener) : 0;
    result.rows.reserve(end-first);
    auto visit = [&](int i, const Lines &value) {
      const auto next = value.consume(state, i);
      const auto role = state.marker ? (next.marker ? Role::Code : Role::Close)
                                     : (next.marker ? Role::Open : Role::Prose);
      if (role == Role::Open) owner = value.id;
      result.rows.append(FenceRow{role, state.marker ? state.opener : next.opener, value.id, owner});
      if (!next.marker) owner = 0;
      state = next;
      ++result.visited;
    };
    if (first < end) slice(tree, 0, first, end, visit);
    result.exit = describe(state);
    return result;
  }
  RawCode::FenceRange fenceAt(int row) const {
    if (row < 0 || row >= rows()) return {};
    const auto part = fenceWindow(row, row+1);
    const auto &here = part.rows.first();
    if (here.role == Role::Prose) return {};
    const int close = here.role == Role::Close ? row : nextClose(row+1, part.exit);
    return {here.opener, close < rows() ? close+1 : rows(), close < rows(), here.owner};
  }
  // Probe a single row from the prefix transition. This is only a
  // dependency proof: the caller must independently verify that the
  // Markdown importer gave this occurrence the same code-block role.
  bool literalFenceRow(int row, QStringView before, QStringView after, QStringView language) const {
    if (row < 1 || row >= rows() || (line(row) != before && line(row) != after)) return false;
    const auto context = fenceWindow(row, row+1);
    if (context.rows.first().role != Role::Code) return false;
    const Fence inside = context.entry;
    const auto open = line(inside.opener);
    if (!open.startsWith(inside.marker)) return false;
    const auto info = open.mid(inside.width);
    const auto field = RawCode::LanguageField::read(info);
    if (info.sliced(field.first,field.end-field.first) != field.spelling(language.toString())) return false;
    auto literal = [&](QStringView value) {
      if (value.contains(u'\n') || value.contains(u'\r') || value.contains(QChar::LineSeparator) ||
          value.contains(QChar::ParagraphSeparator) || value.contains(QChar::ObjectReplacementCharacter) ||
          value.contains(QChar::Nbsp) || !value.isValidUtf16()) return false;
      Lines item;
      item.storage = value.toString();
      item.units = value.size()+1;
      item.classify();
      return !item.closes(inside.marker == QChar(96) ? inside.width : -inside.width);
    };
    return literal(before) && literal(after);
  }
  bool replace(int at, int removed, const QString &inserted) {
    if (at < 0 || removed < 0 || at > length() || removed > length()-at ||
        inserted.size() >= std::numeric_limits<int>::max()-(length()-removed) ||
        inserted.contains(u'\r') || !inserted.isValidUtf16()) return false;
    const int first = rowAt(at), last = rowAt(at+removed);
    const auto a = line(first), b = line(last);
    const int x = at-position(first), y = at+removed-position(last);
    auto splitPair = [](QStringView s, int p) {
      return p && p < s.size() && s[p-1].isHighSurrogate() && s[p].isLowSurrogate();
    };
    if (splitPair(a,x) || splitPair(b,y)) return false;
    if (removed == inserted.size()) {
      if (first == last && a.sliced(x, removed) == inserted) return true;
      if (first != last && QStringView(text(first,last+1)).sliced(x,removed) == inserted) return true;
    }
    // Inserting whole lines at a boundary does not touch the existing
    // adjacent line. Keep its node, including its ID, even for equal text.
    const bool keepLast = !y && (inserted.endsWith(u'\n') || (!x && inserted.isEmpty()));
    const bool keepFirst = x == a.size() && (inserted.startsWith(u'\n') ||
        (inserted.isEmpty() && y == b.size())) && (!keepLast || (first != last && !inserted.isEmpty()));
    const int start = first+keepFirst, stop = last+1-keepLast;
    Tree replacement;
    if (inserted.size() >= int(keepFirst)+int(keepLast)) {
      QString part;
      if (!keepFirst) part += a.left(x);
      part += QStringView(inserted).sliced(keepFirst, inserted.size()-keepFirst-keepLast);
      if (!keepLast) part += b.mid(y);
      replacement = build(part);
    }
    if (stop-start == 1 && count(replacement) == 1)
      return modify(tree, start, replacement->value);
    prepare(replacement);
    return spliceRanks(start,stop-start,std::move(replacement));
  }
};
static_assert(!std::is_convertible_v<SemanticLines *, RankTree<SemanticDetail::Lines, SemanticDetail::Transitions> *>);
} // namespace Logical
