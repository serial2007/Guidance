#pragma once
#include "editor/ranktree.h"
#include "document/fenceboundary.h"
#include <QString>
#include <QStringView>
#include <algorithm>
#include <QVector>
#include <array>
#include <limits>
#include <vector>

namespace Logical {
namespace SemanticDetail {
// Positive widths denote backticks, negative widths tildes. An incoming
// fence that survives a subtree keeps its original opener (rank -1).
struct Path {
  int marker = 0, opener = -1;
  constexpr int slot() const {
    return marker == 0 ? 0 : (qAbs(marker)-3)*2 + (marker < 0 ? 2 : 1);
  }
};
struct Lines {
  QString storage;
  quint64 id = 0;
  int offset = 0;
  int rows = 0, units = 0, blanks = 0, nonSpace = 0;
  int ticks = 0, tildes = 0;
  bool specialSeparators = false;
  // A subtree is a transfer function on the incoming fence. Keep the
  // common widths inline. A wider incoming fence first closes at a
  // prefix maximum of matching bare markers. All widths between two
  // such maxima share one exit. Never replay the intervening fences.
  struct Cut { int width; Path exit; };
  using Wide = std::array<QVector<Cut>, 2>;
  std::shared_ptr<const Wide> wide;
  std::array<Path,5> paths{{{}, {3}, {-3}, {4}, {-4}}};
  Path advance(Path incoming, int first) const {
    Path exit;
    if (qAbs(incoming.marker) <= 4) {
      exit = paths[incoming.slot()];
    } else {
      if (!closes(incoming.marker)) return incoming;
      const auto &cuts = (*wide)[incoming.marker < 0];
      const auto hit = std::lower_bound(cuts.begin(), cuts.end(), qAbs(incoming.marker),
                                        [](const Cut &cut, int width) { return cut.width < width; });
      Q_ASSERT(hit != cuts.end());
      exit = hit->exit;
    }
    if (exit.opener >= 0) return {exit.marker, first+exit.opener};
    return exit.marker ? incoming : Path{};
  }
  bool closes(int marker) const { return marker > 0 ? ticks >= marker : tildes >= -marker; }
  Lines operator+(const Lines &b) const {
    Lines out;
    out.rows = rows+b.rows;
    out.units = units+b.units;
    out.blanks = blanks+b.blanks;
    out.nonSpace = nonSpace+b.nonSpace;
    out.specialSeparators = specialSeparators || b.specialSeparators;
    out.ticks = qMax(ticks,b.ticks);
    out.tildes = qMax(tildes,b.tildes);
    for (int i = 0; i < int(paths.size()); ++i)
      out.paths[i] = b.advance(paths[i], rows);
    if (wide || b.wide) {
      auto joined = std::make_shared<Wide>();
      for (int i = 0; i < 2; ++i) {
        auto &cuts = (*joined)[i];
        if (wide)
          for (const auto &cut : (*wide)[i])
            cuts.append(Cut{cut.width, b.advance(cut.exit, rows)});
        if (!b.wide) continue;
        const int previous = i ? tildes : ticks;
        for (auto cut : (*b.wide)[i]) {
          if (cut.width <= previous) continue;
          if (cut.exit.opener >= 0) cut.exit.opener += rows;
          cuts.append(cut);
        }
      }
      out.wide = std::move(joined);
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
    // QTextDocument::toPlainText normalizes these characters. Only a
    // snapshot containing one needs to be read back after first attachment.
    specialSeparators = s.contains(u'\u00a0') || s.contains(u'\u2028') ||
                        s.contains(u'\u2029') || s.contains(QChar(0xfdd0)) || s.contains(QChar(0xfdd1));
    int first = 0;
    while (first < s.size() && s[first] == u' ') ++first;
    if (first == s.size() || s[first].isSpace()) {
      blanks = s.mid(first).trimmed().isEmpty();
      return;
    }
    const auto fence = RawCode::FenceBoundary::read(s);
    if (!fence.marker) return;
    paths[0] = {fence.marker, 0};
    if (!fence.bare) return;
    (fence.marker > 0 ? ticks : tildes) = qAbs(fence.marker);
    if (qAbs(fence.marker) > 4) {
      auto cuts = std::make_shared<Wide>();
      (*cuts)[fence.marker < 0].append(Cut{qAbs(fence.marker), {}});
      wide = std::move(cuts);
    }
    for (int i = 1; i < int(paths.size()); ++i)
      if (closes(paths[i].marker)) paths[i] = {};
  }
};
} // namespace SemanticDetail

// A private draft index over LF-normalized UTF-16 text. It grants no
// authority over a Document. Views refer to storage owned by the rows.
class SemanticLines final : private RankTree<SemanticDetail::Lines> {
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
      item.rows = 1;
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
      if (node->left) {
        ++visited;
        state = node->left->total.advance(state, first);
      }
      state = node->value.advance(state, row);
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
  static int close(const Tree &t, int from, int marker) {
    if (!t || from >= t->size || !t->total.closes(marker)) return -1;
    const int i = count(t->left);
    if (from <= i) {
      const int left = close(t->left, from, marker);
      if (left >= 0) return left;
      if (t->value.closes(marker)) return i;
    }
    const int right = close(t->right, from-i-1, marker);
    return right < 0 ? -1 : i+1+right;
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
    const int hit = close(tree, qMax(from,state.opener+1), state.marker == u'`' ? state.width : -state.width);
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
      const auto next = value.advance(state, i);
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
    if (!open.startsWith(inside.marker) || open.mid(inside.width).trimmed() != language) return false;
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
    auto left = split(std::move(tree), start);
    auto right = split(std::move(left.second), stop-start);
    tree = join(join(std::move(left.first), std::move(replacement)), std::move(right.second));
    return true;
  }
};
static_assert(!std::is_convertible_v<SemanticLines *, RankTree<SemanticDetail::Lines> *>);
} // namespace Logical
