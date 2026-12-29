#pragma once
#include "document/markdown.h"
#include "editor/codesyntax.h"
#include "editor/ranktree.h"

namespace CodeSyntax {
// One node per code row. Any number of neighbouring prose rows can share
// a node. The first row in each subtree remembers its left join so split,
// paste and undo need only the touched interval and its right neighbour.
struct FenceMeasure {
  int rows = 0, prefix = 0, suffix = 0, longest = 0;
  bool joins = false;
  int offset = 0;
  qreal width = 0;
  int units = 0;
  NativeTransition transition;
  bool sourceLines = false;
  FenceMeasure operator+(const FenceMeasure &b) const {
    if (!rows) return b;
    if (!b.rows) return *this;
    FenceMeasure out;
    out.rows = rows+b.rows;
    out.joins = joins;
    const int link = b.joins ? suffix+b.prefix : 0;
    out.prefix = prefix == rows && b.joins ? link : prefix;
    out.suffix = b.suffix == b.rows && b.joins ? link : b.suffix;
    out.longest = qMax(qMax(longest, b.longest), link);
    out.width = qMax(width, b.width);
    out.units = units + b.units;
    out.transition = transition + b.transition;
    out.sourceLines = sourceLines || b.sourceLines;
    return out;
  }
};

class FenceIndex : private Logical::RankTree<FenceMeasure> {
  NativeLexer lexer;
  int rank(int row) const {
    return lowerBound([row](const FenceMeasure &s) { return s.rows > row; });
  }
  FenceMeasure at(int row) const {
    const int i = rank(row);
    return i < 0 ? FenceMeasure{} : query(tree, i, i+1);
  }
  Tree build(QTextBlock b, int end, int before, int after,
             int offset, const FenceMeasure &neighbour) {
    QVector<FenceMeasure> items;
    int plain = before;
    for (; b.isValid() && b.blockNumber() < end; b = b.next()) {
      if (Markdown::verbatim(b)) {
        if (plain) items.append(FenceMeasure{plain});
        plain = 0;
        FenceMeasure m{1,1,1,1,Markdown::sameVerbatim(b.previous(), b)};
        m.sourceLines = Markdown::sourceLine(b);
        m.units = b.length();
        if (m.units > 2 && m.units <= 4001) {
          const auto text = b.text();
          if (text.contains(u"/*") || text.contains(u"*/")) {
            const auto lang = b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
            m.transition = lexer.transition(text, lexer.initial(lang));
          }
        }
        m.offset = offset;
        if (b.blockNumber()+1 == end && neighbour.longest) {
          m.offset = neighbour.offset;
          m.width = neighbour.width;
        }
        items.append(m);
      } else {
        ++plain;
      }
      offset = 0;
    }
    plain += after;
    if (plain) items.append(FenceMeasure{plain});
    int n = 0;
    return buildRange(items.size(), [&] { return items.at(n++); });
  }
public:
  struct Span {
    int first = -1, end = -1;
    bool valid() const { return first >= 0 && end > first; }
  };
  void clear() { tree.reset(); }
  bool isEmpty() const { return !longest(); }
  bool hasSourceLines() const { return sum(tree).sourceLines; }
  int longest() const { return sum(tree).longest; }
  void reset(QTextDocument *doc) {
    tree = build(doc->begin(), doc->blockCount(), 0, 0, 0, {});
  }
  void change(QTextDocument *doc, int pos, int added) {
    const int total = doc->blockCount(), old = sum(tree).rows;
    const auto first = doc->findBlock(pos);
    const auto last = doc->findBlock(qMin(pos+added, doc->characterCount()-1));
    if (!first.isValid() || !last.isValid()) return;
    const int a = first.blockNumber(), end = qMin(total,last.blockNumber()+2);
    if (!old) {
      // Initial import skips the index for prose-only documents. The first
      // pasted fence needs only its changed rows and two compressed gaps.
      auto code = first;
      while (!Markdown::verbatim(code)) {
        if (code == last) return;
        code = code.next();
      }
      tree = build(code, end, code.blockNumber(), total-end, 0, {});
      return;
    }
    if (old == total && first == last && !Markdown::verbatim(first) &&
        (isEmpty() || !at(a).longest)) return;
    const int previousEnd = end-total+old;
    if (a >= previousEnd || previousEnd > old) return;
    const int from = rank(a), to = rank(previousEnd-1)+1;
    const int before = a-query(tree,0,from).rows;
    const int after = old-previousEnd-query(tree,to,count(tree)).rows;
    const auto neighbour = last.blockNumber()+1 < end ? at(previousEnd-1) : FenceMeasure{};
    auto fresh = build(first, end, before, after, at(a).offset, neighbour);
    auto left = split(std::move(tree),from);
    auto right = split(std::move(left.second),to-from);
    tree = join(join(std::move(left.first),std::move(fresh)),std::move(right.second));
  }
  Span span(int row) const {
    const int i = rank(row);
    if (i < 0) return {};
    const int length = query(tree,0,i+1).suffix;
    if (!length) return {};
    return {row+1-length, row+query(tree,i,count(tree)).prefix};
  }
  int incomingState(const Span &s, const QTextBlock &row) {
    if (!s.valid()) return -1;
    const int start = rank(s.first);
    // Each node counts its separator. The fence excludes the last one.
    if (query(tree, start, rank(s.end-1)+1).units-1 <= LexerLimit) return -1;
    const auto prefix = query(tree, start, rank(row.blockNumber()));
    return prefix.transition.apply(lexer.initial(row.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)));
  }
  QList<QTextLayout::FormatRange> ink(const QTextBlock &row, int &state) {
    return state < 0 ? QList<QTextLayout::FormatRange>() : lexer.ink(row.text(), state);
  }
  qreal width(const Span &s) const {
    return s.valid() ? query(tree,rank(s.first),rank(s.end-1)+1).width : 0;
  }
  void measure(int row, qreal width) {
    const int i = rank(row);
    if (i < 0) return;
    auto m = query(tree,i,i+1);
    if (!m.longest || m.width == width) return;
    m.width = width;
    modify(tree,i,m);
  }
  int offset(int first) const { return at(first).offset; }
  void setOffset(int first, int value) {
    const int i = rank(first);
    if (i < 0) return;
    auto m = query(tree,i,i+1);
    if (!m.longest || m.offset == value) return;
    m.offset = value;
    modify(tree,i,m);
  }
};
} // namespace CodeSyntax
