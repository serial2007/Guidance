#pragma once
#include "editor/layouttrace.h"
#include "editor/ranktree.h"
#include <QTextBlock>
#include <QTextDocument>

namespace Logical {
// Only structural lines can change the outline. Keep their ranks in the
// editable sequence, so splitting a line never renumbers a stored suffix.
class SourceOutline final : private RankTree<int> {
  enum { Ordinary, Marker, Underline, Hash };
  static int kind(const QTextBlock &block) {
    const auto text = block.text();
    const auto line = QStringView(text).trimmed();
    if (line.startsWith('=') || line.startsWith('-'))
      return line.count(line.front()) == line.size() ? Underline : Ordinary;
    if (line.startsWith('#')) return Hash;
    return line.startsWith('>') || line.startsWith('[') ||
           line.startsWith(u"~~~") || line.startsWith(u"```") ? Marker : Ordinary;
  }
  Tree build(QTextBlock first, int n) {
    if (LayoutTrace::current) LayoutTrace::current->outlineIndexed += n;
    return buildRange(n, [&] {
      const int result = kind(first);
      first = first.next();
      return result;
    });
  }
  template<class Visit>
  static void markers(const Tree &t, int start, Visit &visit) {
    if (!sum(t)) return;
    const int row = start+count(t->left);
    markers(t->left, start, visit);
    if (t->value) visit(row, t->value);
    markers(t->right, row+1, visit);
  }
public:
  void clear() { tree.reset(); }
  enum class Change { None, Local, Structural };
  Change change(const QTextDocument *doc, int pos, int added) {
    if (!tree) return Change::Structural;
    const auto first = doc->findBlock(pos);
    const auto last = doc->findBlock(qMin(pos+added, doc->characterCount()-1));
    const int at = first.blockNumber(), after = last.blockNumber()-at+1;
    const int before = count(tree)-doc->blockCount()+after;
    if (!first.isValid() || !last.isValid() || before < 1 || after < 1 || at+before > count(tree)) {
      clear();
      return Change::Structural;
    }
    auto left = split(std::move(tree), at);
    auto right = split(std::move(left.second), before);
    auto replacement = build(first, after);
    const auto old = sum(right.first), next = sum(replacement);
    const bool setext = query(right.second, 0, 1) == Underline;
    tree = join(join(std::move(left.first), std::move(replacement)), std::move(right.second));
    if (!old && !next && !setext) return Change::None;
    // Fences, reference definitions and Setext rules can affect other
    // lines. Only an isolated ATX change can be resolved from this row.
    if (!setext && before == 1 && after == 1 && (!old || old == Hash) && (!next || next == Hash))
      return Change::Local;
    return Change::Structural;
  }
  template<class Visit>
  void visit(const QTextDocument *doc, Visit visitLine) {
    if (count(tree) != doc->blockCount())
      tree = build(doc->begin(), doc->blockCount());
    int previous = -1;
    auto visit = [&](int row, int type) {
      const auto block = doc->findBlockByNumber(row);
      // A Setext rule consumes the preceding line. Supply it exactly
      // once, even if the preceding line was itself a structural marker.
      if (type == Underline && previous+1 < row)
        visitLine(block.previous());
      visitLine(block);
      previous = row;
    };
    markers(tree, 0, visit);
  }
};
} // namespace Logical
