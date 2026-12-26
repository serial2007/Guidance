#pragma once
#include "editor/layouttrace.h"
#include "editor/ranktree.h"
#include "editor/semanticlines.h"
#include "editor/sourcesyntax.h"
#include <QTextBlock>
#include <QTextDocument>

namespace Logical {
// Only structural lines can change the outline. Keep their ranks in the
// editable sequence, so splitting a line never renumbers a stored suffix.
struct SourceMarks {
  int markers = 0;
  SourceSyntax syntax;
  SourceComments comments;
  constexpr SourceMarks operator+(const SourceMarks &b) const {
    return {markers | b.markers, syntax+b.syntax, comments+b.comments};
  }
};
class SourceOutline final : private RankTree<SourceMarks> {
  CodeSyntax::NativeLexer lexer;
  std::unique_ptr<SourceTokens> tokens;
  // A leaf has one kind. A subtree records which kinds can occur there.
  enum { Ordinary = 0, Marker = 1, Underline = 2, Hash = 4, Fence = 8 };
  static int kind(QStringView line) {
    if (line.startsWith('=') || line.startsWith('-'))
      return line.count(line.front()) == line.size() ? Underline : Ordinary;
    if (line.startsWith('#')) return Hash;
    if (line.startsWith(u"~~~") || line.startsWith(u"```")) return Fence;
    return line.startsWith('>') || line.startsWith('[') ? Marker : Ordinary;
  }
  template<class Next>
  Tree build(int n, Next next) {
    if (LayoutTrace::current) LayoutTrace::current->outlineIndexed += n;
    return buildRange(n, [&] {
      const auto text = next();
      const auto line = QStringView(text).trimmed();
      return SourceMarks{kind(line), SourceSyntax::line(text, line, tokens), SourceComments::line(text, lexer)};
    });
  }
  Tree build(QTextBlock first, int n) {
    return build(n, [&] { return std::exchange(first, first.next()).text(); });
  }
  Tree build(const SemanticLines &lines, int first, int n) {
    auto next = lines.reader(first);
    return build(n, [&] { return next().toString(); });
  }
  template<class Visit>
  static void markers(const Tree &t, int start, int &skip, Visit &visit) {
    if (!t || !t->total.markers || start+t->size <= skip) return;
    const int row = start+count(t->left);
    markers(t->left, start, skip, visit);
    if (row >= skip && t->value.markers) visit(row, t->value.markers);
    markers(t->right, row+1, skip, visit);
  }
  // Only the two forward-search masks are needed for a closer lookup.
  // Do not compose the other state machines for every visible marker.
  static MarkdownHighlighter::Closers following(const Tree &t, int row) {
    if (!t || row >= count(t)) return {};
    if (row <= 0) return t->total.syntax.closers;
    const int n = count(t->left);
    if (row > n) return following(t->right, row-n-1);
    auto result = following(t->left, row) + t->value.syntax.closers;
    return result.pass && t->right ? result+t->right->total.syntax.closers : result;
  }
  bool affectsSuffix = false;
  bool pendingFence = false;
  int preparedLength = -1;
public:
  quint8 closersFrom(int row) const { return following(tree, row).found; }
  bool extendedDamage() const { return affectsSuffix; }
  void clear() { tree.reset(); pendingFence = affectsSuffix = false; preparedLength = -1; }
  void reset(const SemanticLines &lines) {
    tree = build(lines, 0, lines.rows());
    preparedLength = lines.length();
    pendingFence = affectsSuffix = false;
  }
  // The caller verifies snapshot identity. The shape checks also reject
  // text whose separators Qt interpreted differently during setPlainText.
  bool adopt(SourceOutline &prepared, const QTextDocument *doc) {
    if (!doc || prepared.preparedLength != doc->characterCount()-1 ||
        count(prepared.tree) != doc->blockCount()) {
      clear();
      return false;
    }
    tree = std::move(prepared.tree);
    seed = prepared.seed;
    prepared.preparedLength = preparedLength = -1;
    pendingFence = affectsSuffix = false;
    return true;
  }
  bool canRestart(const QTextDocument *doc) const {
    return preparedLength < 0 && tree && count(tree) == doc->blockCount() &&
           !tree->total.syntax.paths[SourceSyntax::Start].unsafe;
  }
  struct Restart { int previous, opener; bool continuesIndent = false; };
  Restart before(const QTextBlock &first) const {
    const int row = first.blockNumber();
    const auto p = query(tree, 0, row).syntax.paths[SourceSyntax::Start];
    if (p.opener >= 0 && (p.nativeLanguage() ||
        (p.named() && query(tree, p.opener+1, count(tree)).syntax.prefix[p.state-SourceSyntax::NamedTick]
                          > SourceSyntax::payloadLimit))) {
      const auto opener = first.document()->findBlockByNumber(p.opener);
      const int language = MarkdownHighlighter::nativeFenceState(opener.text());
      return {query(tree, p.opener+1, row).comments.apply(language), -1};
    }
    const int active = p.spans.apply(0, closersFrom(row));
    const int previous = active ? MarkdownHighlighter::continuation(active) : p.previous();
    return {previous, p.named() ? p.opener : -1,
            p.state == SourceSyntax::Indent || p.state == SourceSyntax::IndentGap};
  }
  enum class Change { None, Local, Structural };
  Change change(const QTextDocument *doc, int pos, int added) {
    if (preparedLength >= 0) clear();
    if (!tree) return Change::Structural;
    const auto first = doc->findBlock(pos);
    const auto last = doc->findBlock(qMin(pos+added, doc->characterCount()-1));
    const int at = first.blockNumber(), after = last.blockNumber()-at+1;
    const int before = count(tree)-doc->blockCount()+after;
    if (!first.isValid() || !last.isValid() || before < 1 || after < 1 || at+before > count(tree)) {
      clear();
      return Change::Structural;
    }
    return splice(at, before, build(first, after));
  }
  Change change(const SemanticLines &lines, int first, int removed, int added) {
    if (preparedLength < 0 || first < 0 || removed < 0 || added < 0 ||
        first > count(tree)-removed || count(tree)-removed != lines.rows()-added) {
      reset(lines);
      return Change::Structural;
    }
    preparedLength = lines.length();
    return splice(first, removed, build(lines, first, added));
  }
private:
  Change splice(int at, int before, Tree replacement) {
    const int after = count(replacement);
    auto left = split(std::move(tree), at);
    auto right = split(std::move(left.second), before);
    // A changed opener or changed lexer input invalidates all projected
    // rows, including those across blank lines. No offscreen row is read.
    const auto incoming = sum(left.first).syntax.paths[SourceSyntax::Start];
    const auto a = sum(right.first), b = sum(replacement);
    const auto beforeState = a.syntax.paths[incoming.state], afterState = b.syntax.paths[incoming.state];
    affectsSuffix = incoming.named() || beforeState.named() || afterState.named() ||
                    incoming.nativeLanguage() || beforeState.nativeLanguage() || afterState.nativeLanguage() ||
                    beforeState.state != afterState.state || beforeState.spans != afterState.spans ||
                    a.syntax.closers.pass != b.syntax.closers.pass ||
                    a.syntax.closers.found != b.syntax.closers.found;
    const auto old = a.markers, next = b.markers;
    const int suffix = right.second ? right.second->total.markers : Ordinary;
    const bool setext = query(right.second, 0, 1).markers == Underline;
    tree = join(join(std::move(left.first), std::move(replacement)), std::move(right.second));
    if (!old && !next && !setext) return Change::None;
    // A fence can only hide or reveal candidates at or after this edit.
    // The syntax window still needs affectsSuffix. A later ATX insertion
    // must first resolve whether it falls inside the changed fence.
    if (!((old | next | suffix) & (Marker | Underline | Hash))) {
      pendingFence = true;
      return Change::None;
    }
    // Fences, reference definitions and Setext rules can affect other
    // lines. Only an isolated ATX change can be resolved from this row.
    if (!pendingFence && !setext && before == 1 && after == 1 && (!old || old == Hash) && (!next || next == Hash))
      return Change::Local;
    return Change::Structural;
  }
public:
  template<class Visit, class Skip = std::nullptr_t>
  void visitRows(Visit visitLine, Skip fenceEnd = nullptr) const {
    int previous = -1, skip = 0;
    auto visit = [&](int row, int type) {
      if constexpr (!std::is_same_v<Skip, std::nullptr_t>) {
        if (type == Fence) {
          const int end = fenceEnd(row);
          if (end > row) {
            // Prune the entire hidden subtree, including apparent headings,
            // reference definitions and Setext underlines in the payload.
            skip = end;
            previous = end-1;
            return;
          }
        }
      }
      // A Setext rule consumes the preceding line. Supply it exactly
      // once, even if the preceding line was itself a structural marker.
      if (type == Underline && previous+1 < row)
        visitLine(row-1);
      visitLine(row);
      previous = row;
    };
    markers(tree, 0, skip, visit);
  }
  template<class Visit, class Skip = std::nullptr_t>
  void visit(const QTextDocument *doc, Visit visitLine, Skip fenceEnd = nullptr) {
    if (preparedLength >= 0 || count(tree) != doc->blockCount()) {
      tree = build(doc->begin(), doc->blockCount());
      preparedLength = -1;
    }
    pendingFence = false;
    visitRows([&](int row) { visitLine(doc->findBlockByNumber(row)); }, fenceEnd);
  }
};
} // namespace Logical
