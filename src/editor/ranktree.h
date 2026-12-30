#pragma once
#include "document/editkernel.h"
#include <cstdint>
#include <algorithm>
#include <limits>
#include <utility>
#include <memory>
#include <type_traits>

namespace Logical {
// AVL tree ordered by implicit paragraph rank. Split and concatenate
// do not renumber surviving rows. formal/Rank.v bounds a lookup by height.
struct NoMemo {
  template<class V> static bool equivalent(const V &, const V &) { return true; }
  template<class N> void rebuild(const N &) {}
};
template<class Value, class Memo = NoMemo> class RankTree {
protected:
  struct Node;
  using Tree = std::unique_ptr<Node>;
  struct Node {
    Tree left, right;
    Value value, total;
    // Derived data belongs to the exact subtree. Never propagate it in
    // range sums, value copies or rotations that change that subtree.
    [[no_unique_address]] Memo memo;
    int height = 1;
    int size = 1;
    explicit Node(Value s) : value(std::move(s)), total(value) {}
  };
  Tree tree;
  static int height(const Tree &t) { return t ? t->height : 0; }
  static int count(const Tree &t) { return t ? t->size : 0; }
  static Value sum(const Tree &t) { return t ? t->total : Value{}; }
private:
  static void pull(Node &n, bool refresh = true) {
    n.height = 1+std::max(height(n.left),height(n.right));
    n.size = count(n.left)+1+count(n.right);
    n.total = sum(n.left) + n.value + sum(n.right);
    if (refresh) n.memo.rebuild(n);
  }
  static Tree rotateRight(Tree t) {
    auto p = std::move(t->left);
    t->left = std::move(p->right);
    pull(*t);
    p->right = std::move(t);
    pull(*p);
    return p;
  }
  static Tree rotateLeft(Tree t) {
    auto p = std::move(t->right);
    t->right = std::move(p->left);
    pull(*t);
    p->left = std::move(t);
    pull(*p);
    return p;
  }
  static Tree balance(Tree t) {
    if (height(t->left)>height(t->right)+1) {
      if (height(t->left->right)>height(t->left->left))
        t->left = rotateLeft(std::move(t->left));
      return rotateRight(std::move(t));
    }
    if (height(t->right)>height(t->left)+1) {
      if (height(t->right->left)>height(t->right->right))
        t->right = rotateRight(std::move(t->right));
      return rotateLeft(std::move(t));
    }
    pull(*t);
    return t;
  }
  // Descend only the taller spine until the pivot can join two subtrees
  // directly. The height can increase by at most one on return.
  static Tree bridge(Tree left, Tree pivot, Tree right) {
    if (height(left)>height(right)+1) {
      left->right=bridge(std::move(left->right),std::move(pivot),std::move(right));
      return balance(std::move(left));
    }
    if (height(right)>height(left)+1) {
      right->left=bridge(std::move(left),std::move(pivot),std::move(right->left));
      return balance(std::move(right));
    }
    pivot->left=std::move(left);
    pivot->right=std::move(right);
    pull(*pivot);
    return pivot;
  }
  static Tree detachLast(Tree &t) {
    if (!t->right) {
      auto pivot=std::move(t);
      t=std::move(pivot->left);
      return pivot;
    }
    auto pivot=detachLast(t->right);
    t=balance(std::move(t));
    return pivot;
  }
  static Tree join(Tree a, Tree b) {
    if (!a) return b;
    if (!b) return a;
    auto pivot=detachLast(a);
    return bridge(std::move(a),std::move(pivot),std::move(b));
  }
  static std::pair<Tree,Tree> split(Tree t, int k) {
    if (k <= 0) return {nullptr, std::move(t)};
    if (k >= count(t)) return {std::move(t), nullptr};
    auto left=std::move(t->left), right=std::move(t->right);
    const int n=count(left);
    if (k <= n) {
      auto halves=split(std::move(left),k);
      return {std::move(halves.first),bridge(std::move(halves.second),std::move(t),std::move(right))};
    }
    auto halves=split(std::move(right),k-n-1);
    return {bridge(std::move(left),std::move(t),std::move(halves.first)),std::move(halves.second)};
  }
protected:
  // Recover old ranges before changing their rank. Only the outline
  // consumes the adjoining summaries. Do not query a suffix for other
  // clients. See formal/RankSplice.v for order and work bounds.
  struct Neighbours { Value prefix, suffix, firstAfter; };
  bool acceptsRanks(int at, int removed, std::int64_t inserted) const {
    return EditKernel::spliceable(count(tree),at,removed,inserted,(std::numeric_limits<int>::max)());
  }
  [[nodiscard]] bool spliceRanks(int at, int removed, Tree incoming, Value *previous = nullptr,
                                 Neighbours *neighbours = nullptr) {
    if (!acceptsRanks(at,removed,count(incoming))) return false;
    auto left = split(std::move(tree),at);
    auto right = split(std::move(left.second),removed);
    if (previous) *previous = sum(right.first);
    if (neighbours)
      *neighbours = {sum(left.first),sum(right.second),query(right.second,0,1)};
    tree = join(join(std::move(left.first),std::move(incoming)),std::move(right.second));
    return true;
  }
  // Consume the input generator in source order, once per fresh row.
  template<class Next> static Tree buildRange(int length, Next next) {
    if (length < 0) return {};
    auto build = [&](auto &&self, int n) -> Tree {
      if (!n) return {};
      auto left=self(self,n/2);
      auto node=std::make_unique<Node>(next());
      node->left=std::move(left);
      node->right=self(self,n-n/2-1);
      pull(*node);
      return node;
    };
    return build(build,length);
  }
  static Value query(const Tree &t, int a, int b) {
    if (!t || b <= a || b <= 0 || a >= t->size) return {};
    if (a <= 0 && b >= t->size) return t->total;
    const int n = count(t->left);
    return query(t->left, a, b) + (a <= n && n < b ? t->value : Value{}) +
           query(t->right, a-n-1, b-n-1);
  }

private:
  // The return bit describes the dependency of the subtree memo only.
  // Always install the new value and refresh aggregate counts. Topology
  // changes never use this shortcut (formal/PrefixPath.v, point_ok).
  static bool replaceAt(Tree &t, int index, const Value &value, Value *previous) {
    bool changed;
    const int middle = count(t->left);
    if (index == middle) {
      changed = !t->memo.equivalent(t->value, value);
      if (previous) *previous = std::move(t->value);
      t->value = value;
    } else if (index < middle) changed = replaceAt(t->left, index, value, previous);
    else changed = replaceAt(t->right, index-middle-1, value, previous);
    pull(*t, changed);
    return changed;
  }
protected:
  static bool modify(Tree &t, int index, const Value &value, Value *previous = nullptr) {
    if (!t || index < 0 || index >= t->size)
      return false;
    replaceAt(t, index, value, previous);
    return true;
  }
  // possible(total) must be exactly the disjunction of the individual
  // hits. Only the lower boundary and the first hit can cut a subtree.
  // formal/FenceLookup.v counts failed descents as well as successes.
  template<class Possible>
  static int firstMatching(const Tree &t, int start, int from, const Possible &possible) {
    if (!t || start+count(t)<=from || !possible(t->total)) return -1;
    const int n=start+count(t->left);
    if (from<n) {
      const int hit=firstMatching(t->left,start,from,possible);
      if (hit>=0) return hit;
    }
    if (from<=n && possible(t->value)) return n;
    return firstMatching(t->right,n+1,from,possible);
  }
  // Find the first element for which a monotone prefix predicate holds.
  template<class Reached> int lowerBound(Reached reached) const {
    Value prefix;
    int rank = 0;
    for (auto *n = tree.get(); n;) {
      const auto throughLeft = prefix + sum(n->left);
      if (reached(throughLeft)) {
        n = n->left.get();
        continue;
      }
      rank += count(n->left);
      prefix = throughLeft + n->value;
      if (reached(prefix)) return rank;
      ++rank;
      n = n->right.get();
    }
    return -1;
  }
};
} // namespace Logical
