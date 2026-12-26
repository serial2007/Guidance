#pragma once
#include <cstdint>
#include <vector>
#include <utility>
#include <memory>
#include <type_traits>

namespace Logical {
// An implicit treap by paragraph rank. A paste replaces one subtree
// without shifting subsequent keys. Raw payloads need only subtree sizes.
template<class Value, bool Aggregate = true> class RankTree {
protected:
  struct Node;
  using Tree = std::unique_ptr<Node>;
  struct Node {
    Tree left, right;
    struct Empty {};
    Value value;
    std::conditional_t<Aggregate, Value, Empty> total;
    std::uint32_t priority;
    int size = 1;
    Node(Value s, std::uint32_t p) : value(std::move(s)), priority(p) {
      if constexpr (Aggregate) total = value;
    }
  };
  Tree tree;
  std::uint32_t seed = 0x59aca341;
  static int count(const Tree &t) { return t ? t->size : 0; }
  static Value sum(const Tree &t) { return t ? t->total : Value{}; }
  static void pull(Node &n) {
    n.size = count(n.left)+1+count(n.right);
    if constexpr (Aggregate) n.total = sum(n.left) + n.value + sum(n.right);
  }
  static Tree join(Tree a, Tree b) {
    if (!a) return b;
    if (!b) return a;
    if (a->priority < b->priority) {
      a->right = join(std::move(a->right), std::move(b));
      pull(*a);
      return a;
    }
    b->left = join(std::move(a), std::move(b->left));
    pull(*b);
    return b;
  }
  static std::pair<Tree,Tree> split(Tree t, int k) {
    if (k <= 0) return {nullptr, std::move(t)};
    if (k >= count(t)) return {std::move(t), nullptr};
    const int n = count(t->left);
    if (k <= n) {
      auto halves = split(std::move(t->left), k);
      t->left = std::move(halves.second);
      pull(*t);
      return {std::move(halves.first), std::move(t)};
    }
    auto halves = split(std::move(t->right), k-n-1);
    t->right = std::move(halves.first);
    pull(*t);
    return {std::move(t), std::move(halves.second)};
  }
  // Cartesian tree construction. Each inserted node enters and leaves
  // the right spine at most once, including a single 100k-line paste.
  template<class Next> Tree buildRange(int length, Next next) {
    Tree root;
    std::vector<Node *> spine;
    auto finish = [&] { pull(*spine.back()); spine.pop_back(); };
    for (int i = 0; i < length; ++i) {
      seed ^= seed << 13;
      seed ^= seed >> 17;
      seed ^= seed << 5;
      auto n = std::make_unique<Node>(next(), seed);
      while (!spine.empty() && spine.back()->priority > seed)
        finish();
      auto &slot = spine.empty() ? root : spine.back()->right;
      n->left = std::move(slot);
      spine.push_back(n.get());
      slot = std::move(n);
    }
    while (!spine.empty())
      finish();
    return root;
  }
  static Value query(const Tree &t, int a, int b) {
    if (!t || b <= a || b <= 0 || a >= t->size) return {};
    if (a <= 0 && b >= t->size) return t->total;
    const int n = count(t->left);
    return query(t->left, a, b) + (a <= n && n < b ? t->value : Value{}) +
           query(t->right, a-n-1, b-n-1);
  }

  static bool modify(Tree &t, int index, const Value &value) {
    if (!t || index < 0 || index >= t->size)
      return false;
    const int middle = count(t->left);
    if (index == middle) t->value = value;
    else if (index < middle) modify(t->left, index, value);
    else modify(t->right, index-middle-1, value);
    pull(*t);
    return true;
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
