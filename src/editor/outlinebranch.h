#pragma once
#include "editor/layouttrace.h"
#include <QTextCursor>
#include <QTreeWidget>

namespace Logical {
constexpr bool adopts(int parent, int child) {
  return parent > 0 && parent < child;
}
static_assert(adopts(1, 3) && !adopts(3, 3) && !adopts(3, 2) && !adopts(0, 1));

// A heading belongs to the closest earlier heading of a lower level.
// Its following siblings have non-increasing levels. Editing the heading
// can therefore change only a prefix of the following sibling groups.
class OutlineBranch final {
  struct Slot {
    QTreeWidgetItem *parent;
    int index;
  };
  QVector<Slot> path;
  QTreeWidgetItem *current = nullptr;
  static int level(const QTreeWidgetItem *item) {
    return item->data(0, Qt::UserRole+1).toInt();
  }
  Slot &place(int depth) {
    int i = path.size()-1;
    while (i && !adopts(level(path[i].parent), depth))
      --i;
    return path[i];
  }
  // Qt clears view state when an item changes parent. Remember only
  // expanded nodes in the subtrees actually being moved.
  QVector<QTreeWidgetItem *> expanded;
  void remember(QTreeWidgetItem *item) {
    if (item->isExpanded()) expanded.append(item);
    for (int i = 0; i < item->childCount(); ++i)
      remember(item->child(i));
  }
public:
  bool locate(QTreeWidgetItem *root, const QTextBlock &target) {
    for (auto *p = root; p;) {
      int a = 0, z = p->childCount();
      while (a < z) {
        const int mid = a+(z-a)/2;
        const auto cursor = p->child(mid)->data(0, Qt::UserRole).value<QTextCursor>();
        if (cursor.isNull() || cursor.document() != target.document()) return false;
        const int row = cursor.blockNumber();
        if (row == target.blockNumber()) current = p->child(mid);
        if (row < target.blockNumber()) a = mid+1;
        else z = mid;
      }
      path.append({p, a});
      p = a ? p->child(a-1) : nullptr;
    }
    if (!current) return true;
    const auto &slot = place(level(current));
    return slot.parent->child(slot.index) == current;
  }
  template<class Make, class Update>
  void splice(QTreeWidget &tree, int depth, bool defaultOpen, Make make, Update update) {
    const int prior = current ? level(current) : 0;
    if (LayoutTrace::current) ++LayoutTrace::current->outlinePatched;
    if (prior == depth) {
      if (current) update(current);
      return;
    }
    auto *selected = tree.currentItem();
    const bool created = !current;
    QList<QTreeWidgetItem *> following;
    const bool retained = prior && depth && place(prior).parent == place(depth).parent;
    if (retained) {
      // Changing levels within the same parent leaves all deeper children
      // intact. Locate the children that must move by their descending levels.
      ++place(prior).index;
      int a = 0, z = current->childCount();
      while (a < z) {
        const int mid = a+(z-a)/2;
        if (adopts(depth, level(current->child(mid)))) a = mid+1;
        else z = mid;
      }
      while (auto *branch = current->child(a)) {
        remember(branch);
        following.append(current->takeChild(a));
      }
    } else if (current) {
      remember(current);
      auto &slot = place(prior);
      slot.parent->takeChild(slot.index);
      following = current->takeChildren();
    }
    if (depth && (!prior || depth < prior)) {
      // Promotion may adopt subsequent branches, stopping at the first
      // equal or stronger heading. Never visit that heading's descendants.
      bool stop = false;
      for (int i = path.size()-1; i >= 0 && !stop; --i) {
        auto [parent, index] = path[i];
        while (auto *next = parent->child(index)) {
          if (!adopts(depth, level(next))) {
            stop = true;
            break;
          }
          remember(next);
          following.append(parent->takeChild(index));
        }
      }
    }
    if (depth) {
      if (!current) current = make();
      update(current);
      if (!retained) {
        auto &slot = place(depth);
        slot.parent->insertChild(slot.index++, current);
      }
    } else {
      if (selected == current) selected = nullptr;
      if (!expanded.isEmpty() && expanded.first() == current) expanded.removeFirst();
      delete current;
      current = nullptr;
    }
    for (auto *branch : following) {
      if (adopts(depth, level(branch))) {
        current->addChild(branch);
      } else {
        auto &slot = place(level(branch));
        slot.parent->insertChild(slot.index++, branch);
      }
    }
    for (auto *item : expanded)
      item->setExpanded(true);
    if (created && current)
      current->setExpanded(defaultOpen);
    if (selected && tree.currentItem() != selected)
      tree.setCurrentItem(selected);
  }
};
} // namespace Logical
