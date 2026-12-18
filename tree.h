#pragma once
#include "undohistory.h"
#include <QtWidgets>
#include <memory>
#include <unicode/translit.h>

using Item = QTreeWidgetItem;
inline constexpr int MaxTreeDepth = 64;
inline constexpr int MaxNodes = 100000;

inline bool subtreeFits(const Item *item, int depth) {
  if (depth > MaxTreeDepth)
    return false;
  for (int i = 0; i < item->childCount(); ++i)
    if (!subtreeFits(item->child(i), depth + 1))
      return false;
  return true;
}
enum { Body = Qt::UserRole, Pinyin, Rich, EntryFile, EntryTitle, Private, Owner, Dirty, LineEnding, EntryBom };

inline void setItemOwner(Item *item, Item *owner) {
  if (!item)
    return;
  if (owner)
    item->setData(0, Owner, QVariant::fromValue<quintptr>(
                                     reinterpret_cast<quintptr>(owner)));
  else
    item->setData(0, Owner, QVariant());
}
inline Item *itemOwner(const Item *item) {
  if (!item)
    return nullptr;
  const QVariant value = item->data(0, Owner);
  if (!value.isValid())
    return nullptr;
  return reinterpret_cast<Item *>(value.value<quintptr>());
}
inline bool isSecondLevel(const Item *item) {
  return item && item->data(0, Owner).isValid();
}

inline const icu::Transliterator &pinyinConverter() {
  static const auto converter = [] {
    UErrorCode status = U_ZERO_ERROR;
    auto result = std::unique_ptr<icu::Transliterator>(
        icu::Transliterator::createInstance("Han-Latin; Latin-ASCII; Upper",
                                            UTRANS_FORWARD, status));
    if (U_FAILURE(status))
      qFatal("ICU Han-Latin unavailable");
    return result;
  }();
  return *converter;
}

inline QString pronunciation(const QString &title) {
  const QString name = title.trimmed();
  icu::UnicodeString str(name.utf16(), name.size());
  pinyinConverter().transliterate(str);
  QString key = QString::fromUtf16(str.getBuffer(), str.length()).simplified();
  if (key.isEmpty() || key.front() < 'A' || key.front() > 'Z')
    key.prepend('~');
  return key;
}

class Entry : public Item {
  mutable QString sortKey;

public:
  std::unique_ptr<EntryHistory> history;
  QString recentKey;
  Entry(Item *parent, const QString &title) : Item(parent) {
    setText(0, title);
    setFlags(flags() | Qt::ItemIsEditable);
  }
  void setData(int column, int role, const QVariant &value) override {
    if (role == Qt::EditRole || role == Qt::DisplayRole)
      sortKey.clear();
    Item::setData(column, role, value);
  }
  QVariant data(int column, int role) const override {
    if (role != Pinyin)
      return Item::data(column, role);
    // The pinned header, file windows and manually ordered second-level
    // entries never need to initialize ICU or transliterate their titles.
    if (sortKey.isEmpty())
      sortKey = pronunciation(text(0));
    return sortKey;
  }
  bool operator<(const Item &other) const override {
    auto a = data(0, Pinyin).toString(), b = other.data(0, Pinyin).toString();
    return a == b ? text(0) < other.text(0) : a < b;
  }
};

class TitleDelegate : public QStyledItemDelegate {
  bool topPrefix;

public:
  explicit TitleDelegate(bool topPrefix, QObject *parent = nullptr)
      : QStyledItemDelegate(parent), topPrefix(topPrefix) {}
  void initStyleOption(QStyleOptionViewItem *option,
                       const QModelIndex &index) const override {
    QStyledItemDelegate::initStyleOption(option, index);
    if (option->text.isEmpty())
      option->text = "未命名";
    if (topPrefix)
      option->text = "关于 " + option->text + "......";
    if (index.data(Dirty).toBool())
      option->text += "*";
  }
};

class Tree : public QTreeWidget {
  class PinnedHeader : public QHeaderView {
    QTreeWidget *tree;
  public:
    bool selected = false;
    explicit PinnedHeader(QTreeWidget *tree)
        : QHeaderView(Qt::Horizontal, tree), tree(tree) {
      setStretchLastSection(true);
    }
  protected:
    void paintSection(QPainter *painter, const QRect &rect, int column) const override {
      // Give the style the same item rectangle and font as the first-level rows.
      QStyleOptionViewItem option;
      option.initFrom(tree);
      option.widget = tree;
      option.font = tree->font();
      option.rect = rect.adjusted(tree->indentation(), 0, 0, 0);
      option.displayAlignment = Qt::AlignLeft | Qt::AlignVCenter;
      option.features = QStyleOptionViewItem::HasDisplay;
      option.text = tree->headerItem()->text(column);
      option.state.setFlag(QStyle::State_HasFocus, false);
      option.state.setFlag(QStyle::State_Selected, selected);
      option.showDecorationSelected = true;
      painter->save();
      painter->setFont(option.font);
      painter->fillRect(rect, selected ? option.palette.highlight() : option.palette.base());
      tree->style()->drawControl(QStyle::CE_ItemViewItem, &option, painter, tree);
      painter->restore();
    }
  };
  PinnedHeader *pinned = nullptr;
public:
  Tree() {
    setHeaderHidden(true);
    setRootIsDecorated(true);
    setItemsExpandable(true);
    setIndentation(14);
    setItemDelegate(new TitleDelegate(true,this));
    setEditTriggers(DoubleClicked | EditKeyPressed);
    setExpandsOnDoubleClick(false);
    connect(itemDelegate(), &QAbstractItemDelegate::commitData, this,
            [this] { QTimer::singleShot(0, this, [this] { sortAbout(); }); });
  }
  void sortAbout() { invisibleRootItem()->sortChildren(0, Qt::AscendingOrder); }
  // The header owns the pinned entry. It stays visible while scrolling and
  // is outside both the sortable tree and the set of possible parents.
  void pin(Entry *entry) {
    entry->setFlags(Qt::ItemIsEnabled);
    pinned = new PinnedHeader(this);
    setHeader(pinned);
    setHeaderItem(entry);
    setHeaderHidden(false);
    header()->setSectionsClickable(true);
    header()->setSectionsMovable(false);
    header()->setSectionResizeMode(QHeaderView::Fixed);
    header()->setDefaultAlignment(Qt::AlignLeft | Qt::AlignVCenter);
    header()->setFixedHeight(fontMetrics().height() + 5);
    highlightPinned(false);
  }
  void highlightPinned(bool active) {
    if (pinned) {
      pinned->selected = active;
      pinned->viewport()->update();
    }
  }
  static bool isPrivate(const Item *item) {
    return item && item->data(0, Private).toBool();
  }
  static void expandPublicItems(QTreeWidget *view) {
    QList<Item *> stack;
    for (int i = view->topLevelItemCount() - 1; i >= 0; --i)
      stack.append(view->topLevelItem(i));
    QSet<Item *> seen;
    while (!stack.isEmpty()) {
      Item *item = stack.takeLast();
      if (!item || seen.contains(item) || isPrivate(item))
        continue;
      seen.insert(item);
      item->setExpanded(true);
      for (int i = item->childCount() - 1; i >= 0; --i)
        stack.append(item->child(i));
    }
  }
  void expandAllExceptPrivate() { expandPublicItems(this); }
  void jump(QChar letter) {
    for (int i = 0; i < topLevelItemCount(); ++i) {
      auto *item = topLevelItem(i);
      if (!item->data(0, Pinyin).toString().startsWith(letter))
        continue;
      setCurrentItem(item);
      scrollToItem(item, PositionAtTop);
      return;
    }
  }
};

// The second column displays the second-level entry tree attached to the
// selected first-level tree node. Each first-level node owns its own tree.
class Branch : public QTreeWidget {
  QHash<Item *, QList<Item *>> storedEntries;
  Item *shownOwner = nullptr;

  void syncRootOrder() {
    if (!shownOwner)
      return;
    QList<Item *> order;
    for (int i = 0; i < topLevelItemCount(); ++i)
      order << static_cast<Item *>(topLevelItem(i));
    storedEntries[shownOwner] = order;
  }

public:
  std::function<void()> moved;
  explicit Branch(Tree *owner) {
    Q_UNUSED(owner);
    setHeaderHidden(true);
    setRootIsDecorated(true);
    setIndentation(14);
    setItemDelegate(new TitleDelegate(false, this));
    setEditTriggers(DoubleClicked | EditKeyPressed);
    setExpandsOnDoubleClick(false);
    setDragDropMode(InternalMove);
    setDefaultDropAction(Qt::MoveAction);
    setDropIndicatorShown(true);
    setEnabled(false);
  }
  ~Branch() override {
    // The widget owns only the visible roots. Other owners' trees are detached.
    for (auto it = storedEntries.cbegin(); it != storedEntries.cend(); ++it)
      if (it.key() != shownOwner)
        qDeleteAll(it.value());
  }
  Item *current() const { return static_cast<Item *>(currentItem()); }
  Item *owner() const { return shownOwner; }
  QList<Item *> entries(Item *owner) const { return storedEntries.value(owner); }
  void appendEntry(Item *owner, Item *entry, Item *parentEntry = nullptr) {
    if (!owner || !entry)
      return;
    setItemOwner(entry, owner);
    if (parentEntry) {
      parentEntry->addChild(entry);
      if (shownOwner == owner)
        expandItem(parentEntry);
      return;
    }
    storedEntries[owner].append(entry);
    if (owner == shownOwner)
      addTopLevelItem(entry);
  }
  Item *takeEntry(Item *owner, Item *entry) {
    if (!owner || !entry)
      return nullptr;
    Item *parentEntry = entry->parent();
    if (parentEntry) {
      const int index = parentEntry->indexOfChild(entry);
      if (index >= 0)
        parentEntry->takeChild(index);
    } else {
      if (storedEntries.contains(owner))
        storedEntries[owner].removeAll(entry);
      if (owner == shownOwner) {
        const int index = indexOfTopLevelItem(entry);
        if (index >= 0)
          takeTopLevelItem(index);
      }
    }
    return entry;
  }
  void removeEntry(Item *owner, Item *entry) {
    if (!owner || !entry)
      return;
    takeEntry(owner, entry);
    delete entry;
  }
  QList<Item *> takeEntries(Item *owner) {
    if (!owner)
      return {};
    if (shownOwner == owner)
      showOwner(nullptr);
    return storedEntries.take(owner);
  }
  void removeOwner(Item *owner) { qDeleteAll(takeEntries(owner)); }
  void clearAll() {
    QSignalBlocker block(this);
    while (topLevelItemCount() > 0)
      takeTopLevelItem(0);
    for (auto it = storedEntries.begin(); it != storedEntries.end(); ++it)
      qDeleteAll(it.value());
    storedEntries.clear();
    shownOwner = nullptr;
    clearSelection();
    setCurrentItem(nullptr);
    setEnabled(false);
  }
  void forEachEntry(const std::function<void(Item *)> &fn) const {
    QList<Item *> stack;
    for (auto it = storedEntries.cbegin(); it != storedEntries.cend(); ++it)
      for (Item *entry : it.value())
        if (entry)
          stack.append(entry);
    QSet<Item *> seen;
    while (!stack.isEmpty()) {
      Item *item = stack.takeLast();
      if (!item || seen.contains(item))
        continue;
      seen.insert(item);
      fn(item);
      for (int i = item->childCount() - 1; i >= 0; --i)
        stack.append(item->child(i));
    }
  }
  void showOwner(Item *item) {
    QSignalBlocker block(this);
    while (topLevelItemCount() > 0)
      takeTopLevelItem(0);
    shownOwner = item;
    if (item) {
      for (Item *entry : storedEntries.value(item))
        addTopLevelItem(entry);
    }
    clearSelection();
    setCurrentItem(nullptr);
    setEnabled(item != nullptr);
  }
  void selectItem(Item *item) {
    if (!item)
      return;
    setCurrentItem(item);
    scrollToItem(item);
  }
  void expandAllExceptPrivate() { Tree::expandPublicItems(this); }

protected:
  void dropEvent(QDropEvent *event) override {
    Item *item = current();
    if (event->source() != this || !item || !shownOwner) {
      event->ignore();
      return;
    }
    const QPoint pos = event->position().toPoint();
    Item *target = static_cast<Item *>(itemAt(pos));
    Item *parentItem = nullptr;
    int row = 0;
    const auto indicator = dropIndicatorPosition();
    if (target) {
      if (indicator == QAbstractItemView::OnItem) {
        parentItem = target;
      } else {
        parentItem = target->parent();
      }
    }
    QSet<Item *> seen;
    for (Item *p = parentItem; p && !seen.contains(p); p = p->parent()) {
      seen.insert(p);
      if (p == item) {
        event->ignore();
        return;
      }
    }
    if (!subtreeFits(item, seen.size() + 1)) {
      event->ignore();
      return;
    }
    if (parentItem)
      row = parentItem->childCount();
    if (target && indicator != QAbstractItemView::OnItem) {
      Item *tp = target->parent();
      row = (tp ? tp->indexOfChild(target)
                : indexOfTopLevelItem(target)) +
            (indicator == QAbstractItemView::BelowItem);
    }
    Item *oldParent = item->parent();
    const int oldIndex =
        oldParent ? oldParent->indexOfChild(item) : indexOfTopLevelItem(item);
    if (oldParent == parentItem && oldIndex < row)
      --row;
    QSignalBlocker block(this);
    if (oldParent)
      oldParent->takeChild(oldIndex);
    else
      takeTopLevelItem(oldIndex);
    if (parentItem)
      parentItem->insertChild(qBound(0, row, parentItem->childCount()), item);
    else
      insertTopLevelItem(qBound(0, row, topLevelItemCount()), item);
    syncRootOrder();
    setCurrentItem(item);
    block.unblock();
    event->setDropAction(Qt::IgnoreAction);
    event->accept();
    if (moved)
      moved();
  }
};

class Alphabet : public QWidget {
  Tree *tree;
  const QString letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZ#";
  int active = -1;
  void choose(int y) {
    int index = qBound(0, y * 27 / height(), 26);
    if (index == active)
      return;
    active = index;
    tree->jump(index == 26 ? QChar('~') : letters.at(index));
    update();
  }

public:
  explicit Alphabet(Tree *t) : tree(t) {
    setFixedWidth(fontMetrics().horizontalAdvance('W') + 12);
    setMinimumHeight(27 * 12);
    setCursor(Qt::PointingHandCursor);
  }
  void mousePressEvent(QMouseEvent *e) override { choose(e->position().y()); }
  void mouseMoveEvent(QMouseEvent *e) override { choose(e->position().y()); }
  void mouseReleaseEvent(QMouseEvent *) override {
    active = -1;
    update();
  }
  void paintEvent(QPaintEvent *) override {
    QPainter p(this);
    for (int i = 0; i < 27; ++i) {
      QRectF cell(0, i * height() / 27., width(), height() / 27.);
      if (i == active)
        p.fillRect(cell, palette().highlight());
      p.setPen(i == active ? palette().highlightedText().color() : QColor("#666666"));
      p.drawText(cell, Qt::AlignCenter, letters.mid(i, 1));
    }
  }
};
