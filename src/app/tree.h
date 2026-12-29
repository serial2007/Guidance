#pragma once
#include "editor/undohistory.h"
#include "storage/mdstore.h"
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
enum { Body = Qt::UserRole, Pinyin, Rich, EntryFile, EntryTitle, Private, Owner, Dirty, LineEnding, EntryBom, EntryReadOnly, Mount, OriginDirectory };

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

inline QString childTitle(Item *parent, const QString &title, const Item *except = nullptr) {
  QSet<QString> used;
  for (int i = 0; i < parent->childCount(); ++i)
    if (parent->child(i) != except)
      used.insert(MdStore::titleKey(parent->child(i)->text(0)));
  return MdStore::availableTitle(title, used);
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
  std::optional<SessionCache::Text> coldBody, coldRich;
  bool visiting = false;
  // A detached branch can disappear without a model notification.
  // The inactive queue keeps only a weak ticket, never a dangling Item*.
  std::shared_ptr<Entry *> ticket;

public:
  std::unique_ptr<EntryHistory> history;
  QString sourcePath;
  bool bodyDirty = false;
  bool externalConflict = false;
  std::optional<SourceEdit::Version> pendingVersion;
  std::weak_ptr<Entry *> inactiveTicket() {
    if (!ticket) ticket = std::make_shared<Entry *>(this);
    return ticket;
  }
  void visit() { visiting = true; }
  qint64 inactiveBytes() const {
    SessionCache::Usage usage;
    if (coldBody) coldBody->measure(usage);
    else usage.add(Item::data(0,Body).toString());
    if (coldRich) coldRich->measure(usage);
    else usage.add(Item::data(0,Rich).toString());
    if (pendingVersion) pendingVersion->measure(usage);
    if (history) {
      history->sourceText.measure(usage);
      history->body.measure(usage);
      history->source.measure(usage);
    }
    return usage.bytes;
  }
  void park() {
    const auto body = Item::data(0, Body).toString();
    const auto rich = Item::data(0, Rich).toString();
    SessionCache::Writer writer;
    auto nextVersion = pendingVersion;
    auto nextHistory = history ? std::make_unique<EntryHistory>(*history) : nullptr;
    auto packedBody = coldBody.value_or(SessionCache::Text(body));
    auto packedRich = coldRich.value_or(SessionCache::Text(rich));
    packedBody.park(writer);
    packedRich.park(writer);
    if (nextVersion) nextVersion->park(writer);
    if (nextHistory) nextHistory->park(writer);
    // A missing, full or unwritable cache never consumes the original.
    if (!writer.seal()) return;
    QSignalBlocker block(treeWidget());
    visiting = false;
    if (coldBody || !body.isEmpty()) {
      coldBody = std::move(packedBody);
      Item::setData(0, Body, {});
    }
    if (coldRich || !rich.isEmpty()) {
      coldRich = std::move(packedRich);
      Item::setData(0, Rich, {});
    }
    pendingVersion = std::move(nextVersion);
    history = std::move(nextHistory);
  }
  QString recentKey;
  enum { RecentPage = Item::UserType };
  Entry(Item *parent, const QString &title, int type = Item::Type,
        const QString &savedPath = {}) : Item(parent, type),
      sourcePath(savedPath) {
    setText(0, title);
    setFlags(type == RecentPage ? Qt::ItemIsEnabled | Qt::ItemIsSelectable : flags() | Qt::ItemIsEditable);
  }
  void setData(int column, int role, const QVariant &value) override {
    if (column == 0 && (role == Qt::EditRole || role == Qt::DisplayRole)) {
      if (treeWidget() && type() != RecentPage) {
        auto *root = parent() ? parent() : treeWidget()->invisibleRootItem();
        const auto proposed = MdStore::documentName(value.toString().trimmed());
        const auto name = childTitle(root, proposed, this);
        if (!proposed.isEmpty() && proposed != name && !text(0).isEmpty()) {
          QToolTip::showText(treeWidget()->mapToGlobal(treeWidget()->visualItemRect(this).center()),
                             "同一层级已有此名称，请换一个名字。", treeWidget());
          return;
        }
        sortKey.clear();
        Item::setData(column, role, name);
        return;
      }
      sortKey.clear();
      Item::setData(column, role, MdStore::documentName(value.toString()));
      return;
    }
    if (column == 0 && role == Body) coldBody.reset();
    if (column == 0 && role == Rich) coldRich.reset();
    Item::setData(column, role, value);
  }
  QVariant data(int column, int role) const override {
    if (column == 0 && role == Body && coldBody) return visiting ? coldBody->get() : coldBody->copy();
    if (column == 0 && role == Rich && coldRich) return visiting ? coldRich->get() : coldRich->copy();
    if (column == 0 && role == Qt::ToolTipRole) {
      const auto title = text(0);
      return Qt::mightBeRichText(title) ? Qt::convertFromPlainText(title) : title;
    }
    if (role != Pinyin)
      return Item::data(column, role);
    // File windows and manually ordered second-level entries need no ICU.
    if (sortKey.isEmpty())
      sortKey = pronunciation(text(0));
    return sortKey;
  }
  bool operator<(const Item &other) const override {
    if (type() == RecentPage || other.type() == RecentPage)
      return type() == RecentPage && other.type() != RecentPage;
    auto a = data(0, Pinyin).toString(), b = other.data(0, Pinyin).toString();
    return a == b ? text(0) < other.text(0) : a < b;
  }
};

class TitleDelegate : public QStyledItemDelegate {
  bool topPrefix;

public:
  explicit TitleDelegate(bool topPrefix, QObject *parent = nullptr)
      : QStyledItemDelegate(parent), topPrefix(topPrefix) {}
  static QString about(const QString &title) { return "关于 " + title + "……"; }
  static void draw(QPainter *painter, QStyleOptionViewItem option) {
    auto *style = option.widget->style();
    // Keep the same text inset even when the platform style elides or
    // highlights the current row. Let it paint the background and focus.
    const int inset = style->pixelMetric(QStyle::PM_FocusFrameHMargin, &option, option.widget) + 1;
    const auto area = option.rect.adjusted(inset, 0, -inset, 0);
    const auto label = option.fontMetrics.elidedText(option.text, Qt::ElideRight, area.width());
    option.text.clear();
    style->drawControl(QStyle::CE_ItemViewItem, &option, painter, option.widget);
    painter->save();
    painter->setFont(option.font);
    style->drawItemText(painter, area, Qt::AlignLeft | Qt::AlignVCenter | Qt::TextSingleLine,
                        option.palette, option.state & QStyle::State_Enabled, label,
                        option.state & QStyle::State_Selected ? QPalette::HighlightedText : QPalette::Text);
    painter->restore();
  }
  void paint(QPainter *painter, const QStyleOptionViewItem &option,
             const QModelIndex &index) const override {
    auto row = option;
    initStyleOption(&row, index);
    draw(painter, row);
  }
  void initStyleOption(QStyleOptionViewItem *option,
                       const QModelIndex &index) const override {
    QStyledItemDelegate::initStyleOption(option, index);
    if (option->text.isEmpty())
      option->text = "未命名";
    if (topPrefix)
      option->text = about(option->text);
    if (index.data(Dirty).toBool())
      option->text += "*";
  }
};

class Tree : public QTreeWidget {
public:
  Entry *const recentPage = new Entry(nullptr, "最近的文件", Entry::RecentPage);
  Tree() {
    addTopLevelItem(recentPage);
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
  // Row zero participates in selection and scrolling, but never in storage.
  int entryCount() const { return topLevelItemCount() - 1; }
  Item *entryAt(int i) const { return topLevelItem(i + 1); }
  Item *currentEntry() const { return currentItem() == recentPage ? nullptr : currentItem(); }
  void clearEntries() {
    setCurrentItem(nullptr);
    while (entryCount())
      delete takeTopLevelItem(entryCount());
  }
  void forEachEntry(const std::function<void(Item *)> &fn) {
    for (QTreeWidgetItemIterator it(this); *it; ++it)
      if (*it != recentPage)
        fn(*it);
  }
  static bool isPrivate(const Item *item) {
    return item && item->data(0, Private).toBool();
  }
  static const Item *readOnlyRoot(const Item *item) {
    for (auto *p = item; p; p = p->parent() ? p->parent() : itemOwner(p))
      if (p->data(0, EntryReadOnly).toBool())
        return p;
    return nullptr;
  }
  static const Item *privateRoot(const Item *item) {
    const Item *root = nullptr;
    for (auto *p = item; p; p = p->parent() ? p->parent() : itemOwner(p))
      if (isPrivate(p))
        root = p;
    return root;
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
    for (int i = 0; i < entryCount(); ++i) {
      auto *item = entryAt(i);
      if (item->isHidden() || !item->data(0, Pinyin).toString().startsWith(letter))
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
  void appendNew(Item *owner, Item *entry, Item *parentEntry = nullptr) {
    if (parentEntry)
      entry->setText(0, childTitle(parentEntry, entry->text(0)));
    else {
      QSet<QString> used;
      for (auto *item : entries(owner))
        used.insert(MdStore::titleKey(item->text(0)));
      entry->setText(0, MdStore::availableTitle(entry->text(0), used));
    }
    appendEntry(owner, entry, parentEntry);
  }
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
    invisibleRootItem()->takeChildren();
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
    invisibleRootItem()->takeChildren();
    shownOwner = item;
    if (item)
      addTopLevelItems(storedEntries.value(item));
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
    if (Tree::readOnlyRoot(item) || Tree::readOnlyRoot(parentItem) ||
        !subtreeFits(item, seen.size() + 1)) {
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
    if (oldParent == parentItem && row == oldIndex) {
      event->ignore();
      return;
    }
    if (oldParent != parentItem &&
        childTitle(parentItem ? parentItem : invisibleRootItem(), item->text(0)) != item->text(0)) {
      QToolTip::showText(viewport()->mapToGlobal(pos), "目标已有同名词条，请先重命名。", this);
      event->ignore();
      return;
    }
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
  int visibleRows() const {
    const int capacity = height() / (fontMetrics().capHeight() + 5);
    const int count = letters.size();
    return capacity >= count ? count : qBound(2, capacity, (count + 1) / 2);
  }
  void choose(int y) {
    if (!height())
      return;
    // Interpolate between the centers of A and #, including omitted letters.
    const int rows = visibleRows(), last = letters.size() - 1;
    const qreal row = y * qreal(rows) / height() - .5;
    const int index = qBound(0, qRound(row * last / (rows - 1)), last);
    if (index == active)
      return;
    active = index;
    tree->jump(letters.at(index) == '#' ? QChar('~') : letters.at(index));
    update();
  }

public:
  explicit Alphabet(Tree *t) : tree(t) {
    setFixedWidth(fontMetrics().horizontalAdvance('W') + 12);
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
    const int rows = visibleRows(), last = letters.size() - 1;
    const qreal pitch = height() / qreal(rows);
    if (pitch < fontMetrics().capHeight() + 2) {
      auto smaller = font();
      smaller.setPixelSize(qMax(1, int(pitch)));
      p.setFont(smaller);
    }
    int highlighted = -1;
    if (active == 0 || active == last)
      highlighted = active == 0 ? 0 : rows - 1;
    else if (active > 0 && rows > 2)
      highlighted = qBound(1, qRound(active * qreal(rows - 1) / last), rows - 2);
    for (int row = 0; row < rows; ++row) {
      const bool selected = row == highlighted;
      const int index = selected ? active : qRound(row * qreal(last) / (rows - 1));
      QRectF cell(0, row * pitch, width(), pitch);
      if (selected)
        p.fillRect(cell, palette().highlight());
      p.setPen(selected ? palette().highlightedText().color() : palette().windowText().color());
      p.drawText(cell, Qt::AlignCenter, letters.mid(index, 1));
    }
  }
};
