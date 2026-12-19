#include "tests/probe.h"

namespace recursive_delete_probe {
static void check(bool ok, const char *why) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", why);
    std::exit(1);
  }
}
static void removeTree(QTreeWidget *view, int answers, int first, int second) {
  QAction *del = nullptr;
  for (auto *a : view->actions())
    if (a->text() == "递归删除…")
      del = a;
  check(del && del->isEnabled(), "recursive action");
  int count = 0;
  QTimer timer;
  QObject::connect(&timer, &QTimer::timeout, [&] {
    auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
    check(box && count < 2 && box->defaultButton() == box->button(QMessageBox::No), "safe default");
    if (count == 0)
      check(box->text().contains(QString("%1 个一级词条、%2 个二级词条").arg(first).arg(second)),
            "scope includes detached entries");
    else
      check(box->windowTitle() == "再次确认删除", "second confirmation");
    box->button(++count <= answers ? QMessageBox::Yes : QMessageBox::No)->click();
  });
  timer.start(10);
  del->trigger();
  timer.stop();
  check(count == qMin(answers + 1, 2), "exact confirmation count");
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  Tree *tree = nullptr;
  Branch *branch = nullptr;
  auto setup = [&](NotebookWindow &d) {
    check(d.start(), "start");
    d.show();
    app.processEvents();
    for (auto *w : d.findChildren<QTreeWidget *>()) {
      if (auto *t = dynamic_cast<Tree *>(w))
        tree = t;
      if (auto *b = dynamic_cast<Branch *>(w))
        branch = b;
    }
    check(tree && branch, "both columns");
  };
  {
    NotebookWindow d(data.path());
    setup(d);
    auto *keep = tree->currentItem();
    keep->setText(0, "保留");
    auto *book = new Entry(keep, "删除整本");
    auto *part = new Entry(book, "私密");
    part->setData(0, Private, true);
    auto *other = new Entry(nullptr, "保留章节");
    branch->appendEntry(keep, other);
    auto *one = new Entry(nullptr, "第一章");
    auto *two = new Entry(nullptr, "第二章");
    branch->appendEntry(book, one);
    branch->appendEntry(book, new Entry(nullptr, "小节"), one);
    branch->appendEntry(book, two);
    branch->appendEntry(part, new Entry(nullptr, "嵌套章节"));
    tree->setCurrentItem(book);
    branch->selectItem(one);
    auto *page = d.findChild<QTextEdit *>();
    page->insertPlainText("尚未保存");
    for (int n : {0, 1}) {
      removeTree(branch, n, 0, 2);
      check(page->toPlainText() == "尚未保存" && branch->current() == one && one->childCount() == 1,
            "cancel keeps editing");
    }
    removeTree(branch, 2, 0, 2);
    check(branch->current() == two && branch->entries(book).size() == 1,
          "remove only selected branch");
    for (auto *a : tree->actions())
      if (a->text() == "递归删除…")
        a->trigger();
    check(part->isHidden() && book->childCount() == 1, "cannot delete unseen descendants");
    for (auto *a : d.findChildren<QAction *>())
      if (a->text() == "私密视图")
        a->setChecked(true);
    removeTree(tree, 1, 2, 2);
    check(tree->currentItem() == book && part->parent() == book, "cancel leaves descendants");
    removeTree(tree, 2, 2, 2);
    int count = 0;
    branch->forEachEntry([&](Item *entry) {
      ++count;
      check(entry == other, "no dangling owner");
    });
    check(count == 1 && keep->childCount() == 0 && tree->currentItem() == keep &&
              branch->owner() == keep,
          "parent selected and surviving branch intact");
    check(d.close(), "save");
  }
  {
    NotebookWindow d(data.path());
    setup(d);
    auto *root = tree->entryAt(0);
    check(tree->entryCount() == 1 && root->childCount() == 0 && root->text(0) == "保留" &&
              branch->entries(root).size() == 1,
          "survives restart");
    tree->setCurrentItem(root);
    removeTree(tree, 2, 1, 1);
    check(!tree->entryCount() && tree->topLevelItem(0)==tree->recentPage && !branch->owner() &&
              !d.findChild<QTextEdit *>()->isEnabled(),
          "last item clears editor");
    check(d.close(), "close empty dictionary");
  }
  return 0;
}
} // namespace recursive_delete_probe
