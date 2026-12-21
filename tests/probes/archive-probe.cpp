#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace archive_probe {
static void check(bool ok, QString message) {
  if (!ok) {
    std::cerr << "FAIL " << message.toStdString() << '\n';
    exit(1);
  }
}
static Tree *firstTree(NotebookWindow &d) {
  for (auto *w : d.findChildren<QTreeWidget *>())
    if (auto *t = dynamic_cast<Tree *>(w))
      return t;
  return nullptr;
}
static Branch *secondTree(NotebookWindow &d) {
  for (auto *w : d.findChildren<QTreeWidget *>())
    if (auto *t = dynamic_cast<Branch *>(w))
      return t;
  return nullptr;
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  const auto first = temp.filePath("一级 词条.zip");
  const auto second = temp.filePath("二级.zip");
  const auto all = temp.filePath("总词典.zip");
  const auto from = temp.filePath("from");
  const auto to = temp.filePath("to");
  QDir().mkpath(from + "/main/assets");
  QDir().mkpath(to + "/main/assets");
  QImage photo(100, 50, QImage::Format_RGB32);
  photo.fill(Qt::cyan);
  const QString asset = "/main/assets/中文 图片.png";
  check(photo.save(from + asset), "fixture image");
  check(photo.save(from + "/main/assets/unrelated.png"), "unrelated image");
  QString error;
  const QString content =
      "## 标题\r\n\r\n![图](assets/中文%20图片.png)\r\n\r\n末行";
  {
    dataDirectory() = from;
    NotebookWindow d(from);
    check(d.start(), "start source");
    for (auto *action : d.findChildren<QAction *>())
      if (action->text() == "私密视图")
        action->setChecked(true);
    d.show();
    app.processEvents();
    auto *tree = firstTree(d);
    auto *branch = secondTree(d);
    auto *root = tree->currentItem();
    root->setText(0, "主题");
    root->setData(0, Private, true);
    auto *nested = new Entry(root, "一级子项");
    auto *unrelated = new Entry(tree->invisibleRootItem(), "无关");
    unrelated->setData(0, Body, "仅总词典导出");
    auto *child = new Entry(nullptr, "二级");
    child->setData(0, Body, content);
    branch->appendEntry(root, child);
    auto *grand = new Entry(nullptr, "二级子项");
    grand->setData(
        0, Body,
        "带子项 "
        "`![](assets/missing.png)`\n\n```md\n![](assets/unrelated.png)\n```\n");
    branch->appendEntry(root, grand, child);
    auto *note = new Entry(nullptr, "分支");
    branch->appendEntry(nested, note);
    auto *page = d.findChild<QTextEdit *>();
    page->insertPlainText("未保存的正文");
    QApplication::clipboard()->setImage(photo);
    QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
    QApplication::clipboard()->setText("\n\n公式 $x^2$\n");
    QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
    check(d.exportArchive(first, root, error), error);
    check(d.exportArchive(second, child, error), error);
    check(d.exportArchive(all, nullptr, error), error);
    check(d.close(), "close source");
  }
  check(QDir(from).removeRecursively(), "independent from source");
  dataDirectory() = to;
  {
    NotebookWindow d(to);
    check(d.start(), "start destination");
    d.show();
    app.processEvents();
    auto *tree = firstTree(d);
    auto *branch = secondTree(d);
    auto *original = tree->currentItem();
    original->setText(0, "主题");
    auto *page = d.findChild<QTextEdit *>();
    page->insertPlainText("保留同名词条");
    QImage red = photo;
    red.fill(Qt::red);
    check(red.save(to + asset), "conflicting asset");
    check(!d.importArchive(first, nullptr, error) &&
              tree->entryCount() == 1 &&
              QImage(to + asset).pixelColor(0, 0) == Qt::red,
          "conflict is atomic");
    check(QFile::remove(to + asset), "clear conflict");
    check(d.importArchive(first, nullptr, error), error);
    auto *root = tree->currentItem();
    check(tree->entryCount() == 2 && root != original &&
              Tree::isPrivate(root) &&
              original->data(0, Body).toString().contains("保留同名词条"),
          "non-destructive merge");
    check(root->childCount() == 1 &&
              branch->entries(root->child(0)).size() == 1,
          "first-level subtree");
    check(page->toPlainText().contains("未保存的正文") &&
              page->toPlainText().count(QChar::ObjectReplacementCharacter) == 2,
          "rich content, image, formula");
    check(branch->entries(root).size() == 1 &&
              branch->entries(root).first()->childCount() == 1,
          "nested second-level entries");
    check(QImage(to + asset).convertToFormat(photo.format()) == photo &&
              !QFile::exists(to + "/main/assets/unrelated.png"),
          "only referenced assets restored");
    check(d.importArchive(second, original, error), error);
    auto *entry = branch->current();
    check(entry && itemOwner(entry) == original &&
              entry->data(0, Body).toString() == content &&
              entry->childCount() == 1 &&
              itemOwner(entry->child(0)) == original,
          "second-level import with CRLF");
    check(d.importArchive(second, entry, error), error);
    check(branch->current()->parent() == entry, "nested second destination");
    check(!d.importArchive(first, entry, error), "wrong destination rejected");
    check(d.importArchive(all, nullptr, error), error);
    check(tree->entryCount() == 4 &&
              tree->findItems("无关", Qt::MatchExactly).size() == 1,
          "entire dictionary merged");
    QFile bad(first);
    check(bad.resize(50), "truncate fixture");
    check(!d.importArchive(first, nullptr, error) &&
              tree->entryCount() == 4,
          "reject truncated archive");
    check(d.close(), "save merged dictionary");
  }
  {
    NotebookWindow d(to);
    check(d.start(), "restart");
    auto *t = firstTree(d);
    check(t->entryCount() == 4 &&
              t->findItems("主题", Qt::MatchExactly).size() == 1 &&
              t->findItems("主题 2", Qt::MatchExactly).size() == 1 &&
              t->findItems("主题 3", Qt::MatchExactly).size() == 1,
          "distinct import names persisted");
    QSet<QString> files;
    for (int i = 0; i < t->entryCount(); ++i)
      files.insert(t->entryAt(i)->data(0, EntryFile).toString());
    check(files.size() == 4, "unique entry files");
    check(d.close(), "close");
  }
  std::cerr << "ok\n";
  return 0;
}
} // namespace archive_probe
