#include "tests/probe.h"

namespace private_view_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("FAIL %s", message);
}
template<class T> static T *view(NotebookWindow &window) {
  for (auto *widget : window.findChildren<QWidget *>())
    if (auto *v = dynamic_cast<T *>(widget))
      return v;
  qFatal("missing widget");
  Q_UNREACHABLE();
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  NotebookWindow window(dir.path());
  check(window.start(), "start");
  window.show();
  app.processEvents();
  auto *tree = view<Tree>(window);
  auto *branch = view<Branch>(window);
  auto *editor = view<Editor>(window);
  auto *page = view<WritingPage>(window);
  auto *privacy = editor->fileActions().privateView;
  auto *owner = tree->currentItem();
  auto *other = new Entry(tree->invisibleRootItem(), "Other");
  auto *folder = new Entry(nullptr, "HiddenFolder");
  auto *note = new Entry(nullptr, "HiddenNote");
  folder->setData(0, Private, true);
  note->setData(0, Body, "private body");
  branch->appendEntry(owner, folder);
  branch->appendEntry(owner, note, folder);
  page->insertPlainText("public body");
  editor->fileActions().save->trigger();
  const auto file = note->data(0, EntryFile).toString();
  const auto rel = QDir(editor->assetDirectory()).relativeFilePath(dir.filePath(file));
  check(!rel.isEmpty() && folder->isHidden() && note->isHidden(), "hide second-column subtree");
  tree->setCurrentItem(other);
  tree->setCurrentItem(owner);
  branch->selectItem(note);
  check(!branch->current() && folder->isHidden() && note->isHidden() && page->toPlainText() == "public body",
        "reattaching a branch keeps it hidden and unselectable");
  editor->activateLink(rel + "#intro");
  check(!branch->current() && editor->linkLocation(rel).isEmpty(), "blocked link and hover path");
  {
    NotebookWindow direct(dir.path(), dir.filePath(file));
    check(!direct.start(), "direct file open checks inherited privacy even before notebook load");
  }
  privacy->trigger();
  check(!folder->isHidden() && !note->isHidden(), "enable private rows");
  editor->activateLink(rel);
  check(branch->current() == note && page->toPlainText() == "private body", "private link enabled");
  tree->setCurrentItem(other);
  NotebookWindow reader(dir.path());
  check(reader.start(static_cast<Entry *>(note)->sourcePath), "private view inherited by new window");
  reader.show();
  auto *readerEditor = view<Editor>(reader);
  auto *readerPage = view<WritingPage>(reader);
  check(readerEditor->fileActions().privateView->isChecked() && !readerPage->isReadOnly(),
        "new window opens private entry for editing");
  readerPage->moveCursor(QTextCursor::End);
  readerPage->insertPlainText(" pending");
  privacy->trigger();
  check(!readerEditor->fileActions().privateView->isChecked() &&
        view<Tree>(reader)->currentItem() == view<Tree>(reader)->recentPage &&
        !readerPage->toPlainText().contains("private body") && !readerPage->toPlainText().contains("HiddenNote"),
        "exit in another window hides private text and titles");
  for (auto *action : window.findChildren<QAction *>())
    if (action->text() == "上一个界面")
      action->trigger();
  check(tree->currentItem() == owner && !branch->current() && page->toPlainText() == "public body",
        "back skips private history and still visits public page");
  readerEditor->fileActions().privateView->trigger();
  check(privacy->isChecked(), "toggle synchronized back to first window");
  view<Tree>(reader)->setCurrentItem(view<Tree>(reader)->findItems(owner->text(0), Qt::MatchExactly).first());
  readerEditor->activateLink(rel);
  check(readerPage->toPlainText() == "private body pending", "private edits survive hiding");
  check(reader.close(), "save pending private edit");
  NotebookWindow direct(dir.path(), dir.filePath(file));
  check(direct.start() && view<WritingPage>(direct)->toPlainText().contains("pending"), "private file while enabled");
  direct.show();
  privacy->trigger();
  check(!view<WritingPage>(direct)->toPlainText().contains("private body") &&
        !direct.windowTitle().contains("HiddenNote"), "hide standalone private file");
  QString error;
  const auto archive = dir.filePath("public.zip");
  check(window.exportArchive(archive, nullptr, error), "export visible entries");
  QTemporaryDir copy;
  NotebookWindow imported(copy.path());
  check(imported.start() && imported.importArchive(archive, nullptr, error), "read public archive");
  int count = 0;
  view<Branch>(imported)->forEachEntry([&](Item *) { ++count; });
  check(count == 0 && view<Tree>(imported)->entryCount() == 3, "public export omits private branches");
  return 0;
}
} // namespace private_view_probe
