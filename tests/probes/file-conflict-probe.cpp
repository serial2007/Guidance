#include "tests/probe.h"
#include <QtTest/QTest>

namespace file_conflict_probe {
static void require(bool ok, const char *message) {
  if (!ok)
    qFatal("file conflict: %s", message);
}
static void write(const QString &path, const QByteArray &bytes) {
  require(MdStore::writeBytes(path, bytes), "external atomic replacement");
}
static QByteArray read(const QString &path) {
  QByteArray bytes;
  require(MdStore::readBytes(path, bytes), "read file");
  return bytes;
}
static QAction *action(NotebookWindow &w, const QString &name) {
  for (auto *a : w.findChildren<QAction *>())
    if (a->text() == name)
      return a;
  qFatal("missing action %s", qPrintable(name));
  Q_UNREACHABLE();
}
static void answer(const QString &choice, std::function<void()> before = {}) {
  QTimer::singleShot(0, qApp, [choice, before] {
    auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
    require(box && box->windowTitle() == "文件冲突", "expected conflict prompt");
    require(box->defaultButton() && box->defaultButton()->text() == "取消", "unsafe default");
    if (before)
      before();
    for (auto *button : box->buttons())
      if (button->text() == choice && button->isEnabled()) {
        button->click();
        return;
      }
    qFatal("missing resolution %s", qPrintable(choice));
  });
}
static void reloadDistantParagraphs(const QDir &root) {
  constexpr int middle = 1024;
  QStringList rows{"First **old** paragraph"};
  for (int i = 1; i < 2 * middle; ++i)
    rows << QStringLiteral("Record %1 keeps this passage intact.").arg(i);
  rows << "Last paragraph";
  const auto path = root.filePath("long.md");
  const auto original = rows.join("\n\n");
  write(path, original.toUtf8());
  NotebookWindow w(root.path(), path);
  require(w.start(), "open long file");
  w.resize(1024, 680);
  w.show();
  qApp->processEvents();
  Editor *editor = nullptr;
  for (auto *widget : w.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(w.findChild<QTextEdit *>());
  auto *source = w.findChild<QMarkdownTextEdit *>();
  require(editor && page && source && !page->isReadOnly(), "editable file views");
  // Leave an old source document behind while the body is visible.
  editor->showSource(true);
  require(editor->inSource() && source->toPlainText() == original, "initial source");
  editor->showSource(false);
  qApp->processEvents();
  auto *doc = page->document();
  const auto untouched = doc->findBlockByNumber(middle);
  require(page->viewpoint().windowed() && untouched.text() == rows[middle], "long body fixture");
  QTextCursor cursor(untouched);
  cursor.setPosition(untouched.position()+6);
  cursor.setPosition(untouched.position(), QTextCursor::KeepAnchor);
  page->setTextCursor(cursor);
  page->alignToViewportTop(cursor, page->viewport()->height()/2);
  qApp->processEvents();
  const auto before = editor->viewPosition();
  const auto revision = untouched.revision();
  const QPointer<QAbstractTextDocumentLayout> layout = doc->documentLayout();
  require(before.top > 0 && before.anchor > before.position, "scrolled reverse selection");
  const auto oldLength = rows.first().size();
  rows.first() = "First **revised** paragraph";
  const auto delta = rows.first().size() - oldLength;
  rows.last() = "Updated final paragraph";
  {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    write(path, rows.join("\n\n").toUtf8());
    require(QTest::qWaitFor([&] { return page->document()->lastBlock().text() == rows.last(); }, 5500),
            "external update did not reach the body");
    qApp->processEvents();
    page->viewport()->grab();
    if (work.parse || work.clones || work.partitions || work.summaryRows > 16 || work.grids > 16)
      qFatal("file conflict: reloaded distant edits globally (parse %lld, clones %d, partitions %d, summaries %d, grids %d)",
             work.parse, work.clones, work.partitions, work.summaryRows, work.grids);
  }
  require(layout && doc == page->document() && doc->documentLayout() == layout &&
          page->viewpoint().windowed() && doc->blockCount() == rows.size() &&
          untouched == doc->findBlockByNumber(middle) && untouched.revision() == revision &&
          untouched.text() == rows[middle], "reload rebuilt an untouched paragraph or layout");
  require(doc->begin().text() == "First revised paragraph" && doc->find("revised").charFormat().fontWeight() >= QFont::Bold &&
          !editor->hasPendingEdits() && w.windowTitle() == "long.md - Guidance", "reloaded text, formatting or dirty state");
  const auto after = editor->viewPosition();
  require(after.anchor == before.anchor+delta && after.position == before.position+delta &&
          page->textCursor().selectedText() == "Record" && after.first == before.first+delta &&
          after.y == before.y && after.top == before.top, "reload moved selection or scroll position");
  editor->showSource(true);
  require(editor->inSource() && source->toPlainText() == rows.join("\n\n"), "stale source after external reload");
  editor->showSource(false);
  page->setTextCursor(QTextCursor(page->document()->findBlockByNumber(middle)));
  page->insertPlainText("Local ");
  rows[middle].prepend("Local ");
  action(w, "保存")->trigger();
  require(read(path) == rows.join("\n\n").toUtf8() && w.windowTitle() == "long.md - Guidance",
          "editing and saving lost an external change");
  require(w.close(), "close long file");
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir tmp;
  const QDir root(tmp.path());
  dataDirectory() = tmp.path();
  initializePreferences(preferences());
  preferences().setValue("autoSave", true);
  const auto file = root.filePath("note.md");
  write(file, "a");
  {
    NotebookWindow w(root.path(), file);
    require(w.start(), "open standalone");
    w.show();
    auto *page = w.findChild<QTextEdit *>();
    auto title = [&](const QString &mark) { return w.windowTitle() == "note.md" + mark + " - Guidance"; };
    require(title("") && !page->isReadOnly(), "clean title");
    NotebookWindow other(root.path(), file);
    require(other.start() && other.windowTitle() == "note.md (只读) - Guidance" &&
            other.findChild<QTextEdit *>()->isReadOnly(), "second Guidance window must remain read-only");
    require(other.close(), "close reader");
    write(file, "changed");
    require(QTest::qWaitFor([&] { return page->toPlainText() == "changed"; }, 5500) && title(""),
            "clean writable view did not reload");
    page->moveCursor(QTextCursor::End);
    page->insertPlainText(" local");
    require(title("*"), "unsaved title");
    write(file, "disk");
    require(QTest::qWaitFor([&] { return title(" (冲突)"); }, 5500) &&
            page->toPlainText() == "changed local", "refresh overwrote local edits");
    answer("取消");
    page->setFocus();
    QTest::keySequence(page, QKeySequence(QKeySequence::Save));
    require(read(file) == "disk" && title(" (冲突)"), "cancelled save changed disk or cleared conflict");
    answer("重新加载");
    action(w, "处理文件冲突…")->trigger();
    require(title("") && page->toPlainText() == "disk", "reload did not discard local draft");
    page->moveCursor(QTextCursor::End);
    page->insertPlainText(" new");
    write(file, "different");
    answer("覆盖", [&] {
      write(file, "newer still");
      QTimer::singleShot(0, qApp, [] {
        auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
        require(box && box->windowTitle() == "保存失败", "racing overwrite should be rejected");
        box->accept();
      });
    });
    action(w, "保存")->trigger();
    require(read(file) == "newer still" && title(" (冲突)"), "lost the later edit");
    answer("覆盖");
    action(w, "保存")->trigger();
    require(title("") && read(file) == "disk new", "overwrite");
    page->insertPlainText("!");
    write(file, "final");
    answer("取消");
    require(!w.close() && read(file) == "final", "close cancelled");
    answer("重新加载");
    require(w.close() && read(file) == "final", "close with reload");
  }
  reloadDistantParagraphs(root);
  const QString a = "main/A/README.md", b = "main/A/B.md";
  require(root.mkpath("main/A"), "book directory");
  write(root.filePath(a), "a");
  write(root.filePath(b), "b");
  createTestIndex(root, {QJsonObject{{"sourcePath", a}, {"file", a}, {"title", "A"}, {"kind", "first"}},
                         QJsonObject{{"sourcePath", b}, {"file", b}, {"title", "B"}, {"kind", "second"}, {"owner", a}}});
  NotebookWindow w(root.path());
  require(w.start(a), "open book");
  w.show();
  auto *page = w.findChild<QTextEdit *>();
  Branch *branch = nullptr;
  for (auto *tree : w.findChildren<QTreeWidget *>())
    if ((branch = dynamic_cast<Branch *>(tree))) break;
  require(branch && branch->topLevelItemCount() == 1, "entry list");
  page->moveCursor(QTextCursor::End);
  page->insertPlainText("1");
  require(w.windowTitle() == "A* - Guidance", "entry dirty");
  write(root.filePath(a), "outside");
  branch->selectItem(branch->topLevelItem(0));
  page->moveCursor(QTextCursor::End);
  page->insertPlainText("2");
  auto *timer = w.findChild<QTimer *>("notebookAutoSave");
  require(timer && timer->isActive(), "autosave timer");
  QMetaObject::invokeMethod(timer, "timeout", Qt::DirectConnection);
  require(read(root.filePath(a)) == "outside" && read(root.filePath(b)) == "b2" &&
          action(w,"自动保存")->isChecked() && timer->isActive() && w.windowTitle() == "B - Guidance",
          "one conflict must not block another page");
  auto *added = new Entry(nullptr, "New");
  branch->appendNew(branch->owner(), added);
  branch->selectItem(added);
  page->insertPlainText("third");
  QMetaObject::invokeMethod(timer, "timeout", Qt::DirectConnection);
  require(read(root.filePath(a)) == "outside" && read(root.filePath("main/A/New.md")) == "third",
          "conflict blocked creation or overwrote the other file");
  branch->setCurrentItem(nullptr);
  require(w.windowTitle() == "A (冲突) - Guidance" && page->toPlainText() == "a1", "conflict lost on navigation");
  action(w, "自动保存")->setChecked(false);
  answer("取消");
  require(!w.close() && read(root.filePath(a)) == "outside", "close must warn even with autosave off");
  answer("覆盖");
  require(w.close() && read(root.filePath(a)) == "a1", "close with overwrite");
  return 0;
}
} // namespace file_conflict_probe
