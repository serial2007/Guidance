#include "tests/probe.h"
#include <QtTest/QTest>

namespace reopen_view_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("%s", what);
}

template<class T> static T *widget(NotebookWindow &window) {
  for (auto *w : window.findChildren<QWidget *>())
    if (auto *p = dynamic_cast<T *>(w))
      return p;
  qFatal("missing widget");
  Q_UNREACHABLE();
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  QString body;
  for (int i = 0; i < 100; ++i)
    body += QString("第 %1 段 ").arg(i) + QString("mixed 中文 text ").repeated(12) + "\n\n";
  const auto file = root.filePath("test.md");
  check(MdStore::writeBytes(file, body.toUtf8()), "write file");
  auto open = [&](NotebookWindow &window, int width = 990) {
    check(window.start(), "start");
    window.resize(width, 620);
    window.show();
    auto *editor = widget<Editor>(window);
    const auto first = editor->viewPosition();
    app.processEvents();
    app.processEvents();
    check(editor->viewPosition().sameView(first), "view moved after initial layout");
    return editor;
  };
  auto position = [&](Editor *editor, auto *view, int top, int left = 0) {
    QTextCursor c(view->document());
    c.setPosition(9);
    c.setPosition(3, QTextCursor::KeepAnchor);
    view->setTextCursor(c);
    view->verticalScrollBar()->setValue(top);
    view->horizontalScrollBar()->setValue(left);
    app.processEvents();
    const auto saved = editor->viewPosition();
    check(saved.top == top && saved.left == left && saved.first > 9, "scroll away from reverse selection");
    return saved;
  };
  auto verify = [&](Editor *editor, const Editor::ViewPosition &saved, const char *what) {
    const auto now = editor->viewPosition();
    if (!now.sameView(saved) || now.first != saved.first || now.y != saved.y)
      qFatal("%s: expected %d %d %d %d %d %d %d, got %d %d %d %d %d %d %d", what,
             saved.raw, saved.anchor, saved.position, saved.top, saved.left, saved.first, saved.y,
             now.raw, now.anchor, now.position, now.top, now.left, now.first, now.y);
  };
  Editor::ViewPosition parent, child, raw;
  {
    NotebookWindow window(root.path());
    auto *editor = open(window);
    auto *tree = widget<Tree>(window);
    auto *branch = widget<Branch>(window);
    auto *page = widget<WritingPage>(window);
    auto *entry = new Entry(nullptr, "Child");
    branch->appendEntry(tree->currentItem(), entry);
    page->insertPlainText(body);
    branch->selectItem(entry);
    page->insertPlainText(body);
    editor->fileActions().save->trigger();
    check(!entry->data(0, EntryFile).toString().isEmpty(), "child saved");
    check(window.close(), "save notebook");
  }
  {
    NotebookWindow window(root.path());
    auto *editor = open(window);
    auto *branch = widget<Branch>(window);
    auto *entry = branch->current();
    check(entry, "saved child");
    auto *page = widget<WritingPage>(window);
    branch->setCurrentItem(nullptr);
    app.processEvents();
    parent = position(editor, page, 1007);
    branch->selectItem(entry);
    app.processEvents();
    child = position(editor, page, 2123);
    check(window.close(), "close on child");
  }
  {
    NotebookWindow window(root.path());
    auto *editor = open(window);
    check(widget<Branch>(window)->current(), "reopened child");
    verify(editor, child, "reopen child");
    widget<Branch>(window)->setCurrentItem(nullptr);
    app.processEvents();
    verify(editor, parent, "return to parent");
    check(window.close(), "close on parent");
  }
  {
    NotebookWindow window(root.path());
    auto *editor = open(window, 800);
    auto *page = widget<WritingPage>(window);
    QTextCursor edge(page->document());
    edge.setPosition(parent.first);
    check(editor->viewPosition().sameCursor(parent) && page->cursorRect(edge).top() == parent.y,
          "keep visible text after rewrapping");
    check(window.close(), "close after rewrap");
  }
  {
    NotebookWindow window(root.path(), file);
    auto *editor = open(window);
    editor->showSource(true);
    app.processEvents();
    raw = position(editor, widget<QMarkdownTextEdit>(window), 68, 93);
    check(window.close(), "close source");
  }
  {
    NotebookWindow window(root.path(), file);
    auto *editor = open(window);
    verify(editor, raw, "reopen source");
    editor->showSource(false);
    app.processEvents();
    parent = position(editor, widget<WritingPage>(window), 2381);
    check(window.close(), "close rendered");
  }
  {
    NotebookWindow window(root.path(), file);
    auto *editor = open(window);
    verify(editor, parent, "reopen rendered");
    check(window.close(), "close");
  }
  // Opening the outline changes the width again after the page is shown.
  // Restore a paragraph beyond Qt's first layout chunk, without zooming or
  // requesting documentSize() from the test to complete the layout.
  {
    NotebookWindow window(root.path(), file);
    auto *editor = open(window, 1250);
    auto *page = widget<WritingPage>(window);
    const auto anchor = page->document()->findBlockByNumber(95);
    editor->restoreView({false, 0, 0, 1, 0, anchor.position(), 0});
    check(window.close(), "save deep reading position");
  }
  {
    NotebookWindow window(root.path(), file);
    open(window, 1600);
    auto *page = widget<WritingPage>(window);
    const auto anchor = page->document()->findBlockByNumber(95);
    check(anchor.layout()->lineCount() > 0, "restored paragraph has no lines");
    check(page->cursorRect(QTextCursor(anchor)).top() == 0, "restored paragraph moved");
    const auto image = page->viewport()->grab().toImage();
    int ink = 0;
    for (int y = 0; y < image.height(); ++y)
      for (int x = 0; x < image.width(); ++x)
        ink += qGray(image.pixel(x, y)) < 150;
    check(ink > 100, "blank body after reopening");
    check(window.close(), "close after deep restore");
  }
  return 0;
}
} // namespace reopen_view_probe
