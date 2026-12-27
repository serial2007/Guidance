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
    view->viewpoint().scrollTo(top);
    view->viewpoint().scrollAcross(left);
    app.processEvents();
    const auto saved = editor->viewPosition();
    check(saved.top == top && saved.left == left && saved.first > 9, "scroll away from reverse selection");
    return saved;
  };
  auto verify = [&](Editor *editor, const Editor::ViewPosition &saved, const char *what) {
    const auto now = editor->viewPosition();
    if (!now.sameView(saved) || now.first != saved.first || now.y != saved.y)
      qFatal("%s: expected %d %d %d %d %d %d %.8g, got %d %d %d %d %d %d %.8g", what,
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
    check(editor->viewPosition().sameCursor(parent) && page->viewpoint().lineTop(edge) == parent.y,
          "keep visible text after rewrapping");
    check(window.close(), "close after rewrap");
  }
  {
    NotebookWindow window(root.path(), file);
    auto *editor = open(window);
    editor->showSource(true);
    app.processEvents();
    raw = position(editor, widget<MarkdownSourceEdit>(window), 68, 93);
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
  // A far-away source row has only provisional font metrics until its
  // syntax window is requested. The top may be a continuation line, or
  // the first row wide enough to give the horizontal track a range.
  preferences().setValue("sourceZoomFactor", 1.2);
  for (bool wrap : {false, true}) {
    preferences().setValue("sourceWrap", wrap);
    const auto path = root.filePath(wrap ? "wrap.md" : "pan.md");
    const QString prefix = QString("short\n\n").repeated(130);
    const auto line = QString("mixed 中文 text ").repeated(22);
    check(MdStore::writeBytes(path, (prefix + line + "\n\n" + prefix).toUtf8()), "source fixture");
    Editor::ViewPosition saved;
    {
      NotebookWindow window(root.path(), path);
      auto *editor = open(window, 840);
      editor->showSource(true);
      app.processEvents();
      auto *view = widget<MarkdownSourceEdit>(window);
      QTextCursor target(view->document());
      target.setPosition(prefix.size() + 130);
      view->alignToViewportTop(target);
      app.processEvents();
      if (!wrap) view->viewpoint().scrollAcross(93);
      app.processEvents();
      saved = editor->viewPosition();
      check(saved.first > prefix.size() && saved.first < prefix.size() + line.size() &&
            saved.left == (wrap ? 0 : 93), "source did not reach distant glyph");
      check(window.close(), "save distant source");
    }
    {
      NotebookWindow window(root.path(), path);
      check(window.start(), "reopen distant source");
      window.resize(840, 620);
      window.show();
      auto *editor = widget<Editor>(window);
      auto inspect = [&] {
        const auto now = editor->viewPosition();
        // QPlainTextEdit counts wrapped lines lazily in the scrollbar.
        // The logical glyph and screen position must survive that estimate.
        check(now.sameCursor(saved) && now.first == saved.first && now.y == saved.y &&
              now.left == saved.left, "source lost its first visible glyph or horizontal position");
      };
      inspect();
      app.processEvents();
      app.processEvents();
      inspect();
      check(window.close(), "close distant source");
    }
  }
  preferences().setValue("fitLargeTables", false);
  preferences().setValue("centerStandaloneObjects", true);
  const QString wide = QString("wide").repeated(100);
  const QString header = "| A | B |\n|---|---|\n";
  const auto shortPath = root.filePath("wide.md");
  check(MdStore::writeBytes(shortPath, (header + "| " + wide + " | end |\n").toUtf8()), "short table");
  {
    NotebookWindow window(root.path(), shortPath);
    open(window);
    auto *page = widget<WritingPage>(window);
    const auto tables = Markdown::tables(page->document());
    check(tables.size() == 1, "wide table missing");
    auto inspect = [&] {
      const auto cell = tables.front()->cellAt(1, 0).firstCursorPosition();
      check(page->horizontalScrollBar()->maximum() > 90 &&
            page->viewport()->rect().contains(page->cursorRect(cell).center()),
            "automatic centering hid the start of a wide table");
    };
    inspect();
    page->reflowLayout();
    app.processEvents();
    inspect();
    check(window.close(), "close short table");
  }
  const auto tallPath = root.filePath("distant.md");
  QString table = header;
  for (int i = 0; i < 220; ++i)
    table += QString("| R%1 | %2 |\n").arg(i).arg(i == 112 ? wide : QString("short"));
  check(MdStore::writeBytes(tallPath, table.toUtf8()), "distant table");
  Editor::ViewPosition saved;
  {
    NotebookWindow window(root.path(), tallPath);
    auto *editor = open(window);
    auto *page = widget<WritingPage>(window);
    const auto tables = Markdown::tables(page->document());
    check(tables.size() == 1 && tables.front()->rows() == 221, "distant grid missing");
    const auto cell = tables.front()->cellAt(113, 0).firstCursorPosition();
    editor->setEditingCursor(cell);
    page->alignToViewportTop(cell, 86);
    app.processEvents();
    page->viewpoint().scrollAcross(90);
    app.processEvents();
    saved = editor->viewPosition();
    check(saved.left == 90 && saved.top > 0, "distant grid did not overflow");
    check(window.close(), "save distant table");
  }
  {
    NotebookWindow window(root.path(), tallPath);
    auto *editor = open(window);
    verify(editor, saved, "restore both tracks of distant table");
    check(window.close(), "close distant table");
  }
  // The widest row is no longer resident when we save. Restoring its
  // measured column must not require a visit to that row on the next open.
  const auto learnedPath = root.filePath("learned.md");
  table.replace(wide, "short");
  auto learned = table;
  learned.replace("| R194 | short |", "| R194 | $" + QString("x+").repeated(60) + "y$ |");
  check(MdStore::writeBytes(learnedPath, learned.toUtf8()), "write formula grid");
  QList<int> learnedWidths;
  {
    NotebookWindow window(root.path(), learnedPath);
    auto *editor = open(window);
    auto *page = widget<WritingPage>(window);
    auto *grid = Markdown::tables(page->document()).first();
    auto visit = [&](int row) {
      const auto cell = grid->cellAt(row, 0).firstCursorPosition();
      editor->setEditingCursor(cell);
      page->alignToViewportTop(cell, 86);
      app.processEvents();
      return page->viewpoint().tableGeometry(grid).columns;
    };
    const auto narrow = visit(113);
    learnedWidths = visit(195);
    if (page->viewpoint().windowed())
      check(narrow.last() < learnedWidths.last(), "unvisited formula was premeasured");
    check(visit(113) == learnedWidths, "leaving the widest slice changed its column");
    page->viewpoint().scrollAcross(90);
    saved = editor->viewPosition();
    check(saved.left == 90 && window.close(), "save measured grid");
  }
  {
    NotebookWindow window(root.path(), learnedPath);
    auto *editor = open(window);
    auto *page = widget<WritingPage>(window);
    const auto grid = Markdown::tables(page->document()).first();
    check(page->viewpoint().tableGeometry(grid).columns == learnedWidths, "lost off-screen column width");
    verify(editor, saved, "restore track learned from distant formula");
    check(window.close(), "close measured grid");
  }
  check(MdStore::writeBytes(learnedPath, table.toUtf8()), "replace same-shaped grid");
  {
    NotebookWindow window(root.path(), learnedPath);
    open(window);
    auto *page = widget<WritingPage>(window);
    const auto grid = Markdown::tables(page->document()).first();
    check(page->viewpoint().tableGeometry(grid).columns.last() < learnedWidths.last(),
          "reused stale column after external change");
    check(window.close(), "close replaced grid");
  }
  return 0;
}
} // namespace reopen_view_probe
