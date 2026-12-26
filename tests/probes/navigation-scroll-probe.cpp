#include "tests/probe.h"
#include <QtTest/QTest>

namespace navigation_scroll_probe {
static void check(bool ok, const char *reason) {
  if (!ok) qFatal("navigation scroll: %s", reason);
}

struct PaintWatch final : QObject {
  std::function<void()> inspect;
  bool eventFilter(QObject *, QEvent *e) override {
    if (e->type() == QEvent::Paint && inspect) inspect();
    return false;
  }
};

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("bodyZoomFactor", 1.61);
  preferences().setValue("sourceZoomFactor", 1.61);
  applyInterfaceStyle("Fusion");
  applyCursorBlink(false);
  const auto gap = (QStringLiteral("读取正文，在换行的段落之间移动。").repeated(6) + "\n\n").repeated(192);
  const auto body = "# Start\n\n" + gap + "起点文字\n\n" + gap + "词条直达 ^key\n\n" +
                    gap + "语法建议\n\n" + gap + "<a id=\"named\"></a>\n\n英文定位\n\n" +
                    gap + "## Destination\n\n" + gap + "需要查找的目标\n\n" + gap + "尾部书签 {#tail}\n\n" + gap;
  const auto file = root.filePath("navigation.md");
  check(MdStore::writeBytes(file, body.toUtf8()), "fixture");
  NotebookWindow window(root.path(), file);
  check(window.start(), "window");
  window.resize(1300, 850);
  window.show();
  window.activateWindow();
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  flush();
  Editor *editor = nullptr;
  Office *office = nullptr;
  for (auto *w : window.findChildren<QWidget *>()) {
    if (auto *e = dynamic_cast<Editor *>(w)) editor = e;
    if (auto *o = dynamic_cast<Office *>(w)) office = o;
  }
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = dynamic_cast<MarkdownSourceEdit *>(window.findChild<QMarkdownTextEdit *>());
  auto *outline = window.findChild<QTreeWidget *>("headingOutline");
  check(editor && page && source && outline && office && page->viewpoint().windowed(), "widgets");
  auto test = [&](auto *view, bool raw) {
    editor->showSource(raw);
    view->setFocus();
    flush();
    auto *doc = view->document();
    auto *bar = view->verticalScrollBar();
    auto *vp = view->viewport();
    PaintWatch watcher;
    vp->installEventFilter(&watcher);
    auto origin = doc->find("起点文字");
    check(!origin.isNull(), "start");
    origin.setPosition(origin.selectionEnd());
    origin.setPosition(origin.position()-3, QTextCursor::KeepAnchor);
    view->setTextCursor(origin);
    view->alignToViewportCenter(origin);
    flush();
    const auto saved = editor->viewPosition();
    const auto originalY = view->cursorRect(origin).top();
    check(saved.top > 0 && originalY > 0 && saved.position < saved.anchor, "reversed origin");
    enum Align { Top, Center, Restore };
    auto run = [&](const char *step, QTextCursor expected, Align align, auto action) {
      const auto top = bar->value();
      int first = -1, paints = 0, changes = 0, minimum = top, maximum = top;
      int firstPos = -1, firstAnchor = -1;
      qint64 elapsed = 0;
      LayoutTrace::Sample work;
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      work.event.start();
      watcher.inspect = [&] {
        if (!paints++) {
          first = bar->value();
          firstAnchor = view->textCursor().anchor();
          firstPos = view->textCursor().position();
          elapsed = work.event.nsecsElapsed();
        }
      };
      const auto signal = QObject::connect(bar, &QScrollBar::valueChanged, [&](int value) {
        minimum = qMin(minimum, value);
        maximum = qMax(maximum, value);
        ++changes;
      });
      action();
      const auto immediate = bar->value();
      flush();
      watcher.inspect = {};
      QObject::disconnect(signal);
      const auto c = view->textCursor();
      QTextCursor start = expected;
      start.setPosition(expected.selectionStart());
      const auto rect = view->cursorRect(start);
      const int end = bar->value();
      qInfo("navigation %s %s top=%d/%d/%d/%d min=%d max=%d changes=%d draws=%d first=%.2fms y=%d h=%d target=%d/%d firstSel=%d/%d finalSel=%d/%d leaves=%d partitions=%d clones=%d rows=%d",
            raw?"source":"body", step, top, immediate, first, end, minimum, maximum, changes, paints, elapsed/1e6,
            rect.y(), rect.height(), expected.anchor(), expected.position(), firstAnchor, firstPos, c.anchor(), c.position(),
            work.leaves, work.partitions, work.clones, work.highlightRows);
      check(changes == 1 && minimum == qMin(top,end) && maximum == qMax(top,end), "intermediate scroll on jump");
      check(paints > 0 && firstPos==c.position() && firstAnchor==c.anchor() &&
            first == end && immediate == end, "first frame exposed a different destination");
      check(c.anchor()==expected.anchor() && c.position()==expected.position(), "selected target");
      check(vp->rect().intersects(rect) && view->cursorForPosition(rect.center()+QPoint(1,0)).position()==start.position(), "visible target and hit");
      check(!work.clones && !work.partitions && !work.sourceResets && work.leaves < 128 &&
            work.highlightRows < 128, "full layout or syntax scan on jump");
      if (align == Restore)
        check(end == saved.top && qAbs(rect.top()-originalY)<=1 && view->horizontalScrollBar()->value()==saved.left, "restore position");
      if (align == Top) check(qAbs(rect.top())<=2, "target at top");
      if (align == Center && qAbs(rect.center().y()-vp->height()/2)>rect.height())
        qFatal("navigation scroll: %s center=%d expected=%d height=%d", step, rect.center().y(), vp->height()/2, rect.height());
    };
    auto restore = [&] { run("restore", origin, Restore, [&] { editor->restoreView(saved); }); };
    auto heading = doc->find(raw ? "## Destination" : "Destination");
    const auto matches = outline->findItems("Destination", Qt::MatchExactly|Qt::MatchRecursive);
    check(matches.size()==1 && !heading.isNull(), "outline target");
    run("outline", heading, Top, [&] { outline->itemClicked(matches.front(), 0); });
    auto history = [&](Qt::Key direction) {
      view->setFocus();
      QTest::keyClick(view, direction, Qt::AltModifier);
    };
    run("back", origin, Restore, [&] { history(Qt::Key_Left); });
    run("forward", heading, Top, [&] { history(Qt::Key_Right); });
    restore();
    auto fragment = [&](const char *name, const QString &marker, const QString &text) {
      run(name, doc->find(text), Top, [&] { check(editor->jumpToFragment(marker), "fragment matched"); });
    };
    fragment("block-id", "^key", "词条直达 ^key");
    fragment("heading", "destination", raw ? "## Destination" : "Destination");
    fragment("html", "named", "英文定位");
    fragment("brace-id", "tail", "尾部书签 {#tail}");
    restore();
    if (!raw) {
      // The grammar engine can be absent. Exercise the real issue-selection
      // callback without requiring Java, a download or a local dictionary.
      auto grammar = doc->find("语法建议");
      run("issue", grammar, Center, [&] { office->jumpActive(grammar); office->focusActive(); });
      restore();
    }
    auto at = doc->find("尾部书签");
    at.setPosition(at.selectionStart()+2);
    run("go-to", at, Center, [&] {
      QTimer::singleShot(0, [&] {
        auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
        check(dialog && dialog->windowTitle()=="定位", "position dialog");
        dialog->findChild<QSpinBox *>("goToParagraph")->setValue(at.blockNumber()+1);
        dialog->findChild<QSpinBox *>("goToColumn")->setValue(at.positionInBlock()+1);
        dialog->accept();
      });
      office->goToPosition();
    });
    restore();
    window.activateWindow();
    view->setFocus();
    flush();
    QTest::keyClick(view, Qt::Key_F, Qt::ControlModifier);
    flush();
    auto *scope = window.findChild<QComboBox *>("searchScope");
    check(scope && scope->isVisible(), "local search visible");
    auto *panel = scope->parentWidget();
    auto *needle = panel->findChildren<QLineEdit *>().first();
    auto target = doc->find("需要查找的目标");
    needle->setText(target.selectedText());
    flush();
    QPushButton *find = nullptr;
    for (auto *b : panel->findChildren<QPushButton *>()) if (b->text()=="查找") find = b;
    check(find, "local find");
    run("find", target, Center, [&] { find->click(); });
    check(office->closeSearch(), "close local search");
    flush();
    restore();
    check(view->document()==doc && !editor->hasPendingEdits(), "navigation edited text");
  };
  test(page, false);
  test(source, true);
  return 0;
}
} // namespace navigation_scroll_probe
