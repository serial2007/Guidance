#include "tests/probe.h"
#include <QtTest/QTest>

namespace view_history_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("autoSave", true);
  const auto filler = QString("Some text\n\n").repeated(60);
  const auto first = filler + "[打开段落](other.md#^intro)\n\n" + filler;
  const auto other = QString("## 同名\n\n```\n示例 ^intro\n```\n\n"
                             "`<a id=\"锚点\"></a>` 和 `示例 ^intro`\n\n") + filler +
      "目标段落 ^intro\n\n## 同名\n\n<a id=\"锚点\"></a>\n\n后面的文字\n\n结尾 {#end}\n";
  check(MdStore::writeBytes(root.filePath("first.md"), first.toUtf8()) &&
        MdStore::writeBytes(root.filePath("other.md"), other.toUtf8()), "write fixtures");
  NotebookWindow window(root.path());
  check(window.start(), "start");
  window.show();
  window.activateWindow();
  app.processEvents();
  Editor *ed = nullptr;
  Tree *tree = nullptr;
  Branch *branch = nullptr;
  for (auto *w : window.findChildren<QWidget *>()) {
    if (auto *value = dynamic_cast<Editor *>(w)) ed = value;
    if (auto *value = dynamic_cast<Tree *>(w)) tree = value;
    if (auto *value = dynamic_cast<Branch *>(w)) branch = value;
  }
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = dynamic_cast<MarkdownSourceEdit *>(window.findChild<QMarkdownTextEdit *>());
  auto *outline = window.findChild<QTreeWidget *>("headingOutline");
  auto button = [&](const QString &name) -> QToolButton * {
    for (auto *b : window.menuBar()->cornerWidget()->findChildren<QToolButton *>())
      if (b->text() == name)
        return b;
    qFatal("missing navigation button");
    Q_UNREACHABLE();
  };
  auto *back = button("上一个界面"), *forward = button("下一个界面");
  check(back->isVisible() && forward->isVisible() && !back->isEnabled() && !forward->isEnabled(),
        "initial buttons disabled");
  auto key = [&](Qt::Key arrow) {
    auto *view = ed->inSource() ? static_cast<QWidget *>(source) : page;
    view->setFocus();
    QTest::keyClick(view, arrow, Qt::AltModifier);
    app.processEvents();
  };
  auto *owner = tree->currentItem();
  auto *child = new Entry(nullptr, "Child");
  child->setData(0, Body, "Child text");
  branch->appendEntry(owner, child);
  page->insertPlainText("alpha beta gamma");
  app.processEvents();
  auto pointAt = [](auto *edit, int pos) {
    QTextCursor c(edit->document());
    c.setPosition(pos);
    return edit->cursorRect(c).center();
  };
  auto click = [&](auto *edit, int pos) {
    QTest::mouseClick(edit->viewport(), Qt::LeftButton, {}, pointAt(edit, pos));
    app.processEvents();
    check(edit->textCursor().position() == pos && !edit->textCursor().hasSelection(), "clicked position");
  };
  click(page, 2);
  click(page, 9);
  key(Qt::Key_Left);
  check(page->textCursor().position() == 2 && forward->isEnabled(), "same line Alt+Left");
  click(page, 2);
  forward->click();
  check(page->textCursor().position() == 9 && !forward->isEnabled(), "same line button forward");
  back->click();
  key(Qt::Key_Right);
  check(page->textCursor().position() == 9, "same line button back and Alt+Right");
  auto *vp = page->viewport();
  QTest::mousePress(vp, Qt::LeftButton, {}, pointAt(page, 0));
  QTest::mouseMove(vp, pointAt(page, 3));
  QTest::mouseMove(vp, pointAt(page, 5));
  QTest::mouseRelease(vp, Qt::LeftButton, {}, pointAt(page, 5));
  key(Qt::Key_Left);
  check(page->textCursor().position() == 9 && !page->textCursor().hasSelection(), "one step per drag");
  forward->click();
  check(page->textCursor().selectedText() == "alpha", "forward restores selection");
  click(page, 3);
  back->click();
  check(page->textCursor().selectedText() == "alpha", "click in selection recorded on release");
  QTest::keyClick(page, Qt::Key_End, Qt::ControlModifier);
  check(!forward->isEnabled(), "new keyboard jump discards old branch");
  key(Qt::Key_Left);
  check(page->textCursor().selectedText() == "alpha", "back from keyboard jump");
  forward->click();
  QTest::keyClicks(page, "xyz");
  key(Qt::Key_Left);
  check(page->textCursor().selectedText() == "alpha", "typing adds no intermediate steps");
  key(Qt::Key_Right);
  check(page->textCursor().atEnd(), "forward includes final typed position");
  click(page, 4);
  QTest::mouseClick(branch->viewport(), Qt::LeftButton, {}, branch->visualItemRect(child).center());
  check(page->toPlainText() == "Child text" && back->isEnabled(), "mouse opens second column");
  click(page, 3);
  click(page, 7);
  back->click();
  check(page->textCursor().position() == 3, "child click history");
  key(Qt::Key_Left);
  key(Qt::Key_Left);
  check(page->toPlainText() == "alpha beta gammaxyz" && page->textCursor().position() == 4, "Alt+Left to owner");
  key(Qt::Key_Right);
  check(branch->current() == child && forward->isEnabled(), "Alt+Right to second column");
  forward->click();
  key(Qt::Key_Right);
  check(page->textCursor().position() == 7 && !forward->isEnabled(), "forward through child positions");
  ed->activateLink(QDir(ed->assetDirectory()).relativeFilePath(root.filePath("first.md")));
  app.processEvents();
  key(Qt::Key_Left);
  check(branch->current() == child && page->toPlainText() == "Child text", "file back to notebook entry");
  key(Qt::Key_Right);
  check(window.windowTitle().contains("first.md"), "entry forward to file");
  auto link = page->document()->find("打开段落");
  check(!link.isNull(), "first document");
  link.setPosition(link.selectionStart() + 1);
  page->setTextCursor(link);
  page->ensureCursorVisible();
  page->viewpoint().scrollTo(page->verticalScrollBar()->value() + 80);
  const int scroll = page->verticalScrollBar()->value();
  const auto point = page->cursorRect(link).center();
  check(scroll > 0 && page->viewport()->rect().contains(point), "visible link in scrolled page");
  check(page->anchorAt(point) == "other.md#^intro", "block ID in href");
  QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, point);
  app.processEvents();
  check(page->textCursor().selectedText() == "目标段落 ^intro", "mouse follows block ID, skipping code");
  check(qAbs(page->cursorRect(QTextCursor(page->textCursor().block())).top()) <= 1, "paragraph at top");
  page->moveCursor(QTextCursor::End);
  page->insertPlainText("unsaved");
  QTimer::singleShot(0, [] {
    auto *dialog = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
    check(dialog, "prompt before leaving unsaved file");
    for (auto *choice : dialog->buttons())
      if (choice->text() == "取消") {
        choice->click();
        return;
      }
    check(false, "cancel available");
  });
  back->click();
  check(page->toPlainText().endsWith("unsaved") && !forward->isEnabled(), "cancel preserves history and edits");
  window.activateWindow();
  page->setFocus();
  check(QTest::qWaitFor([&] { return page->hasFocus(); }), "focus after dismissing save prompt");
  static_cast<WritingPage *>(page)->undoWithCursor();
  ed->fileActions().save->trigger();
  check(ed->jumpToFragment("^intro"), "edited paragraph still addressable");
  const auto before = page->toPlainText();
  back->click();
  app.processEvents();
  check(page->toPlainText().contains("打开段落") && page->verticalScrollBar()->value() == scroll,
        "button restores reading position");
  forward->click();
  check(page->toPlainText() == before, "anchor examples in code survive save and reopen");
  check(page->textCursor().selectedText() == "目标段落 ^intro", "button restores selected paragraph");
  ed->activateLink("#同名-1");
  check(page->textCursor().blockNumber() > 30 && page->textCursor().selectedText() == "同名",
        "duplicate heading slug");
  ed->activateLink("#%E9%94%9A%E7%82%B9");
  check(page->textCursor().selectedText() == "后面的文字", "encoded named anchor");
  key(Qt::Key_Left);
  check(page->textCursor().selectedText() == "同名" && forward->isEnabled(), "same-page back");
  ed->activateLink("#missing");
  check(forward->isEnabled(), "unresolved link does not discard forward history");
  ed->activateLink("#end");
  check(page->textCursor().selectedText().startsWith("结尾") && !forward->isEnabled(), "new branch");
  outline->itemClicked(outline->topLevelItem(0), 0);
  check(page->textCursor().blockNumber() == 0, "outline jump");
  key(Qt::Key_Left);
  check(page->textCursor().selectedText().startsWith("结尾"), "back from outline");
  ed->showSource(true);
  app.processEvents();
  source->viewpoint().scrollTo(0);
  click(source, 1);
  click(source, 4);
  back->click();
  check(source->textCursor().position() == 1, "same file source back");
  key(Qt::Key_Right);
  check(source->textCursor().position() == 4, "same file source forward");
  ed->activateLink("#^intro");
  check(source->textCursor().selectedText() == "目标段落 ^intro", "source block ID");
  ed->activateLink("#锚点");
  check(source->textCursor().selectedText() == "后面的文字", "source named anchor");
  key(Qt::Key_Left);
  check(source->textCursor().selectedText() == "目标段落 ^intro", "source Alt+Left");
  key(Qt::Key_Right);
  check(source->textCursor().selectedText() == "后面的文字", "source Alt+Right");
  ed->showSource(false);
  const auto md = Markdown::write(page->document(), true);
  const auto cache = RichDocument::write(page->document());
  check(md.contains("<a id=\"锚点\"></a>") && md.contains("^intro") && md.contains("{#end}"),
        "keep paragraph IDs and HTML anchor on export");
  ed->load(md, cache);
  check(ed->jumpToFragment("锚点") && page->textCursor().selectedText() == "后面的文字",
        "cached anchor round trip");
  ed->fileActions().recent->trigger();
  check(tree->currentItem() == tree->recentPage, "recent page");
  key(Qt::Key_Left);
  check(page->textCursor().selectedText() == "后面的文字", "back from recent");
  key(Qt::Key_Right);
  check(tree->currentItem() == tree->recentPage && button("返回到当前文件")->isVisible(), "forward to recent");
  back->click();
  ed->load("<a name=\"a&amp;b\"></a>正文\n\n第二段", {});
  check(ed->jumpToFragment("a&b") && page->textCursor().selectedText() == "正文", "inline anchor");
  page->moveCursor(QTextCursor::EndOfBlock);
  QTest::keyClick(page, Qt::Key_Return);
  const auto split = Markdown::write(page->document(), true);
  check(split.count("<a id=\"a&amp;b\"></a>") == 1, "paragraph split preserves a single anchor");
  ed->load(split, {});
  check(ed->jumpToFragment("a&b") && page->textCursor().selectedText() == "正文", "uncached anchor round trip");
  return 0;
}
} // namespace view_history_probe
