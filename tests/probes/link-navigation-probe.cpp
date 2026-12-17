#define main appMain
#include "main.cpp"
#undef main
#include <QTextBrowser>
#include <QtTest/QTest>

static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}

int main(int argc, char **argv) {
  QApplication app(argc, argv);
  applyInterfaceStyle("Fusion");
  QTemporaryDir root;
  dataDirectory() = root.path();
  check(QDir().mkpath(root.filePath("子 dir")), "mkdir");
  const auto first = root.filePath("index.md");
  const auto child = root.filePath("子 dir/child.md");
  const auto pdf = root.filePath("子 dir/demo.pdf");
  check(MdStore::writeBytes(first, "[child](子%20dir/child.md#target)\n\n# End\n") &&
        MdStore::writeBytes(child, "# Target\n\n[third](../note.TXT)\n") &&
        MdStore::writeBytes(root.filePath("note.TXT"), "last") &&
        MdStore::writeBytes(pdf, "test"), "write");
  check(QFileInfo(documentLink(child, root.path()).toLocalFile()) == QFileInfo(child) &&
        documentLink("https://example.org/abc", root.path()).scheme() == "https", "absolute links");
  Diary window(root.filePath("library"), first);
  check(window.start(), "start");
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  QAction *back = nullptr;
  for (auto *a : window.actions())
    if (a->text() == "回到上一个界面")
      back = a;
  check(editor && page && back && !back->isVisible(), "no initial history");
  window.activateWindow();
  page->setFocus();
  check(QTest::qWaitFor([&] { return page->hasFocus(); }), "active shortcut window");
  auto *status = window.findChild<QLabel *>("editorStatus");
  auto hover = [&](auto *edit) {
    auto cursor = edit->document()->find("child");
    cursor.setPosition(cursor.selectionStart() + 1);
    const auto pos = edit->cursorRect(cursor).center();
    auto *view = edit->viewport();
    QMouseEvent move(QEvent::MouseMove, pos, view->mapToGlobal(pos), Qt::NoButton, Qt::NoButton, {});
    app.sendEvent(view, &move);
    check(status && status->text().endsWith(QDir::toNativeSeparators(child) + "#target") &&
          edit->textCursor().position() != cursor.position(), "hover resolves path without moving caret");
  };
  hover(page);
  editor->showSource(true);
  app.processEvents();
  check(!status->text().contains("child.md"), "mode change clears link");
  hover(window.findChild<QMarkdownTextEdit *>());
  editor->showSource(false);
  page->setFocus();
  app.processEvents();
  auto click = [&](QString title) {
    auto cursor = page->document()->find(title);
    check(!cursor.isNull(), "link label");
    cursor.setPosition(cursor.selectionStart() + 1);
    auto pos = page->cursorRect(cursor).center();
    check(!page->anchorAt(pos).isEmpty(), "anchor");
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::ControlModifier, pos);
    app.processEvents();
  };
  editor->activateLink("#end");
  check(page->textCursor().block().text() == "End" && back->isVisible(), "same page jump");
  check(back->isEnabled() && page->hasFocus(), "back shortcut ready");
  QTest::keyClick(window.windowHandle(), Qt::Key_Left, Qt::AltModifier);
  app.processEvents();
  check(!back->isVisible(), "same page back");
  click("child");
  check(window.windowTitle().contains("child.md") && back->isVisible() &&
        page->textCursor().block().text() == "Target", "relative markdown and heading");
  QTextBrowser handler;
  QDesktopServices::setUrlHandler("file", &handler, "setSource");
  editor->activateLink("demo.pdf");
  QDesktopServices::unsetUrlHandler("file");
  check(QFileInfo(handler.source().toLocalFile()) == QFileInfo(pdf), "external application");
  click("third");
  check(page->toPlainText() == "last", "uppercase TXT in parent directory");
  page->moveCursor(QTextCursor::End);
  QTest::keyClicks(page, "dirty");
  auto respond = [](QMessageBox::ButtonRole role) {
    QTimer::singleShot(0, [role] {
      auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
      if (!box || box->windowTitle() != "未保存的更改")
        qFatal("FAIL save confirmation role=%d title=%s", int(role),
               box ? qPrintable(box->windowTitle()) : "no modal");
      for (auto *button : box->buttons())
        if (box->buttonRole(button) == role) {
          button->click();
          return;
        }
      check(false, "missing button");
    });
  };
  respond(QMessageBox::RejectRole);
  back->trigger();
  check(page->toPlainText() == "lastdirty" && back->isVisible(), "cancel preserves document and stack");
  respond(QMessageBox::AcceptRole);
  back->trigger();
  app.processEvents();
  check(window.windowTitle().contains("child.md") && back->isVisible(), "first back");
  QTimer::singleShot(0, [] {
    auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
    check(box && box->windowTitle() == "打开失败", "missing document warning");
    box->accept();
  });
  editor->activateLink("missing.md");
  back->trigger();
  app.processEvents();
  check(window.windowTitle().contains("index.md") && !back->isVisible(), "second back");
  window.close();
  preferences().setValue("autoSave", true);
  Diary library(root.path());
  check(library.start(), "start library");
  library.show();
  for (auto *widget : library.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  page = dynamic_cast<WritingPage *>(library.findChild<QTextEdit *>());
  check(editor && page, "library editor");
  page->insertPlainText("original entry");
  editor->activateLink("index.md");
  check(library.windowTitle().contains("index.md"), "library to file");
  for (auto *a : library.actions())
    if (a->text() == "回到上一个界面")
      a->trigger();
  check(page->toPlainText() == "original entry" && !page->pureMarkdown, "back to library");
}
