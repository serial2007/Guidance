#include "tests/probe.h"
#include <QTextBrowser>
#include <QtTest/QTest>

namespace link_navigation_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}

static Editor *editorFor(NotebookWindow &window) {
  for (auto *widget : window.findChildren<QWidget *>())
    if (auto *editor = dynamic_cast<Editor *>(widget))
      return editor;
  qFatal("missing editor");
  Q_UNREACHABLE();
}

static QSet<NotebookWindow *> windows() {
  QSet<NotebookWindow *> result;
  for (auto *widget : QApplication::topLevelWidgets())
    if (auto *window = dynamic_cast<NotebookWindow *>(widget); window && window->isVisible())
      result.insert(window);
  return result;
}

template <typename Follow> static NotebookWindow *openLink(Follow follow) {
  const auto before = windows();
  QTimer guard;
  QObject::connect(&guard, &QTimer::timeout, [] {
    if (QApplication::activeModalWidget())
      qFatal("following a link should not prompt to save");
  });
  guard.start(50);
  follow();
  QApplication::processEvents();
  const auto after = windows();
  const auto added = after - before;
  check(added.size() == 1 && (before - after).isEmpty(), "one independent window added");
  return *added.begin();
}

static void closeWindow(QPointer<NotebookWindow> window) {
  check(window->close(), "close linked window");
  QApplication::sendPostedEvents(nullptr, QEvent::DeferredDelete);
  check(window.isNull(), "linked window released");
}

static void captionClicks(const QTemporaryDir &root) {
  const auto dir = root.filePath("资料/词库");
  check(QDir().mkpath(dir), "create notebook root");
  const QString title = "服务原语的执行次序 · 第 26 页";
  const QString href = "../../../../class/大三上/计算机网络原理/第2章%20网络体系结构.pdf#page=26";
  const auto file = root.filePath("class/大三上/计算机网络原理/第2章 网络体系结构.pdf");
  check(QDir().mkpath(QFileInfo(file).absolutePath()) && MdStore::writeBytes(file, "test"), "create slide");
  NotebookWindow window(dir);
  check(window.start(), "caption notebook");
  window.resize(1280, 760);
  window.show();
  auto *editor = editorFor(window);
  auto *page = window.findChild<QTextEdit *>();
  auto *source = window.findChild<QMarkdownTextEdit *>();
  editor->load("[" + title + "](" + href + ")\n\n[另一处链接](" + href + ")", {});
  page->setAlignment(Qt::AlignHCenter);
  QApplication::processEvents();
  QStringList clicks;
  editor->activateLink = [&](const QString &link) {
    clicks << link;
    check(editor->linkLocation(link) == QDir::toNativeSeparators(file) + "#page=26",
          "caption target and page");
  };
  auto exercise = [&](auto *edit) {
    edit->setFocus();
    QApplication::processEvents();
    auto label = edit->document()->find(title);
    check(!label.isNull(), "Chinese caption");
    auto point = [&](int offset) {
      auto c = label;
      c.setPosition(label.selectionStart() + offset);
      return edit->cursorRect(c).center();
    };
    auto *view = edit->viewport();
    const auto pos = point(2);
    for (bool readOnly : {false, true}) {
      editor->setReadOnly(readOnly);
      edit->setTextCursor(label);
      clicks.clear();
      QTest::mouseClick(view, Qt::LeftButton, {}, pos);
      check(clicks.size() == 1, "first click inside an existing selection opens caption");
      QTest::mouseClick(view, Qt::LeftButton, {}, pos);
      check(clicks.size() == 2, "next click opens caption once");
      QTest::mousePress(view, Qt::LeftButton, {}, pos);
      QTest::mouseMove(view, point(8));
      QTest::mouseRelease(view, Qt::LeftButton, {}, point(8));
      check(edit->textCursor().hasSelection() && clicks.size() == 2, "drag selects without following");
      const auto selection = edit->textCursor().selectedText();
      QTest::mouseClick(view, Qt::LeftButton, Qt::ControlModifier, pos);
      check(clicks.size() == 3 && edit->textCursor().selectedText() == selection, "Ctrl click retains selection");
      edit->moveCursor(QTextCursor::Start);
      QTest::mousePress(view, Qt::LeftButton, {}, pos);
      QTest::mouseMove(view, point(8));
      QTest::mouseRelease(view, Qt::LeftButton, Qt::ControlModifier, point(8));
      check(clicks.size() == 3 && edit->textCursor().hasSelection(), "late Ctrl does not follow a drag");
      edit->moveCursor(QTextCursor::Start);
      QTest::mousePress(view, Qt::LeftButton, {}, pos);
      QTest::mouseMove(view, point(8));
      QTest::mouseMove(view, pos);
      QTest::mouseRelease(view, Qt::LeftButton, {}, pos);
      check(clicks.size() == 3, "returning to the drag origin is not a click");
      auto second = edit->document()->find("另一处链接");
      second.setPosition(second.selectionStart() + 2);
      QTest::mousePress(view, Qt::LeftButton, Qt::ControlModifier, pos);
      QTest::mouseRelease(view, Qt::LeftButton, Qt::ControlModifier, edit->cursorRect(second).center());
      check(clicks.size() == 3, "distinct anchors with identical destinations");
    }
    editor->setReadOnly(false);
  };
  exercise(page);
  editor->showSource(true);
  exercise(source);
  editor->showSource(false);
  editor->load("alpha\n\n[" + title + "](" + href + ")\n\n- [ ] work", {});
  auto *tool = window.findChild<QToolButton *>("highlightColorButton");
  QTest::mouseDClick(tool, Qt::LeftButton, {}, {8, 8});
  QTest::mouseRelease(tool, Qt::LeftButton, {}, {8, 8});
  auto at = [&](const QString &word, int offset) {
    auto c = page->document()->find(word);
    c.setPosition(c.selectionStart() + offset);
    return page->cursorRect(c).center();
  };
  auto *view = page->viewport();
  clicks.clear();
  QTest::mousePress(view, Qt::LeftButton, {}, at("alpha", 0));
  QTest::mouseMove(view, at("alpha", 5));
  QTest::mouseRelease(view, Qt::LeftButton, {}, at("alpha", 5));
  auto retained = [&] {
    QApplication::processEvents();
    check(clicks.isEmpty() && page->textCursor().selectedText() == "alpha" &&
          page->document()->find("alpha").charFormat().background().style() != Qt::NoBrush,
          "unrelated release must not reapply the highlighter");
  };
  retained();
  for (bool outside : {true, false}) {
    QTest::mousePress(view, Qt::LeftButton, Qt::ControlModifier, at(title, 2));
    QTest::mouseRelease(view, Qt::LeftButton, outside ? Qt::ControlModifier : Qt::NoModifier,
                        outside ? at("work", 2) : at(title, 2));
    retained();
  }
  QTest::mouseClick(view, Qt::LeftButton, {}, at("work", 0) - QPoint(10, 0));
  retained();
  check(page->document()->find("work").blockFormat().marker() == QTextBlockFormat::MarkerType::Checked,
        "task toggled while painting");
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  applyInterfaceStyle("Fusion");
  QTemporaryDir root;
  dataDirectory() = root.path();
  {
    MarkdownSourceEdit source;
    const QString tags = R"tag(<span data-guidance-block style="text-align:left;line-height:112.5%"></span><span style="font-family:Yu Mincho">割に　利口</span><i title="x > y" style="background:url(https://img.test/a.png)">样式</i>)tag";
    const QString line = tags + " <https://example.org> [真实](page.md) <user@example.org> "
                                "<a href=\"next.md\">下一页</a> https://example.org/a</span>";
    source.setPlainText(line);
    source.highlighter()->rehighlight();
    for (int i = 0; i < tags.size(); ++i)
      check(source.getMarkdownUrlAtPosition(line, i).isEmpty() &&
            !source.highlighter()->isPosInALink(0, i), "HTML/CSS became a source link");
    for (const auto &[label, url] : QList<QPair<QString, QString>>{
             {"<https", "https://example.org"}, {"真实", "page.md"}, {"user@", "user@example.org"},
             {"下一页", "next.md"}, {"org/a", "https://example.org/a"}})
      if (const auto hit = source.getMarkdownUrlAtPosition(line, line.indexOf(label) + 1); hit != url)
        qFatal("link next to CSS: %s returned %s instead of %s", qPrintable(label), qPrintable(hit), qPrintable(url));
    check(source.getMarkdownUrlAtPosition(line, line.lastIndexOf("</span>") + 2).isEmpty(),
          "bare link swallowed closing tag");
  }
  captionClicks(root);
  check(QDir().mkpath(root.filePath("子 dir")), "mkdir");
  const auto first = root.filePath("index.md");
  const auto child = root.filePath("子 dir/child.md");
  const auto pdf = root.filePath("子 dir/demo.pdf");
  const auto slide = documentLink("子%20dir/课件%20%231.PDF#page=16", root.path());
  const auto slidePath = root.filePath("子 dir/课件 #1.PDF");
  check(slide.toLocalFile() == slidePath && slide.fragment() == "page=16", "PDF page URL");
#ifdef Q_OS_WIN
  const auto native = QDir::toNativeSeparators(slidePath);
  check(pdfPageArguments("SumatraPDF.exe", slide) == QStringList{"-page", "16", native} &&
        pdfPageArguments("AcroRd32.exe", slide) == QStringList{"/A", "page=16", native},
        "native PDF reader page switches");
  const auto args = pdfPageArguments("msedge.exe", slide);
  check(args.size() == 1 && args.first().endsWith(".PDF#page=16") &&
        args.first().contains("%20%231") && QUrl(args.first()).toLocalFile() == slidePath,
        "browser gets the entire PDF URL as one argument");
  check(pdfPageArguments("msedge.exe", QUrl::fromLocalFile(pdf)).isEmpty() &&
        pdfPageArguments("msedge.exe", documentLink("demo.pdf#page=0", root.path())).isEmpty() &&
        pdfPageArguments("msedge.exe", documentLink("demo.md#page=1", root.path())).isEmpty(),
        "ordinary links stay with the original handler");
#endif
  const auto special = root.filePath("子 dir/笔记 #1 (50%).md");
  check(MdStore::writeBytes(special, "test"), "create file with URL delimiters");
  const auto encoded = encodeFileLink(root.path(), special, true);
  check(QUrl(encoded).isRelative() && encoded.contains("子%20dir/笔记") && !encoded.contains('#') &&
        documentLink(encoded, root.path()).toLocalFile() == special &&
        encodeFileLink(root.path(), special, false).contains("子%20dir/笔记"),
        "relative and absolute file links round trip");
  check(MdStore::writeBytes(first, "[child](子%20dir/child.md#target)\n\n# End\n") &&
        MdStore::writeBytes(child, "Intro\n\n# Target\n\n[third](../note.TXT)\n") &&
        MdStore::writeBytes(root.filePath("note.TXT"), "last") &&
        MdStore::writeBytes(pdf, "test"), "write");
  check(QFileInfo(documentLink(child, root.path()).toLocalFile()) == QFileInfo(child) &&
        documentLink("https://example.org/abc", root.path()).scheme() == "https", "absolute links");
  NotebookWindow window(root.filePath("library"), first);
  check(window.start(), "start");
  window.show();
  app.processEvents();
  auto *editor = editorFor(window);
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(page, "file editor");
  auto *corner = window.menuBar()->cornerWidget();
  check(corner && corner->findChildren<QToolButton *>().size() >= 2, "navigation in menu corner");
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
  auto click = [](auto *edit, const QString &title) {
    auto cursor = edit->document()->find(title);
    check(!cursor.isNull(), "link label");
    cursor.setPosition(cursor.selectionStart() + 1);
    const auto pos = edit->cursorRect(cursor).center();
    check(edit->viewport()->rect().contains(pos), "link visible");
    const auto selection = edit->textCursor();
    const int scroll = edit->verticalScrollBar()->value();
    auto *opened = openLink([&] {
      QTest::mouseClick(edit->viewport(), Qt::LeftButton, Qt::ControlModifier, pos);
    });
    check(edit->textCursor().anchor() == selection.anchor() &&
          edit->textCursor().position() == selection.position() &&
          edit->verticalScrollBar()->value() == scroll, "selection and scroll unchanged");
    return opened;
  };
  auto *source = window.findChild<QMarkdownTextEdit *>();
  QAction *ctrlLinks = nullptr;
  for (auto *action : window.findChildren<QAction *>())
    if (action->text() == "按住 Ctrl 单击打开超链接")
      ctrlLinks = action;
  check(ctrlLinks && ctrlLinks->isCheckable() && !ctrlLinks->isChecked(), "single click default");
  auto plainClick = [&](auto *edit) {
    auto cursor = edit->document()->find("child");
    cursor.setPosition(cursor.selectionStart() + 1);
    const auto pos = edit->cursorRect(cursor).center();
    auto *view = edit->viewport();
    hover(edit);
    check(view->cursor().shape() == Qt::PointingHandCursor, "plain hover points at link");
    auto *opened = openLink([&] { QTest::mouseClick(view, Qt::LeftButton, {}, pos); });
    check(opened->windowTitle().contains("child.md"), "plain click follows relative link");
    closeWindow(opened);
    opened = openLink([&] {
      QTest::mouseDClick(view, Qt::LeftButton, {}, pos);
      QTest::mouseRelease(view, Qt::LeftButton, {}, pos);
    });
    check(!edit->textCursor().hasSelection() && opened->windowTitle().contains("child.md"),
          "double-click follows link without selecting a word");
    closeWindow(opened);
    ctrlLinks->trigger();
    check(preferences().value("linksRequireCtrl").toBool(), "Ctrl preference saved");
    QTest::mouseClick(view, Qt::LeftButton, {}, pos);
    app.processEvents();
    check(windows().size() == 1, "plain click edits link with Ctrl required");
  };
  hover(source);
  plainClick(source);
  source->setTextCursor(source->document()->find("End"));
  auto *fromSource = click(source, "child");
  check(source->isVisible() && fromSource->windowTitle().contains("child.md"),
        "source mode stays open");
  closeWindow(fromSource);
  ctrlLinks->trigger();
  editor->showSource(false);
  page->setFocus();
  app.processEvents();
  page->moveCursor(QTextCursor::End);
  plainClick(page);
  window.activateWindow();
  page->setFocus();
  check(QTest::qWaitFor([&] { return page->hasFocus(); }), "active after closing linked windows");
  page->moveCursor(QTextCursor::Start);
  editor->activateLink("#end");
  check(page->textCursor().block().text() == "End" && windows().size() == 1, "same page jump");
  QTest::keyClick(page, Qt::Key_Left, Qt::AltModifier);
  check(page->textCursor().block().text().contains("child"), "back to the original link");
  const auto original = page->toPlainText();
  page->moveCursor(QTextCursor::End);
  page->insertPlainText("dirty");
  page->setTextCursor(page->document()->find("dirty"));
  auto *childWindow = click(page, "child");
  ctrlLinks->trigger();
  auto *childPage = childWindow->findChild<QTextEdit *>();
  check(childWindow->windowTitle().contains("child.md") && childPage &&
        childPage->textCursor().block().text() == "Target", "relative markdown and heading");
  check(window.windowTitle().contains("index.md") && window.windowTitle().contains('*') &&
        page->toPlainText() == original + "dirty", "original file still dirty");
  QTextBrowser handler;
  QDesktopServices::setUrlHandler("file", &handler, "setSource");
#ifdef Q_OS_LINUX
  // Exercise the Qt fallback without launching the desktop PDF reader.
  const auto savedPath = qgetenv("PATH");
  QTemporaryDir emptyPath;
  qputenv("PATH", emptyPath.path().toLocal8Bit());
#endif
  editorFor(*childWindow)->activateLink("demo.pdf");
#ifdef Q_OS_LINUX
  qputenv("PATH", savedPath);
#endif
  QDesktopServices::unsetUrlHandler("file");
  check(QFileInfo(handler.source().toLocalFile()) == QFileInfo(pdf), "external application");
  auto *third = click(childPage, "third");
  closeWindow(childWindow);
  check(third->isVisible() && third->findChild<QTextEdit *>()->toPlainText() == "last",
        "uppercase TXT stays open after closing referring window");
  closeWindow(third);
  auto *same = openLink([&] { editor->activateLink("index.md#end"); });
  check(same->findChild<QTextEdit *>()->toPlainText() == original &&
        page->textCursor().selectedText() == "dirty", "explicit same-file link reads saved copy");
  closeWindow(same);
  QTimer::singleShot(0, [] {
    auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
    check(box && box->windowTitle() == "打开失败", "missing document warning");
    box->accept();
  });
  editor->activateLink("missing.md");
  check(windows().size() == 1 && page->textCursor().selectedText() == "dirty", "failed link preserves edits");
  window.activateWindow();
  page->setFocus();
  check(QTest::qWaitFor([&] { return page->hasFocus(); }), "reactivate original window");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  app.processEvents();
  check(page->toPlainText() == original, "original undo history intact");
  QTimer::singleShot(0, &window, [] {
    if (auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget()))
      for (auto *button : box->buttons())
        if (box->buttonRole(button) == QMessageBox::DestructiveRole) {
          button->click();
          return;
        }
  });
  check(window.close(), "close original");
  preferences().setValue("autoSave", true);
  NotebookWindow library(root.path());
  check(library.start(), "start library");
  library.show();
  editor = editorFor(library);
  page = dynamic_cast<WritingPage *>(library.findChild<QTextEdit *>());
  check(editor && page, "library editor");
  page->insertPlainText("original entry");
  editor->activateLink(QDir(editor->assetDirectory()).relativeFilePath(root.filePath("index.md")));
  check(windows() == QSet<NotebookWindow *>{&library} && library.windowTitle().contains("index.md"),
        "open notebook file in place");
  editor->activateLink("子%20dir/child.md#target");
  check(windows() == QSet<NotebookWindow *>{&library} && library.windowTitle().contains("child.md") &&
        page->textCursor().block().text() == "Target", "navigate within notebook in place");
  editor->activateLink("../main/今天/README.md");
  check(windows() == QSet<NotebookWindow *>{&library} && page->toPlainText() == "original entry" &&
        !page->pureMarkdown, "managed entry returns to library editor");
  auto *readOnly = editor->fileActions().readOnly;
  readOnly->trigger();
  editor->activateLink(QDir(editor->assetDirectory()).relativeFilePath(root.filePath("index.md")));
  check(readOnly->isChecked() && page->isReadOnly() && MdStore::tryWriteLock(first),
        "manual read-only follows entry to file without holding its lock");
  auto occupied = MdStore::tryWriteLock(child);
  check(bool(occupied), "lock second document");
  editor->activateLink("子%20dir/child.md");
  editor->activateLink("../main/今天/README.md");
  check(page->isReadOnly() && page->toPlainText() == "original entry" &&
        MdStore::tryWriteLock(root.filePath("main/今天/README.md")), "manual mode survives locked file");
  readOnly->trigger();
  check(!page->isReadOnly(), "manual mode clears on request");
  editor->activateLink("../../子%20dir/child.md");
  check(page->isReadOnly(), "lock conflict restricts file");
  editor->activateLink(QDir(editor->assetDirectory()).relativeFilePath(root.filePath("index.md")));
  check(!page->isReadOnly() && !readOnly->isChecked(), "temporary read-only ends on navigation");
  editor->activateLink("main/今天/README.md");
  occupied.reset();
  auto insert = [&](int kind, const QString &fragment = {}) {
    QTimer::singleShot(0, &library, [&] {
      auto *dialog = qobject_cast<QDialog *>(QApplication::activeModalWidget());
      check(dialog && dialog->windowTitle() == "插入链接", "link picker");
      for (auto *combo : dialog->findChildren<QComboBox *>())
        if (combo->findText("文件链接") >= 0)
          combo->setCurrentIndex(kind);
      if (kind == 1) {
        dialog->findChild<QLineEdit *>()->setText(special);
        dialog->findChild<QCheckBox *>()->setChecked(false);
      }
      if (!fragment.isEmpty())
        dialog->findChildren<QLineEdit *>().last()->setText(fragment);
      dialog->accept();
    });
    for (auto *action : library.findChildren<QAction *>())
      if (action->text() == "链接") {
        action->trigger();
        return;
      }
    check(false, "link action");
  };
  auto hrefAt = [&](const QString &label) {
    auto cursor = page->document()->find(label);
    check(!cursor.isNull(), "inserted link text");
    cursor.setPosition(cursor.selectionStart() + 1);
    return cursor.charFormat().anchorHref();
  };
  page->moveCursor(QTextCursor::End);
  insert(1);
  check(!preferences().value("relativeFileLinks", true).toBool() &&
        hrefAt(QFileInfo(special).fileName()).startsWith("file:"), "disable relative links");
  insert(2, "#^intro");
  check(hrefAt("今天") == "README.md#^intro",
        "page links keep a relative path and separate block fragment");
  return 0;
}
} // namespace link_navigation_probe
