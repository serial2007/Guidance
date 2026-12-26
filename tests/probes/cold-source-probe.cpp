#include "tests/probe.h"
#include <QtTest/QTest>

namespace cold_source_probe {
static void check(bool ok, const char *reason) {
  if (!ok) qFatal("cold source: %s", reason);
}

static int position(const QString &text, bool repeated) {
  if (!repeated) return 0;
  int at = -1;
  for (int i = 0; i < 801; ++i) {
    at = int(text.indexOf("Alpha", at+1));
    check(at >= 0, "missing duplicate occurrence");
  }
  return at+2;
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  const auto repeated = QStringLiteral("相同段落 🌱 Alpha  **保留加粗** 和空格。\n\n").repeated(512);
  const auto original = "First paragraph\r\n\r\n" + repeated + "\n" + repeated + "Last paragraph\r\n";
  for (bool reload : {false, true}) {
    const auto file = root.filePath(reload ? "reload.md" : "first.md");
    auto disk = original;
    check(MdStore::writeBytes(file, disk.toUtf8()), "write fixture");
    NotebookWindow window(root.path(), file);
    check(window.start(), "open Markdown file");
    window.resize(1050, 720);
    window.show();
    app.processEvents();
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    auto *source = window.findChild<QMarkdownTextEdit *>();
    check(editor && page && source && !editor->inSource() && !page->isReadOnly(), "editable body");
    auto cold = [&] {
      return !editor->inSource() && source->document()->isEmpty() && source->document()->blockCount() == 1;
    };
    check(cold() && !editor->hasPendingEdits() && editor->currentMarkdown() == disk,
          "opening the body built a hidden source document or changed the original");
    const auto *body = page->document();
    if (reload) {
      disk.replace("First paragraph", "Updated first paragraph").replace("Last paragraph", "Updated last paragraph");
      LayoutTrace::Sample work;
      work.event.start();
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      check(MdStore::writeBytes(file, disk.toUtf8()), "replace the file on disk");
      check(QTest::qWaitFor([&] { return page->document()->begin().text() == "Updated first paragraph"; }, 5500),
            "automatic reload did not reach the body");
      check(cold() && !editor->hasPendingEdits() && editor->currentMarkdown() == disk &&
            page->document() == body && !work.parse && !work.clones && !work.partitions &&
            !page->document()->find("Updated last paragraph").isNull(),
            "external edits rebuilt the body, populated hidden source or lost line endings");
    }
    const auto untouched = disk.toUtf8();
    auto visible = page->toPlainText();
    const int at = position(visible, reload), rawAt = position(RawCode::normalized(disk), reload);
    QTextCursor cursor(page->document());
    cursor.setPosition(at);
    page->setTextCursor(cursor);
    page->setFocus();
    QTest::keyClick(page, Qt::Key_X);
    app.processEvents();
    visible.insert(at, 'x');
    disk.insert(position(disk, reload), 'x');
    check(cold() && editor->hasPendingEdits() && page->toPlainText() == visible, "typing warmed hidden source");
    editor->showSource(true);
    app.processEvents();
    check(editor->inSource() && editor->hasPendingEdits() && source->toPlainText() == RawCode::normalized(disk) &&
          source->textCursor().position() == rawAt+1 && !editor->stepHistory(false),
          "first source visit lost the draft or caret, or created a phantom undo");
    editor->showSource(false);
    app.processEvents();
    check(!editor->inSource() && page->document() == body && page->toPlainText() == visible &&
          page->textCursor().position() == at+1 && editor->hasPendingEdits(),
          "returning to the body rebuilt or changed the live draft");
    QByteArray saved;
    check(MdStore::readBytes(file, saved) && saved == untouched, "view switching modified the file before save");
    editor->fileActions().save->trigger();
    check(!editor->hasPendingEdits() && editor->currentMarkdown() == disk &&
          MdStore::readBytes(file, saved) && saved == disk.toUtf8(), "save changed untouched bytes or line endings");
    check(window.close(), "close clean file");
  }
  return 0;
}
} // namespace cold_source_probe
