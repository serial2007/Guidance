#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace defaults_refresh_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("default refresh: %s", what);
}

template<class T> static T *widget(NotebookWindow &window) {
  for (auto *w : window.findChildren<QWidget *>())
    if (auto *p = dynamic_cast<T *>(w))
      return p;
  qFatal("missing editor widget");
  Q_UNREACHABLE();
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  const TestFonts fonts;
  fonts.apply();
  const auto first = root.filePath("a.md"), second = root.filePath("b.md");
  const QString text = "# Title\n\nbody 中文\n\n`inline`\n\n```cpp\nfence\n```\n";
  check(MdStore::writeBytes(first, text.toUtf8()) && MdStore::writeBytes(second, text.toUtf8()), "fixtures");
  NotebookWindow a(root.path(), first), b(root.path(), second);
  check(a.start() && b.start(), "open");
  auto zoom = [&](NotebookWindow &window, const QString &label) {
    window.show();
    app.processEvents();
    auto *ed = widget<Editor>(window);
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == label) {
        action->trigger();
        ed->showSource(true);
        action->trigger();
        ed->showSource(false);
        app.processEvents();
        return;
      }
    qFatal("missing zoom action");
  };
  zoom(a, "放大");
  zoom(b, "缩小");
  auto *page = widget<WritingPage>(a);
  auto *source = widget<QMarkdownTextEdit>(a);
  const auto factor = page->viewpoint().displayZoom();
  const auto sourceSize = source->font().pointSizeF();
  auto cursor = page->document()->find("body");
  cursor.clearSelection();
  page->setTextCursor(cursor);
  QTest::keyClicks(page, "a");
  app.processEvents();

  preferences().setValue("fontSize", 18);
  preferences().setValue("englishFontOverride", fonts.otherLatin);
  preferences().setValue("codeFont", fonts.otherMono);
  widget<Office>(b)->refreshDefaultFonts();
  app.processEvents();
  check(qAbs(page->viewpoint().displayZoom() - factor) < 0.001 &&
        qAbs(source->font().pointSizeF() - sourceSize) < 0.001, "independent window zoom");
  check(qAbs(page->viewpoint().displayFont().pointSizeF() - 18 * factor) < 0.01 &&
        qAbs(page->viewpoint().displayFormat(page->document()->find("Title")).fontPointSize() - 36 * factor) < 0.01,
        "body and heading sizes");
  check(source->font().family() == fonts.otherMono &&
        page->document()->find("inline").charFormat().fontFamilies().toStringList().value(0) == fonts.otherMono &&
        page->document()->find("fence").charFormat().fontFamilies().toStringList().value(0) == fonts.otherMono,
        "monospace default shared with source and code");
  auto family = [&] { return page->document()->find("body").charFormat().fontFamilies().toStringList().value(0); };
  check(family() == fonts.otherLatin && page->history.canUndo(), "new default family");
  page->undoWithCursor();
  app.processEvents();
  check(family() == fonts.otherLatin && !page->toPlainText().contains("bodya"), "undo uses current default");
  page->redoWithCursor();
  app.processEvents();
  check(family() == fonts.otherLatin && page->toPlainText().contains("bodya"), "redo uses current default");
  check(!widget<WritingPage>(b)->history.canUndo() && widget<Editor>(b)->currentMarkdown() == text,
        "clean window unchanged");
  return 0;
}
} // namespace defaults_refresh_probe
