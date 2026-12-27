#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace reload_font_probe {
int run(int argc, char **argv) {
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  QApplication app(argc, argv);
  QTemporaryDir tmp;
  dataDirectory() = tmp.path();
  initializePreferences(preferences());
  TestFonts fonts;
  fonts.apply();
  Editor editor;
  editor.resize(980, 650);
  editor.show();
  auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  if (!page) return 1;
  const auto tail = QStringLiteral("\n\nOther paragraphs 保持不动。").repeated(80);
  const auto start = QStringLiteral("First\n\n");
  editor.loadFile(start + "修改前" + tail, {});
  app.processEvents();
  QPointer<QTextDocument> doc = page->document();
  if (!page->viewpoint().windowed()) return 2;
  // Checking only the settled frame misses an unstyled replacement
  // followed by a second notification that patches its font.
  int publications = 0;
  bool valid = true;
  auto check = [&] {
    const auto block = doc->findBlockByNumber(1);
    for (const auto &token : {QStringLiteral("中文"), QStringLiteral("ABC"), QStringLiteral("测试")}) {
      const auto at = block.text().indexOf(token);
      if (at < 0) continue;
      QTextCursor c(block);
      c.setPosition(block.position()+at);
      c.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      const auto expected = token == "ABC" ? fonts.latin : fonts.primary;
      valid &= c.charFormat().fontFamilies().toStringList().value(0) == expected;
      valid &= page->viewpoint().displayFormat(c).fontFamilies().toStringList().value(0) == expected;
    }
    ++publications;
  };
  const auto connection = QObject::connect(doc, &QTextDocument::contentsChanged, &editor, check);
  QString prior = editor.currentMarkdown();
  for (const QString &line : QStringList{"中文ABC123测试", "中文**ABC**测试", "中文ABC测试"}) {
    const auto next = start + line + tail;
    const int previous = publications;
    editor.reloadView(next, {}, {}, true);
    app.processEvents();
    if (!doc || page->document() != doc || publications == previous) return 3;
    check();
    if (!valid || editor.currentMarkdown() != next || editor.hasPendingEdits() || !page->history.canUndo())
      return 4;
    if (!editor.stepHistory(false) || editor.currentMarkdown() != prior || !valid) return 5;
    if (!editor.stepHistory(true) || editor.currentMarkdown() != next || !valid) return 6;
    prior = next;
  }
  QObject::disconnect(connection);
  editor.loadFile("old\r\n\r\n原文", {});
  editor.reloadView("外部 **new**\n", {}, {}, true);
  editor.reloadView("外部 **new**\n", {}, {}, true);
  editor.showSource(true);
  if (!editor.stepHistory(false) || editor.currentMarkdown() != "old\r\n\r\n原文" ||
      editor.stepHistory(false)) return 7;
  editor.showSource(false);
  if (!editor.stepHistory(true) || editor.currentMarkdown() != "外部 **new**\n") return 8;
  auto *raw = editor.findChild<QMarkdownTextEdit *>();
  if (!raw) return 9;
  for (bool source : {false, true}) {
    auto append = [&] {
      auto c = editor.editingCursor();
      c.movePosition(QTextCursor::End);
      editor.setEditingCursor(c);
      QTest::keyClicks(source ? static_cast<QWidget *>(raw) : page, "x");
      editor.flushContent();
    };
    // An external replacement is one command between local edits, even
    // if both sides of the replacement have the same character count.
    editor.loadFile("base", {}, {}, source);
    append();
    if (editor.currentMarkdown() != "basex") return 10;
    editor.reloadView("disk1", {}, {}, true);
    editor.reloadView("disk2", {}, {}, true);
    auto step = [&](bool redo, const QString &expected) {
      return editor.stepHistory(redo) && editor.currentMarkdown() == expected;
    };
    if (!step(false, "disk1") || !step(false, "basex") || !step(false, "base") ||
        editor.stepHistory(false)) return 11;
    if (!step(true, "basex") || !step(true, "disk1") || !step(true, "disk2") ||
        editor.stepHistory(true)) return 12;

    // The unused peer can still hold a redo endpoint when the active
    // pane branches. First opening that peer must not resurrect it.
    editor.loadFile("old", {}, {}, source);
    editor.reloadView("new", {}, {}, true);
    if (!step(false, "old")) return 13;
    append();
    if (editor.currentMarkdown() != "oldx") return 14;
    editor.showSource(!source);
    if (editor.stepHistory(true) || editor.currentMarkdown() != "oldx") return 15;
    editor.showSource(source);
    if (!step(false, "old") || editor.stepHistory(false)) return 16;
    editor.loadFile("unrelated", {}, {}, !source);
    editor.showSource(!source);
    if (editor.stepHistory(false) || editor.stepHistory(true) ||
        editor.currentMarkdown() != "unrelated") return 17;
  }
  return 0;
}
}
