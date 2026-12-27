#include "tests/probe.h"
#include "tests/testfonts.h"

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
  for (const QString &line : QStringList{"中文ABC123测试", "中文**ABC**测试", "中文ABC测试"}) {
    const auto next = start + line + tail;
    const int previous = publications;
    editor.reloadView(next, {}, {}, true);
    app.processEvents();
    if (!doc || page->document() != doc || publications == previous) return 3;
    check();
    if (!valid || editor.currentMarkdown() != next || editor.hasPendingEdits() || page->history.canUndo())
      return 4;
  }
  QObject::disconnect(connection);
  return 0;
}
}
