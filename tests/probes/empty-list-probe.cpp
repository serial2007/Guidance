#include "tests/probe.h"

namespace empty_list_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  for (const auto &source : QStringList{"- first\n- second\n- third", "* first\n* second\n* third",
       "+ first\n+ second\n+ third", "1. first\n2. second\n3. third", "1) first\n2) second\n3) third",
       "- [x] first\n- [ ] second\n- [x] third"}) {
    for (bool pure : {false, true}) {
      for (int i = 0; i < 3; ++i) {
        QTextDocument doc;
        Markdown::read(&doc, source);
        const auto block = doc.findBlockByNumber(i);
        QTextCursor cursor(block);
        cursor.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
        cursor.removeSelectedText();
        const auto saved = Markdown::write(&doc, pure);
        QTextDocument reopened;
        Markdown::read(&reopened, saved);
        const auto empty = reopened.findBlockByNumber(i);
        if (reopened.toPlainText() != doc.toPlainText() || !empty.textList() ||
            empty.textList()->count() != 3 || empty.blockFormat().marker() != block.blockFormat().marker() ||
            Markdown::write(&reopened, pure) != saved)
          qFatal() << "lost list item" << source << pure << i << saved << reopened.toPlainText();
      }
    }
  }
  QTextDocument doc;
  Markdown::read(&doc, "Title\n-\n\n```text\n- \n1. \n```");
  if (doc.begin().blockFormat().headingLevel() != 2 || doc.toPlainText().contains(QChar(0xe003)))
    qFatal("empty item detection corrupted a heading or fenced code");
  const auto file = root.filePath("note.md");
  const QByteArray original = "1.  \r\n2.  text\r\n3.  \r\n";
  if (!MdStore::writeBytes(file, original))
    return 1;
  NotebookWindow window(root.path(), file);
  if (!window.start())
    return 2;
  window.show();
  app.processEvents();
  for (auto *a : window.findChildren<QAction *>())
    if (a->text() == "保存")
      a->trigger();
  QByteArray bytes;
  if (!window.close() || !MdStore::readBytes(file, bytes) || bytes != original)
    qFatal("empty list changed on save without edits");
  return 0;
}
} // namespace empty_list_probe
