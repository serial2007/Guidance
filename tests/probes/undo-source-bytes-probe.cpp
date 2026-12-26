#include "tests/probe.h"
#include <QtTest/QTest>

namespace undo_source_bytes_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("undo source: %s", message);
}
static QByteArray read(const QString &path) {
  QByteArray bytes;
  check(MdStore::readBytes(path, bytes), "read fixture");
  return bytes;
}
static void deferredParagraphs() {
  for (int depth : {0, 1, 50}) {
    Rendering::ViewportControl<QTextEdit> view;
    view.setPlainText("top\nabc\n\n漢字\nxyz\nuntouched\nend");
    auto *doc = view.document();
    auto marked = doc->find("漢字");
    QTextCharFormat strong;
    strong.setFontWeight(QFont::Bold);
    marked.mergeCharFormat(strong);
    auto title = QTextCursor(doc->findBlockByNumber(1));
    auto format = title.blockFormat();
    format.setHeadingLevel(2);
    title.setBlockFormat(format);
    const auto original = doc->toPlainText();
    UndoHistory history;
    history.bind(doc);
    history.setLimits(depth, depth);
    auto baseline = history.deferredBaseline();
    auto verify = [&] {
      const auto copy = baseline();
      check(copy->toPlainText() == original && copy->findBlockByNumber(1).blockFormat().headingLevel() == 2 &&
            copy->find("漢字").charFormat().fontWeight() == QFont::Bold, "restore original text and styles");
    };
    LayoutTrace::Sample trace;
    {
      QScopedValueRollback<LayoutTrace::Sample *> record(LayoutTrace::current, &trace);
      for (int pass = 0; pass < 60; ++pass) {
        for (int row : {3, 2, 1, 4}) {
          QTextCursor c(doc->findBlockByNumber(row));
          c.insertBlock();
          c.insertText("extra");
          c.deletePreviousChar();
          c.movePosition(QTextCursor::StartOfBlock);
          c.deletePreviousChar();
        }
      }
    }
    check(trace.deferredRows == 4 && !trace.clones && !trace.fullFragments,
          "repeated splices retained intermediate paragraphs");
    check(history.snapshot().past.size() == depth, "deferred baseline changed undo depth");
    verify();
    // An untouched gap must stay outside the retained span.
    QTextCursor edge(doc->lastBlock());
    edge.insertBlock();
    edge.insertText("tail");
    verify();
    if (depth) {
      check(history.step(&view, false) && history.step(&view, true), "undo redo after many local splices");
      verify();
    }
  }
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  deferredParagraphs();
  const QByteArray original = "**CSMA/CD（带冲突检测的载波监听多路访问）\\*\\*  \r\n\r\n末行\n尾部";
  const auto path = root.filePath("main/Root/README.md");
  const auto cache = MdStore::richFile(path);
  QTextDocument doc;
  Markdown::read(&doc, RawCode::normalized(QString::fromUtf8(original)));
  const auto legacy = QByteArray("<!-- Guidance file version=\"") + MdStore::Version +
      "\" sha256=\"" + MdStore::hash(original) + "\" -->\n" + RichDocument::write(&doc).toUtf8();
  check(QDir(root.path()).mkpath("main/Root"), "create fixture");
  createTestIndex(QDir(root.path()), QJsonArray{QJsonObject{{"title", "Root"}, {"sourcePath", "f0"},
      {"kind", "first"}, {"file", "main/Root/README.md"}}});
  for (bool standalone : {true, false}) {
    check(MdStore::writeBytes(path, original) && MdStore::writeBytes(cache, legacy), "fixture");
    NotebookWindow window(root.path(), standalone ? path : QString());
    check(window.start(standalone ? QString() : QStringLiteral("main/Root/README.md")), "open");
    window.show();
    app.processEvents();
    Editor *editor = nullptr;
    for (auto *w : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(w)))
        break;
    check(editor, "editor");
    auto *body = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    auto *source = window.findChild<QMarkdownTextEdit *>();
    for (bool raw : {false, true}) {
      editor->showSource(raw);
      auto *view = raw ? static_cast<QWidget *>(source) : body;
      const auto title = window.windowTitle();
      auto cursor = editor->editingCursor();
      cursor.movePosition(QTextCursor::End);
      editor->setEditingCursor(cursor);
      QTest::keyClicks(view, "x");
      check(editor->stepHistory(false), "undo");
      app.processEvents();
      check(window.windowTitle() == title, "stale dirty marker");
      editor->fileActions().save->trigger();
      check(read(path) == original && read(cache) == legacy, "save after undo");
      check(editor->stepHistory(true) && editor->stepHistory(false), "redo and undo");
      editor->fileActions().saveAll->trigger();
      check(read(path) == original && read(cache) == legacy, "save all after undo");
    }
    editor->showSource(false);
    body->moveCursor(QTextCursor::End);
    QTest::keyClicks(body, "a");
    check(editor->stepHistory(false), "branch undo");
    QTest::keyClicks(body, "b");
    check(!editor->stepHistory(true) && editor->stepHistory(false), "branch redo cleared");
    editor->fileActions().save->trigger();
    check(read(path) == original && read(cache) == legacy, "branch undo preserves original");
    editor->showSource(true);
    auto *ending = window.findChild<QComboBox *>("sourceLineEnding");
    ending->setCurrentIndex(1 - ending->currentIndex());
    editor->fileActions().save->trigger();
    check(read(path) != original, "explicit line ending change lost");
    editor->showSource(false);
    body->history.setLimits(1, 1);
    body->moveCursor(QTextCursor::End);
    body->insertPlainText("aa");
    body->moveCursor(QTextCursor::Start);
    body->insertPlainText("bb");
    check(editor->stepHistory(false) && !editor->stepHistory(false), "history limit");
    editor->fileActions().save->trigger();
    check(read(path).contains("aa") && !read(path).startsWith("bb"), "truncated stack stays dirty");
    check(window.close(), "close");
  }
  return 0;
}
} // namespace undo_source_bytes_probe
