#include "tests/probe.h"
#include "document/textdiff.h"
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
static void clippedInput() {
  using namespace SourceFormat;
  QString paste = QString(65536, u'x') + QStringLiteral("\r\n🌱!");
  PieceText live;
  check(live.replace(0, 0, paste) && !paste.isDetached(), "unmodified input remains shared");
  {
    const auto saved = live;
    check(live.replace(0, 65536, {}) && saved.text(0, saved.size()) == paste &&
          !paste.isDetached(), "history keeps the uncut input");
  }
  check(paste.isDetached() && live.text(0, 5) == QStringLiteral("\r\n🌱!") &&
        !live.text(1, 1) && !live.text(2, 1), "tiny suffix releases paste without splitting units");
  check(live.replace(0, 2, {}) && live.replace(2, 1, QStringLiteral("?")), "edit detached suffix");
  QString visited;
  live.visit([](int, int) { check(false, "survivor became original"); },
             [&](const QString &part) { visited += part; });
  check(visited == QStringLiteral("🌱?") && live.text(0, 3) == visited, "logical and storage offsets");

  // Cut both edge pieces and drop multiple interior pages in one operation.
  QString left(32768, u'a'), right(32768, u'b');
  OriginRuns runs;
  runs.replace(0, 0, left);
  for (int i = 0; i < 300; ++i) runs.replace(runs.covered(), 0, QString::number(i));
  runs.replace(runs.covered(), 0, right);
  runs.replace(2, runs.covered()-5, QString());
  check(left.isDetached() && right.isDetached() && runs.text(0, 5) == QStringLiteral("aabbb"),
        "cross-page clips release both owners");

  // A spelling belongs to a whole fragment. A shift keeps it, a cut does not.
  OriginRuns marked{{0, 0, 4}};
  marked.replace(2, 0, QStringLiteral("read"));
  QString spelling(8192, u'x');
  const auto initial = marked.gapAt(2, 4);
  check(initial && marked.describe(*initial, 4, {2, 0, 4, 2, 2, spelling}), "describe original gap");
  marked.replace(0, 0, QStringLiteral("!"));
  const auto shifted = marked.gapAt(3, 4);
  check(shifted && marked.description(*shifted) && !spelling.isDetached(), "shift preserves spelling");
  marked.replace(4, 2, QString());
  const auto clipped = marked.gapAt(3, 4);
  check(clipped && spelling.isDetached() && marked.text(3, 2) == QStringLiteral("rd") &&
        !marked.description(*clipped), "partial input releases whole spelling");
}
static void externalSplices() {
  SourceFormat::PieceText live;
  QString before;
  for (int n = 0; n < 512; ++n) {
    auto part = QStringLiteral("第%1行🌱\n").arg(n);
    check(live.replace(live.size(), 0, part), "fragmented source");
    before += part;
  }
  const auto original = live;
  auto after = before;
  after.replace("第0行", "第一百行").replace("第511行", "尾");
  const auto changes = TextDiff::changes(before, after);
  check(changes.size() >= 2 && live.applyChanges(before, after, changes), "two distant external edits");
  const int src = before.indexOf("第256行"), dst = after.indexOf("第256行");
  check(original.text(0, original.size()) == before && live.text(0, live.size()) == after &&
        live.sharesLeafWith(dst, original, src), "middle leaf survives a changed prefix and suffix");
  const auto saved = live;
  check(live.applyChanges(after, after, {}) && live.sharesLeafWith(0, saved, 0) &&
        live.sharesLeafWith(live.size()-1, saved, saved.size()-1), "no-op reuses both edge leaves");
  check(!live.applyChanges(after, before, {changes.first()}) && live.sharesLeafWith(0, saved, 0) &&
        live.text(0, live.size()) == after, "incomplete batch leaves the original tree intact");
  const auto units = QStringLiteral("a🌱\r\nz");
  SourceFormat::PieceText exact(units);
  for (int cut : {2, 4}) {
    const auto split = QString(units).insert(cut, u'x');
    check(!exact.applyChanges(units, split, {{cut, 0, cut, 1}}) && exact.text(0, exact.size()) == units,
          "a splice cannot split a surrogate pair or CRLF");
  }
}
static void replayStorage() {
  auto exercise = [](auto &view, bool raw) {
    const auto initial = QStringLiteral("first\nlast");
    view.setPlainText(initial);
    auto *doc = view.document();
    UndoHistory history;
    history.bind(doc, raw ? &initial : nullptr);
    history.setLimits(1, 1);
    const auto inserted = QStringLiteral("a long line of text\n").repeated(512);
    QTextCursor c(doc);
    c.insertText(inserted);
    const int steps = doc->availableUndoSteps();
    check(steps > 0 && !history.step(&view, true) && doc->availableUndoSteps() == steps,
          "rejected replay disturbed native input");
    int native = 0;
    QObject::connect(doc, &QTextDocument::undoCommandAdded, &history, [&] { ++native; });
    for (int cycle = 0; cycle < 4; ++cycle) {
      check(history.step(&view, false) && doc->toPlainText() == initial &&
            !history.canUndo() && history.canRedo(), "undo one complete insertion");
      check(history.step(&view, true) && doc->toPlainText() == inserted + initial &&
            history.canUndo() && !history.canRedo(), "redo one complete insertion");
      check(!native && !doc->availableUndoSteps() && doc->isUndoRedoEnabled(),
            "replay grew a second undo stack");
    }
    QTextCursor(doc).insertText("!");
    check(native && history.step(&view, false) && doc->toPlainText() == inserted + initial,
          "first input after replay lost its undo boundary");
  };
  Rendering::ViewportControl<QTextEdit> body;
  Rendering::ViewportControl<QPlainTextEdit> source;
  exercise(body, false);
  exercise(source, true);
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
  clippedInput();
  externalSplices();
  replayStorage();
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
