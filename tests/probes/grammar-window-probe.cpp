#include "tests/probe.h"
#include <QtTest/QTest>

namespace grammar_window_probe {
static void check(bool ok, const char *why) {
  if (!ok) qFatal("grammar window: %s", why);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
#ifdef Q_OS_WIN
  if (!qEnvironmentVariableIsSet("LANGUAGETOOL_HOME")) {
    const auto base = qEnvironmentVariable("LOCALAPPDATA");
    const auto path = base + "/Programs/Guidance/LanguageTool";
    if (!base.isEmpty() && QFileInfo::exists(path + "/languagetool-commandline.jar"))
      qputenv("LANGUAGETOOL_HOME", path.toUtf8());
  }
#endif
  const bool available = !GrammarCheck::command().isEmpty();
  QTemporaryDir data;
  dataDirectory() = data.path();
  initializePreferences(preferences());
  preferences().setValue("grammarCheck", false);
  preferences().setValue("grammarLanguage", "auto");
  NotebookWindow window(data.path());
  check(window.start(), "startup");
  window.resize(1180, 760);
  window.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *status = window.findChild<QToolButton *>("grammarStatus");
  auto *toggle = window.findChild<QAction *>("grammarCheck");
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  check(page && editor && status && toggle && toggle->isEnabled() == available, "grammar controls");
  const auto gap = QStringLiteral("The cat sleeps.\n\n").repeated(3000);
  // All English sentences stay short. This exercises the same three explicit
  // locale variants across both full and bundled LanguageTool distributions.
  const auto middle = QStringLiteral("🌱我已经消毁了所有文件。\n\nHe are here.\n\nこれわ本です。\n\n"
                                     "`He are here.`\n\n```cpp\nHe are here.\n```\n\n");
  editor->loadFile(gap + middle + gap + QStringLiteral("🌱我们应该削减不必要的开消。"), {});
  page->setFocus();
  app.processEvents();
  auto *doc = page->document();
  auto *bar = page->verticalScrollBar();
  const auto word = doc->find("消毁");
  const auto tail = doc->find("开消");
  auto *percent = window.findChild<QLineEdit *>("zoomPercent");
  check(percent && !word.isNull() && !tail.isNull(), "fixture");
  const int initialHeight = page->height();
  auto endOfTrack = [&](int height) {
    page->setFixedHeight(height);
    app.processEvents();
    page->viewpoint().scrollTo(0);
    page->viewpoint().scrollTo(bar->maximum());
    app.processEvents();
    const auto snapshot = page->viewpoint().proseWindow();
    const auto rect = page->cursorRect(tail);
    if (!snapshot || snapshot->begin() <= 0 || snapshot->limit() != doc->characterCount() ||
        !snapshot->text().contains("开消") || !rect.intersects(page->viewport()->rect()))
      qFatal("grammar window: last line outside viewport at height %d, zoom %.2f, y=%d h=%d, scroll=%d/%d",
             height, page->viewpoint().displayZoom(), rect.y(), rect.height(), bar->value(), bar->maximum());
  };
  check(initialHeight > 300, "initial page height");
  endOfTrack(initialHeight);
  endOfTrack(150);
  for (int zoom : {161, 100}) {
    QTest::mouseDClick(percent, Qt::LeftButton);
    QTest::keyClicks(percent, QString::number(zoom) + "%");
    QTest::keyClick(percent, Qt::Key_Return);
    app.processEvents();
    check(qAbs(page->viewpoint().displayZoom() - zoom / 100.) < .001, "custom zoom");
    endOfTrack(initialHeight);
    endOfTrack(150);
  }
  page->viewpoint().scrollTo(0);
  app.processEvents();
  if (!available) {
    qInfo("grammar window: geometry verified, optional local LanguageTool is unavailable");
    return 0;
  }
  auto count = [&](int expected) {
    const auto wanted = QString("语法检查：%1 处").arg(expected);
    if (!QTest::qWaitFor([&] { return status->text() == wanted; }, 30000))
      qFatal("grammar window: expected %d, got %s; scroll=%d/%d",
             expected, qPrintable(status->text()), bar->value(), bar->maximum());
  };
  auto marked = [&](const QTextCursor &where) {
    const auto selections = page->extraSelections();
    return std::any_of(selections.cbegin(), selections.cend(), [&](const auto &s) {
      return s.format.hasProperty(WritingPage::GrammarWave) && s.cursor.selectionStart() == where.selectionStart() &&
             s.cursor.selectionEnd() == where.selectionEnd();
    });
  };
  auto jump = [&](const QTextCursor &where) {
    status->click();
    check(QTest::qWaitFor([&] {
      const auto c = page->textCursor();
      return c.selectionStart() == where.selectionStart() && c.selectionEnd() == where.selectionEnd() &&
             page->viewport()->rect().intersects(page->cursorRect()) && marked(where);
    }, 6000), "jump selected an offscreen or unmarked word");
  };

  const auto first = page->viewpoint().proseWindow();
  check(first && !first->begin() && first->blocks() <= Rendering::ProseWindow::maxBlocks &&
        first->limit() < word.selectionStart(), "first window cannot see middle or tail");
  status->click();
  count(0);
  check(toggle->isChecked() && page->extraSelections().isEmpty(), "clean first page");
  // Only use the scrollbar. A caret- or issue-driven refresh misses this jump.
  page->viewpoint().scrollTo(bar->maximum());
  count(1);
  check(QTest::qWaitFor([&] { return marked(tail); }, 3000), "tail wave after a clean viewport");
  jump(tail);
  QMenu suggestions;
  page->grammarMenu(suggestions, tail.selectionStart());
  check(!suggestions.actions().isEmpty() && suggestions.actions().first()->text() == "开销", "Chinese replacement");
  suggestions.actions().first()->trigger();
  count(0);
  check(doc->find("开消").isNull() && !doc->find("开销").isNull() && page->extraSelections().isEmpty(),
        "edit refreshes the current window");

  // The checker has context beyond the painted area. Navigation must make
  // the next target visible before creating its nonempty selection.
  QTextCursor above(doc->findBlockByNumber(word.blockNumber() - 9));
  page->setTextCursor(above);
  page->alignToViewportTop(above, 0);
  app.processEvents();
  const auto context = page->viewpoint().proseWindow();
  check(context && context->begin() > 0 && context->limit() < tail.selectionStart() &&
        context->text().contains("消毁") && context->text().count("He are here.") == 1 &&
        !page->viewpoint().visibleBlocks().contains(word.blockNumber()),
        "nearby context includes prose, skips code and stays offscreen");
  count(3);
  jump(word);
  jump(doc->find("are", word.selectionEnd()));
  jump(doc->find("これわ"));
  check(page->textCursor().selectedText() == "これわ", "ordered language jumps");
  toggle->trigger();
  check(!toggle->isChecked() && page->extraSelections().isEmpty(), "disable clears marks");
  return 0;
}
} // namespace grammar_window_probe
