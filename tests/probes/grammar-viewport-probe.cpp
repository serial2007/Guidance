#include "tests/probe.h"
#include <QtTest/QTest>

namespace grammar_viewport_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("grammar viewport: %s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  applyInterfaceStyle("Fusion");
  applyCursorBlink(false);
  preferences().setValue("grammarCheck", false);
  preferences().setValue("grammarLanguage", "en");
  preferences().setValue("bodyZoomFactor", 1.61);
  const auto file = root.filePath("grammar.md");
  const auto good = QStringLiteral("They are here.\n\n");
  const auto bad = QStringLiteral("He are here.\n\n");
  const auto body = bad + good.repeated(16) + "They is here.\n\n" + good.repeated(85) + bad.repeated(600);
  check(MdStore::writeBytes(file, body.toUtf8()), "write fixture");
  NotebookWindow window(root.path(), file);
  check(window.start(), "open fixture");
  window.setAttribute(Qt::WA_DontShowOnScreen);
  window.resize(1290, 850);
  window.show();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *status = window.findChild<QToolButton *>("grammarStatus");
  auto *percent = window.findChild<QLineEdit *>("zoomPercent");
  check(editor && page && status && percent, "missing controls");
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  flush();
  auto *view = page->viewport();
  const QPointer<QTextDocument> doc(page->document());
  auto windowSize = [&](bool top) {
    const auto visible = page->viewpoint().visibleBlocks();
    const auto sample = page->viewpoint().proseWindow();
    check(sample && sample->current() && sample->blocks() <= 256, "missing or oversized sample");
    const int first = doc->findBlock(sample->begin()).blockNumber();
    const int before = visible.first-first, after = first+sample->blocks()-visible.end;
    check((top ? first == 0 : before >= 12 && before <= 17) && after >= 12 && after <= 17,
          "grammar context is not bounded around the visible paragraphs");
    return sample->blocks();
  };
  const auto available = !GrammarCheck::command().isEmpty();
  windowSize(true);
  if (available) {
    auto waitFor = [&](int count) {
      const auto expected = QString("语法检查：%1 处").arg(count);
      if (!QTest::qWaitFor([&] { return status->text() == expected; }, 60000))
        qFatal("grammar viewport: expected %s, got %s", qPrintable(expected), qPrintable(status->text()));
    };
    status->click();
    waitFor(2);
    check(page->extraSelections().size() == 1, "only the first issue should be visible at 161%");
    auto zoom = [&](const QString &value) {
      QTest::mouseDClick(percent, Qt::LeftButton);
      QTest::keyClicks(percent, value);
      QTest::keyClick(percent, Qt::Key_Return);
      flush();
      check(!page->verticalScrollBar()->value(), "top-of-file zoom scrolled");
    };
    zoom("75%");
    check(QTest::qWaitFor([&] { return page->extraSelections().size() == 2; }, 5000),
          "zoom did not project the newly visible issue");
    flush();
    const auto issue = page->extraSelections().last().cursor;
    check(issue.selectedText() == "is", "wrong newly visible issue");
    // Inspect the real backing store. A forced render could mask a missing
    // repaint after the list of visible diagnostics changed.
    auto left = issue;
    left.setPosition(issue.selectionStart());
    const auto box = page->cursorRect(left).united(page->cursorRect(issue)).adjusted(-1, 0, 1, 4);
    auto *store = window.backingStore();
    auto *device = store ? store->paintDevice() : nullptr;
    check(device && device->devType() == QInternal::Image, "raster backing store");
    const auto scale = window.devicePixelRatioF();
    const auto start = view->mapTo(&window, box.topLeft());
    const auto shot = static_cast<QImage *>(device)->copy(
        QRectF(QPointF(start)*scale, QSizeF(box.size())*scale).toAlignedRect());
    bool red = false;
    for (int y = 0; y < shot.height() && !red; ++y)
      for (int x = 0; x < shot.width(); ++x) {
        const auto p = shot.pixel(x,y);
        red |= qRed(p)-qGreen(p) > 60 && qRed(p)-qBlue(p) > 35;
      }
    check(red, "newly exposed grammar wave was not painted");
    zoom("161%");
    check(QTest::qWaitFor([&] { return page->extraSelections().size() == 1; }, 5000),
          "zoom retained a hidden diagnostic");

    // Apply the external update through the same local reload path that
    // retains the live document. Neither old ranges nor counts may survive.
    const auto fixed = good.repeated(103) + bad.repeated(600);
    editor->reloadView(fixed, {}, {}, true);
    check(doc && page->document() == doc && doc->begin().text() == "They are here.", "local reload");
    check(page->extraSelections().isEmpty() && status->text() != "语法检查：2 处", "stale reload results");
    waitFor(0);
    status->click();
    check(!page->textCursor().hasSelection(), "jumped to a corrected error");
  }

  // An issue-free window must not suppress checking after a distant scroll.
  // Each sentence in this new window contributes exactly one occurrence.
  page->alignToViewportTop(QTextCursor(doc->findBlockByNumber(400)), view->height()/2);
  flush();
  const int nearby = windowSize(false);
  if (available) {
    const auto expected = QString("语法检查：%1 处").arg(nearby);
    check(QTest::qWaitFor([&] { return status->text() == expected && !page->extraSelections().isEmpty(); }, 60000),
          "distant local issue count or paint did not refresh");
  }
  return 0;
}
} // namespace grammar_viewport_probe
