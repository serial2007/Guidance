#include "tests/probe.h"
#include <QtTest/QTest>

namespace complex_viewpoint_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("pureMarkdown", false);
  preferences().setValue("bodyZoomFactor", 1.);
  preferences().setValue("cursorBlink", false);
  preferences().setValue("codeBlockShading", true);
  preferences().setValue("codeLineNumbers", true);
  QImage image(180, 72, QImage::Format_ARGB32_Premultiplied);
  image.fill(QColor("#3176a8"));
  const auto photo = root.filePath("example.png");
  if (!image.save(photo)) return 1;
  NotebookWindow window(root.path());
  if (!window.start()) return 2;
  window.resize(1180, 800);
  window.show();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!editor || !page) return 3;
  auto pump = [&] { for (int i=0; i<3; ++i) app.processEvents(); };
  auto pixels = [&] { return page->viewport()->grab().toImage(); };
  const QString padding = QStringLiteral("正文保留原始空格  ABC 和标点。重复段落用来检查远处对象。\n\n").repeated(130);
  auto zoom = [&](QString name) {
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == name) {
        action->trigger();
        pump();
        return;
      }
    qFatal("missing zoom command");
  };
  int failures = 0;
  const QStringList objects{
    "~~~text\n第一行 abc\n第二行 ──→ 数字 123\n第三行\n~~~",
    "前<ruby>競合<rt>きょうごう</rt></ruby>後",
    "行内公式 $x^2+1$ 测试",
    QStringLiteral("![示例](%1)").arg(QUrl::fromLocalFile(photo).toString()),
    "| 名称 | Value |\n|---|---|\n| 文字 | 123 |\n| 测试 | 456 |"
  };
  for (int i=0;i<objects.size();++i) {
    qputenv("GUIDANCE_WINDOWED_EDIT", "0");
    const auto body = "开头\n\n" + objects.at(i) + "\n\n尾部\n\n" + padding + objects.at(i) + "\n\n末尾";
    editor->load(body, {});
    editor->setReadOnly(true);
    page->clearFocus();
    page->viewpoint().scrollTo(0);
    pump();
    auto *doc = page->document();
    const auto original = doc->toPlainText();
    int matches = 0;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      if (i == 0 && Markdown::code(b)) ++matches;
      if (i == 4 && QTextCursor(b).currentTable()) ++matches;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment().charFormat();
        if ((i == 1 && f.hasProperty(Ruby::Reading)) ||
            (i == 2 && FormulaMeta::isFormula(f)) ||
            (i == 3 && f.isImageFormat() && !FormulaMeta::isFormula(f))) ++matches;
      }
    }
    if (matches < 2) qFatal("missing typed fixture %d", i);
    window.resize(1011,796);
    pump();
    const auto narrow = pixels();
    window.resize(1180,800);
    pump();
    zoom("放大");
    const auto bigger = pixels();
    zoom("缩小");
    const int revision = doc->revision();
    const auto reference = pixels();
    const auto ratio = qEnvironmentVariable("GUIDANCE_TEST_DPR").toDouble();
    if (ratio && !qFuzzyCompare(reference.devicePixelRatio(), ratio))
      qFatal("unexpected DPR %g, expected %g", reference.devicePixelRatio(), ratio);
    auto sample = doc->find("尾部");
    const auto before = page->cursorRect(sample);
    QVector<QPair<QPoint,int>> hits;
    for (int y=0; y<=before.bottom(); ++y)
      for (int x=2; x<reference.width()/reference.devicePixelRatio(); x+=23) {
        const QPoint p(x,y);
        hits.append({p, page->cursorForPosition(p).position()});
      }
    qputenv("GUIDANCE_WINDOWED_EDIT","1");
    const auto ok = page->enterReadWindow();
    pump();
    const auto after = pixels();
    qInfo() << "case" << i << "active" << ok << page->readWindowStatus()
            << "tail" << before << page->cursorRect(sample) << "pixels" << (after==reference);
    if (!ok || !page->viewpoint().windowed() || reference != after || before != page->cursorRect(sample)) {
      ++failures;
      if (qEnvironmentVariableIsSet("GUIDANCE_TEST_SHOTS")) {
        reference.save(QString("build/complex-%1-native.png").arg(i));
        after.save(QString("build/complex-%1-view.png").arg(i));
      }
    }
    if (!page->viewpoint().windowed()) return 5;
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    int wrong = 0;
    for (const auto &[point, pos] : hits)
      if (page->cursorForPosition(point).position() != pos) {
        if (wrong++ < 4) qWarning() << "different hit" << i << point << pos << page->cursorForPosition(point).position();
        ++failures;
      }
    if (wrong) qWarning() << "bad hit count" << wrong;
    auto equal = [&](const char *step, const QImage &expected) {
      const auto actual = pixels();
      if (actual == expected && page->viewpoint().windowed()) return;
      qWarning() << "case" << i << step << "different" << page->readWindowStatus();
      if (qEnvironmentVariableIsSet("GUIDANCE_TEST_SHOTS")) {
        expected.save(QString("build/complex-%1-%2-native.png").arg(i).arg(step));
        actual.save(QString("build/complex-%1-%2-view.png").arg(i).arg(step));
      }
      ++failures;
    };
    window.resize(1011,796);
    pump();
    equal("narrow", narrow);
    window.resize(1180,800);
    pump();
    zoom("放大");
    equal("zoom", bigger);
    zoom("缩小");
    equal("return", reference);
    auto *bar = page->verticalScrollBar();
    page->viewpoint().scrollTo(bar->maximum()/2);
    pump();
    const auto visible = page->viewpoint().visibleBlocks();
    QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
    window.resize(1011, 796);
    pump();
    page->viewpoint().scrollTo(bar->maximum());
    pump();
    if (!page->viewpoint().windowed() || visible.first <= 0 || visible.end >= doc->blockCount() ||
        doc->revision() != revision || doc->toPlainText() != original || work.clones || work.partitions ||
        page->textCursor().selectionStart()!=0 || page->textCursor().selectionEnd()!=doc->characterCount()-1)
      qFatal("complex case %d: active=%d resident=%d..%d count=%d rev=%d/%d clone=%d parts=%d sel=%d..%d/%d",
             i, int(page->viewpoint().windowed()), visible.first, visible.end, doc->blockCount(),
             doc->revision(), revision, work.clones, work.partitions, page->textCursor().selectionStart(),
             page->textCursor().selectionEnd(), doc->characterCount()-1);
    auto *layout = doc->documentLayout();
    page->leaveReadWindow();
    if (!page->viewpoint().windowed() || doc->documentLayout() != layout)
      qFatal("an active window was replaced with native layout");
    qputenv("GUIDANCE_WINDOWED_EDIT","0");
    page->leaveReadWindow();
    if (page->viewpoint().windowed()) qFatal("explicit native test opt-out ignored");
    qputenv("GUIDANCE_WINDOWED_EDIT","1");

    // Also exercise the normal direct import. Comparing only a layout
    // swap would hide geometry inherited from native full-document lines.
    window.resize(1180, 800);
    pump();
    editor->load(body, {});
    editor->setReadOnly(true);
    page->clearFocus();
    page->viewpoint().scrollTo(0);
    pump();
    auto *fresh = page->document();
    if (!page->viewpoint().windowed() || fresh->toPlainText() != original ||
        fresh->lastBlock().layout()->lineCount() || page->cursorRect(fresh->find("尾部")) != before)
      qFatal("direct import %d lost content, anchor or locality", i);
    equal("direct", reference);
    window.resize(1011, 796);
    pump();
    equal("direct-narrow", narrow);
    window.resize(1180, 800);
    pump();
    zoom("放大");
    equal("direct-zoom", bigger);
    zoom("缩小");
    equal("direct-return", reference);
    qputenv("GUIDANCE_WINDOWED_EDIT", "0");
    editor->setReadOnly(false);
    window.resize(1180, 800);
    pump();
  }
  // A size notification can hide the horizontal scrollbar synchronously
  // inside documentChanged. Exercise the real action and both history paths.
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  preferences().setValue("codeWrap", false);
  const auto wide = QStringLiteral("abc中文123 ").repeated(40);
  for (int cycle = 0; cycle < 3; ++cycle) {
    editor->load("~~~cpp\n" + wide + "\nshort\n~~~\n", {});
    page->setSideLayout(380, 45);
    page->moveCursor(QTextCursor::Start);
    page->moveCursor(QTextCursor::EndOfBlock);
    pump();
    if (!page->viewpoint().windowed() || !page->horizontalScrollBar()->isVisible())
      qFatal("wide code needs a visible horizontal scrollbar in the projected layout");
    QAction *remove = nullptr;
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == "删除代码块" && action->isEnabled() && !action->menu()) {
        remove = action;
        break;
      }
    if (!remove) qFatal("missing code removal action");
    remove->trigger();
    pump();
    if (page->horizontalScrollBar()->isVisible() || !page->toPlainText().trimmed().isEmpty())
      qFatal("deleting wide code must clear its scroll extent");
    page->undoWithCursor();
    pump();
    if (!page->toPlainText().contains(wide) || !page->horizontalScrollBar()->isVisible())
      qFatal("undo must restore the original code and scroll extent");
    page->redoWithCursor();
    pump();
    if (page->horizontalScrollBar()->isVisible() || !page->toPlainText().trimmed().isEmpty())
      qFatal("redo must clear the scroll extent");
  }
  // Multiple synchronous jumps share one eventual paint. The code overlay
  // must follow each installed band, even with updates disabled throughout.
  preferences().setValue("codeWrap", "scroll");
  const auto gap = QStringLiteral("ordinary paragraph\n\n").repeated(80);
  QString fences = "~~~cpp\nfirst_" + wide + "\n" + QString("int v;\n").repeated(180) +
                   "inside_first\n" + QString("int w;\n").repeated(180) + "~~~\n\n";
  QStringList targets;
  for (int i = 0; i < 16; ++i) {
    targets.append(QString("target_%1_").arg(i));
    fences += gap + "~~~cpp\n" + targets.last() + wide + "\n~~~\n\n";
  }
  fences += gap + "| A | B |\n|---|---|\n| table_target | 123 |\n\n" + gap;
  editor->load(fences, {});
  page->setSideLayout(380, 45);
  pump();
  auto *doc = page->document();
  const auto beforeJumps = doc->toPlainText();
  auto bars = [&] { return page->viewport()->findChildren<QScrollBar *>("codeScrollBar"); };
  auto jump = [&](const QString &label) {
    const auto hit = doc->find(label);
    if (hit.isNull()) qFatal("missing synchronous jump target %s", qPrintable(label));
    page->alignToViewportTop(QTextCursor(hit.block()), page->viewport()->height()/2);
    if (!page->viewpoint().windowed() || !page->viewpoint().visibleBlocks().contains(hit.blockNumber()))
      qFatal("synchronous jump missed %s", qPrintable(label));
  };
  page->viewport()->setUpdatesEnabled(false);
  jump("first_");
  if (bars().size() != 1 || bars().first()->maximum() <= 31)
    qFatal("missing scrollable first fence");
  QPointer<QScrollBar> firstBar = bars().first();
  const int maximum = firstBar->maximum();
  firstBar->setValue(31);
  jump("inside_first");
  if (bars().size() != 1 || bars().first() != firstBar.data() ||
      firstBar->maximum() != maximum || firstBar->value() != 31)
    qFatal("jumping within a fence lost its measured width or offset");
  for (const auto &label : targets) {
    jump(label);
    if (firstBar || bars().size() != 1 || bars().first()->value())
      qFatal("offscreen fence retained a bar or leaked its offset at %s", qPrintable(label));
  }
  jump("table_target");
  if (!bars().isEmpty() || !doc->find("table_target").currentTable())
    qFatal("leaving the last wide fence kept its overlay over a table");
  jump("first_");
  if (bars().size() != 1 || bars().first()->maximum() != maximum || bars().first()->value() != 31 ||
      doc->toPlainText() != beforeJumps)
    qFatal("eviction lost the original fence offset, extent or text");
  page->viewport()->setUpdatesEnabled(true);
  pump();
  page->setTextCursor(doc->find("first_"));
  page->moveCursor(QTextCursor::StartOfBlock);
  QTest::keyClick(page, Qt::Key_X);
  pump();
  if (doc->find("xfirst_").isNull() || bars().size() != 1 || bars().first()->value() != 0)
    qFatal("typing at the start of a reloaded fence did not reveal the caret");
  qunsetenv("GUIDANCE_WINDOWED_EDIT");
  return failures ? 4 : 0;
}
} // namespace complex_viewpoint_probe
