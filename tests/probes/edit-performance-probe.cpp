#include "tests/probe.h"
#include <QtTest/QTest>

namespace edit_performance_probe {
// Run a release build with GUIDANCE_BENCH_ROWS=600 for comparable timings.
// Report durations instead of enforcing hardware-dependent wall clock limits.
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  if (!window.start())
    return 1;
  window.resize(1320, 820);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  QAction *larger = nullptr;
  for (auto *a : window.findChildren<QAction *>())
    if (a->text() == "放大") larger = a;
  if (!editor || !page || !larger)
    return 2;
  const int rows = qMax(60, qEnvironmentVariableIntValue("GUIDANCE_BENCH_ROWS"));
  const int repeat = 3;
  auto settle = [&] { for (int i=0; i<3; ++i) app.processEvents(); };
  auto measure = [](auto task, int count=1) {
    QElapsedTimer timer;
    timer.start();
    for (int i=0; i<count; ++i) task();
    return timer.nsecsElapsed() / 1.e6 / count;
  };
  editor->load("warmup 中文", "");
  settle();
  for (const QString kind : {"code", "inline", "body", "ascii"}) {
    QString md;
    bool code = kind == "code" || kind == "ascii";
    if (code) md += "```cpp\n";
    for (int i=0; i<rows; ++i) {
      if (code)
        md += QString("int item%1 = calculate(arg, 123); // %2\n").arg(i)
                  .arg(kind == "code" ? "中文字符与 English 混排" : "plain ASCII");
      else
        md += QString("第 %1 行 文本 %2 结尾。\n\n").arg(i)
                  .arg(kind == "inline" ? "`value = 代码片段42 + function(x)`" : "正文 English 123");
    }
    if (code) md += "```\n";
    const auto load = measure([&] {editor->load(md,""); settle();});
    if (page->document()->blockCount() < rows)
      return 3;
    QTextCursor c(page->document()->findBlockByNumber(rows/2));
    c.movePosition(QTextCursor::EndOfBlock);
    page->setTextCursor(c);
    page->setFocus();
    settle();
    const auto mono = measure([&] {page->applyMonoMetrics();},repeat);
    const auto layout = measure([&] {page->reflowLayout();},repeat);
    const auto paint = measure([&] {
      auto *bar = page->verticalScrollBar();
      page->viewpoint().scrollTo(bar->value()+22);
      page->viewport()->grab();
    },repeat);
    const auto typing = measure([&] {QTest::keyClick(page,Qt::Key_X);settle();},repeat);
    if (!page->textCursor().block().text().endsWith("xxx"))
      return 4;
    const auto save = measure([&] {editor->flushContent();});
    const auto zoom = measure([&] {larger->trigger();settle();});
    fprintf(stderr, "BENCH %s n=%d load=%.1f mono=%.1f layout=%.1f scroll=%.1f key=%.1f flush=%.1f zoom=%.1f ms\n",
            qPrintable(kind), rows, load, mono, layout, paint, typing, save, zoom);
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == "缩小") {a->trigger();break;}
    settle();
  }

  // A local change can alter the syntax state of later, untouched lines.
  const QString lines = QString("int a = 42;\n").repeated(80);
  auto fenced = [](const QString &code) { return "```cpp\n" + code + "```"; };
  auto colors = [&] {
    QList<QBrush> result;
    for (auto b = page->document()->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment();
        for (int i = 0; i < f.length(); ++i)
          result.append(f.charFormat().foreground());
      }
    }
    return result;
  };
  editor->load(fenced(lines), "");
  const auto plain = colors();
  QTextCursor start(page->document()->findBlockByNumber(30));
  start.insertText("/* ");
  QTest::qWait(45);
  const auto edited = colors();
  QString commented = lines;
  commented.insert(30 * QString("int a = 42;\n").size(), "/* ");
  editor->load(fenced(commented), "");
  if (edited != colors() || plain.last() == edited.last()) {
    qCritical() << "FAIL incremental syntax differs from reopening";
    return 5;
  }
  const auto large = lines.repeated(4);
  editor->load(fenced(large), "");
  if (!QTest::qWaitFor([&] { return colors().first() == plain.first(); }, 3000))
    return 6;
  const auto normal = colors();
  QTextCursor mid(page->document()->findBlockByNumber(150));
  mid.insertText("/* ");
  if (!QTest::qWaitFor([&] { return colors().last() != normal.last(); }, 3000))
    return 7;
  mid.insertText("*/ ");
  QTest::qWait(15);
  editor->load("无代码 plain", "");
  QTest::qWait(100);
  if (page->document()->begin().text() != "无代码 plain" ||
      page->history.canUndo() || colors().last().style() != Qt::NoBrush)
    return 8;
  return 0;
}
} // namespace edit_performance_probe
