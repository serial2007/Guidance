#include "tests/probe.h"
#include <QtTest/QTest>

namespace long_document_probe {
static QString sample(int size) {
  QString source;
  for (int i = 1; source.size() < size; ++i) {
    source += QStringLiteral("## %1.3 记录\n\n- [ ] 复核事件\n  - [ ] 保留原始时间顺序\n  - [x] 校验记录\n\n")
                  .arg(i, 3, 10, QLatin1Char('0'));
    for (int j = 0; j < 5; ++j)
      source += QStringLiteral("在 Windows 与 Linux 之间共享 Markdown 文档，保留 **完整格式**、标点与原始空格。").repeated(3) + "\n\n";
  }
  return source;
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  NotebookWindow window(root.path());
  if (!window.start())
    return 1;
  window.resize(1200, 800);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!page || !editor)
    return 2;
  auto frame = [&](const char *name, auto action) {
    LayoutTrace::Sample data;
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &data);
    QElapsedTimer timer;
    timer.start();
    action();
    const double handler = timer.nsecsElapsed() / 1e6;
    app.processEvents();
    app.processEvents();
    page->viewport()->grab();
    const double elapsed = timer.nsecsElapsed() / 1e6;
    fprintf(stderr, "FRAME %s blocks=%d handler=%.2f frame=%.2f parse=%.2f formula=%.2f prepare=%.2f layout=%.2f mirror=%.2f paint=%.2f clones=%d grids=%d fine=%d\n",
            name, page->document()->blockCount(), handler, elapsed, (data.parse - data.formula)/1e6,
            data.formula/1e6, data.prepare/1e6, data.layout/1e6, data.history/1e6, data.paint/1e6,
            data.clones, data.grids, data.fine);
    return elapsed;
  };
  const auto size = qBound(10, qEnvironmentVariableIntValue("GUIDANCE_LONG_K"), 1000);
  const auto body = sample(size * 1000);
  frame("load", [&] { editor->loadFile(body, {}); });
  if (editor->inSource() || !page->document()->find("002.3").block().isValid())
    return 3;
  frame("jump", [&] { page->verticalScrollBar()->setValue(page->verticalScrollBar()->maximum()/2); });
  frame("scroll", [&] { page->verticalScrollBar()->setValue(page->verticalScrollBar()->value()+72); });
  frame("resize", [&] { window.resize(1030, 800); });
  for (auto label : {"放大", "缩小"}) {
    QAction *target = nullptr;
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == label)
        target = action;
    if (!target)
      return 4;
    frame("zoom", [&] { target->trigger(); });
  }
  if (editor->currentMarkdown() != body)
    return 5;
  page->setFocus();
  auto cursor = page->document()->find("共享", page->document()->characterCount()/2);
  if (cursor.isNull())
    return 6;
  cursor.clearSelection();
  page->setTextCursor(cursor);
  app.processEvents();
  frame("first", [&] { QTest::keyClick(page, Qt::Key_X); });
  frame("next", [&] { QTest::keyClick(page, Qt::Key_Y); });
  auto expected = body;
  auto visible = page->toPlainText();
  const int ordinal = visible.left(page->textCursor().position()).count("共享");
  int pos = -1;
  for (int i = 0; i < ordinal; ++i)
    pos = body.indexOf("共享", pos+1);
  expected.insert(pos+2, "xy");
  QString saved;
  frame("save", [&] { saved = editor->currentMarkdown(); });
  if (saved != expected)
    return 7;
  return 0;
}
} // namespace long_document_probe
