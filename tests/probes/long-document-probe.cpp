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

static bool compareIndex(WritingPage *page) {
  auto *doc = page->document();
  auto *layout = doc->documentLayout();
  const double zoom = ZoomMeta::factor(doc);
  Rendering::ViewportIndex index;
  index.reset(Rendering::partition(doc, zoom), page->viewport()->width(), zoom);
  if (index.size() < 3 || index.blocks(index.size()-1).end != doc->blockCount())
    return false;
  QVector<double> tops;
  for (int i = 0; i < index.size(); ++i) {
    const auto range = index.blocks(i);
    for (int n = range.first; n < range.end; ++n)
      if (index.forBlock(n) != i)
        return false;
    tops.append(layout->blockBoundingRect(doc->findBlockByNumber(range.first)).top());
  }
  tops.append(layout->documentSize().height());
  const auto previous = index.generation();
  index.invalidate(page->viewport()->width(), zoom);
  if (index.correct(0, 20, previous) || index.locate(index.total()) != -1)
    return false;
  int measured = 0;
  auto measure = [&](int i, Rendering::BlockRange) {
    ++measured;
    return tops[i+1] - tops[i];
  };
  const int middle = index.size()/2;
  const auto span = index.cover(middle, 0, {0, tops[middle+2]-tops[middle]}, measure);
  if (span.first != middle || span.end != middle+2 || measured != 2 ||
      index.measured(index.forBlock(0)))
    return false;
  const double y = 7, inLine = 13;
  const auto anchor = [&] { return Rendering::anchored(index.prefix(middle), inLine, y); };
  const auto before = anchor();
  if (!index.correct(0, index.prefix(1)+90, index.generation()) ||
      qAbs(anchor()-before-90) > 0.001 || qAbs(index.prefix(middle)+inLine-anchor()-y) > 0.001)
    return false;
  for (int i = index.size()-1; i >= 0; --i)
    if (!index.correct(i, measure(i, index.blocks(i)), index.generation()))
      return false;
  for (int i = 0; i < index.size(); ++i)
    if (index.locate(index.prefix(i)) != i || index.locate(index.prefix(i+1)-0.01) != i ||
        qAbs(index.prefix(i) - tops[i] + tops.first()) > 0.001)
      return false;
  return index.locate(index.total()) == -1;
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
    return data;
  };
  const auto size = qBound(10, qEnvironmentVariableIntValue("GUIDANCE_LONG_K"), 1000);
  const auto body = sample(size * 1000);
  frame("load", [&] { editor->loadFile(body, {}); });
  if (editor->inSource() || !page->document()->find("002.3").block().isValid())
    return 3;
  if (!compareIndex(page))
    return 8;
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
  if (!compareIndex(page) || editor->currentMarkdown() != body)
    return 5;
  page->setFocus();
  auto cursor = page->document()->find("共享", page->document()->characterCount()/2);
  if (cursor.isNull())
    return 6;
  cursor.clearSelection();
  page->setTextCursor(cursor);
  app.processEvents();
  if (frame("first", [&] { QTest::keyClick(page, Qt::Key_X); }).clones)
    return 9;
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

  editor->loadFile(body, {});
  auto *doc = page->document();
  const auto heading = doc->find("002.3");
  const auto item = QStringLiteral("保留原始时间顺序");
  auto task = doc->find(item, heading.selectionEnd());
  if (task.isNull() || !task.currentList())
    return 10;
  task.clearSelection();
  page->setTextCursor(task);
  app.processEvents();
  const auto split = frame("return", [&] { QTest::keyClick(page, Qt::Key_Return); });
  if (split.clones || split.grids >= doc->blockCount())
    return 16;
  QTest::keyClicks(page, "abc");
  QInputMethodEvent composing(QStringLiteral("zhong"), {});
  QApplication::sendEvent(page, &composing);
  if (page->toPlainText().contains("zhong"))
    return 11;
  QInputMethodEvent commit;
  commit.setCommitString(QStringLiteral("中文"));
  const auto typed = frame("commit", [&] { QApplication::sendEvent(page, &commit); });
  if (typed.clones || typed.grids >= doc->blockCount())
    return 17;
  auto inserted = body;
  inserted.insert(body.indexOf(item, body.indexOf("002.3")) + item.size(), "\n  - [ ] abc中文");
  const auto edited = page->toPlainText();
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  if (page->toPlainText() == edited)
    return 12;
  QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
  if (page->toPlainText() != edited)
    return 13;
  frame("task-save", [&] { saved = editor->currentMarkdown(); });
  if (saved != inserted) {
    int diff = 0;
    while (diff < saved.size() && diff < inserted.size() && saved[diff] == inserted[diff])
      ++diff;
    qWarning() << "first diff" << diff << saved.mid(qMax(0,diff-20),85) << inserted.mid(qMax(0,diff-20),85);
    return 14;
  }
  editor->loadFile(saved, {});
  if (page->toPlainText() != edited || editor->currentMarkdown() != inserted)
    return 15;
  return 0;
}
} // namespace long_document_probe
