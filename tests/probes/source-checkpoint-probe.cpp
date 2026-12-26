#include "tests/probe.h"
#include <QtTest/QTest>

namespace source_checkpoint_probe {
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
  auto *source = window.findChild<QMarkdownTextEdit *>();
  if (!page || !editor || !source)
    return 2;
  auto frame = [&](auto action) {
    LayoutTrace::Sample data;
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &data);
    data.event.start();
    action();
    app.processEvents();
    return data;
  };
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  const QString rootText = "## BEGIN\n\n起点 Alpha  文字 **原样** 和 Windows 原样。\n\n";
  const QString suffix = "\n\n终点 Alpha 文字 **原样** 和 Windows 原样。\n\n";
  const QString line = "一段 Windows 与 Linux 渲染 **保留**、重复定位文字。\n\n";
  const auto requested = qBound(10, qEnvironmentVariableIntValue("GUIDANCE_LONG_K"), 1000);
  // Force the repeated-text diff past its small-input path for the distant paragraph split.
  const auto sample = [&](int k) {
    return rootText + line.repeated((k * 1000 + line.size() - 1) / line.size()) + suffix;
  };
  auto body = sample(requested);
  auto load = [&] {
    if (editor->inSource())
      editor->showSource(false);
    editor->loadFile(body, {});
    editor->setReadOnly(false);
    app.processEvents();
    if (!page->viewpoint().windowed() || editor->currentMarkdown() != body)
      qFatal("bad fixture");
  };
  auto equal = [&](QString name, const QString &actual, const QString &expected) {
    if (actual == expected)
      return;
    int i = 0;
    while (i < actual.size() && i < expected.size() && actual[i] == expected[i])
      ++i;
    qInfo() << "FAIL" << name << i << actual.size() << expected.size() << actual.mid(qMax(0, i - 12), 60)
            << expected.mid(qMax(0, i - 12), 60);
    qFatal("source checkpoint mismatch");
  };
  auto save = [&](const QString &expected) {
    auto v = editor->fileVersion();
    if (!v)
      qFatal("fileVersion refused");
    equal("fileVersion", v->text(), expected);
  };
  auto rawEdit = [&](const QString &before, int pos, int n, const QString &after) {
    editor->showSource(true);
    app.processEvents();
    equal("enter", source->toPlainText(), before);
    QTextCursor c(source->document());
    c.setPosition(pos + n);
    c.setPosition(pos, QTextCursor::KeepAnchor);
    source->setTextCursor(c);
    source->insertPlainText(after);
    auto wanted = QString(before).replace(pos, n, after);
    equal("input", source->toPlainText(), wanted);
    auto *same = page->document();
    const auto work = frame([&] { editor->showSource(false); });
    if (!editor->hasPendingEdits() || editor->inSource() || page->document() != same || work.parse ||
        work.clones || work.navigationBuilds || work.history || work.partitions || work.outlineIndexed)
      qFatal("pending projection failed");
    return wanted;
  };
  auto bodyType = [&](const QString &current) {
    const auto text = page->toPlainText();
    auto ix = text.lastIndexOf("Windows");
    QTextCursor t(page->document());
    t.setPosition(ix + 2);
    page->setTextCursor(t);
    frame([&] { QTest::keyClick(page, Qt::Key_X); });
    equal("live input", page->toPlainText(), QString(text).insert(ix + 2, 'x'));
    return QString(current).insert(current.lastIndexOf("Windows") + 2, 'x');
  };
  auto step = [&](bool redo, const QString &expected) {
    if (!editor->stepHistory(redo))
      qFatal("step rejected");
    app.processEvents();
    save(expected);
  };
  const int head = body.indexOf("起点");
  for (const auto &mode :
       QStringLiteral(
           "guard,eol,undo,source-undo,edit,save-edit,multi,source-edit,join,disjoint,save-disjoint,distant-split,after-save")
           .split(',')) {
    if (mode == "distant-split" && requested < 500)
      body = sample(500);
    if (mode == "after-save")
      body = sample(requested);
    load();
    if (mode == "disjoint" || mode == "save-disjoint") {
      editor->showSource(true);
      app.processEvents();
      const auto *doc = page->document();
      QString want = body;
      auto insert = [&](int at, const QString &prefix) {
        QTextCursor c(source->document());
        c.setPosition(at);
        source->setTextCursor(c);
        source->insertPlainText(prefix);
        want.insert(at, prefix);
      };
      insert(want.indexOf("终点"), "#### ");
      insert(head, "### ");
      const auto middle = want.indexOf("Windows", want.size()/2);
      insert(middle, "跨区 ");
      equal("three raw edits", source->toPlainText(), want);
      if (mode == "save-disjoint") save(want);
      const auto work = frame([&] { editor->showSource(false); });
      if (page->document() != doc || editor->inSource() || work.parse || work.clones ||
          work.navigationBuilds || work.history || work.partitions || work.outlineIndexed ||
          work.outlineBuilds || work.outlineVisited)
        qFatal("sparse projection failed: parse %.2f clones %d nav %d history %d parts %d outline %d/%d/%d",
               double(work.parse), int(work.clones), int(work.navigationBuilds), int(work.history),
               int(work.partitions), int(work.outlineIndexed), int(work.outlineBuilds), int(work.outlineVisited));
      if (doc->find("起点").blockFormat().headingLevel() != 3 ||
          doc->find("终点").blockFormat().headingLevel() != 4 || doc->find("跨区 Windows").isNull())
        qFatal("one of the disjoint edits disappeared");
      save(want);
      step(false, body);
      step(true, want);
      continue;
    }
    if (mode == "eol") {
      QString mixedEol = body;
      mixedEol.replace(0, 9, "## BEGIN\r\n");
      editor->loadFile(mixedEol, {});
      editor->setReadOnly(false);
      app.processEvents();
      rawEdit(body, head, 0, "### ");
      save(QString(mixedEol).insert(head + 1, "### "));
      step(false, mixedEol);
      step(true, QString(mixedEol).insert(head + 1, "### "));
      continue;
    }
    const auto h = rawEdit(body, head, 0, "### ");
    if (page->document()->find("起点").blockFormat().headingLevel() != 3)
      qFatal("heading lost");
    if (mode == "guard") {
      step(false, body);
      const auto text = page->toPlainText();
      const auto c = page->textCursor();
      const auto canUndo = page->history.canUndo();
      auto old = page->history.resolveCheckpoint;
      page->history.resolveCheckpoint = [](const UndoHistory::Frozen &) -> std::optional<SourceEdit::Version> {
        return {};
      };
      if (editor->stepHistory(true) || page->history.canUndo() != canUndo || !page->history.canRedo() ||
          page->toPlainText() != text || page->textCursor().position() != c.position() ||
          page->textCursor().anchor() != c.anchor() || editor->hasPendingEdits())
        qFatal("failed checkpoint mutated state");
      page->history.resolveCheckpoint = old;
      step(true, h);
    } else if (mode == "undo" || mode == "source-undo") {
      if (mode == "source-undo") {
        editor->showSource(true);
        equal("revisit", source->toPlainText(), h);
      }
      step(false, body);
      step(true, h);
    } else if (mode == "edit" || mode == "save-edit") {
      const auto typed = bodyType(h);
      if (mode == "edit") {
        editor->showSource(true);
        equal("typed-switch", source->toPlainText(), typed);
        editor->showSource(false);
      }
      save(typed);
      step(false, h);
      step(true, typed);
    } else if (mode == "multi") {
      const auto h2 = rawEdit(h, head, 3, "##");
      const auto strong = rawEdit(h2, h2.lastIndexOf("Windows"), 7, "**Windows**");
      const auto final = rawEdit(strong, strong.indexOf("Windows") + 3, 0, "\n");
      save(final);
      step(false, strong);
      step(false, h2);
      step(false, h);
      step(false, body);
      step(true, h);
      step(true, h2);
      step(true, strong);
      step(true, final);
    } else if (mode == "source-edit") {
      const auto typed = bodyType(h);
      const auto changed = rawEdit(typed, head, 3, "##");
      editor->showSource(true);
      equal("combined", source->toPlainText(), changed);
      save(changed);
      step(false, typed);
      step(true, changed);
    } else if (mode == "join") {
      auto split = rawEdit(h, h.lastIndexOf("Windows") + 3, 0, "\n\n插入\n\n");
      auto joined = rawEdit(split, split.lastIndexOf("Win\n\n插入") + 3, 6, "");
      equal("joined", joined, h);
      save(h);
      step(false, split);
      step(true, h);
    } else if (mode == "distant-split" || mode == "after-save") {
      if (mode == "after-save")
        save(h);
      auto last = page->document()->find("终点");
      QTextCursor t(page->document());
      t.setPosition(last.selectionStart() + 1);
      page->setTextCursor(t);
      QTest::keyClick(page, Qt::Key_Return);
      auto want = QString(h).insert(h.indexOf("终点") + 1, "\n\n");
      save(want);
      step(false, h);
      step(true, want);
    }
  }
  // Both soft breaks exist at import, before any local section projection.
  // Identical paragraphs on either side must keep their occurrence ranks.
  body = line.repeated(60) + "First\n    continued\n\n- Item\n  continued\n\n" + line.repeated(60);
  load();
  auto *same = page->document();
  const auto prose = same->find("First continued"), item = same->find("Item continued");
  if (prose.isNull() || prose.currentList() || item.isNull() || !item.currentList())
    qFatal("missing soft-wrapped prose or list item");
  const auto changed = rawEdit(body, body.lastIndexOf("Windows")+2, 0, "y");
  const auto expected = bodyType(changed);
  const auto work = frame([&] { editor->showSource(true); });
  if (!editor->inSource() || !editor->hasPendingEdits() || page->document() != same ||
      work.parse || work.clones || work.partitions || work.navigationBuilds || work.history ||
      work.fullTexts || work.fullFragments || work.sourceResets)
    qFatal("an untouched soft break forced a full projection");
  equal("soft breaks", source->toPlainText(), expected);
  save(expected);

  // A collapsed navigation map alone cannot prove a soft break.
  Logical::DraftLines pairs;
  QTextDocument raw, joined;
  const QString separated = "First\n\ncontinued";
  raw.setPlainText(separated);
  joined.setPlainText("First continued");
  if (pairs.bind(&joined, &raw, Editor::searchText(separated), separated))
    qFatal("a blank line was crossed while pairing a continuation");
  return 0;
}

} // namespace source_checkpoint_probe
