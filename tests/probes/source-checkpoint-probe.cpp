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
    equal("fileVersion", v.text(), expected);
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
      bool rejectedFastPath = false;
      page->history.resolveCheckpoint = [&](const UndoHistory::Frozen &, bool eligible)
          -> std::optional<UndoHistory::Endpoint> {
        rejectedFastPath |= eligible;
        return {};
      };
      if (editor->stepHistory(true) || page->history.canUndo() != canUndo || !page->history.canRedo() ||
          page->toPlainText() != text || page->textCursor().position() != c.position() ||
          page->textCursor().anchor() != c.anchor() || editor->hasPendingEdits())
        qFatal("failed checkpoint mutated state");
      if (!rejectedFastPath)
        qFatal("eligible checkpoint bypassed rejection");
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
  // Edits are applied in descending source order. The paired view must
  // undo and redo the three distinct rows as one operation in either direction.
  for (bool editSource : {true, false}) {
    body = "North wind.\n\n" + line.repeated(72) + "Middle point.\n\n" + line.repeated(72) + "South coast.";
    load();
    const auto initial = page->toPlainText();
    editor->showSource(true);
    app.processEvents();
    if (!editSource) {
      editor->showSource(false);
      app.processEvents();
    }
    auto expected = body, visible = initial;
    auto append = [&](const QString &word, const QString &suffix) {
      auto *doc = editSource ? source->document() : page->document();
      auto c = doc->find(word);
      if (c.isNull())
        qFatal("missing disjoint edit target");
      c.clearSelection();
      editor->setEditingCursor(c);
      if (editSource)
        source->insertPlainText(suffix);
      else
        page->insertPlainText(suffix);
      app.processEvents();
      expected.insert(expected.indexOf(word) + word.size(), suffix);
      visible.insert(visible.indexOf(word) + word.size(), suffix);
    };
    append("South", "ern");
    append("North", "ern");
    append("Middle", "most");
    auto paired = [&] { return editSource ? page->toPlainText() : source->toPlainText(); };
    editor->showSource(!editSource);
    app.processEvents();
    equal("three paired edits", paired(), editSource ? visible : expected);
    save(expected);
    step(false, body);
    equal("paired undo", paired(), editSource ? initial : body);
    step(true, expected);
    equal("paired redo", paired(), editSource ? visible : expected);
  }

  // Promoting two distant paragraphs can consume a different number of
  // generated blank rows on every side. Compare every block, including
  // the empty ones, with a fresh open in each direction.
  auto visibleRows = [&] {
    QList<QPair<QString, int>> rows;
    for (auto b = page->document()->begin(); b.isValid(); b = b.next())
      rows.append(qMakePair(b.text(), b.blockFormat().headingLevel()));
    return rows;
  };
  for (int gap = 3; gap <= 5; ++gap) {
    const QString left(gap, '\n'), right(8 - gap, '\n');
    const auto plain = "Before" + left + "起点 Alpha" + right + "First neighbour\n\n" +
                       line.repeated(64) + "Last neighbour" + right + "终点 Omega" + left + "After";
    const auto headings = QString(plain).replace("起点 Alpha", "### 起点 Alpha")
                                        .replace("终点 Omega", "#### 终点 Omega");
    for (bool promote : {true, false}) {
      body = promote ? plain : headings;
      const auto expected = promote ? headings : plain;
      load();
      const auto before = visibleRows();
      auto *original = page->document();
      editor->showSource(true);
      app.processEvents();
      auto toggle = [&](const QString &label, const QString &marker) {
        const int at = body.indexOf(label);
        QTextCursor c(source->document());
        c.setPosition(at);
        if (!promote)
          c.setPosition(at - marker.size(), QTextCursor::KeepAnchor);
        source->setTextCursor(c);
        if (promote)
          source->insertPlainText(marker);
        else
          QTest::keyClick(source, Qt::Key_Backspace);
      };
      toggle("终点 Omega", "#### ");
      toggle("起点 Alpha", "### ");
      equal("sparse heading input", source->toPlainText(), expected);
      const auto work = frame([&] { editor->showSource(false); });
      if (editor->inSource() || page->document() != original || work.parse || work.clones ||
          work.navigationBuilds || work.history || work.partitions || work.outlineBuilds)
        qFatal("full reload for two headings separated by %d newlines (promote=%d)", gap, int(promote));
      const auto after = visibleRows();
      save(expected);
      step(false, body);
      if (visibleRows() != before)
        qFatal("sparse undo lost a blank paragraph or heading");
      step(true, expected);
      if (visibleRows() != after)
        qFatal("sparse redo moved a blank paragraph or heading");
      body = expected;
      load();
      if (visibleRows() != after)
        qFatal("sparse heading projection differs from reopening the saved source");
    }
  }
  // Both soft breaks exist at import, before any local section projection.
  // Identical paragraphs on either side must keep their occurrence ranks.
  body = line.repeated(60) + "First\n<em>continued</em>\n\n- Item\n  continued\n\n"
                             "Second\n    indented\n\n" + line.repeated(60);
  load();
  auto *same = page->document();
  const auto prose = same->find("First continued"), item = same->find("Item continued");
  if (prose.isNull() || prose.currentList() || item.isNull() || !item.currentList())
    qFatal("missing soft-wrapped prose or list item");
  const auto indented = same->find("Second").block().next();
  if (!Markdown::bodyLine(indented) || indented.text() != "    indented")
    qFatal("literal indentation must remain visible and independent of list indentation");
  const auto changed = rawEdit(body, body.lastIndexOf("Windows")+2, 0, "y");
  const auto expected = bodyType(changed);
  const auto work = frame([&] { editor->showSource(true); });
  if (!editor->inSource() || !editor->hasPendingEdits() || page->document() != same ||
      work.parse || work.clones || work.partitions || work.navigationBuilds || work.history ||
      work.fullTexts || work.fullFragments || work.sourceResets)
    qFatal("an untouched soft break forced a full projection");
  equal("soft breaks", source->toPlainText(), expected);
  save(expected);

  // A continuation owns its list prefix, while ordinary indentation
  // remains visible. Move the source cursor before returning so a saved
  // selection cannot mask an incorrect mapping in either direction.
  editor->showSource(false);
  for (const auto &prefix : QStringList{"    ", "\t", "    - ", "\t- ", "    > ",
                                       "- item\n  ", "1.  item\n    "}) {
    const auto raw = "Before\n\n" + prefix + "cursor target\n\nAfter.";
    editor->loadFile(raw, {});
    auto hit = page->document()->find("cursor");
    if (hit.isNull()) qFatal("missing indented cursor target");
    const int visual = hit.selectionStart() + 3;
    const int physical = raw.indexOf("cursor") + 3;
    hit.setPosition(visual);
    editor->setEditingCursor(hit);
    editor->showSource(true);
    if (source->textCursor().position() != physical) qFatal("incorrect indented source offset");
    QTextCursor moved(source->document());
    moved.setPosition(physical+1);
    editor->setEditingCursor(moved);
    editor->showSource(false);
    if (page->textCursor().position() != visual+1 || editor->currentMarkdown() != raw)
      qFatal("incorrect indented body offset or source changed");
  }

  // A collapsed navigation map alone cannot prove a soft break.
  Logical::DraftLines pairs;
  QTextDocument raw, joined;
  const QString separated = "First\n\ncontinued";
  raw.setPlainText(separated);
  joined.setPlainText("First continued");
  if (pairs.bind(&joined, &raw, Editor::searchText(separated), separated))
    qFatal("a blank line was crossed while pairing a continuation");
  Logical::SemanticLines lines;
  lines.reset(separated);
  if (pairs.bind(&joined, lines, Editor::searchText(separated), separated))
    qFatal("detached pairing crossed a blank line");

  // Edit the second identical paragraph before the source document exists.
  // Attaching it must retain the precise occurrence and soft-break ranks.
  const QString snapshot = "First\ncontinued\n\nAlpha\n\nAlpha\n";
  lines.reset(snapshot);
  joined.setPlainText("First continued\nAlpha\nAlpha");
  auto map = [](const QString &s) {
    Logical::DraftLines::Map m;
    m.plain = s;
    for (int i = 0; i < s.size(); ++i) m.sourceStart.append(i);
    return m;
  };
  if (!pairs.bind(&joined, lines, map(snapshot), snapshot) || !pairs.prepared(&joined) ||
      pairs.current(&joined, &raw) || pairs.bodyRow(1) != 0 || pairs.sourceRow(2) != 5)
    qFatal("detached draft does not preserve physical source ranks");
  const auto updated = QString(snapshot).replace(0, 1, "X");
  if (!pairs.rebasePrepared(snapshot, updated) || pairs.rebasePrepared(snapshot, updated) ||
      !pairs.rebasePrepared(updated, snapshot))
    qFatal("detached snapshot advanced from a stale version");
  const int at = joined.lastBlock().position()+2;
  QTextCursor insert(&joined);
  insert.setPosition(at);
  insert.insertText("x");
  pairs.note(false, at, 0, 1, [](int) { return QStringLiteral("Alpha"); });
  if (!pairs.changed() || pairs.rebasePrepared(snapshot, updated) || pairs.attach(&raw, snapshot))
    qFatal("detached draft lost an edit or accepted the wrong source size");
  raw.setPlainText(snapshot);
  if (pairs.attach(&raw, updated) || !pairs.attach(&raw, snapshot) ||
      !pairs.current(&joined, &raw) || pairs.prepared(&joined))
    qFatal("draft attachment lost its snapshot identity");
  const auto patches = pairs.plan(false, map, [](auto &&...) { return true; });
  if (patches.size() != 1 || patches.first().target.blockNumber() != 5 || patches.first().offset != 2 ||
      patches.first().removed || patches.first().inserted != "x")
    qFatal("attaching the source discarded or relocated the pending edit");
  return 0;
}

} // namespace source_checkpoint_probe
