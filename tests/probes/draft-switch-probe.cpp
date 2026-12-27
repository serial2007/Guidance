#include "tests/probe.h"
#include <QtTest/QTest>

namespace draft_switch_probe {
static void check(bool ok, const char *why) {
  if (!ok) qFatal("Draft switch: %s",why);
}

int run(int argc, char **argv) {
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  check(window.start(), "start");
  window.resize(980, 600);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  check(editor && page && source, "views");
  const auto para = QStringLiteral("段落相同 Alpha 中文 **加粗内容** 保留空格 🌱。");
  const auto section = QStringLiteral("## 重复标题\n\n- [ ] 任务\n  - [x] 子任务\n\n") + para + "\n\n";
  QString md = section.repeated(84) + "最后一段";
  auto open = [&] {
    if (editor->inSource()) editor->showSource(false);
    editor->loadFile(md, {});
    page->setFocus();
    app.processEvents();
    check(page->viewpoint().windowed() && !editor->hasPendingEdits(), "editable window");
  };
  open();
  const auto plain = page->toPlainText();
  const auto original = page->document();
  auto occurrence = [](const QString &text, const QString &token, int nth) {
    int pos = -1;
    do { pos = text.indexOf(token,pos+1); } while (pos >= 0 && --nth);
    check(pos >= 0, "occurrence exists");
    return pos;
  };
  const int at = occurrence(plain,"Alpha",53)+2;
  const int rawAt = occurrence(md,"Alpha",53)+2;
  auto position = [&](int anchor, int focus) {
    auto c = editor->editingCursor();
    c.setPosition(anchor);
    c.setPosition(focus,QTextCursor::KeepAnchor);
    editor->setEditingCursor(c);
    app.processEvents();
  };
  auto changeView = [&](bool raw, int caret) {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current,&work);
    auto *doc = page->document();
    editor->showSource(raw);
    app.processEvents();
    (raw ? source->viewport() : page->viewport())->grab();
    if (editor->inSource() != raw || !editor->hasPendingEdits() || work.clones ||
        work.navigationBuilds || work.partitions || work.outlineBuilds || work.grids > 3 ||
        work.parse || page->document() != doc || !page->viewpoint().windowed()) {
      qWarning() << "raw" << raw << "pending" << editor->hasPendingEdits() << "work"
                 << work.clones << work.navigationBuilds << work.partitions << work.outlineBuilds
                 << work.grids << work.parse;
      check(false, "dirty switch ran whole-document work");
    }
    check(editor->editingCursor().position() == caret, "caret in the correct duplicate occurrence");
  };
  position(at,at);
  QTest::keyClicks(page,"xyz");
  changeView(true,rawAt+3);
  auto current = QString(md).insert(rawAt,"xyz");
  check(source->toPlainText() == current && !editor->stepHistory(false), "no phantom undo on first source visit");
  QTest::keyClicks(source,"abc");
  current.insert(rawAt+3,"abc");
  changeView(false,at+6);
  check(page->document() == original && page->toPlainText() == QString(plain).insert(at,"xyzabc"),
        "source edit appears at exactly one occurrence");
  for (int i = 0; i < 4; ++i)
    changeView(!(i%2), (i%2 ? at : rawAt)+6);
  check(editor->currentMarkdown() == current && !editor->hasPendingEdits(), "flush both pending edits");
  editor->showSource(true);
  check(source->toPlainText() == current, "no replay after saving");
  QTest::keyClick(source,Qt::Key_Backspace);
  current.remove(rawAt+5,1);
  changeView(false,at+5);
  check(editor->currentMarkdown() == current, "source deletion saved");
  editor->loadFile(current,{});
  check(editor->currentMarkdown() == current && page->toPlainText() == QString(plain).insert(at,"xyzab"),
        "reopen after source deletion");

  open();
  position(at,at);
  QTest::keyClicks(page,"q");
  changeView(true,rawAt+1);
  QTest::keyClicks(source,"z");
  changeView(false,at+2);
  check(editor->stepHistory(false) && page->toPlainText() == QString(plain).insert(at,"q"),
        "undo source session from body");
  check(editor->stepHistory(false) && page->toPlainText() == plain && editor->currentMarkdown() == md,
        "undo body and restore source");
  check(editor->stepHistory(true) && editor->stepHistory(true) &&
        editor->currentMarkdown() == QString(md).insert(rawAt,"qz"), "redo both sessions");

  open();
  position(at+2,at);
  QTest::keyClick(page, Qt::Key_M);
  changeView(true,rawAt+1);
  check(editor->currentMarkdown() == QString(md).replace(rawAt,2,"m"), "reverse replacement saved from source");
  editor->showSource(false);
  check(page->toPlainText() == QString(plain).replace(at,2,"m"), "reverse replacement reopened");

  open();
  const int bold = occurrence(plain,"加粗内容",27)+2;
  const int rawBold = occurrence(md,"加粗内容",27)+2;
  position(bold,bold);
  QTest::keyClick(page,Qt::Key_X);
  changeView(true,rawBold+1);
  QTest::keyClick(source,Qt::Key_Y);
  changeView(false,bold+2);
  auto text = page->document()->find("加粗xy内容");
  check(!text.isNull() && text.charFormat().fontWeight() >= QFont::Bold &&
        editor->currentMarkdown() == QString(md).insert(rawBold,"xy"), "inline emphasis remains local");

  const int nearPos = occurrence(plain,"Alpha",2)+1, farPos = occurrence(plain,"Alpha",81)+1;
  const int rawNear = occurrence(md,"Alpha",2)+1, rawFar = occurrence(md,"Alpha",81)+1;
  const auto changedMd = QString(md).insert(rawFar,"ww").insert(rawNear,"aa");
  const auto changedPlain = QString(plain).insert(farPos,"ww").insert(nearPos,"aa");
  for (bool fromSource : {false,true}) {
    open();
    // Visit both modes first so the destination has an undo checkpoint.
    editor->showSource(true);
    if (!fromSource)
      editor->showSource(false);
    QWidget *view = fromSource ? static_cast<QWidget *>(source) : page;
    const int first = fromSource ? rawNear : nearPos;
    const int last = fromSource ? rawFar : farPos;
    position(last,last);
    QTest::keyClicks(view,"ww");
    position(first,first);
    QTest::keyClicks(view,"aa");
    changeView(!fromSource, (fromSource ? nearPos : rawNear)+2);
    check(page->toPlainText() == changedPlain && source->toPlainText() == changedMd,
          "two distant changes, untouched middle");
    auto step = [&](bool redo) {
      LayoutTrace::Sample work;
      work.event.start();
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current,&work);
      check(editor->stepHistory(redo), "paired history step");
      app.processEvents();
      check(!work.clones && !work.partitions && work.grids <= 4, "sparse undo visited the gap");
    };
    step(false);
    check((fromSource ? page->toPlainText() : source->toPlainText()) == (fromSource ? plain : md),
          "one undo restores both positions");
    step(true);
    check((fromSource ? page->toPlainText() : source->toPlainText()) == (fromSource ? changedPlain : changedMd),
          "one redo restores both positions");
    check(editor->currentMarkdown() == changedMd, "original bytes survive a sparse session");
  }
  // No save between a sparse paste, a view change, undo and the next
  // view change. Fetching currentMarkdown() would hide a full rebuild.
  for (bool fromSource : {false, true}) {
    open();
    editor->showSource(true);
    if (!fromSource) editor->showSource(false);
    auto *doc = page->document();
    auto patch = [&](int pos, const QString &value) {
      position(pos,pos);
      if (fromSource) source->insertPlainText(value);
      else page->insertPlainText(value);
    };
    // Two separated insertions in the same row and a remote occurrence.
    const int extra = fromSource ? md.indexOf("保留空格", rawNear) : plain.indexOf("保留空格", nearPos);
    patch(fromSource ? rawFar : farPos, "ww");
    patch(extra+1, "，。");
    patch(fromSource ? rawNear : nearPos, "aa");
    changeView(!fromSource, (fromSource ? nearPos : rawNear)+2);
    auto local = [&](auto action, const char *name) {
      LayoutTrace::Sample work;
      work.event.start();
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current,&work);
      action();
      app.processEvents();
      if (work.fullTexts || work.fullFragments || work.sourceResets || work.clones ||
          work.partitions || work.navigationBuilds || work.parse || work.history ||
          page->document() != doc || !page->viewpoint().windowed())
        qFatal("sparse %s (source %d): texts %d fragments %d resets %d clones %d nav %d",
               name, int(fromSource), work.fullTexts, work.fullFragments, work.sourceResets,
               work.clones, work.navigationBuilds);
    };
    local([&]{check(editor->stepHistory(false), "undo projected rows");}, "undo");
    check(!editor->hasPendingEdits(), "undo returned to original snapshot");
    local([&]{check(editor->stepHistory(true), "redo projected rows");}, "redo");
    check(editor->hasPendingEdits() &&
          source->toPlainText() == QString(changedMd).insert(md.indexOf("保留空格",rawNear)+3,"，。") &&
          page->toPlainText() == QString(changedPlain).insert(plain.indexOf("保留空格",nearPos)+3,"，。"),
          "redo restored exact duplicate rows");
    local([&]{check(editor->stepHistory(false), "repeat undo of projected rows");}, "second undo");
    local([&]{editor->showSource(fromSource);}, "switch after undo");
    check(editor->inSource() == fromSource && page->toPlainText() == plain &&
          source->toPlainText() == md && !editor->hasPendingEdits(), "both surfaces restored");
    check(editor->currentMarkdown() == md, "sparse undo lost raw spelling");
    local([&]{editor->showSource(!fromSource);}, "return to restored tab");
    local([&]{check(editor->stepHistory(true), "redo after tab switch");}, "redo after switch");
    auto again = QString(changedMd).insert(md.indexOf("保留空格",rawNear)+3,"，。");
    check(editor->currentMarkdown() == again, "redo after tab switch changed source spelling");
  }
  // If the last patch contains syntax, the earlier plain patch must not
  // have been published before switching to the full parser.
  open();
  editor->showSource(true);
  position(rawFar,rawFar);
  source->insertPlainText("ww");
  position(rawNear,rawNear);
  source->insertPlainText("**B**");
  editor->showSource(false);
  check(editor->currentMarkdown() == QString(md).insert(rawFar,"ww").insert(rawNear,"**B**") &&
        page->toPlainText() == QString(plain).insert(farPos,"ww").insert(nearPos,"B"), "atomic fallback");
  check(editor->stepHistory(false) && page->toPlainText() == plain, "fallback left no partial patch");

  // Syntax changes use the existing parser. Never project delimiters as text.
  open();
  editor->showSource(true);
  position(rawAt-2,rawAt+3);
  source->insertPlainText("**Beta**");
  editor->showSource(false);
  const auto token = page->document()->find("Beta");
  check(!token.isNull() && token.charFormat().fontWeight() >= QFont::Bold &&
        editor->currentMarkdown() == QString(md).replace(rawAt-2,5,"**Beta**"), "structural fallback");
  // Edits between unmodified tables must not normalize alignment, cell
  // padding or the number of separator lines when entering source mode.
  const auto objects = QStringLiteral("~~~text\n第一行  中文\n第二行  ABC \n~~~\n\n"
                                      "<ruby>今日<rt>きょう</rt></ruby> $x^2+1$\n\n"
                                      "| 名称 | Value |\n|---|---|\n| 文字 | 123 |\n\n");
  const auto repeat = QStringLiteral("普通段落 中文  DMA  测试 **先来先服务（FCFS）**按进入顺序分配 CPU，保留 \\*\\*\\*\\*SPOOLing\\*\\*\\*\\*。\n\n").repeated(300);
  md = objects + repeat + "第一处 uniqueFirst 文本保留。\n\n" + repeat +
       "第二处 uniqueSecond 文本保留。\n\n" + repeat + objects + "结束。";
  open();
  auto hit = page->document()->find("uniqueFirst");
  check(!hit.isNull(), "locate between tables");
  editor->setEditingCursor(hit);
  page->insertPlainText("中文  DMA  输入");
  auto switchAroundTable = [&](bool raw) {
    LayoutTrace::Sample work;
    auto *same = page->document();
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current,&work);
    editor->showSource(raw);
    app.processEvents();
    if (editor->inSource() != raw || !editor->hasPendingEdits() || work.clones ||
        work.navigationBuilds || work.partitions || work.outlineBuilds || work.fullTexts ||
        work.fullFragments || work.sourceResets || work.history || work.parse ||
        same != page->document() || !page->viewpoint().windowed())
      qFatal("plain text near table forced full switch (%d): texts %d nav %d parse %lld",
             int(raw), work.fullTexts, work.navigationBuilds, work.parse);
  };
  switchAroundTable(true);
  auto expected = QString(md).replace("uniqueFirst", "中文  DMA  输入");
  check(editor->inSource() && source->toPlainText() == expected, "preserve unedited tables in source");
  const int second = expected.indexOf("uniqueSecond");
  position(second, second + 12);
  source->insertPlainText("原文  CPU  保留");
  expected.replace("uniqueSecond", "原文  CPU  保留");
  switchAroundTable(false);
  check(!editor->inSource() && editor->stepHistory(false) && editor->stepHistory(true) &&
        editor->currentMarkdown() == expected, "mixed document survives undo, redo and save");

  // Literal source changes must not rebuild every paragraph because a
  // list item happens to contain a literal underscore in its identifier.
  md = QStringLiteral("- snake_case_name Alpha\n- Other\n\n") + repeat;
  open();
  editor->showSource(true);
  const int rawItem = md.indexOf("Alpha")+2, item = page->toPlainText().indexOf("Alpha")+2;
  position(rawItem,rawItem);
  source->insertPlainText("test");
  changeView(false,item+4);
  check(page->document()->begin().textList() && page->document()->begin().text() == "snake_case_name Altestpha" &&
        editor->currentMarkdown() == QString(md).insert(rawItem,"test"), "list marker and literal underscores");

  // Keep both surfaces alive while replacing the same external snapshot
  // repeatedly. Source offsets include blank lines, body offsets do not.
  const auto padding = QStringLiteral("Ordinary paragraph  保留空格。\n\n").repeated(180);
  md = padding + "Alpha\r\n\r\nBravo\n\nViewport anchor\n\nSelected word\n\n"
                 "Open marker\n\n**literal text**\n\nClose marker\n\n" + padding + "Last\r\n";
  open();
  editor->showSource(true);
  editor->showSource(false);
  app.processEvents();
  auto *raw = dynamic_cast<MarkdownSourceEdit *>(source);
  check(raw, "Markdown source surface");
  const auto *bodyView = &page->viewpoint(), *rawView = &raw->viewpoint();
  const QPointer<QTextDocument> bodyDoc = page->document(), rawDoc = source->document();
  const QPointer<QAbstractTextDocumentLayout> layout = bodyDoc->documentLayout();
  const auto unedited = page->toPlainText();
  auto sameViews = [&] {
    return bodyDoc && rawDoc && layout && page->document() == bodyDoc && source->document() == rawDoc &&
           bodyDoc->documentLayout() == layout && &page->viewpoint() == bodyView &&
           &raw->viewpoint() == rawView && bodyView->windowed();
  };
  auto selectPassage = [&](bool inSource) {
    auto *doc = inSource ? source->document() : page->document();
    const auto selection = doc->find("Selected"), edge = doc->find("Viewport anchor");
    check(!selection.isNull() && !edge.isNull(), "external update anchors");
    position(selection.selectionEnd(), selection.selectionStart());
    if (inSource) raw->alignToViewportTop(QTextCursor(edge.block()));
    else page->alignToViewportTop(QTextCursor(edge.block()), 0);
    app.processEvents();
  };
  auto reload = [&](const QString &next, bool readOnly, int delta) {
    editor->setReadOnly(readOnly);
    app.processEvents();
    const auto before = editor->viewPosition();
    check(sameViews() && before.top > 0 && before.anchor > before.position, "access change replaced the view");
    LayoutTrace::Sample work;
    work.event.start();
    {
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      editor->reloadView(next, {}, {}, true);
      app.processEvents();
      (before.raw ? source->viewport() : page->viewport())->grab();
    }
    if (!sameViews() || work.partitions || work.parse || work.navigationBuilds || work.clones || work.sourceResets)
      qFatal("external reload (raw %d, readonly %d): partitions %d parse %lld nav %d clones %d resets %d",
             int(before.raw), int(readOnly), work.partitions, work.parse, work.navigationBuilds,
             work.clones, work.sourceResets);
    const auto after = editor->viewPosition();
    check(after.raw == before.raw && after.anchor == before.anchor+delta && after.position == before.position+delta &&
          after.first == before.first+delta && after.y == before.y && editor->editingCursor().selectedText() == "Selected",
          "external reload moved the selection or viewport");
    check(editor->isReadOnly() == readOnly && !editor->hasPendingEdits() && page->history.canUndo() &&
          editor->currentMarkdown() == next, "external reload changed access, history or mixed line endings");
  };
  selectPassage(false);
  const auto inserted = QString(md).replace("Alpha\r\n\r\nBravo", "Alpha\r\n\r\nnew\r\n\r\nBravo");
  reload(inserted, true, 4);
  check(page->toPlainText() == QString(unedited).replace("Alpha\nBravo", "Alpha\nnew\nBravo"),
        "inserted external paragraph is not a distinct body block");
  reload(md, false, -4);
  check(page->toPlainText() == unedited, "deleting a paragraph changed its neighbours");
  editor->showSource(true);
  check(source->toPlainText() == RawCode::normalized(md), "stale source after external paragraph edits");
  selectPassage(true);
  const auto revised = QString(md).replace("Alpha", "EditedAlpha");
  reload(revised, false, 6);
  check(source->toPlainText() == RawCode::normalized(revised) && editor->stepHistory(false) &&
        editor->currentMarkdown() == md && editor->stepHistory(true) &&
        editor->currentMarkdown() == revised && sameViews(),
        "external source change must round-trip in one step");
  editor->showSource(false);
  check(sameViews() && page->toPlainText() == QString(unedited).replace("Alpha", "EditedAlpha") &&
        editor->currentMarkdown() == revised, "switch after external edit lost the body or the original endings");

  // The unedited middle changes meaning when two remote lines become a
  // fence. A pair of independent line replacements would leave it bold.
  auto fenced = QString(revised).replace("Open marker", "~~~text").replace("Close marker", "~~~");
  editor->reloadView(fenced, {}, {}, true);
  app.processEvents();
  const auto literal = page->document()->find("**literal text**");
  check(!literal.isNull() && Markdown::code(literal.block()) && !Markdown::code(page->document()->lastBlock()) &&
        !editor->hasPendingEdits() && editor->currentMarkdown() == fenced,
        "unsafe external edits left partially projected Markdown");
  check(editor->stepHistory(false) && editor->currentMarkdown() == revised &&
        editor->stepHistory(true) && editor->currentMarkdown() == fenced,
        "structural external replacement undo/redo");
  return 0;
}
} // namespace draft_switch_probe
