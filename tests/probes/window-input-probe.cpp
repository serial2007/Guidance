#include "tests/probe.h"
#include <QtTest/QTest>

namespace window_input_probe {
// A clipboard owner may compute a flavor on demand and dispatch events
// while doing so. The destination and payload must predate those events.
class DeferredText final : public QMimeData {
public:
  mutable int requests = 0;
  std::function<void()> onRead;
  explicit DeferredText(const QString &value) { setText(value); }
  QVariant retrieveData(const QString &type, QMetaType preferred) const override {
    if (type == "text/plain") {
      if (++requests > 1) return QStringLiteral("another clipboard");
      if (onRead) onRead();
    }
    return QMimeData::retrieveData(type, preferred);
  }
};

static void check(bool ok, const char *why) {
  if (!ok)
    qFatal("Window input: %s", why);
}

static void emptyParagraphs() {
  QTextDocument doc;
  doc.setPlainText(QStringLiteral("head") + QString(12000, '\n') + QStringLiteral("tail"));
  Logical::BlockSummary index;
  index.reset(&doc);
  doc.documentLayout();
  QObject::connect(&doc, &QTextDocument::contentsChange, &doc, [&](int p, int, int added) {
    index.changed(&doc, p, added);
  });
  auto verify = [&] {
    const int last = doc.lastBlock().position();
    for (int end : {last, last+1})
      for (bool backward : {false,true}) {
        QTextCursor c(&doc);
        c.setPosition(backward ? end : 4);
        c.setPosition(backward ? 4 : end, QTextCursor::KeepAnchor);
        check(index.current(&doc) && index.replacementFormat(c) == Formatting::replacementFormat(c),
              "first selected character after empty paragraphs");
      }
  };
  verify();
  QTextCursor c(doc.findBlockByNumber(6020));
  auto f = c.blockFormat();
  f.setHeadingLevel(2);
  c.setBlockFormat(f);
  check(index.bodyLines(0,6019) && !index.bodyLines(0,6020) && !index.bodyLines(6020,12000),
        "body line range includes both end blocks");
  QTextCharFormat bold;
  bold.setFontWeight(QFont::Bold);
  c.insertText("x", bold);
  verify();
  c.deletePreviousChar();
  verify();
}

// Offsets refer to the string after removing a directed selection.
// Reading the screen alone cannot detect a receipt at the wrong offset.
static void relativeCommit(Editor &editor, WritingPage &page) {
  auto *source=dynamic_cast<MarkdownSourceEdit *>(editor.findChild<QMarkdownTextEdit *>());
  check(source, "source IME target");
  const QString original = "abcdef";
  auto verify = [&](auto *view, bool raw) {
    for (bool accept : {false,true})
      for (bool reverse : {false,true}) {
        editor.load(original,{});
        editor.showSource(raw);
        view->setFocus();
        auto c = view->textCursor();
        c.setPosition(reverse ? 4 : 2);
        c.setPosition(reverse ? 2 : 4,QTextCursor::KeepAnchor);
        view->setTextCursor(c);
        for (const auto &word : QStringList{"n","ni","ni hao"}) {
          QInputMethodEvent pending(word,{});
          QApplication::sendEvent(view,&pending);
          check(view->toPlainText()==original && !editor.hasPendingEdits() &&
                editor.currentMarkdown()==original && view->inputCursor().anchor()==c.anchor() &&
                view->inputCursor().position()==c.position(),"preedit consumed a selected range");
        }
        QInputMethodEvent finish;
        if (accept) finish.setCommitString("你好");
        QApplication::sendEvent(view,&finish);
        if (accept) {
          check(view->toPlainText()=="ab你好ef" && editor.currentMarkdown()=="ab你好ef" &&
                editor.stepHistory(false) && editor.currentMarkdown()==original &&
                !editor.stepHistory(false),"composition split a single replacement into two steps");
        } else {
          check(view->textCursor().position()==c.position() && view->textCursor().anchor()==c.anchor() &&
                view->toPlainText()==original && editor.currentMarkdown()==original &&
                !editor.stepHistory(false),"cancel left an edit or lost selection direction");
        }
      }
    for (auto [anchor,focus] : {std::pair{3,3}, {2,4}, {4,2}}) {
      for (auto [offset,n] : {std::pair{-1,1}, {1,0}, {1,1}, {-2,0}, {-1,2}, {0,1},
                             {-7,0}, {1,-1}, {0,10}, {INT_MAX,0}, {0,INT_MAX}, {INT_MIN,2}}) {
        editor.load(original,{});
        editor.showSource(raw);
        view->setFocus();
        auto c = view->textCursor();
        c.setPosition(anchor);
        c.setPosition(focus,QTextCursor::KeepAnchor);
        view->setTextCursor(c);
        const int a=qMin(anchor,focus), z=qMax(anchor,focus);
        const qint64 first=qint64(a)+offset;
        const bool valid=first>=0 && n>=0 && first+n<=original.size()-(z-a);
        auto expected = original;
        if (valid) expected.remove(a,z-a).replace(first,n,"Z");
        QInputMethodEvent commit;
        commit.setCommitString("Z",offset,n);
        QApplication::sendEvent(view,&commit);
        const auto saved = editor.currentMarkdown();
        if (saved != expected || view->toPlainText()!=expected)
          qWarning()<<"relative IME"<<raw<<anchor<<focus<<offset<<n<<expected<<view->toPlainText()<<saved;
        check(saved==expected && view->toPlainText()==expected, "IME receipt and visible edit disagree");
        if (!valid) {
          check(view->textCursor().position()==focus && view->textCursor().anchor()==anchor &&
                !editor.hasPendingEdits() && !editor.stepHistory(false), "invalid IME edit consumed state");
        } else {
          check(editor.stepHistory(false) && editor.currentMarkdown()==original &&
                editor.stepHistory(true) && editor.currentMarkdown()==expected, "IME edit was not one undo unit");
        }
      }
    }
    // The changed cuts straddle a noncanonical spelling of an unchanged
    // character. A text-only check could miss re-encoding that character.
    const QString middle = "A&#x42;C";
    const QString input = "aa"+middle+"zz";
    for (bool right : {false,true}) {
      editor.load(input,{});
      editor.showSource(raw);
      const int keep = raw ? int(middle.size()) : 3;
      const int start = right ? 0 : keep+2;
      QTextCursor c(view->document());
      c.setPosition(start+2);
      c.setPosition(start,QTextCursor::KeepAnchor);
      view->setTextCursor(c);
      QInputMethodEvent change;
      change.setCommitString("X",right ? keep : -start,2);
      QApplication::sendEvent(view,&change);
      const auto visible = raw ? middle : QStringLiteral("ABC");
      const auto saved = right ? middle+"X" : "X"+middle;
      check(view->toPlainText()==(right ? visible+"X" : "X"+visible) &&
            editor.currentMarkdown()==saved, "IME cuts rewrote the intervening owner");
      check(editor.stepHistory(false) && editor.currentMarkdown()==input &&
            editor.stepHistory(true) && editor.currentMarkdown()==saved, "disjoint receipt lost the raw middle");
    }
    editor.load("a🌱b",{});
    editor.showSource(raw);
    QTextCursor c(view->document());
    c.setPosition(1);
    view->setTextCursor(c);
    QInputMethodEvent split;
    split.setCommitString("x",1,0);
    QApplication::sendEvent(view,&split);
    check(view->toPlainText()=="a🌱b" && !editor.hasPendingEdits() && !editor.stepHistory(false),
          "relative insertion broke a UTF-16 scalar");
  };
  verify(&page,false);
  verify(source,true);
  editor.showSource(false);
}

int run(int argc, char **argv) {
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  QApplication app(argc, argv);
  emptyParagraphs();
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  check(window.start(), "startup");
  window.resize(960, 560);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "editor");
  relativeCommit(*editor,*page);
  QString source;
  for (int i = 0; i < 1100; ++i)
    source += QStringLiteral("第 %1 段 保留原文 🌱\n\n").arg(i);
  auto open = [&] {
    editor->loadFile(source, {});
    page->setFocus();
    app.processEvents();
    check(page->viewpoint().windowed(), "initial frame");
    const auto offscreen = page->document()->findBlockByNumber(900);
    check(offscreen.isValid() && !offscreen.layout()->lineCount(),
          "opening a long entry did not install offscreen lines");
  };
  open();
  const auto plain = page->toPlainText();
  const int a = page->document()->findBlockByNumber(37).position()+2;
  const int b = page->document()->findBlockByNumber(1012).position()+1;
  const int sep = plain.indexOf('\n');
  const auto inserted = QStringLiteral("新 文A🌱");
  auto frame = [&] {
    app.processEvents();
    return page->viewport()->grab().toImage();
  };
  auto local = [&](const char *name, auto action) {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    action();
    auto pixels = frame();
    const auto rows = page->viewpoint().visibleBlocks();
    if (!page->viewpoint().windowed() || rows.end <= rows.first || rows.end-rows.first >= 120 ||
        work.clones || work.partitions || work.grids > 3 || work.leaves > 180) {
      qWarning() << name << page->viewpoint().windowed() << rows.first << rows.end
                 << work.clones << work.partitions << work.grids << work.leaves;
      check(false, "non-local input");
    }
    return pixels;
  };
  auto ime = [&](QString preedit, QString commit = {}) {
    QInputMethodEvent event(preedit, {});
    event.setCommitString(commit);
    QApplication::sendEvent(page, &event);
  };
  auto select = [&](int from, int to) {
    QTextCursor c(page->document());
    c.setPosition(from);
    c.setPosition(to, QTextCursor::KeepAnchor);
    page->setTextCursor(c);
    auto *bar = page->verticalScrollBar();
    page->viewpoint().scrollTo(bar->maximum()/2);
    return frame();
  };
  auto matches = [&](int from, int to) {
    return page->textCursor().anchor() == from && page->textCursor().position() == to;
  };
  for (auto ends : {std::pair{a,b}, {b,a}, {0,int(plain.size())}, {int(plain.size()),0},
                    {sep,sep+1}, {a+3,a}}) {
    const auto [from,to] = ends;
    const int first = qMin(from,to), last = qMax(from,to);
    const auto before = select(from,to);
    const int track = page->verticalScrollBar()->value();
    local("preedit", [&] { ime("xin"); });
    check(matches(first,first) && page->textCursor().block().layout()->preeditAreaText() == "xin" &&
          page->toPlainText() == plain, "defer replacement");
    local("scroll", [&] { auto *bar = page->verticalScrollBar(); page->viewpoint().scrollTo(bar->maximum()); });
    local("update", [&] { ime("xin wen"); });
    check(page->textCursor().block().layout()->preeditAreaText() == "xin wen", "resume after eviction");
    const auto after = local("cancel", [&] { ime({}); });
    check(matches(from,to) && page->toPlainText() == plain && !page->history.canUndo() &&
          !editor->hasPendingEdits(), "cancel must restore selection and history");
    check(track == page->verticalScrollBar()->value() && before == after, "cancel restores original pixels");
    check(editor->currentMarkdown() == source, "cancel preserves exact source");
    local("restart", [&] { ime("xin"); });
    local("commit", [&] { ime({}, inserted); });
    const auto expected = plain.left(first)+inserted+plain.mid(last);
    check(page->toPlainText() == expected && matches(first+inserted.size(), first+inserted.size()),
          "replace exactly once");
    QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
    check(page->toPlainText() == plain && matches(first,first) && editor->currentMarkdown() == source,
          "undo restores source and collapses at the start of the edit");
    QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
    check(page->toPlainText() == expected, "redo composition");
    open();
  }
  QApplication::clipboard()->setText(inserted);
  for (bool shift : {false,true})
    for (auto ends : {std::pair{a,a}, {a,b}, {b,a}, {0,int(plain.size())}}) {
      const auto [from,to] = ends;
      select(from,to);
      local("paste", [&] {
        QTest::keyClick(page, shift ? Qt::Key_Insert : Qt::Key_V, shift ? Qt::ShiftModifier : Qt::ControlModifier);
      });
      check(page->toPlainText() == plain.left(qMin(from,to))+inserted+plain.mid(qMax(from,to)),
            "paste at logical range");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      check(page->toPlainText() == plain && editor->currentMarkdown() == source, "undo paste");
      open();
    }
  // A single empty Qt block can be structural. Reject only the initial
  // unmarked paragraph; never infer emptiness from plain-text length alone.
  {
    QTextDocument fragment;
    check(EditorInput::emptyPaste(fragment), "bare document sentinel");
    QTextCursor cursor(&fragment);
    QTextBlockFormat rule;
    rule.setProperty(QTextFormat::BlockTrailingHorizontalRulerWidth, 1);
    cursor.setBlockFormat(rule);
    check(!EditorInput::emptyPaste(fragment), "horizontal rule is content");
    QTextBlockFormat anchor;
    anchor.setProperty(BlockMeta::Anchors, QStringList{"destination"});
    cursor.setBlockFormat(anchor);
    check(!EditorInput::emptyPaste(fragment), "anchor is content");
    cursor.setBlockFormat(QTextBlockFormat());
    cursor.createList(QTextListFormat::ListDisc);
    check(!EditorInput::emptyPaste(fragment), "empty list item is content");
    QTextDocument grid;
    QTextCursor(&grid).insertTable(1, 1);
    check(!EditorInput::emptyPaste(grid), "empty table is content");
  }
  for (int kind = 0; kind < 3; ++kind) {
    const auto before = select(b,a);
    const int revision = page->document()->revision();
    QMimeData empty;
    if (kind == 0)
      empty.setHtml("<html><body><!-- empty --></body></html>");
    else if (kind == 1)
      empty.setData("text/markdown", "[unused]: https://example.org");
    else
      empty.setData("application/x-guidance-rich", "<html><body></body></html>\n<!--Guidance:W10=-->");
    const auto after = local("empty paste", [&] { page->pasteMime(&empty, PasteMode::Rich); });
    check(before == after && matches(b,a) && page->document()->revision() == revision &&
          page->toPlainText() == plain && editor->currentMarkdown() == source &&
          !page->history.canUndo() && !page->history.canRedo() && !editor->hasPendingEdits(),
          "empty imported content must not erase the selection");
    empty.setText("plain fallback");
    page->pasteMime(&empty, PasteMode::Rich);
    check(page->toPlainText() == plain.left(a)+"plain fallback"+plain.mid(b), "empty import uses plain fallback");
    page->undoWithCursor();
    check(page->toPlainText() == plain && editor->currentMarkdown() == source, "undo plain fallback");
    open();
  }
  // A real keyboard paste goes through Markdown detection by default.
  for (const auto &payload : {QStringLiteral("文字\r\n```"), QString(33000, 'q')}) {
    select(b,a);
    DeferredText moved(payload);
    moved.onRead = [&] { page->setTextCursor(QTextCursor(page->document())); };
    page->pasteMime(&moved, PasteMode::Plain);
    check(moved.requests == 1 && matches(0,0) && page->toPlainText() == plain &&
          editor->currentMarkdown() == source && !page->history.canUndo(),
          "paste reentered during the first flavor read used an unowned selection");
    select(b,a);
    DeferredText stable(payload);
    page->pasteMime(&stable, PasteMode::Plain);
    check(stable.requests == 1 &&
          page->toPlainText() == plain.left(a)+RawCode::normalized(payload)+plain.mid(b),
          "a single paste read more than one clipboard generation");
    page->undoWithCursor();
    check(editor->currentMarkdown() == source, "undo a lazy clipboard paste");
    open();
  }
  {
    select(b,a);
    auto *clipboard = QApplication::clipboard();
    const auto nested = QObject::connect(clipboard,&QClipboard::dataChanged,page,[&] {
      page->setTextCursor(QTextCursor(page->document()));
    });
    page->cut();
    QObject::disconnect(nested);
    check(matches(0,0) && page->toPlainText()==plain && !page->history.canUndo() &&
          editor->currentMarkdown()==source, "clipboard publication retargeted a pending cut");
  }
  // Replacing the clipboard while the modal dialog is open must be safe.
  const auto large = QString(8191, 'a') + "\r\n" + QStringLiteral("批量输入 A🌱\r\n").repeated(4096);
  for (bool shift : {false,true}) {
    const auto before = select(b,a);
    const auto revision = page->document()->revision();
    QApplication::clipboard()->setText(large);
    bool cancelled = false;
    QTimer::singleShot(0, &window, [&] {
      if (auto *progress = window.findChild<QProgressDialog *>("guidanceBatchProgress")) {
        cancelled = progress->isVisible();
        QApplication::clipboard()->setText("changed");
        progress->cancel();
      }
    });
    const auto after = local("cancel paste", [&] {
      QTest::keyClick(page, shift ? Qt::Key_Insert : Qt::Key_V, shift ? Qt::ShiftModifier : Qt::ControlModifier);
    });
    check(cancelled && matches(b,a) && before == after && page->document()->revision() == revision &&
          !page->history.canUndo() && !page->history.canRedo() && !editor->hasPendingEdits() &&
          editor->currentMarkdown() == source, "cancel keyboard paste without mutating document or view");
  }
  // A browser or Guidance selection may carry a short fallback and a
  // much larger HTML, Markdown or private rich payload. The clipboard can
  // be replaced while the dialog is visible; a canceled paste owns no edit.
  for (const auto &type : {"text/markdown", "text/html", "application/x-guidance-rich"}) {
    const auto before = select(b,a);
    const auto revision = page->document()->revision();
    auto *mime = new QMimeData;
    mime->setText("fallback");
    mime->setData(type, large.toUtf8());
    QApplication::clipboard()->setMimeData(mime);
    bool canceled = false;
    QTimer::singleShot(0, &window, [&] {
      if (auto *p = window.findChild<QProgressDialog *>("guidanceBatchProgress")) {
        canceled = p->isVisible();
        QApplication::clipboard()->setText("changed");
        p->cancel();
      }
    });
    const auto after = local("cancel formatted paste", [&] { page->pasteRich(); });
    check(canceled && before == after && matches(b,a) && page->document()->revision() == revision &&
          !page->history.canUndo() && !page->history.canRedo() && editor->currentMarkdown() == source,
          "cancel formatted paste with a small plain-text alternative");
  }
  select(b,a);
  QApplication::clipboard()->setText(large);
  QTimer::singleShot(0, &window, [] { QApplication::clipboard()->setText("changed"); });
  page->pastePlain();
  frame();
  check(page->toPlainText() == plain.left(a) + RawCode::normalized(large) + plain.mid(b),
        "one stable clipboard snapshot including CRLF at a chunk boundary");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  check(page->toPlainText() == plain && editor->currentMarkdown() == source, "undo large paste");
  editor->showSource(true);
  auto *raw = window.findChild<QMarkdownTextEdit *>();
  check(raw && editor->inSource(), "source paste surface");
  for (bool shift : {false, true}) {
    QTextCursor selected(raw->document());
    selected.setPosition(b);
    selected.setPosition(a, QTextCursor::KeepAnchor);
    raw->setTextCursor(selected);
    raw->setFocus();
    app.processEvents();
    const int revision = raw->document()->revision();
    const int scroll = raw->verticalScrollBar()->value();
    const auto text = raw->toPlainText();
    auto *mime = new QMimeData;
    mime->setText(large);
    mime->setData("text/markdown", large.toUtf8());
    QApplication::clipboard()->setMimeData(mime);
    bool canceled = false;
    QTimer::singleShot(0, &window, [&] {
      if (auto *p = window.findChild<QProgressDialog *>("guidanceBatchProgress")) {
        canceled = p->isVisible();
        QApplication::clipboard()->setText("changed");
        p->cancel();
      }
    });
    QTest::keyClick(raw, shift ? Qt::Key_Insert : Qt::Key_V, shift ? Qt::ShiftModifier : Qt::ControlModifier);
    app.processEvents();
    check(canceled && raw->document()->revision() == revision && raw->toPlainText() == text &&
          raw->textCursor().anchor() == b && raw->textCursor().position() == a &&
          raw->verticalScrollBar()->value() == scroll && editor->currentMarkdown() == source,
          "source paste cancellation leaves reversed selection and scroll intact");
  }
  {
    auto *markdown = dynamic_cast<MarkdownSourceEdit *>(raw);
    check(markdown, "Markdown clipboard target");
    const auto text = raw->toPlainText();
    {
      const auto previous = raw->textCursor();
      QApplication::clipboard()->setText("delayed");
      QScopedValueRollback<decltype(markdown->clipboardMarkdown)> restore(markdown->clipboardMarkdown,
          [&](const MarkdownSourceEdit::PasteTarget &,const QMimeData *) {
            raw->setTextCursor(QTextCursor(raw->document()));
            return QStringLiteral("processed");
          });
      markdown->pasteSelection(true);
      check(raw->toPlainText() == text && raw->textCursor().position() == 0 &&
            editor->currentMarkdown() == source, "paste used a different destination after conversion");
      raw->setTextCursor(previous);
    }
    const int revision = raw->document()->revision();
    for (int kind = 0; kind < 3; ++kind) {
      auto *empty = new QMimeData;
      if (kind == 0)
        empty->setData("text/markdown", {});
      else if (kind == 1)
        empty->setHtml("<p>HTML without a plain text flavor</p>");
      else
        empty->setData("image/png", "not a PNG");
      QApplication::clipboard()->setMimeData(empty);
      if (kind == 1)
        QTest::keyClick(raw, Qt::Key_Insert, Qt::ShiftModifier);
      else
        markdown->pasteSelection(true);
      check(raw->document()->revision() == revision && raw->toPlainText() == text &&
            raw->textCursor().anchor() == b && raw->textCursor().position() == a &&
            editor->currentMarkdown() == source, "empty source paste never deletes the selection");
    }
    auto *fallback = new QMimeData;
    fallback->setData("text/markdown", {});
    fallback->setText("fallback\r\ntext");
    QApplication::clipboard()->setMimeData(fallback);
    markdown->pasteSelection(true);
    check(raw->toPlainText() == text.left(a)+"fallback\ntext"+text.mid(b),
          "empty Markdown flavor falls back to non-empty plain text");
    QTest::keyClick(raw, Qt::Key_Z, Qt::ControlModifier);
    check(raw->toPlainText() == text && editor->currentMarkdown() == source, "undo source paste fallback");
    QTextCursor selected(raw->document());
    selected.setPosition(b);
    selected.setPosition(a, QTextCursor::KeepAnchor);
    raw->setTextCursor(selected);
    auto *mime = new QMimeData;
    mime->setText("fallback");
    mime->setData("text/markdown", large.toUtf8());
    QApplication::clipboard()->setMimeData(mime);
    QTimer::singleShot(0, &window, [] { QApplication::clipboard()->setText("changed"); });
    markdown->pasteSelection(true);
    check(raw->toPlainText() == text.left(a)+RawCode::normalized(large)+text.mid(b),
          "source paste uses the captured Markdown flavor and original range");
    QTest::keyClick(raw, Qt::Key_Z, Qt::ControlModifier);
    check(raw->toPlainText() == text && editor->currentMarkdown() == source, "source paste is one undo step");
  }
  editor->showSource(false);
  // A one-character operation inside a grid must not copy the article
  // into history. The sibling cell and both distant tails remain intact.
  const QString table = "| 名称 | 内容 |\n|---|---|\n| 相邻 | 测试单元格 |\n| 其他 | 例子 |\n\n";
  const auto sheet = source + table + source;
  editor->loadFile(sheet, {});
  auto *gridDoc = page->document();
  auto cell = gridDoc->find("测试单元格");
  check(!cell.isNull() && cell.currentTable(), "find a cell in the middle of long text");
  cell.clearSelection();
  page->setTextCursor(cell);
  page->alignToViewportTop(cell, 150);
  frame();
  auto inside = [&](QString expected, auto command) {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    command();
    frame();
    const auto target = gridDoc->find("测试单元格");
    auto *t = target.currentTable();
    check(page->viewpoint().windowed() && !work.clones && !work.partitions &&
          work.leaves < 120 && work.grids < 120 && t && t->rows() == 3 && t->columns() == 2 &&
          t->cellAt(1,0).firstCursorPosition().block().text() == "相邻" &&
          target.block().text() == expected, "cell edit is local and does not replace the grid");
  };
  inside("测试单元格a", [&] { QTest::keyClick(page, Qt::Key_A); });
  inside("测试单元格", [&] { page->undoWithCursor(); });
  inside("测试单元格a", [&] { page->redoWithCursor(); });
  cell = gridDoc->find("测试单元格");
  cell.clearSelection();
  page->setTextCursor(cell);
  inside("测试单元格Hia", [&] { page->insertTextAsMarkdown("**Hi**", true); });
  inside("测试单元格a", [&] { page->undoWithCursor(); });
  inside("测试单元格Hia", [&] { page->redoWithCursor(); });
  check(gridDoc->find("Hi").charFormat().fontWeight() >= QFont::Bold, "cell format survives redo");
  inside("测试单元格a", [&] { page->undoWithCursor(); });
  inside("测试单元格", [&] { page->undoWithCursor(); });
  check(editor->currentMarkdown() == sheet, "cell history roundtrip preserves every source byte");
  // At a heading immediately before a list, Qt extends the preedit
  // notification into a different structural group. Copying the affected
  // paragraphs into an undo mirror would fall back to a whole-doc clone.
  const auto mixed = QStringLiteral("## 标题\n\n- [ ] 任务\n  - [x] 子任务\n\n正文\n\n").repeated(140);
  editor->loadFile(mixed, {});
  page->setFocus();
  frame();
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  const auto selection = page->textCursor();
  local("heading preedit", [&] { ime("han"); });
  local("heading cancel", [&] { ime({}); });
  check(matches(selection.anchor(), selection.position()) && !page->history.canUndo() &&
        !editor->hasPendingEdits() && editor->currentMarkdown() == mixed, "heading is unchanged");
  // An unrelated styled row must not force the whole file to be parsed
  // when switching back from a literal edit in the Markdown view.
  for (int count : {65, 2500}) {
    auto original = QStringLiteral("开头 Windows 文字\n\n") +
        QStringLiteral("中间的文字和原始空格 ABC。\n\n").repeated(count) +
        "<ruby>水<rt>みず</rt></ruby><span style=\"color:#112233\">原文</span>\n";
    editor->loadFile(original, {});
    auto *paired = page->document();
    auto *raw = window.findChild<QMarkdownTextEdit *>();
    auto toggle = [&](bool on) {
      LayoutTrace::Sample data;
      QScopedValueRollback<LayoutTrace::Sample *> guard(LayoutTrace::current, &data);
      editor->showSource(on);
      app.processEvents();
      check(editor->inSource() == on && page->document() == paired && !data.parse && !data.clones &&
            !data.partitions && !data.navigationBuilds, "mixed paragraph switch must stay local");
    };
    toggle(true);
    QTextCursor at(raw->document());
    at.setPosition(original.indexOf("Windows")+3);
    raw->setTextCursor(at);
    QTest::keyClick(raw, Qt::Key_X);
    auto edited = original;
    edited.insert(at.position()-1, "x");
    check(raw->toPlainText() == edited, "literal source edit");
    toggle(false);
    check(!paired->find("Winxdows").isNull() && paired->find("水").charFormat().hasProperty(Ruby::Reading) &&
          paired->find("原文").charFormat().foreground().color() == QColor("#112233") &&
          editor->currentMarkdown() == edited, "mixed source preserves remote markup");
    page->undoWithCursor();
    check(editor->currentMarkdown() == original, "mixed source undo restores original bytes");
    page->redoWithCursor();
    check(editor->currentMarkdown() == edited, "mixed source redo preserves literal edits");
  }
  return 0;
}
} // namespace window_input_probe
