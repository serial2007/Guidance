#include "tests/probe.h"
#include <QtTest/QTest>

namespace logical_selection_probe {
static void check(bool ok, const char *why) {
  if (!ok)
    qFatal("Logical selection: %s", why);
}

static QString selected(const Logical::Selection &selection) {
  QString result;
  selection.visit([&](const QTextBlock &b, Logical::BlockSlice part) {
    if (!part.text.empty())
      result += b.text().mid(part.text.first - b.position(), part.text.length());
    if (part.separator)
      result += '\n';
  });
  return result;
}

static void summaryEdits() {
  QTextDocument d;
  d.setPlainText(QStringLiteral("abc\n中文\n").repeated(32));
  Logical::BlockSummary index;
  index.reset(&d);
  const Logical::Selection absent{QTextCursor{}};
  check(!absent.current(&d) && selected(absent).isEmpty() && !index.selected({}).any,
        "temporary null cursor during document replacement");
  d.documentLayout();
  QObject::connect(&d, &QTextDocument::contentsChange, &d, [&](int at, int, int added) {
    index.changed(&d, at, added);
  });
  QRandomGenerator random(4572);
  for (int trial = 0; trial < 220; ++trial) {
    QTextCursor edit(&d);
    const int p = random.bounded(d.characterCount());
    edit.setPosition(p);
    edit.setPosition(qMin(p + random.bounded(8), d.characterCount()-1), QTextCursor::KeepAnchor);
    QTextCharFormat f;
    f.setFontWeight(trial % 2 ? QFont::Bold : QFont::Normal);
    f.setFontItalic(trial % 3 == 0);
    f.setFontUnderline(trial % 5 == 0);
    f.setFontStrikeOut(trial % 7 == 0);
    if (trial % 4 == 0) edit.mergeCharFormat(f);
    else if (trial % 4 == 1) edit.removeSelectedText();
    else edit.insertText(trial % 4 == 2 ? "ab\n\n中\ncd" : "字", f);
    for (int sample = 0; sample < 8; ++sample) {
      QTextCursor range(&d);
      range.setPosition(sample ? random.bounded(d.characterCount()) : d.characterCount()-1);
      range.setPosition(sample ? random.bounded(d.characterCount()) : 0, QTextCursor::KeepAnchor);
      Logical::Summary truth;
      Logical::Selection(range).visit([&](const QTextBlock &b, Logical::BlockSlice part) {
        truth = truth + Logical::Summary::read(b, part.text);
      });
      const auto actual = index.selected(range);
      check(actual.any == truth.any && actual.every == truth.every, "rank summary after split/join/format");
    }
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  summaryEdits();
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  const QString raw = QStringLiteral("\n甲🌱\n\nZ中\n末尾\n");
  doc.setPlainText(raw);
  for (int a = 0; a <= raw.size(); ++a)
    for (int b = 0; b <= raw.size(); ++b) {
      QTextCursor cursor(&doc);
      cursor.setPosition(a);
      cursor.setPosition(b, QTextCursor::KeepAnchor);
      const Logical::Selection selection(cursor);
      check(selection.endpoints().anchor == a && selection.endpoints().focus == b, "direction");
      check(selected(selection) == raw.mid(qMin(a,b), qAbs(a-b)), "partition including line breaks");
      check(selected(selection) == cursor.selectedText().replace(QChar::ParagraphSeparator, '\n'), "native range");
    }
  QTextCursor all(&doc);
  all.select(QTextCursor::Document);
  const Logical::Selection saved(all);
  check(selected(saved) == raw, "select all includes trailing empty line");
  QTextDocument other(raw);
  check(saved.project(other.begin()).empty(), "reject unrelated document");
  QTextCursor(&doc).insertText("前");
  check(!saved.current(&doc) && selected(saved).isEmpty(), "reject stale range");

  QTextDocument grid;
  auto *table = QTextCursor(&grid).insertTable(3, 4);
  for (int n = 0; n < 12; ++n)
    table->cellAt(n/4,n%4).firstCursorPosition().insertText(QString::number(n));
  for (bool reverse : {true,false}) {
    auto range = table->cellAt(reverse ? 2 : 0, reverse ? 2 : 1).firstCursorPosition();
    range.setPosition(table->cellAt(reverse ? 0 : 2, reverse ? 1 : 2).lastPosition(), QTextCursor::KeepAnchor);
    const Logical::Selection cells(range);
    check(cells.rectangular() && selected(cells) == "1\n2\n5\n6\n9\n10\n", "rectangle skips adjacent cells");
    QString runs;
    Formatting::selectedTextRuns(range, [&](int from, int to, QTextCharFormat) {
      runs += grid.toPlainText().mid(from, to-from);
    });
    check(runs == "1256910", "formatting uses the same cells");
  }
  table->mergeCells(0,0,1,2);
  auto cursor = table->cellAt(1,1).firstCursorPosition();
  Formatting::selectAll(cursor);
  check(cursor.hasComplexSelection(), "select table before document");
  const auto contents = selected(Logical::Selection(cursor));
  check(contents.count("0 1") == 1 || contents.count("0\n1\n") == 1, "merged cell visited once");
  Formatting::selectAll(cursor);
  check(cursor.selectionStart() == 0 && cursor.selectionEnd() == grid.characterCount()-1, "second select all");

  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  check(window.start(), "window");
  window.resize(1040, 620);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "editor");
  QString source;
  for (int i = 0; i < 420; ++i)
    source += QStringLiteral("第 %1 段 保留原文 🌱\n\n").arg(i);
  editor->loadFile(source, {});
  page->setFocus();
  auto *body = page->document();
  const auto visible = body->toPlainText();
  auto copy = [&] {
    QTest::keyClick(page, Qt::Key_C, Qt::ControlModifier);
    return QApplication::clipboard()->text();
  };
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  check(page->textCursor().selectionEnd() == body->characterCount()-1 && copy() == visible, "full clipboard");
  const int a = body->findBlockByNumber(13).position()+1;
  const int b = body->findBlockByNumber(398).position();
  // Use the same screen coordinates for the two directions. Neither
  // endpoint is visible, so painting just the active block cannot pass.
  auto middlePixels = [&](int anchor, int focus) {
    QTextCursor range(body);
    range.setPosition(anchor);
    range.setPosition(focus, QTextCursor::KeepAnchor);
    page->setTextCursor(range);
    // The scrollbar maximum changes as estimated heights become exact.
    // Compare the same clipped line, not different estimates of the midpoint.
    const QTextCursor edge(body->findBlockByNumber(210));
    page->alignToViewportTop(edge, -5);
    app.processEvents();
    check(page->cursorForPosition({2, 2}).block() == edge.block() &&
          page->cursorRect(edge).top() == -5, "same selection viewport anchor");
    return page->viewport()->grab().toImage();
  };
  const auto normal = middlePixels(a, a);
  const auto forward = middlePixels(a, b);
  const auto backward = middlePixels(b, a);
  check(forward == backward && normal.size() == forward.size(), "same pixels in either direction");
  for (int band = 0; band < 3; ++band) {
    int changes = 0;
    for (int y = band*normal.height()/3; y < (band+1)*normal.height()/3; ++y)
      for (int x = 0; x < normal.width(); ++x)
        changes += normal.pixel(x,y) != forward.pixel(x,y);
    check(changes > 100, "cross-screen selection visible throughout viewport");
  }
  const bool native = !page->viewpoint().windowed();
  if (native) {
    const auto flag = qgetenv("GUIDANCE_WINDOWED_EDIT");
    qputenv("GUIDANCE_WINDOWED_EDIT", "1");
    const bool opened = page->enterReadWindow();
    if (flag.isNull())
      qunsetenv("GUIDANCE_WINDOWED_EDIT");
    else
      qputenv("GUIDANCE_WINDOWED_EDIT", flag);
    check(opened, "editable viewport available for directional comparison");
    middlePixels(a, a);
    const auto startToEnd = middlePixels(a, b);
    const auto endToStart = middlePixels(b, a);
    check(page->viewpoint().windowed() && startToEnd == endToStart,
          "same scroll fraction after measuring newly visible paragraphs");
  }
  // A fixed-height single-line fixture makes every vertical key comparable
  // to a logical row, including crossings of the resident boundary.
  const int origin = body->findBlockByNumber(177).position();
  QTextCursor initial(body);
  initial.setPosition(origin);
  page->setTextCursor(initial);
  page->alignToViewportTop(initial, 45);
  app.processEvents();
  {
    LayoutTrace::Sample work;
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    auto local = [&] {
      const auto range = page->viewpoint().visibleBlocks();
      check(page->viewpoint().windowed() && range.first < range.end &&
            range.end-range.first < body->blockCount()/3 &&
            !work.clones && !work.partitions && !work.grids, "navigation measured unrelated text");
    };
    int row = 177;
    for (int delta : {1,-1,-1,1}) {
      for (int i = 0; i < 48; ++i) {
        QTest::keyClick(page, delta > 0 ? Qt::Key_Down : Qt::Key_Up, Qt::ShiftModifier);
        row += delta;
        const auto c = page->textCursor();
        check(c.anchor() == origin && c.position() == body->findBlockByNumber(row).position(),
              "Shift+arrow must advance exactly one visual row");
        check(page->viewport()->rect().intersects(page->cursorRect(c)), "active end stays visible");
        local();
      }
    }
    for (int delta : {1,1,-1,-1,-1,1}) {
      const auto previous = page->textCursor().position();
      QTest::keyClick(page, delta > 0 ? Qt::Key_PageDown : Qt::Key_PageUp, Qt::ShiftModifier);
      const auto c = page->textCursor();
      check(c.anchor() == origin && (c.position()-previous)*delta > 0 &&
            page->viewport()->rect().intersects(page->cursorRect(c)), "extend a screen with Shift+Page");
      local();
    }
    QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
    check(page->textCursor().selectionStart() == 0 &&
          page->textCursor().selectionEnd() == body->characterCount()-1, "logical full range");
    local();
    QTest::keyClick(page, Qt::Key_Left);
    check(!page->textCursor().hasSelection() && page->textCursor().atStart(), "collapse at start");
    local();
    QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
    QTest::keyClick(page, Qt::Key_Right);
    check(!page->textCursor().hasSelection() && page->textCursor().atEnd(), "collapse at end");
    local();
  }
  if (native)
    page->leaveReadWindow();
  for (bool reverse : {false,true}) {
    QTextCursor range(body);
    range.setPosition(reverse ? b : a);
    range.setPosition(reverse ? a : b, QTextCursor::KeepAnchor);
    page->setTextCursor(range);
    page->viewpoint().scrollTo(page->verticalScrollBar()->maximum()/2);
    window.resize(reverse ? 930 : 980, 620);
    app.processEvents();
    page->viewport()->grab();
    check(page->textCursor().anchor() == range.anchor() && page->textCursor().position() == range.position(),
          "reflow preserves direction");
    check(copy() == visible.mid(a,b-a), "cross-screen clipboard includes final separator");
  }
  check(editor->currentMarkdown() == source, "view and copy leave source untouched");
  QTest::keyClick(page, Qt::Key_X);
  if (!native)
    check(page->viewpoint().windowed(), "selection replacement left the viewport");
  check(page->toPlainText() == visible.left(a)+"x"+visible.mid(b), "replace across screens");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  check(page->toPlainText() == visible && editor->currentMarkdown() == source, "undo entire selection edit");
  QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
  check(page->toPlainText() == visible.left(a)+"x"+visible.mid(b), "redo entire selection edit");
  // A single bulk replacement is one undo unit even when the pasted
  // range has orders of magnitude more paragraphs than the old view.
  const auto bulk = QStringLiteral("批量输入 mixed text 保留空格 🌱\n").repeated(2400) + "末行";
  editor->loadFile(source, {});
  const auto before = page->toPlainText();
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  QApplication::clipboard()->setText(bulk);
  const auto prior = page->textCursor();
  const auto revision = page->document()->revision();
  const bool undo = page->history.canUndo(), redo = page->history.canRedo();
  bool canceled = false;
  QTimer::singleShot(0, &window, [&] {
    if (auto *dialog = window.findChild<QProgressDialog *>("guidanceBatchProgress")) {
      canceled = dialog->isVisible();
      dialog->cancel();
    }
  });
  page->pastePlain();
  check(canceled && page->document()->revision() == revision && page->toPlainText() == before &&
        page->textCursor().anchor() == prior.anchor() && page->textCursor().position() == prior.position() &&
        page->history.canUndo() == undo && page->history.canRedo() == redo && !editor->hasPendingEdits(),
        "cancel bulk paste before replacing selection");
  page->pastePlain();
  app.processEvents();
  check(page->toPlainText() == bulk, "all replaced by 2401 paragraphs");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  check(page->toPlainText() == before && editor->currentMarkdown() == source, "bulk undo exact source");
  QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
  check(page->toPlainText() == bulk, "bulk redo exact text");
  const auto bulkSaved = editor->currentMarkdown();
  editor->loadFile(bulkSaved, {});
  check(page->toPlainText() == bulk && editor->currentMarkdown() == bulkSaved, "bulk save and reopen");
  return 0;
}
} // namespace logical_selection_probe
