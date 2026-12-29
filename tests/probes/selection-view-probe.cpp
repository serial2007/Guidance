#include "tests/probe.h"
#include <QtTest/QTest>

namespace selection_view_probe {
static int failures = 0;
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL: %s\n", what);
    ++failures;
  }
}

static QPoint scroll(QAbstractScrollArea *edit) {
  return {edit->horizontalScrollBar()->value(), edit->verticalScrollBar()->value()};
}

// Observe real Qt geometry requests, separately from clipboard work. An
// image comparison alone would miss an implementation that visits all rows
// and discards each offscreen rectangle after laying it out.
class ColumnLayout final : public QPlainTextDocumentLayout {
public:
  using QPlainTextDocumentLayout::QPlainTextDocumentLayout;
  mutable QSet<int> visited;
  QRectF blockBoundingRect(const QTextBlock &block) const override {
    visited.insert(block.blockNumber());
    return QPlainTextDocumentLayout::blockBoundingRect(block);
  }
};

class ColumnSource final : public QMarkdownTextEdit {
public:
  ColumnSource() : QMarkdownTextEdit(nullptr, false) {}
  void extendRows(int first, int last) {
    _blockSelStartBlock = first;
    _blockSelEndBlock = last;
  }
  using QMarkdownTextEdit::blockSelectionText;
  using QMarkdownTextEdit::firstVisibleBlock;
  QImage overlay(qreal ratio) {
    QImage mask(viewport()->size()*ratio, QImage::Format_ARGB32_Premultiplied);
    mask.setDevicePixelRatio(ratio);
    mask.fill(Qt::transparent);
    QPainter painter(&mask);
    paintBlockSelection(painter);
    painter.end();
    return mask;
  }
};

static void checkColumns() {
  ColumnSource view;
  auto *doc = new QTextDocument(&view);
  auto *layout = new ColumnLayout(doc);
  doc->setDocumentLayout(layout);
  view.setDocument(doc);
  view.resize(470, 280);
  view.setLineWrapMode(QPlainTextEdit::NoWrap);
  constexpr int count = 512;
  const QString text = QString("abcdefgh\n").repeated(count-1) + "abcdefgh";
  view.setPlainText(text);
  view.show();
  view.activateWindow();
  view.setFocus();
  QApplication::processEvents();
  view.verticalScrollBar()->setValue(count/2);
  QApplication::processEvents();
  const int row = view.firstVisibleBlock().blockNumber();
  auto point = [&](int n, int column) {
    QTextCursor cursor(doc->findBlockByNumber(n));
    cursor.setPosition(cursor.position()+column);
    return view.cursorRect(cursor).center();
  };
  const auto left = point(row+1, 2), right = point(row+3, 5);
  for (bool reversed : {false, true}) {
    QTest::mousePress(view.viewport(), Qt::LeftButton, Qt::AltModifier, reversed ? right : left);
    QTest::mouseRelease(view.viewport(), Qt::LeftButton, Qt::AltModifier, reversed ? left : right);
    check(view.blockSelectionText()=="cde\ncde\ncde", "Alt drag normalizes row and column direction");
  }
  // Extend the same columns well past both screen edges, leaving the
  // document's first and last row outside the logical selection.
  view.extendRows(1, count-2);
  const auto before = scroll(&view);
  const int last = view.cursorForPosition(view.viewport()->rect().bottomLeft()).blockNumber();
  check(row > 1 && last < count-2, "rectangle spans the viewport");
  for (qreal ratio : {1., 1.5, 2.}) {
    layout->visited.clear();
    const auto mask = view.overlay(ratio);
    check(!layout->visited.isEmpty() && std::all_of(layout->visited.cbegin(), layout->visited.cend(),
          [&](int n) { return n >= row && n <= last; }), "column paint visits only visible source rows");
    auto marked = [&](int n, int column) {
      return mask.pixelColor(point(n, column)*ratio).alpha() != 0;
    };
    check(marked(row,3) && marked(row+2,3) && marked(last-1,3) &&
          !marked(row+2,1) && !marked(row+2,6), "column overlay clips vertically at every DPI");
  }
  check(scroll(&view)==before, "column paint preserves the scroll position");
  QTest::keySequence(&view, QKeySequence(QKeySequence::Copy));
  const auto copied = QString("cde\n").repeated(count-3)+"cde";
  check(QApplication::clipboard()->text()==copied && view.toPlainText()==text,
        "column copy includes both offscreen ends");
  QTest::keySequence(&view, QKeySequence(QKeySequence::Cut));
  check(QApplication::clipboard()->text()==copied &&
        view.toPlainText()=="abcdefgh\n"+QString("abfgh\n").repeated(count-2)+"abcdefgh",
        "column cut removes every selected row and preserves unselected ends");
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  checkColumns();
  NotebookWindow window(dir.path());
  if (!window.start())
    return 1;
  window.resize(1600, 700);
  window.show();
  window.activateWindow();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = dynamic_cast<MarkdownSourceEdit *>(window.findChild<QMarkdownTextEdit *>());
  auto action = [&](const QString &name) -> QAction * {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == name && !a->menu())
        return a;
    qFatal("missing action: %s", qPrintable(name));
    Q_UNREACHABLE();
  };
  auto stable = [&](auto *edit, const QPoint &before, const char *what) {
    app.processEvents();
    if (scroll(edit) != before) {
      fprintf(stderr, "%s: (%d,%d) -> (%d,%d)\n", what, before.x(), before.y(),
              scroll(edit).x(), scroll(edit).y());
      ++failures;
    }
  };
  auto scrollKeys = [&](auto *edit) {
    edit->setFocus();
    // Wheel scrolling leaves a collapsed caret outside the visible range.
    // A remapped mouse can send both the side button and a media key.
    edit->setTextCursor(QTextCursor(edit->document()));
    auto *view = edit->viewport();
    auto exercise = [&](auto send, const char *name) {
      edit->viewpoint().scrollTo(edit->verticalScrollBar()->maximum());
      app.processEvents();
      const auto before = scroll(edit);
      check(before.y()>0, "offscreen caret");
      send();
      stable(edit,before,name);
      check(edit->textCursor().position()==0 && !edit->textCursor().hasSelection(),
            "auxiliary input keeps caret");
    };
    for (const auto button : {Qt::BackButton,Qt::ForwardButton}) {
      exercise([&]{ QTest::mouseClick(view,button); }, "mouse side button");
      exercise([&]{ QTest::mouseDClick(view,button); QTest::mouseRelease(view,button); },
               "mouse side double click");
    }
    for (const auto key : {Qt::Key_VolumeDown,Qt::Key_VolumeUp,Qt::Key_VolumeMute,Qt::Key_MediaPlay,
                           Qt::Key_Back,Qt::Key_Forward,
                           Qt::Key_unknown,Qt::Key_F13}) {
      exercise([&]{
        for (int i=0; i<3; ++i) {
          QKeyEvent event(i==2 ? QEvent::KeyRelease : QEvent::KeyPress,key,Qt::NoModifier,{},i==1);
          app.sendEvent(edit,&event);
        }
      }, qPrintable(QString("auxiliary key %1").arg(int(key),0,16)));
    }
    edit->setTextCursor(edit->document()->find("abc"));
    auto *bar = edit->verticalScrollBar();
    const auto c = edit->textCursor();
    check(c.hasSelection() && bar->maximum() > bar->pageStep(), "scrollable selection");
    auto press = [&](QWidget *target, Qt::Key key, int expected) {
      QTest::keyClick(target, key);
      app.processEvents();
      // End measures the tail for the first time and can correct its estimate.
      if (key == Qt::Key_End && edit == static_cast<QWidget *>(page) && page->viewpoint().windowed())
        expected = bar->maximum();
      check(bar->value() == expected, "navigation key scrolls current viewport");
      check(edit->textCursor().position() == c.position() && edit->textCursor().anchor() == c.anchor(),
            "viewport navigation keeps the caret and selection");
    };
    press(edit, Qt::Key_Home, bar->minimum());
    press(edit, Qt::Key_PageDown, bar->pageStep());
    press(edit, Qt::Key_PageUp, bar->minimum());
    press(edit, Qt::Key_End, bar->maximum());
    for (auto *widget : window.findChildren<QTreeWidget *>()) {
      if (dynamic_cast<Tree *>(widget)) {
        widget->setFocus();
        const auto *item = widget->currentItem();
        press(widget, Qt::Key_Home, bar->minimum());
        check(widget->currentItem() == item, "sidebar navigation does not switch files");
      }
    }
    edit->setFocus();
    QTest::keyClick(edit, Qt::Key_End, Qt::ControlModifier);
    check(edit->textCursor().atEnd() && !edit->textCursor().hasSelection(), "Ctrl+End moves caret");
    QTest::keyClick(edit, Qt::Key_Home, Qt::ControlModifier | Qt::ShiftModifier);
    check(edit->textCursor().position() == 0 && edit->textCursor().hasSelection(), "extend to start");
  };
  auto selectDocument = [&](auto *edit) {
    edit->setFocus();
    const auto before = scroll(edit);
    QTest::keyClick(edit, Qt::Key_A, Qt::ControlModifier);
    stable(edit, before, "Ctrl+A");
    check(edit->textCursor().selectionStart() == 0 &&
          edit->textCursor().selectionEnd() == edit->document()->characterCount() - 1, "select document");
    edit->setTextCursor(edit->cursorForPosition(edit->viewport()->rect().center()));
    action("全选")->trigger();
    stable(edit, before, "menu select all");
    const auto pos = edit->viewport()->rect().center();
    const auto hit = edit->cursorForPosition(pos);
    QTest::mouseClick(edit->viewport(), Qt::LeftButton, {}, pos);
    stable(edit, before, "click in whole-document selection");
    check(!edit->textCursor().hasSelection() && edit->textCursor().position() == hit.position(),
          "click clears whole-document selection");
  };
  auto slightMotion = [&](auto *edit, QPoint pos) {
    // One pixel across a character's midpoint changes Qt's hit-test result.
    const int start = edit->cursorForPosition(pos).position();
    do {
      ++pos.rx();
    } while (pos.x() < edit->viewport()->width() && edit->cursorForPosition(pos).position() == start);
    check(pos.x() < edit->viewport()->width(), "character boundary visible");
    auto *view = edit->viewport();
    QTest::mousePress(view, Qt::LeftButton, {}, pos - QPoint(1, 0));
    QTest::mouseMove(view, pos);
    QTest::mouseRelease(view, Qt::LeftButton, {}, pos);
    check(!edit->textCursor().hasSelection() && edit->textCursor().position() == start,
          "slight movement during click does not select an adjacent character");
  };
  auto reselect = [&](auto *edit) {
    edit->setFocus();
    app.processEvents();
    auto *view = edit->viewport();
    const auto text = edit->toPlainText();
    auto point = [&](int offset) {
      QTextCursor c(edit->document());
      c.setPosition(offset);
      return edit->cursorRect(c).center();
    };
    auto drag = [&](int start, int end) {
      const auto before = scroll(edit);
      const auto from = point(start), to = point(end);
      check(view->rect().contains(from) && view->rect().contains(to), "drag endpoints visible");
      check(edit->textCursor().selectionStart() < start && start < edit->textCursor().selectionEnd(),
            "press inside previous selection");
      QTest::mousePress(view, Qt::LeftButton, {}, from);
      check(!edit->textCursor().hasSelection() && edit->textCursor().position() == start,
            "press immediately replaces selection with new anchor");
      QTest::mouseMove(view, to);
      check(edit->textCursor().anchor() == start && edit->textCursor().position() == end,
            "drag inside selection selects live instead of moving text");
      QTest::mouseRelease(view, Qt::LeftButton, {}, to);
      stable(edit, before, "reselect without scrolling");
      const auto c = edit->textCursor();
      check(c.anchor() == start && c.position() == end &&
            c.selectedText() == text.mid(qMin(start, end), qAbs(end - start)), "new range after release");
      check(edit->toPlainText() == text, "reselection never moves or copies text");
    };
    edit->selectAll();
    drag(1, 10);
    drag(6, 16);
    drag(11, 2);
    QTest::mouseClick(view, Qt::LeftButton, Qt::ShiftModifier, point(8));
    check(edit->textCursor().anchor() == 11 && edit->textCursor().position() == 8,
          "Shift-click inside selection retains the anchor");
  };

  const QString sample = "alpha beta gamma delta";
  editor->load(sample, {});
  reselect(page);
  editor->setReadOnly(true);
  reselect(page);
  editor->setReadOnly(false);
  editor->showSource(true);
  reselect(source);
  editor->setReadOnly(true);
  reselect(source);
  editor->setReadOnly(false);
  editor->showSource(false);
  {
    FormulaSourceEdit formula;
    formula.setPlainText(sample);
    formula.resize(500, 100);
    formula.show();
    reselect(&formula);
  }
  window.activateWindow();

  editor->load(QString("abc def ghi 中文 测试\n\n").repeated(120), {});
  app.processEvents();
  scrollKeys(page);
  auto readOnlyKeys = [&](auto *edit) {
    edit->setFocus();
    app.processEvents();
    auto *doc = edit->document();
    const auto text = edit->toPlainText();
    const auto match = doc->find("def", doc->characterCount() / 2);
    const int start = match.selectionStart() + 1;
    const auto ctrlShift = Qt::ControlModifier | Qt::ShiftModifier;
    auto extend = [&](Qt::Key key, Qt::KeyboardModifiers mods, int expected = -1) {
      QTextCursor c(doc);
      c.setPosition(start);
      edit->setTextCursor(c);
      QTest::keyClick(edit, key, mods);
      const auto result = edit->textCursor();
      if (result.anchor() != start || !result.hasSelection() ||
          (expected >= 0 && result.position() != expected))
        qFatal("selection %s started at %d, got %d -> %d, expected %d",
               qPrintable(QKeySequence(mods | key).toString()), start, result.anchor(), result.position(), expected);
    };
    extend(Qt::Key_Left, ctrlShift, start - 1);
    extend(Qt::Key_Right, ctrlShift, start + 3);
    for (auto key : {Qt::Key_Up, Qt::Key_Down, Qt::Key_PageUp, Qt::Key_PageDown}) {
      extend(key, Qt::ShiftModifier);
      extend(key, ctrlShift);
    }
    extend(Qt::Key_Home, Qt::ShiftModifier, match.block().position());
    extend(Qt::Key_End, Qt::ShiftModifier, match.block().position() + match.block().length() - 1);
    extend(Qt::Key_Home, ctrlShift, 0);
    extend(Qt::Key_End, ctrlShift, doc->characterCount() - 1);
    const auto chinese = doc->find("中文");
    auto c = chinese;
    c.clearSelection();
    edit->setTextCursor(c);
    QTest::keyClick(edit, Qt::Key_Left, ctrlShift);
    check(edit->textCursor().selectedText() == "中文", "extend by Chinese word");
    QTest::keyClick(edit, Qt::Key_Right, ctrlShift);
    check(edit->textCursor().anchor() == chinese.selectionEnd() &&
          edit->textCursor().selectedText().trimmed().isEmpty(), "reverse word selection");
    check(edit->isReadOnly() && edit->toPlainText() == text, "keyboard selection never edits");
  };
  editor->setReadOnly(true);
  readOnlyKeys(page);
  editor->showSource(true);
  readOnlyKeys(source);
  editor->showSource(false);
  editor->setReadOnly(false);
  const auto filler = QString("alpha beta gamma delta\n\n").repeated(120);
  editor->load(filler, "");
  page->setFocus();
  app.processEvents();
  auto *v = page->verticalScrollBar();
  auto target = page->document()->findBlockByNumber(60);
  QTextCursor cursor(target);
  cursor.setPosition(target.position() + 6);
  if (page->viewpoint().windowed())
    page->alignToViewportTop(cursor, -5);
  else
    page->viewpoint().scrollTo(v->value() + page->cursorRect(cursor).top() + 5);
  auto pos = page->cursorRect(cursor).center();
  check(page->cursorRect(cursor).top() < 0 && pos.y() >= 0, "partially visible line");
  auto before = scroll(page);
  QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, pos);
  stable(page, before, "click partially visible line");
  check(page->textCursor() == cursor, "place caret on clicked line");
  selectDocument(page);
  slightMotion(page, pos);

  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  auto *button = bar->widgetForAction(action("高亮"));
  QTest::mouseDClick(button, Qt::LeftButton, {}, {8, 8});
  QTest::mouseRelease(button, Qt::LeftButton, {}, {8, 8});
  app.processEvents();
  check(window.findChild<QToolButton *>("paintMode")->isVisible(), "locked highlighter");
  page->setTextCursor(page->document()->find("alpha"));
  if (page->viewpoint().windowed())
    page->alignToViewportTop(cursor, 120);
  else
    page->viewpoint().scrollTo(v->value() + page->cursorRect(cursor).top() - 120);
  pos = page->cursorRect(cursor).center();
  before = scroll(page);
  QTest::mousePress(page->viewport(), Qt::LeftButton, {}, pos);
  stable(page, before, "new press after scrolling past highlighted selection");
  check(page->textCursor() == cursor, "new selection starts under pointer");
  QTest::mouseMove(page->viewport(), pos + QPoint(1, 0));
  QTest::mouseRelease(page->viewport(), Qt::LeftButton, {}, pos + QPoint(1, 0));
  stable(page, before, "release highlighter");
  check(page->textCursor() == cursor, "click does not select other text");
  QTest::keyClick(page, Qt::Key_Escape);
  QTest::keyClick(page, Qt::Key_Left, Qt::AltModifier);
  check(page->textCursor().selectedText() == "alpha" &&
        page->viewport()->rect().intersects(page->cursorRect()), "back reveals offscreen selection");
  action("下一个界面")->trigger();
  stable(page, before, "forward restores click after scroll");
  check(page->textCursor() == cursor, "forward restores caret after scroll");

  editor->load(filler + "| A | B |\n| --- | --- |\n" + QString("| x | y |\n").repeated(90)
               + "\n" + filler, "");
  app.processEvents();
  auto *table = Markdown::tables(page->document()).first();
  page->setTextCursor(table->cellAt(30, 0).firstCursorPosition());
  app.processEvents();
  before = scroll(page);
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  stable(page, before, "Ctrl+A inside table");
  check(page->textCursor().hasComplexSelection(), "select table first");
  QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
  stable(page, before, "Ctrl+A after whole table");
  check(page->textCursor().selectionEnd() == page->document()->characterCount() - 1, "extend to document");

  editor->showSource(true);
  source->setLineWrapMode(QPlainTextEdit::NoWrap);
  source->setPlainText((QString("abcdefgh ").repeated(50) + "\n").repeated(120));
  app.processEvents();
  scrollKeys(source);
  source->viewpoint().scrollTo(47);
  source->viewpoint().scrollAcross(120);
  check(scroll(source) == QPoint(120, 47), "scrolled source");
  selectDocument(source);
  slightMotion(source, source->viewport()->rect().center());
  before = scroll(source);
  const QPoint bottom(75, source->viewport()->height() - 1);
  const auto hit = source->cursorForPosition(bottom);
  QTest::mouseClick(source->viewport(), Qt::LeftButton, {}, bottom);
  stable(source, before, "click last visible source line");
  check(source->textCursor() == hit, "source caret at click");
  return failures != 0;
}
} // namespace selection_view_probe
