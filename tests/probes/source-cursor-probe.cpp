#include "tests/probe.h"
#include <QtTest/QTest>

namespace source_cursor_probe {
template<class T, class = void> struct NativeFind : std::false_type {};
template<class T> struct NativeFind<T, std::void_t<decltype(std::declval<T &>().find(QString{}))>>
    : std::true_type {};
template<class T, class = void> struct NativeCenter : std::false_type {};
template<class T> struct NativeCenter<T, std::void_t<decltype(std::declval<T &>().centerCursor())>>
    : std::true_type {};
template<class T> constexpr bool routed =
    std::is_invocable_v<decltype(&Rendering::placeCursor), T *, const QTextCursor &> &&
    std::is_invocable_v<decltype(&Rendering::revealCursor), T *> &&
    std::is_invocable_v<decltype(&Rendering::insertText), T *, const QString &>;
template<class Host, class Base> constexpr bool ownsView =
    std::is_base_of_v<Rendering::ViewportControl<Base>, Host> && routed<Host> &&
    std::is_same_v<decltype(std::declval<Host &>().verticalScrollBar()), const QScrollBar *> &&
    std::is_same_v<decltype(std::declval<Host &>().horizontalScrollBar()), const QScrollBar *> &&
    !NativeFind<Host>::value && !NativeCenter<Host>::value;
static_assert(ownsView<WritingPage, QTextEdit> && ownsView<ReadingEdit, QTextEdit> &&
              ownsView<MarkdownSourceEdit, QMarkdownTextEdit> && ownsView<FormulaSourceEdit, QPlainTextEdit>);
static_assert(!routed<QTextEdit> && !routed<QPlainTextEdit> && !routed<QMarkdownTextEdit> &&
              NativeFind<QTextEdit>::value && NativeCenter<QPlainTextEdit>::value);

static void check(bool ok, const char *message) {
  if (!ok) qFatal("source cursor: %s", message);
}

// A correct-looking caret alone cannot distinguish native QPlainTextEdit
// calls from commands delegated to the source Viewpoint.
struct Source final : MarkdownSourceEdit {
  int places = 0, reveals = 0, selections = 0, scrolls = 0;
  void setTextCursor(const QTextCursor &c) override {
    ++places;
    MarkdownSourceEdit::setTextCursor(c);
  }
  void ensureCursorVisible() override {
    ++reveals;
    MarkdownSourceEdit::ensureCursorVisible();
  }
  void selectAll() override {
    ++selections;
    MarkdownSourceEdit::selectAll();
  }
  void scrollByLines(int delta) override {
    ++scrolls;
    MarkdownSourceEdit::scrollByLines(delta);
  }
};
struct FormulaInput final : FormulaSourceEdit {
  int selections = 0;
  void selectAll() override {
    ++selections;
    FormulaSourceEdit::selectAll();
  }
};

// Exercise IME layout damage without testing character advance widths.
// A stale syntax cache can leave *surrounding* text without its CJK face
// even when the candidate itself uses the right font.
template<class Host>
static void composingText(Host *host, const QString &sample) {
  auto c=host->document()->find(sample);
  check(!c.isNull(),"composition fixture");
  const auto original=host->document()->toRawText();
  const int first=c.selectionStart();
  host->setFocus();
  auto visible=[&] {
    auto *layout=host->textCursor().block().layout();
    const int count=int(host->textCursor().block().text().size()+layout->preeditAreaText().size());
    const auto shaped=layout->glyphRuns(0,count);
    check(!shaped.isEmpty(),"missing IME layout");
    for (const auto &run : shaped)
      check(!run.glyphIndexes().contains(0),"preedit discarded a surrounding script font");
    check(host->document()->toRawText()==original,"transient IME text entered the document");
  };
  for (int at : {first,first+1,first+int(sample.size())}) {
    c.setPosition(at);
    host->setTextCursor(c);
    QApplication::processEvents();
    host->viewport()->grab();
    visible();
    for (const auto &draft : QStringList{"p","pinyin","预输入","a",""}) {
      QTextCharFormat marker;
      marker.setUnderlineStyle(QTextCharFormat::SingleUnderline);
      QInputMethodEvent event(draft,{{QInputMethodEvent::TextFormat,0,int(draft.size()),marker}});
      QApplication::sendEvent(host,&event);
      check(c.block().layout()->preeditAreaText()==draft,"preedit contents or cancellation");
      visible();
      QApplication::processEvents();
      host->viewport()->grab();
      visible();
    }
  }
}

static void monoComposition(Editor *editor, WritingPage *page, MarkdownSourceEdit *source) {
  const auto sample=QStringLiteral("中文测试");
  const auto tail=QStringLiteral("unchanged text 中文\n\n").repeated(160);
  for (const auto &row : QStringList{sample,"~~~cpp\n"+sample+"\n~~~",
                                     "`"+sample+"`","|A|B|\n|---|---|\n| `"+sample+"` | other |"}) {
    const auto text="header\n\n"+row+"\n\n"+tail;
    editor->showSource(false);
    editor->loadFile(text,{});
    editor->showSource(row==sample);
    QApplication::processEvents();
    if (editor->inSource()) {
      check(source->syntaxWindow(),"windowed syntax must be exercised");
      composingText(source,sample);
    } else composingText(page,sample);
    check(!editor->hasPendingEdits() && editor->currentMarkdown()==text,"IME cancellation changed Markdown");
  }
  FormulaSourceEdit formula;
  formula.display=[] { return false; };
  formula.setFont(MarkdownSourceEdit::gridFont());
  formula.document()->setDefaultFont(formula.font());
  Formula::Highlighter highlighter(formula.document());
  formula.setPlainText("x+"+sample);
  formula.show();
  composingText(&formula,sample);
}

static void blankRowSwitches(const QString &root) {
  NotebookWindow window(root);
  check(window.start(), "blank row notebook");
  window.resize(1040, 740);
  window.show();
  QApplication::processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page, "blank row editor");
  auto select = [&](int from, int to) {
    auto c = editor->editingCursor();
    c.setPosition(from);
    c.setPosition(to, QTextCursor::KeepAnchor);
    editor->setEditingCursor(c);
  };
  auto verify = [&](bool raw, int anchor, int position) {
    editor->showSource(raw);
    QApplication::processEvents();
    const auto c = editor->editingCursor();
    if (editor->inSource() != raw || c.anchor() != anchor || c.position() != position)
      qFatal("blank rows to %s: got %d..%d, expected %d..%d",
             raw ? "source" : "body", c.anchor(), c.position(), anchor, position);
  };
  for (int copies : {0, 200}) {
    const auto padding = QStringLiteral("repeat **Alpha**.\n\n").repeated(copies);
    for (const auto &indent : QStringList{"", "    ", "\t"}) {
      for (int breaks : {3, 4}) {
        const auto text = padding + "Before" + QString(breaks, '\n') + indent + "FOOBAR token\n\nAfter." + padding;
        editor->loadFile(text, {});
        QApplication::processEvents();
        const auto first = page->document()->find("Before"), last = page->document()->find("FOOBAR");
        check(!first.isNull() && !last.isNull() && last.block().text() == indent + "FOOBAR token",
              "blank row fixture lost literal indentation");
        const int left = first.selectionStart()+1, right = last.selectionStart()+3;
        const int rawLeft = text.indexOf("Before")+1, rawRight = text.indexOf("FOOBAR")+3;
        select(right, right);
        verify(true, rawRight, rawRight);
        // Move before returning. A cached round-trip endpoint would not
        // exercise the independent source-to-body mapping.
        select(rawRight+1, rawRight+1);
        verify(false, right+1, right+1);
        for (bool reverse : {false, true}) {
          select(reverse ? right : left, reverse ? left : right);
          verify(true, reverse ? rawRight : rawLeft, reverse ? rawLeft : rawRight);
          select((reverse ? rawRight : rawLeft)+1, (reverse ? rawLeft : rawRight)+1);
          verify(false, (reverse ? right : left)+1, (reverse ? left : right)+1);
        }
        check(!editor->hasPendingEdits() && editor->currentMarkdown() == text, "switch rewrote blank lines");
      }
    }
  }

  // One physical line can cover many body lines. The reading anchor
  // can stay put only while the active end of the selection is visible.
  auto *source=dynamic_cast<MarkdownSourceEdit *>(window.findChild<QMarkdownTextEdit *>());
  check(source,"source switch host");
  const auto text=(QStringLiteral("A long paragraph with variable length words. ").repeated(12)+"\n\n").repeated(120);
  auto visible=[](auto *view) { return view->viewport()->rect().intersects(view->cursorRect()); };
  for (bool raw : {false,true}) for (bool reverse : {false,true}) {
    editor->showSource(false);
    editor->loadFile(text,{});
    editor->showSource(raw);
    source->setLineWrapMode(QPlainTextEdit::NoWrap);
    QApplication::processEvents();
    auto prepare=[&](auto *host) {
      auto first=QTextCursor(host->document()->findBlockByNumber(host->document()->blockCount()/2));
      Rendering::Viewpoint::locate(*host,first,Rendering::Landing::BlockTop);
      QApplication::processEvents();
      auto c=host->cursorForPosition(host->viewport()->rect().center());
      const int pos=c.position();
      select(pos+int(reverse),pos);
      host->ensureCursorVisible();
      QApplication::processEvents();
      check(visible(host),"switch starts with a visible focus");
    };
    if (raw) prepare(source);
    else prepare(page);
    const auto before=editor->viewPosition();
    for (int step=0;step<4;++step) {
      editor->showSource(!editor->inSource());
      auto verifyFocus=[&](auto *host) {
        check(visible(host),"focus outside viewport on switch");
        QApplication::processEvents();
        host->viewport()->grab();
        QApplication::processEvents();
        check(visible(host),"first paint lost mapped focus");
      };
      if (editor->inSource()) verifyFocus(source);
      else verifyFocus(page);
      if (editor->inSource()==raw)
        check(before.sameCursor(editor->viewPosition()),"round trip moved logical selection");
    }
    check(!editor->hasPendingEdits() && editor->currentMarkdown()==text,"following focus changed source");
  }
  monoComposition(editor,page,source);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  Source edit;
  check(!edit.searchWidget() && !edit.findChild<QPlainTextEditSearchWidget *>(),
        "third-party search can reposition the host outside Viewpoint");
  edit.setLineWrapMode(QPlainTextEdit::NoWrap);
  edit.resize(740, 480);
  edit.show();
  edit.activateWindow();
  edit.setFocus();
  const auto text = QStringLiteral("first\n") + QStringLiteral("源码 input\n").repeated(512) + "last";
  edit.setPlainText(text);
  auto *bar = edit.verticalScrollBar();
  auto at = [&](int pos) {
    QTextCursor c(edit.document());
    c.setPosition(pos);
    edit.setTextCursor(c);
    app.processEvents();
  };
  at(3);
  check(edit.hasFocus(), "source focus before key input");
  edit.places = 0;
  QTest::keyClick(&edit, Qt::Key_Up);
  check(edit.places == 1 && edit.textCursor().position() == 0, "first-line Up");
  at(text.size()-2);
  edit.places = 0;
  QTest::keyClick(&edit, Qt::Key_Down);
  check(edit.places == 1 && edit.textCursor().position() == text.size(), "last-line Down");
  at(edit.document()->findBlockByNumber(256).position());
  edit.alignToViewportCenter(edit.textCursor());
  app.processEvents();
  const int middle = bar->value();
  check(middle > 1 && middle < bar->maximum()-1, "middle of source");
#ifndef Q_OS_MAC
  const int caret = edit.textCursor().position();
  QTest::keyClick(&edit, Qt::Key_Down, Qt::ControlModifier);
  check(edit.scrolls == 1 && bar->value() == middle+1, "Ctrl+Down");
  QTest::keyClick(&edit, Qt::Key_Up, Qt::ControlModifier);
  check(edit.scrolls == 2 && bar->value() == middle && edit.textCursor().position() == caret, "Ctrl+Up");
#endif
  for (bool readOnly : {false, true}) {
    edit.setReadOnly(readOnly);
    at(edit.document()->findBlockByNumber(256).position());
    const int top = bar->value();
    const auto center = edit.viewport()->rect().center();
    const auto hit = edit.cursorForPosition(center);
    const auto geometry = edit.cursorRect(hit);
    const auto sameView = [&] {
      return edit.cursorForPosition(center) == hit && edit.cursorRect(hit) == geometry;
    };
    edit.selections = 0;
    int moves = 0;
    const auto track = QObject::connect(bar, &QScrollBar::valueChanged, [&](int) { ++moves; });
    QTest::keyClick(&edit, Qt::Key_A, Qt::ControlModifier);
    check(sameView(), "select all moved the internal top row before paint");
    app.processEvents();
    check(sameView(), "select all changed hit testing after paint");
    check(edit.selections == 1 && edit.textCursor().selectionStart() == 0 &&
          edit.textCursor().selectionEnd() == text.size() && edit.toPlainText() == text, "native select all");
    QTextCursor first(edit.document());
    check(Rendering::Viewpoint::locate(edit, first, Rendering::Landing::Preserve) &&
          edit.textCursor().position() == 0 && sameView(), "preserving a distant cursor changed hit testing");
    QObject::disconnect(track);
    check(!moves && bar->value() == top, "select all moved the source");
  }
  edit.setReadOnly(false);
  // Both document ends can already be the active end of a selection.
  // Qt's movePosition then reports no movement despite clearing its anchor.
  for (bool reversed : {false, true}) {
    const int end = edit.document()->characterCount()-1;
    QTextCursor opposite(edit.document());
    opposite.setPosition(reversed ? end : 0);
    opposite.setPosition(reversed ? 0 : end, QTextCursor::KeepAnchor);
    const auto top = bar->value();
    check(Rendering::Viewpoint::locate(edit, opposite, Rendering::Landing::Preserve), "reversed selection");
    QTextDocument foreign("foreign");
    check(!Rendering::Viewpoint::locate(edit, QTextCursor(&foreign), Rendering::Landing::Center) &&
          !Rendering::Viewpoint::locate(edit, QTextCursor(), Rendering::Landing::Reveal) &&
          edit.textCursor().anchor() == opposite.anchor() && edit.textCursor().position() == opposite.position() &&
          bar->value() == top, "foreign cursor changed the selection or scroll");
    edit.moveCursor(reversed ? QTextCursor::Start : QTextCursor::End);
    check(!edit.textCursor().hasSelection() && edit.textCursor().position() == opposite.position(),
          "boundary movement left an active selection");
  }
  edit.setPlainText("1. input");
  at(8);
  edit.reveals = 0;
  QTest::keyClick(&edit, Qt::Key_Return);
  check(edit.reveals && edit.toPlainText() == "1. input\n2. ", "list continuation reveal");
  // A wrapped source list uses a temporary hanging indent for painting
  // and native mouse input. The view's public hit and caret must agree
  // with that layout even between paints, after Qt restores its lines.
  edit.resize(420, 480);
  edit.setLineWrapMode(QPlainTextEdit::WidgetWidth);
  const auto list = "132. " + QStringLiteral("alpha beta gamma 木曜日 ").repeated(12) + "\nNext line";
  for (bool hanging : {false, true}) {
    edit.setHangingIndentEnabled(hanging);
    edit.setPlainText(list);
    app.processEvents();
    const auto first = edit.cursorRect(QTextCursor(edit.document()));
    check(edit.document()->begin().layout()->lineCount() > 3, "source list wraps");
    for (int row : {1, 2, 3}) {
      const QPoint point(93, first.center().y() + row*first.height());
      const auto predicted = edit.viewpoint().hit(point);
      QTest::mouseClick(edit.viewport(), Qt::LeftButton, {}, point);
      const auto clicked = edit.textCursor();
      check(predicted == clicked, "wrapped source hit and mouse disagree");
      const auto caret = edit.cursorRect(clicked);
      check(qAbs(caret.left()-point.x()) <= edit.fontMetrics().height() &&
            point.y() >= caret.top() && point.y() <= caret.bottom(), "wrapped source caret detached from click");
      app.processEvents();
      check(edit.cursorForPosition(point) == clicked && edit.cursorRect(clicked) == caret &&
            edit.toPlainText() == list, "wrapped source hit changed during paint");
    }
  }
  // At some widths the continuation indent adds one visual row to each
  // preceding item. Even a small drift per item can move Find by many rows.
  for (int length : {12, 14, 16, 18, 20}) {
    const auto row = "132. " + QStringLiteral("alpha beta ").repeated(length) + "\n";
    edit.setPlainText(row.repeated(160) + "center probe\n" + row.repeated(60));
    app.processEvents();
    auto target = edit.document()->find("center probe");
    check(!target.isNull(), "wrapped list target");
    target.setPosition(target.selectionStart());
    int moves = 0;
    const auto track = QObject::connect(bar, &QScrollBar::valueChanged, [&](int) { ++moves; });
    check(Rendering::Viewpoint::locate(edit, target, Rendering::Landing::Center), "wrapped list locate");
    const auto first = edit.cursorRect(target);
    app.processEvents();
    QObject::disconnect(track);
    const auto box = edit.cursorRect(target);
    if (moves != 1 || first != box || qAbs(box.center().y()-edit.viewport()->height()/2) > box.height() ||
        edit.cursorForPosition(box.center()+QPoint(1,0)).position() != target.position())
      qFatal("wrapped list %d jump: moves=%d first=%d final=%d expected=%d height=%d", length, moves,
             first.center().y(), box.center().y(), edit.viewport()->height()/2, box.height());
  }
  FormulaInput formula;
  formula.resize(360, 180);
  formula.setPlainText(QStringLiteral("x^2 + y^2\n").repeated(120));
  formula.show();
  formula.activateWindow();
  formula.setFocus();
  app.processEvents();
  const QTextCursor middleRow(formula.document()->findBlockByNumber(63));
  check(Rendering::Viewpoint::locate(formula, middleRow, Rendering::Landing::Center), "formula centre");
  const auto point = formula.viewport()->rect().center();
  const auto atPoint = formula.cursorForPosition(point);
  const int track = formula.verticalScrollBar()->value();
  QTest::keyClick(&formula, Qt::Key_A, Qt::ControlModifier);
  app.processEvents();
  check(formula.selections == 1 && formula.textCursor().selectionStart() == 0 &&
        formula.textCursor().selectionEnd() == formula.document()->characterCount()-1 &&
        track > 0 && formula.verticalScrollBar()->value() == track && formula.cursorForPosition(point) == atPoint,
        "formula select all bypassed the host or moved its viewport");
  blankRowSwitches(root.path());
  return 0;
}
} // namespace source_cursor_probe
