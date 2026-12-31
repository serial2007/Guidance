#include "tests/formulaactivation.h"
#include <QtTest/QTest>

namespace block_cursor_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}

struct PaintRecorder : QObject {
  QRegion painted;
  bool eventFilter(QObject *, QEvent *event) override {
    if (event->type() == QEvent::Paint)
      painted += static_cast<QPaintEvent *>(event)->region();
    return false;
  }
};

static void inputMethodBounds(Editor *editor, WritingPage *body) {
  editor->loadFile(QStringLiteral("日文と English の入力位置。\n\n").repeated(111), {});
  body->setFocus();
  auto settle = [] { QApplication::processEvents(); QApplication::processEvents(); };
  settle();
  auto at = [&](int row) {
    auto block = body->document()->findBlockByNumber(row);
    check(block.isValid(), "IME target block");
    QTextCursor c(block);
    c.setPosition(block.position()+3);
    return c;
  };
  // Check both endpoints in one platform query. A selection can give the
  // cursor zero width, but the reported baseline must still be in bounds.
  auto query = [&](int focusEdge, int anchorEdge) {
    const auto before = body->textCursor();
    const auto track = body->verticalScrollBar()->value();
    QInputMethodQueryEvent event(Qt::ImCursorRectangle | Qt::ImAnchorRectangle);
    QApplication::sendEvent(body, &event);
    const QRectF view = body->viewport()->geometry();
    auto verify = [&](Qt::InputMethodQuery kind, int edge) {
      const QRectF box = event.value(kind).toRectF();
      check(box.height() > 0 && box.left() >= view.left() && box.right() <= view.right() &&
            box.top() >= view.top() && box.bottom() <= view.bottom(), "IME rectangle left the viewport");
      if (edge)
        check(qAbs(edge < 0 ? box.top()-view.top() : box.bottom()-view.bottom()) <= 1,
              "IME rectangle parked at the wrong edge");
      else
        check(box == body->QTextEdit::inputMethodQuery(kind).toRectF(),
              "visible IME rectangle lost native subpixel precision");
    };
    verify(Qt::ImCursorRectangle, focusEdge);
    verify(Qt::ImAnchorRectangle, anchorEdge);
    const auto after = body->textCursor();
    check(track == body->verticalScrollBar()->value() && before.position() == after.position() &&
          before.anchor() == after.anchor(), "IME query moved the document or selection");
  };
  const auto mid = at(55);
  body->setTextCursor(mid);
  body->alignToViewportCenter(mid);
  settle();
  query(0, 0);
  QInputMethodEvent preedit("きょう", {QInputMethodEvent::Attribute(QInputMethodEvent::Cursor, 2, 1, {})});
  QApplication::sendEvent(body, &preedit);
  settle();
  check(mid.block().layout()->preeditAreaText() == "きょう", "IME draft not active");
  query(0, 0);
  for (int edge : {-1, 1}) {
    body->viewpoint().scrollTo(edge < 0 ? body->verticalScrollBar()->maximum() : 0);
    settle();
    query(edge, edge);
    body->alignToViewportCenter(mid);
    settle();
    query(0, 0);
  }
  QInputMethodEvent cancel;
  QApplication::sendEvent(body, &cancel);
  const auto first = at(12), last = at(97);
  auto reverse = last;
  reverse.setPosition(first.position(), QTextCursor::KeepAnchor);
  body->setTextCursor(reverse);
  body->alignToViewportCenter(first);
  settle();
  query(0, 1);
  body->alignToViewportCenter(last);
  settle();
  query(-1, 0);
}

static void readingCaret(Editor *editor, WritingPage *body) {
  // Wider furigana adds transient letter spacing. After an IME commit the
  // projected glyphs can still look right while Qt has lost every live line.
  const auto text = QStringLiteral(
      "この<ruby>妖怪<rt>ようかい</rt></ruby>が<ruby>使<rt>つか</rt></ruby>う"
      "<ruby>妖術<rt>ようじゅつ</rt></ruby>は、速さやトリッキーな動きで見る者を惑わす術である。"
      "視界の<ruby>左<rt>ひだり</rt></ruby>に消えたと思ったら右から出てくる。"
      "これは動きの速さと正確さを利用した術であり、　　　<ruby>手品<rt>てじな</rt></ruby>に近い術である。\n\n");
  editor->load(text.repeated(33), {});
  body->setFocus();
  auto *view = body->viewport();
  const auto block = body->document()->findBlockByNumber(16);
  check(block.isValid() && block.blockFormat().alignment() == Qt::AlignJustify, "justified ruby fixture");
  QTextCursor target(block);
  target.setPosition(block.position()+3);
  editor->setEditingCursor(target);
  QApplication::processEvents();
  QTest::mouseClick(view, Qt::LeftButton, {}, body->cursorRect().center());
  check(body->textCursor().position() == target.position(), "click within the ruby base");
  auto visible = [&] {
    QApplication::processEvents();
    const auto current = body->textCursor();
    const auto r = body->cursorRect();
    check(body->hasFocus() && body->cursorWidth() == 1 && current.block() == block &&
          block.layout()->lineCount() > 1 && block.layout()->lineForTextPosition(current.positionInBlock()).isValid() &&
          r.x() > 2 && view->rect().intersects(r) && body->cursorForPosition(r.center()).position() == current.position(),
          "ruby IME lost the caret line or hit target");
    const auto shown = view->grab().toImage();
    body->clearFocus();
    QApplication::processEvents();
    const auto hidden = view->grab().toImage();
    const double scale = view->devicePixelRatioF();
    int pixels = 0;
    for (int y = qMax(0, qRound(r.y()*scale)); y < qMin(shown.height(), qRound((r.bottom()+1)*scale)); ++y)
      for (int x = qMax(0, qRound(r.x()*scale)-2); x <= qMin(shown.width()-1, qRound(r.x()*scale)+2); ++x)
        pixels += shown.pixel(x,y) != hidden.pixel(x,y);
    check(pixels >= qRound(r.height()*scale/2), "visible ruby caret is missing at the hit target");
    body->setFocus();
  };
  QInputMethodEvent commit;
  commit.setCommitString("使");
  QApplication::sendEvent(body, &commit);
  check(block.text().startsWith("この妖使怪"), "IME did not commit inside the ruby base");
  visible();
  QTest::keyClick(body, Qt::Key_Down);
  visible();
  QTest::keyClick(body, Qt::Key_Up);
  visible();
  QInputMethodEvent preedit("し", {});
  QApplication::sendEvent(body, &preedit);
  QInputMethodEvent cancel;
  QApplication::sendEvent(body, &cancel);
  visible();
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  applyInterfaceStyle("Fusion");
  preferences().setValue("fontSize", 28);
  preferences().setValue("codeFont", qEnvironmentVariable("GUIDANCE_TEST_MONO", "Hack"));
  preferences().setValue("cursorBlink", false);
  applyCursorBlink(preferences().value("cursorBlink").toBool());
  NotebookWindow window(dir.path());
  check(window.start(), "start");
  window.resize(1360, 760);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *body = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = dynamic_cast<MarkdownSourceEdit *>(window.findChild<QMarkdownTextEdit *>());
  auto action = [&](const QString &name) -> QAction * {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == name)
        return a;
    return nullptr;
  };
  auto *block = action("实心块光标"), *overwrite = action("改写模式");
  check(editor && body && source && block && overwrite, "widgets");
  auto place = [&](auto *view, const QString &word) {
    if (!window.isActiveWindow())
      window.activateWindow();
    view->setFocus();
    auto cursor = view->document()->find(word);
    check(!cursor.isNull(), "cursor target");
    cursor.setPosition(cursor.selectionStart());
    view->setTextCursor(cursor);
    app.processEvents();
  };
  auto verify = [&](auto *view, const QString &word) {
    place(view, word);
    check(QTest::qWaitFor([&] { return view->hasFocus(); }), "focus");
    const auto pixels = view->viewport()->grab().toImage();
    auto next = view->textCursor();
    next.movePosition(QTextCursor::NextCharacter);
    const auto rect = view->cursorRect();
    const int width = view->cursorRect(next).x() - rect.x();
    if (width <= 2 || qAbs(view->cursorWidth() - width) > 1)
      fprintf(stderr, "%s U+%04x x=%d next=%d caret=%d viewport=%d\n",
              view->metaObject()->className(), int(word.front().unicode()), rect.x(),
              view->cursorRect(next).x(), view->cursorWidth(), view->viewport()->width());
    check(width > 2 && qAbs(view->cursorWidth() - width) <= 1, "whole character width");
    int dark = 0;
    for (int y = rect.top(); y <= rect.bottom(); ++y)
      for (int x = rect.x() + width / 2; x < rect.x() + width; ++x)
        dark += pixels.pixelColor(qRound(x * pixels.devicePixelRatio()),
                                  qRound(y * pixels.devicePixelRatio())).lightness() < 128;
    check(dark > width * rect.height() / 5, "paint covers second half");
  };
  auto toggle = [&](auto *view) {
    const auto before = view->textCursor();
    const bool was = overwrite->isChecked();
    QTest::keyClick(view, Qt::Key_Insert);
    app.processEvents();
    check(overwrite->isChecked() != was && view->textCursor().position() == before.position() &&
          view->textCursor().anchor() == before.anchor(), "Insert toggles once without moving");
  };
  auto commit = [](auto *view, const QString &text) {
    QInputMethodEvent ime;
    ime.setCommitString(text);
    QApplication::sendEvent(view, &ime);
  };
  auto blankWidth = [&](auto *view, QFont font) {
    view->moveCursor(QTextCursor::EndOfBlock);
    app.processEvents();
    const auto space = QFontMetricsF(font, view->viewport()).horizontalAdvance(' ');
    if (qAbs(view->cursorWidth() - space) > 1) {
      fprintf(stderr, "width %d, space %f\n", view->cursorWidth(), space);
      check(false, "blank caret matches one Latin space");
    }
  };
  auto checkSelection = [&](auto *view, const QString &word) {
    const auto found = view->document()->find(word);
    check(!found.isNull(), "selection target");
    auto left = found, right = found;
    left.setPosition(found.selectionStart());
    right.setPosition(found.selectionEnd());
    view->setTextCursor(right);
    app.processEvents();
    const auto original = view->viewport()->grab().toImage();
    auto r = view->cursorRect(left);
    const int end = view->cursorRect(right).left();
    if (r.top() != view->cursorRect(right).top() || end <= r.left())
      fprintf(stderr, "%s selection (%d,%d)..(%d,%d), viewport %d\n", qPrintable(word),
              r.left(), r.top(), end, view->cursorRect(right).top(), view->viewport()->width());
    check(r.top() == view->cursorRect(right).top() && end > r.left(), "visible selection");
    // The selection must cover the same row as the displayed block caret.
    // Qt's cursorRect alone still reports the fallback font's natural height.
    if constexpr (std::is_same_v<decltype(view), WritingPage *>) {
      const auto row = view->blockCaretRect();
      r.moveTop(row.top());
      r.setHeight(row.height());
    }
    for (bool reverse : {false, true}) {
      auto cursor = reverse ? right : left;
      cursor.setPosition(reverse ? left.position() : right.position(), QTextCursor::KeepAnchor);
      view->setTextCursor(cursor);
      app.processEvents();
      const auto pixels = view->viewport()->grab().toImage();
      const qreal dpr = pixels.devicePixelRatio();
      if (word.contains(QChar::ObjectReplacementCharacter)) {
        auto object = left;
        int ink = 0, picture = 0;
        for (int i = 0; i < word.size(); ++i) {
          if (word.at(i) != QChar::ObjectReplacementCharacter)
            continue;
          object.setPosition(left.position() + i);
          const auto start = view->cursorRect(object).x();
          object.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
          const auto stop = view->cursorRect(object).x();
          const bool formula = FormulaMeta::isFormula(object.charFormat());
          for (int y = r.top() + 1; y < r.bottom(); ++y)
            for (int x = start + 1; x < stop - 1; ++x) {
              const auto p = pixels.pixelColor(qRound(x * dpr), qRound(y * dpr));
              ink += formula && p.lightness() > 160;
              picture += !formula && p == QColor("#ca6b3d");
            }
        }
        check(ink > 5 && picture > 50, "selected formula and image remain visible in inverse colors");
      }
      if (!reverse && (word.contains("/class/") || word.contains(QChar::ObjectReplacementCharacter))) {
        const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
        if (!dir.isEmpty()) {
          const auto prefix = dir + (word.contains("/class/") ? "/link" : "/objects");
          original.save(prefix + "-normal.png");
          pixels.save(prefix + "-inverted.png");
        }
      }
      int changed = 0, total = 0;
      for (int y = r.top() + 1; y < r.bottom(); ++y)
        for (int x = r.left() + 1; x < end - 1; ++x) {
          const QPoint pos(qRound(x * dpr), qRound(y * dpr));
          const auto before = original.pixelColor(pos), after = pixels.pixelColor(pos);
          changed += qAbs(before.red() + after.red() - 255) > 2 ||
                     qAbs(before.green() + after.green() - 255) > 2 ||
                     qAbs(before.blue() + after.blue() - 255) > 2;
          ++total;
        }
      if (changed || !total || view->cursorWidth())
        fprintf(stderr, "%s reverse=%d mismatches=%d/%d rect=%d,%d..%d,%d now=%d,%d width=%d\n",
                qPrintable(word), reverse, changed, total, r.left(), r.top(), end, r.bottom(),
                view->cursorRect(left).x(), view->cursorRect(left).y(), view->cursorWidth());
      check(view->cursorWidth() == 0 && total && changed == 0,
            "selection only inverts original RGB, including glyphs and decorations");
    }
    view->setTextCursor(left);
  };
  auto checkCentered = [&](auto *view) {
    place(view, "妈");
    const auto r = view->cursorRect();
    auto grab = [&] { return view->viewport()->grab().toImage(); };
    const auto on = grab();
    view->moveCursor(QTextCursor::Start);
    app.processEvents();
    const auto off = grab();
    const auto scale = on.devicePixelRatio();
    int changed = 0, count = 0;
    for (int y = r.top() + 1; y < r.bottom(); ++y)
      for (int x = r.left() + 1; x < r.right(); ++x) {
        const QPoint p(qRound(x * scale), qRound(y * scale));
        const int delta = qGray(on.pixel(p)) + qGray(off.pixel(p)) - 255;
        changed += qAbs(delta) > 30;
        ++count;
      }
    check(count > 0 && changed < count / 20, "block inverts centered glyph without moving it");
  };
  auto checkVerticalMove = [&](auto *view) {
    place(view, "中");
    auto *viewport = view->viewport();
    PaintRecorder recorder;
    viewport->installEventFilter(&recorder);
    for (auto key : {Qt::Key_Down, Qt::Key_Up}) {
      const auto old = view->cursorRect();
      recorder.painted = {};
      QTest::keyClick(view, key);
      app.processEvents();
      const auto now = view->cursorRect();
      check(key == Qt::Key_Down ? now.top() > old.top() && now.width() < old.width()
                                : now.top() < old.top() && now.width() > old.width(),
            "move between wide and narrow glyphs");
      // A full grab would repaint over a stranded half-caret and hide the bug.
      check((QRegion(old) + now).subtracted(recorder.painted).isEmpty(),
            "incremental paint covers both complete caret rectangles");
    }
    viewport->removeEventFilter(&recorder);
  };
  auto checkWords = [&](auto *view) {
    const auto ctrl = Qt::ControlModifier;
    const auto extend = ctrl | Qt::ShiftModifier;
    editor->load("我們正在學習中文分詞\n日本語の文章を読みます\nhello中文测试ABC", {});
    place(view, "我們");
    QTest::keyClick(view, Qt::Key_Right, ctrl);
    check(view->textCursor().positionInBlock() == 2, "Ctrl+Right crosses one Chinese word");
    QTest::keyClick(view, Qt::Key_Right, extend);
    QTest::keyClick(view, Qt::Key_Right, extend);
    check(view->textCursor().selectedText() == "正在學習", "extend by two words");
    QTest::keyClick(view, Qt::Key_Left, extend);
    check(view->textCursor().selectedText() == "正在", "shrink by one word");
    place(view, "習");
    QTest::keyClick(view, Qt::Key_Left, ctrl);
    check(view->textCursor().positionInBlock() == 4, "from inside a Chinese word");
    place(view, "日本語");
    QTest::keyClick(view, Qt::Key_Right, ctrl);
    check(view->textCursor().positionInBlock() == 3, "Japanese compound");
    QTest::keyClick(view, Qt::Key_Right, ctrl);
    check(view->textCursor().positionInBlock() == 4, "Japanese particle");
    QTest::keyClick(view, Qt::Key_Right, ctrl);
    QTest::keyClick(view, Qt::Key_Left, extend);
    check(view->textCursor().selectedText() == "文章", "select Japanese word backwards");
    place(view, "hello");
    QTest::keyClick(view, Qt::Key_Right, ctrl);
    QTest::keyClick(view, Qt::Key_Right, extend);
    check(view->textCursor().selectedText() == "中文", "adjacent Latin and Chinese");
    editor->setReadOnly(true);
    view->moveCursor(QTextCursor::End);
    QTest::keyClick(view, Qt::Key_Left, ctrl);
    QTest::keyClick(view, Qt::Key_Left, ctrl);
    check(view->textCursor().positionInBlock() == 7, "read-only mixed word navigation");
    const auto original = view->toPlainText();
    QTest::keyClick(view, Qt::Key_Backspace, ctrl);
    check(view->toPlainText() == original, "word deletion respects read-only mode");
    editor->setReadOnly(false);
    place(view, "正在");
    QTest::keyClick(view, Qt::Key_Delete, ctrl);
    check(view->toPlainText().startsWith("我們學習"), "delete next Chinese word");
    QTest::keyClick(view, Qt::Key_Z, ctrl);
    check(view->toPlainText() == original && view->textCursor().position() == 2 &&
          !view->textCursor().hasSelection(), "undo word deletion restores caret");
    place(view, "學習");
    QTest::keyClick(view, Qt::Key_Backspace, ctrl);
    check(view->toPlainText().startsWith("我們學習"), "delete previous Chinese word");
  };
  checkWords(body);
  editor->load("我們正在學習中文分詞\n日本語の文章を読みます\nhello中文测试ABC", {});
  place(body, "正在");
  auto *canvas = body->viewport();
  auto mouse = [&](QEvent::Type type, QPoint point) {
    QMouseEvent event(type, point, canvas->mapToGlobal(point),
                      type == QEvent::MouseMove ? Qt::NoButton : Qt::LeftButton,
                      type == QEvent::MouseButtonRelease ? Qt::NoButton : Qt::LeftButton, {});
    QApplication::sendEvent(canvas, &event);
  };
  auto wordClick = [&](const QString &word, bool trailing) {
    auto hit = body->document()->find(word);
    if (!trailing) hit.setPosition(hit.selectionStart());
    const auto point = body->cursorRect(hit).center() + QPoint(trailing ? -3 : 3, 0);
    mouse(QEvent::MouseButtonDblClick, point);
    mouse(QEvent::MouseMove, point + QPoint(1, 0));
    mouse(QEvent::MouseButtonRelease, point);
    if (body->textCursor().selectedText() != word)
      qFatal("double click at %d,%d expected %s, selected %s", point.x(), point.y(),
             qPrintable(word), qPrintable(body->textCursor().selectedText()));
    return point;
  };
  const auto doublePoint = wordClick("正在", true);
  mouse(QEvent::MouseButtonPress, doublePoint);
  mouse(QEvent::MouseButtonRelease, doublePoint);
  check(body->textCursor().selectionStart() == 0 &&
        body->textCursor().selectionEnd() == body->document()->begin().length(),
        "third click still selects the paragraph and its separator");
  mouse(QEvent::MouseButtonDblClick, doublePoint);
  mouse(QEvent::MouseButtonRelease, doublePoint);
  check(body->textCursor().selectedText() == body->document()->begin().text(), "native fourth click");
  mouse(QEvent::MouseButtonPress, doublePoint);
  mouse(QEvent::MouseButtonRelease, doublePoint);
  check(body->textCursor().selectionStart() == 0 &&
        body->textCursor().selectionEnd() == body->document()->begin().length(), "native fifth click");
  mouse(QEvent::MouseButtonDblClick, doublePoint);
  mouse(QEvent::MouseButtonRelease, doublePoint);
  check(body->textCursor().selectedText() == body->document()->begin().text(), "native sixth click");
  for (const auto &word : {"日本語", "文章", "hello", "中文", "ABC", "學習"}) {
    wordClick(word, false);
    wordClick(word, true);
  }
  mouse(QEvent::MouseButtonDblClick, doublePoint);
  const auto beyond = body->cursorRect(body->document()->find("學習")).center() - QPoint(3, 0);
  mouse(QEvent::MouseMove, beyond);
  check(body->textCursor().selectedText() == "正在學習", "extend double click by whole words");
  const auto before = body->cursorRect(body->document()->find("我們")).center() - QPoint(3, 0);
  mouse(QEvent::MouseMove, before);
  check(body->textCursor().selectedText() == "我們正在", "reverse double click drag");
  mouse(QEvent::MouseMove, doublePoint);
  mouse(QEvent::MouseButtonRelease, doublePoint);
  check(body->textCursor().selectedText() == "正在", "return to the original word");
  editor->showSource(true);
  checkWords(source);
  // White is neutral for a multiply overlay. Any change inside these
  // cells means selection redrew the ink (including syntax decorations).
  editor->load("[甲中文乙](https://example.org)", {});
  const auto originalPalette = source->palette();
  auto neutral = originalPalette;
  neutral.setColor(QPalette::Highlight, Qt::white);
  source->setPalette(neutral);
  source->moveCursor(QTextCursor::Start);
  app.processEvents();
  const auto range = source->document()->find("中文");
  auto linkStart = range;
  linkStart.setPosition(range.selectionStart());
  auto cells = source->cursorRect(linkStart);
  cells.setRight(source->cursorRect(range).left() - 1);
  check(!range.isNull() && !cells.isEmpty() && source->viewport()->rect().contains(cells), "visible link cells");
  const auto unselected = source->viewport()->grab(cells).toImage();
  source->setTextCursor(range);
  app.processEvents();
  check(source->viewport()->grab(cells).toImage() == unselected, "selection changed source glyphs");
  source->setPalette(originalPalette);
  editor->showSource(false);
  const auto normalSelection = body->palette().highlight();
  block->trigger();
  editor->load("**代码涵盖**\n\n```sh\nexperimental/math/ntt/op_host\n\n"
               "experimental/math/ntt/tests/ut/op_kernel/test_ntt.cpp  # CPU\n```\n\n测试入口", {});
  verify(body, "代");
  verify(body, "host");
  verify(body, "代");
  checkSelection(body, "代码");
  // Different fallback ascents must not change the painted row bounds.
  editor->load("甲【】\n**乙✓★**\n丙，。", {});
  body->moveCursor(QTextCursor::End);
  app.processEvents();
  const auto reference = body->viewport()->grab().toImage();
  int rowHeight = 0, lastTop = 0;
  for (const auto &word : {"甲", "乙", "丙"}) {
    place(body, word);
    const int x = body->cursorRect().center().x();
    for (bool selected : {false, true}) {
      if (selected)
        body->setTextCursor(body->document()->find(word));
      app.processEvents();
      const auto pixels = body->viewport()->grab().toImage();
      const int col = qRound(x * pixels.devicePixelRatio());
      int top = pixels.height(), bottom = -1;
      for (int y = 0; y < pixels.height(); ++y) {
        if (pixels.pixel(col, y) != reference.pixel(col, y)) {
          top = qMin(top, y);
          bottom = y;
        }
      }
      const int height = bottom - top + 1;
      if (rowHeight == 0)
        rowHeight = height;
      else {
        const auto gap = Markdown::paragraphGap(body->document()) * pixels.devicePixelRatio();
        check(qAbs(top - lastTop - (selected ? 0 : rowHeight + gap)) <= 1.5,
              "adjacent rows align across punctuation and bold fallback");
      }
      check(height > 0 && qAbs(height - rowHeight) <= 1, "uniform painted caret and selection height");
      lastTop = top;
    }
  }
  editor->load("A彩色字B", {});
  auto colored = body->document()->find("彩色字");
  QTextCharFormat colors;
  colors.setForeground(QColor("#1c7baf"));
  colors.setBackground(QColor("#f7ca75"));
  colors.setFontUnderline(true);
  colored.mergeCharFormat(colors);
  checkSelection(body, "彩色字");
  editor->load("对$x+y$、图片", {});
  const QString object(QChar::ObjectReplacementCharacter);
  auto formula = body->document()->find(object);
  check(!formula.isNull() && FormulaMeta::isFormula(formula.charFormat()), "inline formula");
  auto insert = body->document()->find("、");
  insert.setPosition(insert.selectionEnd());
  QImage sample(32, 32, QImage::Format_RGB32);
  sample.fill(QColor("#3594c2"));
  const auto file = dir.filePath("sample.png");
  check(sample.save(file), "write sample image");
  QTextImageFormat picture;
  picture.setName(QUrl::fromLocalFile(file).toString());
  picture.setWidth(sample.width());
  picture.setHeight(sample.height());
  insert.insertImage(picture);
  body->reflowLayout();
  app.processEvents();
  checkSelection(body, "对" + object + "、" + object);
  editor->load("中文\n\niii", {});
  checkVerticalMove(body);
  // A large run on the first visual line makes subsequent small text share
  // a row taller than Qt's own selection and cursor update rectangles.
  editor->load("大" + QStringLiteral("混排小字abcdef").repeated(120) + "\n\n尾", {});
  auto text = body->document()->begin();
  QTextCursor mixed(text);
  mixed.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
  QTextCharFormat size;
  size.setFontPointSize(12);
  mixed.mergeCharFormat(size);
  size.setFontPointSize(48);
  body->document()->find("大").mergeCharFormat(size);
  body->reflowLayout();
  place(body, "大");
  auto *vp = body->viewport();
  auto *layout = text.layout();
  check(layout->lineCount() >= 4, "wrapped mixed sizes");
  const auto smallLine = layout->lineAt(1);
  const int pos = smallLine.textStart() + 1;
  QTextCursor start(text);
  start.setPosition(pos);
  body->setTextCursor(start);
  app.processEvents();
  const auto cell = body->blockCaretRect();
  check(cell.height() > smallLine.height() + 4 && vp->rect().contains(cell), "tall small-text cell");
  PaintRecorder edits;
  vp->installEventFilter(&edits);
  // Retract a normal (tinted) selection across a wrapped line. Qt's own
  // repaint may stop at the glyphs and leave a strip in the line spacing.
  block->trigger();
  app.processEvents();
  auto point = [&](int offset) {
    QTextCursor cursor(text);
    cursor.setPosition(offset);
    return body->cursorRect(cursor).center();
  };
  QTest::mousePress(vp, Qt::LeftButton, {}, point(0));
  QTest::mouseMove(vp, point(pos + 4));
  app.processEvents();
  check(body->textCursor().selectionEnd() == pos + 4, "drag onto second row");
  edits.painted = {};
  QTest::mouseMove(vp, point(2));
  app.processEvents();
  check(body->textCursor().selectionEnd() == 2, "drag back onto first row");
  check(QRegion(cell).subtracted(edits.painted).isEmpty(), "clear full height of retracted tint");
  QTest::mouseRelease(vp, Qt::LeftButton, {}, point(2));
  block->trigger();
  body->setTextCursor(start);
  app.processEvents();
  auto select = [&](int from, int to) {
    QTextCursor c(text);
    c.setPosition(from);
    c.setPosition(to, QTextCursor::KeepAnchor);
    edits.painted = {};
    body->setTextCursor(c);
    app.processEvents();
  };
  select(pos, pos + 4);
  check(!edits.painted.contains(vp->rect().bottomRight()), "selecting one word avoids full viewport repaint");
  select(pos + 2, pos + 4);
  check(QRegion(cell).subtracted(edits.painted).isEmpty(), "shrinking selection clears full mixed-size row");
  select(pos, pos + 4);
  select(layout->lineAt(2).textStart(), layout->lineAt(2).textStart() + 3);
  check(QRegion(cell).subtracted(edits.painted).isEmpty(), "moving selection clears old mixed-size row");
  select(pos, pos + 4);
  select(0, 0);
  check(QRegion(cell).subtracted(edits.painted).isEmpty(), "collapsing selection clears old mixed-size row");
  select(0, layout->lineAt(2).textStart() + 3);
  for (int i = 0; i < 2; ++i) {
    edits.painted = {};
    block->trigger();
    app.processEvents();
    check(QRegion(cell).subtracted(edits.painted).isEmpty(), "style toggle updates middle of selection");
  }
  // A wrapped, justified tab changes x after the line has been shaped.
  // Count both the painted caret and the incremental erase on the next row.
  if (block->isChecked())
    block->trigger();
  editor->load("测试" + QString("顶").repeated(12) + "\t" + QString("顶").repeated(28) +
               "\t" + QString("顶").repeated(12), {});
  body->setFocus();
  app.processEvents();
  auto caret = body->textCursor();
  const auto paragraph = caret.block();
  check(paragraph.blockFormat().alignment() == Qt::AlignJustify &&
        paragraph.layout()->lineCount() > 1, "wrapped justified paragraph");
  caret.setPosition(paragraph.text().indexOf('\t') + 1);
  body->setTextCursor(caret);
  app.processEvents();
  const auto previousCaret = body->cursorRect();
  edits.painted = {};
  caret.setPosition(paragraph.text().lastIndexOf('\t') + 1);
  body->setTextCursor(caret);
  app.processEvents();
  check(QRegion(previousCaret).subtracted(edits.painted).isEmpty(), "erase previous tab caret");
  const auto after = body->cursorRect();
  const auto withCaret = vp->grab().toImage();
  body->clearFocus();
  app.processEvents();
  const auto withoutCaret = vp->grab().toImage();
  int ink = 0;
  for (int y = 0; y < withCaret.height(); ++y)
    for (int x = 0; x < withCaret.width(); ++x)
      if (withCaret.pixel(x, y) != withoutCaret.pixel(x, y)) {
        check(after.adjusted(-1,-1,1,1).contains(QPointF(x, y).toPoint() / vp->devicePixelRatioF()),
              "no second caret at another tab stop");
        ++ink;
      }
  check(ink > 0, "visible insertion caret");
  body->setFocus();
  block->trigger();
  vp->removeEventFilter(&edits);
  auto latin = body->document()->defaultFont();
  latin.setFamily(preferences().value("englishFontOverride").toString());
  for (const auto &sample : {"考试", "English", ""}) {
    editor->load(sample, {});
    blankWidth(body, latin);
  }
  editor->load("| 名称 |\n| --- |\n| 计算机组成 |\n", {});
  verify(body, "机");
  blankWidth(body, latin);
  toggle(body);
  QTest::keyClick(body, Qt::Key_X);
  check(body->textCursor().currentTable() && body->textCursor().block().text() == "计算机组成x",
        "table cell boundary");
  toggle(body);
  check(body->cursorWidth() > 1 && block->isChecked(), "keep block preference after Insert");
  editor->load("计算机组成 iW", {});
  verify(body, "机");
  const auto initialWidth = body->cursorWidth();
  auto *zoom = action("放大");
  check(zoom, "zoom action");
  for (int i = 0; i < 4; ++i)
    zoom->trigger();
  verify(body, "机");
  check(body->cursorWidth() > initialWidth, "zoom follows character width");
  verify(body, "i");
  QTest::keyClick(body, Qt::Key_A);
  check(body->toPlainText().contains("aiW"), "block style alone inserts");
  editor->showSource(true);
  verify(source, "机");
  editor->load("中文\niii", {});
  checkVerticalMove(source);
  editor->load("[A中文A](https://example.org)", {});
  source->moveCursor(QTextCursor::End);
  source->viewpoint().scrollAcross(0);
  app.processEvents();
  const auto label = source->document()->find("A中文A");
  check(!label.isNull(), "mixed link");
  auto left = label, right = label;
  left.setPosition(label.selectionStart());
  right.setPosition(label.selectionEnd());
  const auto image = source->viewport()->grab().toImage();
  const auto dpr = image.devicePixelRatio();
  const auto r = source->cursorRect(left);
  const int end = source->cursorRect(right).left();
  int longest = 0;
  for (int y = r.center().y(); y <= r.bottom() + 1; ++y) {
    int ink = 0;
    for (int x = r.x(); x < end; ++x) {
      auto color = image.pixelColor(qRound(x * dpr), qRound(y * dpr));
      ink += color.blue() - color.red() > 80;
    }
    longest = qMax(longest, ink);
  }
  check(longest >= end - r.x() - 2 && longest > 0, "link underline spans Latin and Chinese");
  checkSelection(source, "A中文A");
  editor->load("[/class/大二下/NTT](guidance:open/test)", {});
  checkSelection(source, "/class/大二下/NTT");
  if (source->viewport()->width() > 600) {
    for (int i = 0; i < 24; ++i)
      zoom->trigger();
    checkSelection(source, "/class/大二下/NTT");
    auto *out = action("缩小");
    check(out, "zoom out action");
    for (int i = 0; i < 24; ++i)
      out->trigger();
  }
  editor->load("[他（妈）在](https://example.org)", {});
  for (int i = 0; i < 6; ++i)
    zoom->trigger();
  checkCentered(source);
  checkSelection(source, "妈");
  editor->load("计算机组成\nnext", {});
  verify(source, "机");
  blankWidth(source, source->document()->defaultFont());
  block->trigger();
  check(source->cursorWidth() == 1, "disable block");
  check(body->palette().highlight() == normalSelection, "restore selection palette");
  toggle(source);
  verify(source, "机");
  QTest::keyClick(source, Qt::Key_A);
  check(source->toPlainText() == "计算a组成\nnext", "source overwrite");
  QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
  check(source->toPlainText() == "计算机组成\nnext", "single undo");
  source->moveCursor(QTextCursor::EndOfBlock);
  QTest::keyClick(source, Qt::Key_X);
  check(source->toPlainText() == "计算机组成x\nnext", "source newline protected");
  source->moveCursor(QTextCursor::End);
  toggle(source);
  toggle(source);
  editor->load("a中文\nsecond", {});
  place(source, "中");
  commit(source, "测试");
  check(source->toPlainText() == "a测试\nsecond", "source IME overwrite");
  place(source, "测");
  QInputMethodEvent explicitRange;
  explicitRange.setCommitString("Z", -1, 1);
  QApplication::sendEvent(source, &explicitRange);
  check(source->toPlainText() == "Z测试\nsecond", "respect IME replacement range");
  editor->showSource(false);
  editor->load("`他（妈）在`", {});
  checkCentered(body);
  editor->load("```cpp\nabc\nnext\n```", {});
  place(body, "b");
  QTest::keyClick(body, Qt::Key_X);
  body->moveCursor(QTextCursor::EndOfBlock);
  QTest::keyClick(body, Qt::Key_Z);
  check(body->textCursor().block().text() == "axcz" &&
        body->textCursor().block().next().text() == "next" &&
        Markdown::code(body->textCursor().block()), "code line boundary");
  editor->load("abc\nnext", {});
  place(body, "b");
  QInputMethodEvent preedit("zhong", {});
  QApplication::sendEvent(body, &preedit);
  check(body->toPlainText() == "abc\nnext", "preedit does not overwrite");
  commit(body, "中文词");
  check(body->toPlainText() == "a中文词\nnext", "IME stops at line end");
  body->setTextCursor(body->document()->find("中文"));
  toggle(body);
  toggle(body);
  QTest::keyClick(body, Qt::Key_X);
  check(body->toPlainText() == "ax词\nnext", "selection only");
  body->setTextCursor(body->document()->find("x"));
  QInputMethodEvent selectedPreedit("zi", {});
  QApplication::sendEvent(body, &selectedPreedit);
  commit(body, "字");
  check(body->toPlainText() == "a字词\nnext", "preedit replaces only original selection");
  editor->load("a😀éz", {});
  place(body, "😀");
  QTest::keyClicks(body, "xy");
  check(body->toPlainText() == "axyz", "whole surrogate and combining clusters");
  editor->load("a $x+y$ bc", {});
  body->setFocus();
  auto c = body->document()->find(QString(QChar::ObjectReplacementCharacter));
  check(!c.isNull(), "formula object");
  c.setPosition(c.selectionStart());
  body->setTextCursor(c);
  QTest::keyClick(body, Qt::Key_P);
  check(body->document()->characterAt(body->textCursor().position()) == QChar::ObjectReplacementCharacter,
        "typing before a formula preserves it");
  passAndOpenFormula(body, Qt::Key_Right);
  auto *input = window.findChild<QPlainTextEdit *>("formulaSource");
  check(input && input->isVisible(), "open formula");
  verify(input, "x");
  checkSelection(input, "x+");
  toggle(input);
  toggle(input);
  QTest::keyClick(input, Qt::Key_T);
  check(input->toPlainText() == "t+y", "formula overwrite");
  blankWidth(input, input->document()->defaultFont());
  QTest::keyClick(input, Qt::Key_Z);
  check(input->toPlainText() == "t+yz", "formula end appends");
  QTest::keyClick(input, Qt::Key_Right);
  check(!input->isVisible(), "exit formula at end");
  QTest::keyClick(body, Qt::Key_R);
  check(Markdown::write(body->document(), true).contains("p$t+yz$rbc"), "right boundary");
  QTest::keyClick(body, Qt::Key_Left);
  passAndOpenFormula(body, Qt::Key_Left);
  check(input->isVisible() && input->textCursor().atStart(), "double-click opens formula");
  input->moveCursor(QTextCursor::Start);
  QTest::keyClick(input, Qt::Key_Left);
  check(!input->isVisible(), "exit formula at start");
  QTest::keyClick(body, Qt::Key_Left);
  commit(body, "中文");
  check(Markdown::write(body->document(), true).contains("中文$t+yz$rbc"),
        "multi-character commit stops before formula");
  toggle(body);
  check(body->cursorWidth() == 1 && !block->isChecked(), "restore normal caret");
  editor->load(QString("两端对齐的文字在移动光标和拖选时应清除上一行的旧字形。CPU 调度。").repeated(8), {});
  place(body, "两端");
  const auto first = body->document()->begin();
  check(first.layout()->lineCount() >= 3 && first.blockFormat().alignment().testFlag(Qt::AlignJustify),
        "wrapped justified paragraph");
  PaintRecorder rows;
  vp->installEventFilter(&rows);
  auto move = [&](int pos, QTextCursor::MoveMode mode) {
    auto c = body->textCursor();
    const auto old = body->cursorRect(c).center().y();
    rows.painted = {};
    c.setPosition(pos, mode);
    body->setTextCursor(c);
    app.processEvents();
    for (int y : {old, body->cursorRect().center().y()})
      check(QRegion(QRect(0, y, vp->width(), 1)).subtracted(rows.painted).isEmpty(),
            "repaint both justified rows, including fractional glyph overhang");
    check(!rows.painted.contains(vp->rect().bottomRight()), "caret move avoids full viewport");
  };
  move(2, QTextCursor::MoveAnchor);
  move(first.layout()->lineAt(1).textStart() + 3, QTextCursor::KeepAnchor);
  move(4, QTextCursor::KeepAnchor);
  move(1, QTextCursor::MoveAnchor);
  vp->removeEventFilter(&rows);
  // Clicking in the blank right margin of a wrapped line must target the
  // line-end cursor, not fall back to the character before the last glyph.
  editor->load(QString(9, QChar(0x7532)) +
               QStringLiteral("某企业技术转让所得收益为1。").repeated(2) +
               QStringLiteral("1以下。"), "");
  body->setFocus();
  app.processEvents();
  const auto wrapped = body->document()->begin();
  const auto firstRow = wrapped.layout()->lineAt(0);
  const int rowEnd = firstRow.textStart() + firstRow.textLength();
  check(firstRow.textLength() < wrapped.text().size(), "line must wrap");
  QTextCursor lastChar(wrapped);
  lastChar.setPosition(wrapped.position() + rowEnd - 1);
  body->setTextCursor(lastChar);
  app.processEvents();
  const QRect lastRect = body->cursorRect(lastChar);
  const qreal advance = firstRow.cursorToX(rowEnd) - firstRow.cursorToX(rowEnd - 1);
  const int marginX = qMin(vp->width() - 2, qRound(lastRect.left() + advance + 8));
  QTest::mouseClick(vp, Qt::LeftButton, Qt::NoModifier, QPoint(marginX, lastRect.center().y()));
  app.processEvents();
  check(body->textCursor().position() - wrapped.position() == rowEnd &&
        !body->textCursor().hasSelection(), "margin click reaches line-end cursor");
  // The same line-end and next-line-left alignment applies while read-only.
  body->setReadOnly(true);
  body->setFocus();
  check(QTest::qWaitFor([&] { return body->hasFocus(); }), "read-only focus");
  body->setTextCursor(lastChar);
  app.processEvents();
  QTest::mouseClick(vp, Qt::LeftButton, Qt::NoModifier, QPoint(marginX, lastRect.center().y()));
  app.processEvents();
  const QRect wrapRect = body->cursorRect();
  check(body->textCursor().position() - wrapped.position() == rowEnd &&
        !body->textCursor().hasSelection() &&
        qAbs(wrapRect.left() - qRound(lastRect.left() + advance)) <= 1 &&
        wrapRect.top() == lastRect.top(), "read-only margin click keeps line-end caret");
  const auto secondRow = wrapped.layout()->lineAt(1);
  QTextCursor secondChar(wrapped);
  secondChar.setPosition(wrapped.position() + secondRow.textStart() + qMin(1, secondRow.textLength() - 1));
  const int secondY = body->cursorRect(secondChar).center().y();
  QTest::mouseClick(vp, Qt::LeftButton, Qt::NoModifier, QPoint(2, secondY));
  app.processEvents();
  check(body->textCursor().position() - wrapped.position() >= secondRow.textStart() &&
        qAbs(body->cursorRect().center().y() - secondY) <= 2,
        "read-only next-line left margin click stays on next line");
  body->setReadOnly(false);
  readingCaret(editor, body);
  inputMethodBounds(editor, body);
  return 0;
}
} // namespace block_cursor_probe
