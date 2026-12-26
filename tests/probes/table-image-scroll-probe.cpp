#include "tests/probe.h"
#include <QtTest/QTest>

namespace table_image_scroll_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("table/image scroll: %s", message);
}

struct PaintWatch final : QObject {
  std::function<void()> inspect;
  bool eventFilter(QObject *, QEvent *event) override {
    if (event->type() == QEvent::Paint && inspect) inspect();
    return false;
  }
};

// A Qt base pointer must not bypass the document host, even when the
// visible text and caret would happen to match on a short document.
template<class Edit>
constexpr bool canRestore = std::is_invocable_v<decltype(&Formatting::restoreSelection),
                                               Edit *, const QTextCursor &>;
template<class Edit>
constexpr bool canSuggest = std::is_invocable_v<decltype(&GrammarCheck::Exclusions::addActions),
                                               GrammarCheck::Exclusions &, QMenu &, Edit *,
                                               const GrammarCheck::Issue &>;
static_assert(canRestore<WritingPage> && canSuggest<WritingPage>);
static_assert(!canRestore<QTextEdit> && !canRestore<QPlainTextEdit>);
static_assert(!canSuggest<QTextEdit> && !canSuggest<QPlainTextEdit>);

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("bodyZoomFactor", 1.61);
  preferences().setValue("copyPastedImages", true);
  preferences().setValue("pureMarkdown", false);
  preferences().setValue("autoSave", false);
  applyInterfaceStyle("Fusion");
  applyCursorBlink(false);
  NotebookWindow window(root.path());
  check(window.start(), "window");
  window.setAttribute(Qt::WA_DontShowOnScreen);
  window.resize(1320, 860);
  window.show();
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  flush();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  check(page && editor, "widgets");
  editor->setAssetDirectory(root.path());
  auto *view = page->viewport();
  auto *bar = page->verticalScrollBar();
  PaintWatch paint;
  view->installEventFilter(&paint);
  const auto prose = (QStringLiteral("缓冲区从队列摘下后，按当前用途传送数据，完成时通知 CPU。").repeated(5) + "\n\n");
  enum class Case { Table, Image, ZoomedImage };
  for (auto scenario : {Case::Table, Case::Image, Case::ZoomedImage}) {
    const bool image = scenario != Case::Table;
    const auto content = image ? QStringLiteral("插图位置") :
        QStringLiteral("| 科目 | 时间 | 数据 |\n| --- | --- | --- |\n| 科 | 跨平台 | 12 |\n| 备注 | 说明文字 | 34 |");
    const int row = scenario == Case::ZoomedImage ? 304 : 512;
    editor->load(prose.repeated(row) + "固定参照\n\n" + content + "\n\n" + prose.repeated(608-row), {});
    page->setFocus();
    flush();
    check(page->viewpoint().windowed() && qRound(page->viewpoint().displayZoom()*100) == 161, "windowed at 161%");
    auto *doc = page->document();
    const auto anchor = doc->find("固定参照").selectionStart();
    auto ref = [&] {
      QTextCursor cursor(page->document());
      cursor.setPosition(anchor);
      return cursor;
    };
    if (scenario == Case::ZoomedImage) {
      // The document keeps its previous scale when only the visible leaves zoom.
      auto *zoom = window.findChild<QLineEdit *>("zoomPercent");
      check(zoom, "zoom control");
      QTest::mouseDClick(zoom, Qt::LeftButton);
      QTest::keyClicks(zoom, "137%");
      QTest::keyClick(zoom, Qt::Key_Return);
      page->setFocus();
      flush();
      check(qRound(page->viewpoint().displayZoom()*100) == 137 &&
            !qFuzzyCompare(ZoomMeta::factor(doc), page->viewpoint().displayZoom()), "independent projected zoom");
    }
    page->alignToViewportTop(ref(), view->height()/4);
    flush();
    const int y = page->cursorRect(ref()).top();
    const int track = bar->value();
    check(track > 0 && y > 0 && y < view->height()/2, "anchor not visible");
    auto observe = [&](const char *name, auto operation) {
      int frames = 0, first = -1, delta = 0;
      auto verify = [&](const char *stage) {
        const int top = page->cursorRect(ref()).top();
        if (qAbs(y-top)>1 || !page->viewpoint().windowed())
          qFatal("table/image scroll: %s %s y=%d->%d track=%d->%d", name, stage, y, top, track, bar->value());
        return top;
      };
      paint.inspect = [&] {
        const auto top = verify("paint");
        if (!frames++) first = top;
      };
      const auto signal = QObject::connect(bar, &QScrollBar::valueChanged, [&](int value) {
        delta = qMax(delta, qAbs(value-track));
      });
      operation(verify);
      const auto immediate = verify("immediate");
      flush();
      const auto finalY = verify("settled");
      QObject::disconnect(signal);
      paint.inspect = {};
      qInfo("table/image scroll: %s y=%d/%d/%d/%d frames=%d track=%d->%d maxDelta=%d",
            name, y, immediate, first, finalY, frames, track, bar->value(), delta);
      check(delta == 0 && bar->value() == track, "transient scrollbar jump");
      check(frames > 0 && page->cursorForPosition(page->cursorRect(ref()).center()+QPoint(1,0)).position() == anchor,
            "anchor hit or missing paint");
    };
    auto click = [&](const char *name, QPoint pt) {
      check(view->rect().contains(pt), "click target outside viewport");
      observe(name, [&](auto verify) {
        QTest::mousePress(view, Qt::LeftButton, {}, pt);
        verify("press");
        QTest::mouseRelease(view, Qt::LeftButton, {}, pt);
      });
    };
    auto drag = [&](const char *name, QPoint edge, int dx) {
      observe(name, [&](auto verify) {
        QTest::mousePress(view, Qt::LeftButton, {}, edge);
        verify("press");
        for (int x : {dx/2, dx}) {
          QTest::mouseMove(view, edge+QPoint(x,0));
          verify("move");
        }
        QTest::mouseRelease(view, Qt::LeftButton, {}, edge+QPoint(dx,0));
      });
    };
    auto key = [&](const char *name, Qt::Key code, Qt::KeyboardModifiers mods = Qt::ControlModifier) {
      observe(name, [&](auto) { QTest::keyClick(page, code, mods); });
    };
    if (!image) {
      auto table = [&] {
        auto *t = page->document()->find("跨平台").currentTable();
        check(t && t->columns()==3 && t->rows()==3, "table");
        return t;
      };
      auto cell = [&] { return table()->cellAt(1,0).firstCursorPosition(); };
      click("cell", page->cursorRect(cell()).center()+QPoint(1,0));
      check(page->textCursor().position()==cell().position(), "cell click");
      key("type", Qt::Key_A, Qt::NoModifier);
      check(cell().block().text()=="a科", "cell text");
      QApplication::clipboard()->setText("X");
      key("paste", Qt::Key_V);
      check(cell().block().text()=="aX科", "cell paste");
      key("paste undo", Qt::Key_Z);
      check(cell().block().text()=="a科", "cell undo");
      key("paste redo", Qt::Key_Y);
      check(cell().block().text()=="aX科", "cell redo");
      QAction *symbol = nullptr;
      for (auto *action : window.findChildren<QAction *>())
        if (action->text() == "±") { symbol = action; break; }
      check(symbol, "office symbol action");
      observe("office symbol", [&](auto) { symbol->trigger(); });
      check(cell().block().text()=="aX±科", "toolbar insertion");
      key("symbol undo", Qt::Key_Z);
      check(cell().block().text()=="aX科", "toolbar undo");
      auto word = cell();
      word.setPosition(word.position()+1, QTextCursor::KeepAnchor);
      observe("format selection", [&](auto) { Formatting::restoreSelection(page, word); });
      check(page->textCursor().selectedText()=="a", "formatting selection");
      GrammarCheck::Exclusions grammar(preferences());
      QMenu menu;
      grammar.addActions(menu, page, {word.selectionStart(), word.selectionEnd(), "check", "a", {}, {"b"}});
      observe("grammar replacement", [&](auto) { menu.actions().first()->trigger(); });
      check(cell().block().text()=="bX科" && page->textCursor().position()==cell().position()+1, "grammar replacement");
      key("grammar undo", Qt::Key_Z);
      check(cell().block().text()=="aX科", "grammar undo");
      const auto before = Markdown::widths(table());
      const auto box = page->cursorRect(table()->cellAt(1,1).firstCursorPosition());
      const int x = box.left()-qRound(table()->format().cellPadding())-1;
      drag("column", {x,box.center().y()}, 16);
      const auto changed = Markdown::widths(table());
      check(changed[0]==before[0]+16, "column drag");
      key("column undo", Qt::Key_Z);
      check(Markdown::widths(table())==before, "column undo");
      key("column redo", Qt::Key_Y);
      check(Markdown::widths(table())==changed, "column redo");
    } else {
      const int pos = doc->find("插图位置").selectionEnd();
      auto cursor = [&] (int extra) {
        QTextCursor c(page->document());
        c.setPosition(pos+extra);
        return c;
      };
      click("insertion point", page->cursorRect(cursor(0)).center()+QPoint(1,0));
      check(page->textCursor().position()==pos, "image insertion caret");
      QImage shot(96, 56, QImage::Format_ARGB32);
      shot.fill(Qt::red);
      QApplication::clipboard()->setImage(shot);
      key("insert image", Qt::Key_V);
      auto imageBox = [&] {
        check(cursor(1).charFormat().isImageFormat(), "missing image");
        return QRect(page->cursorRect(cursor(0)).topLeft(),page->cursorRect(cursor(1)).bottomLeft());
      };
      const auto box = imageBox();
      click("select image", box.center());
      check(qAbs(box.width()-1 - shot.width()*page->viewpoint().displayZoom()) <= 1, "image display width at zoom");
      drag("resize image", box.bottomRight()-QPoint(1,0), 36);
      const auto resized = imageBox();
      check(qAbs(resized.width()-box.width()-36) <= 1, "resize image");
      key("resize undo", Qt::Key_Z);
      check(imageBox().size()==box.size(), "image resize undo");
      key("insert undo", Qt::Key_Z);
      check(!page->document()->find("插图位置").isNull() && !cursor(0).block().text().contains(QChar::ObjectReplacementCharacter), "insert undo");
      key("insert redo", Qt::Key_Y);
      check(imageBox().size()==box.size(), "image insert redo");
      key("resize redo", Qt::Key_Y);
      check(imageBox().size()==resized.size(), "image resize redo");
    }
  }
  // A rectangular selection must keep its orientation and all off-screen
  // cells while the viewport visits disjoint stretches of the same table.
  QString grid = "| 排除 | 第一列 | 第二列 |\n| --- | --- | --- |\n";
  QStringList expected;
  for (int n = 1; n <= 224; ++n) {
    grid += QStringLiteral("| X%1 | A%1 | B%1 |\n").arg(n);
    if (n >= 21 && n <= 207)
      expected << QStringLiteral("A%1").arg(n) << QStringLiteral("B%1").arg(n);
  }
  editor->load(prose.repeated(96) + grid + "\n" + prose.repeated(32), {});
  page->setFocus();
  flush();
  auto *doc = page->document();
  auto *table = doc->find("第一列").currentTable();
  check(table && table->rows()==225 && table->columns()==3 && page->viewpoint().windowed(), "multi-screen table");
  const auto original = doc->toPlainText();
  for (bool reverse : {true, false}) {
    auto range = table->cellAt(reverse ? 207 : 21, reverse ? 2 : 1).firstCursorPosition();
    range.setPosition(table->cellAt(reverse ? 21 : 207, reverse ? 1 : 2).lastPosition(), QTextCursor::KeepAnchor);
    int first = 0, rows = 0, left = 0, cols = 0;
    range.selectedTableCells(&first, &rows, &left, &cols);
    check(first == 21 && rows == 187 && left == 1 && cols == 2 &&
          (range.position() < range.anchor()) == reverse, "rectangular endpoints");
    page->setTextCursor(range);
    flush();
    QPoint point;
    for (int row : {207, 117, 21, 117}) {
      const auto target = table->cellAt(row, 1).firstCursorPosition();
      LayoutTrace::Sample work;
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      work.event.start();
      page->alignToViewportCenter(target);
      flush();
      const auto selected = page->textCursor();
      check(selected.position()==range.position() && selected.anchor()==range.anchor() &&
            selected.hasComplexSelection(), "moving viewport changed table selection");
      const auto box = page->cursorRect(target);
      point = box.center()+QPoint(1,0);
      check(view->rect().contains(point) && page->cursorForPosition(point).position()==target.position(),
            "multi-screen table hit");
      check(work.leaves < 128 && !work.clones && !work.partitions, "table jump rebuilt distant rows");
    }
    std::unique_ptr<QMimeData> copy(page->selectionMime(false));
    check(copy->text() == expected.join('\n'), "table clipboard lost or duplicated distant cells");
    QTest::mouseClick(view, Qt::LeftButton, {}, point);
    flush();
    check(!page->textCursor().hasSelection() &&
          page->textCursor().position()==table->cellAt(117,1).firstPosition() &&
          doc->toPlainText()==original, "table click cancelled incorrectly");
  }
  return 0;
}
} // namespace table_image_scroll_probe
