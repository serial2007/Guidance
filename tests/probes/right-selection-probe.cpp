#include "tests/probe.h"
#include <QtTest/QTest>

namespace right_selection_probe {
static void check(bool ok, const char *message) {
  if (!ok) qFatal("right selection: %s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  applyInterfaceStyle("Fusion");
  applyCursorBlink(false);
  preferences().setValue("bodyZoomFactor", 1.61);
  preferences().setValue("fontSize", 12);
  preferences().setValue("paragraph/global", QVariantList{125.});
  preferences().setValue("pureMarkdown", false);
  const QString dma = "以设备输入为例，驱动程序设置内存缓冲区首地址、传送字节数和方向，启动设备。"
                      "设备准备好后提出 DMA 请求，DMA 控制器获得总线，将数据送入主存。每传送一个单位，"
                      "地址相应递增、计数相应递减。整块传送结束时通知 CPU，由中断处理程序检查状态并完成请求。";
  const int target = dma.indexOf("动设备。");
  const QString prose = "多个进程先把作业写入磁盘队列，后台程序按作业串行使用磁带机，避免不同进程的顺序数据交错。"
                        "一个缓冲区传输时填充另一个，维持磁带连续运行。\n\n";
  const auto body = dma + "\n\n" + prose.repeated(100) + "end";
  auto flush = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
  for (bool projected : {true, false}) {
    qputenv("GUIDANCE_WINDOWED_EDIT", projected ? "1" : "0");
    const auto file = root.filePath(projected ? "window.md" : "native.md");
    check(MdStore::writeBytes(file, body.toUtf8()), "write fixture");
    NotebookWindow window(root.path(), file);
    check(window.start(), "open fixture");
    window.setAttribute(Qt::WA_DontShowOnScreen);
    window.resize(1290, 850);
    window.show();
    QApplication::setActiveWindow(&window);
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    check(editor, "missing editor");
    editor->setPureMarkdownMode(false);
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    check(page, "missing body");
    auto *view = page->viewport();
    auto *bar = page->verticalScrollBar();
    page->setFocus();
    flush();
    auto *doc = page->document();
    const auto plain = doc->toPlainText();
    check(plain.startsWith(dma) && page->viewpoint().windowed() == projected &&
          qRound(page->viewpoint().displayZoom()*100) == 161 && page->paragraphDefault.lineHeight() == 125,
          "wrong layout, zoom or spacing");
    // Fit the reported wrap to the installed font metrics.
    auto lineStart = [&] {
      const auto *layout = doc->begin().layout();
      return layout->lineCount() > 1 ? layout->lineAt(1).textStart() : -1;
    };
    int lo = 240, hi = view->width()-24;
    while (lo <= hi) {
      const int width = (lo+hi)/2;
      page->setSideLayout(width, 12);
      flush();
      const int start = lineStart();
      if (start == target) break;
      if (start >= 0 && start < target) lo = width+1;
      else hi = width-1;
    }
    // Neither grab() nor render() can observe the stale pixels. Copy the
    // actual incremental raster before explicitly scheduling the redraw.
    auto pixels = [&] {
      flush();
      auto *store = window.backingStore();
      auto *dev = store ? store->paintDevice() : nullptr;
      check(dev && dev->devType() == QInternal::Image, "raster backing store");
      const auto scale = window.devicePixelRatioF();
      const auto origin = view->mapTo(&window, QPoint());
      const auto rect = QRectF(QPointF(origin)*scale, QSizeF(view->size())*scale).toAlignedRect();
      return static_cast<QImage *>(dev)->copy(rect);
    };
    auto compare = [&](const char *stage, const QString &alignment) {
      const auto before = pixels();
      view->update();
      if (before.isNull() || before != pixels())
        qFatal("right selection: %s, alignment %s, projected %d, scroll %d",
               stage, qPrintable(alignment), projected, bar->value());
    };
    auto select = [&] {
      QTest::keyClick(page, Qt::Key_A, Qt::ControlModifier);
      flush();
    };
    auto verifyAll = [&] {
      const auto c = page->textCursor();
      check(c.selectionStart() == 0 && c.selectionEnd() == doc->characterCount()-1, "select all endpoints");
      std::unique_ptr<QMimeData> copy(page->selectionMime(false));
      check(copy->text() == plain, "plain copy changed");
    };
    for (const auto &name : QStringList{"右对齐", "左对齐", "居中", "两端对齐"}) {
      page->viewpoint().scrollTo(0);
      flush();
      select();
      QAction *action = nullptr;
      for (auto *a : window.findChildren<QAction *>())
        if (a->text() == name) { action = a; break; }
      check(action && action->isEnabled(), "missing alignment command");
      action->trigger();
      page->viewpoint().scrollTo(0);
      flush();
      check(doc->begin().blockFormat().alignment().testFlag(Qt::AlignmentFlag(action->data().toInt())),
            "alignment was not applied");
      check(lineStart() == target, "second row must begin with the reported four characters");
      verifyAll();
      for (int scroll : {12, bar->maximum()/2}) {
        if (!page->textCursor().hasSelection()) select();
        page->viewpoint().scrollTo(scroll);
        compare("scroll selection", name);
        verifyAll();
        QTextCursor cursor(doc);
        cursor.setPosition(target+4);
        const auto point = scroll == 12 ? page->cursorRect(cursor).center() : view->rect().center();
        QTest::mouseClick(view, Qt::LeftButton, {}, point);
        check(!page->textCursor().hasSelection(), "click did not clear the selection");
        compare("clear selection", name);
      }
      // Both ends of the old selection are visible. Moving both ends off
      // screen must also invalidate the full lines between the old ends.
      for (bool reverse : {false, true}) {
        page->selectAll();
        page->moveCursor(QTextCursor::End);
        compare("visible end caret", name);
        QTextCursor distant(doc);
        const int last = doc->characterCount()-1;
        distant.setPosition(reverse ? last/2 : last/4);
        distant.setPosition(reverse ? last/4 : last/2, QTextCursor::KeepAnchor);
        // At unit scale Qt paints the normal thin caret. It must disappear
        // even if neither endpoint of the new selection has a layout.
        page->setTextCursor(distant);
        compare("replace caret with distant selection", name);
        page->moveCursor(QTextCursor::End);
        flush();
        const int x = view->width(), y = view->height();
        const auto top = page->cursorForPosition({x*63/100, y*13/100});
        const auto bottom = page->cursorForPosition({x*37/100, y*87/100});
        check(bottom.blockNumber() > top.blockNumber()+1, "multiline fixture");
        auto local = reverse ? bottom : top;
        local.setPosition((reverse ? top : bottom).position(), QTextCursor::KeepAnchor);
        page->setTextCursor(local);
        compare("visible multiline selection", name);
        page->setTextCursor(distant);
        check(page->textCursor().anchor() == distant.anchor() &&
              page->textCursor().position() == distant.position(), "distant selection endpoints");
        compare("replace multiline selection", name);
      }
    }
    editor->loadFile("| 键 | 值 |\n| --- | --- |\n| 变量 | 内容 |\n\n" + prose.repeated(100), {});
    editor->setPureMarkdownMode(false);
    page->viewpoint().scrollTo(0);
    flush();
    auto *table = page->document()->find("键").currentTable();
    check(table && table->columns() == 2, "table fixture");
    for (bool reverse : {false, true}) {
      page->viewpoint().scrollTo(0);
      flush();
      const auto left = table->cellAt(0,0).firstCursorPosition();
      const auto right = table->cellAt(0,1).lastCursorPosition();
      auto cells = reverse ? right : left;
      cells.setPosition((reverse ? left : right).position(), QTextCursor::KeepAnchor);
      page->setTextCursor(cells);
      check(page->textCursor().hasComplexSelection(), "table row not selected");
      compare("select table row", "table");
      page->viewpoint().scrollTo(bar->maximum()/2);
      compare("scroll away from selected row", "table");
      page->viewpoint().scrollTo(0);
      compare("return to selected row", "table");
      QTextCursor distant(page->document());
      const int last = page->document()->characterCount()-1;
      distant.setPosition(reverse ? last*3/4 : last/2);
      distant.setPosition(reverse ? last/2 : last*3/4, QTextCursor::KeepAnchor);
      page->setTextCursor(distant);
      compare("replace table row selection", "table");
    }
    page->setSideLayout(0, 16);
    editor->loadFile("## 主存与缓存\n\n" + (dma+"\n\n"+prose).repeated(180) + "end", {});
    editor->setPureMarkdownMode(false);
    flush();
    if (projected) {
      // A scroll changes the painted caret bounds without moving its
      // logical endpoints. The next selection has no resident rows.
      page->setTextCursor(QTextCursor(page->document()));
      page->viewpoint().scrollTo(0);
      compare("heading caret", "heading");
      page->viewpoint().scrollTo(33);
      compare("partially visible heading caret", "heading");
      QTextCursor distant(page->document());
      const int last = page->document()->characterCount()-1;
      distant.setPosition(last*64/100);
      distant.setPosition(last*68/100, QTextCursor::KeepAnchor);
      page->setTextCursor(distant);
      compare("replace scrolled caret", "heading");
    } else {
      // An upward fractional-DPR scroll exposes the top of a selected
      // heading. Its background includes the leading above the glyphs.
      page->viewpoint().scrollTo(bar->maximum()*42/100);
      flush();
      QTextCursor backwards(page->document());
      backwards.movePosition(QTextCursor::End);
      backwards.setPosition(0, QTextCursor::KeepAnchor);
      page->setTextCursor(backwards);
      compare("reverse selection", "heading");
      page->viewpoint().scrollTo(qMax(0, bar->value()-87));
      compare("scroll to selected heading", "heading");
    }
  }
  return 0;
}
} // namespace right_selection_probe
