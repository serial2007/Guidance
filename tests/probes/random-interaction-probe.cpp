#include "tests/probe.h"
#include <QtTest/QTest>

namespace random_interaction_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root, otherRoot;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("autoSave", true);
  preferences().setValue("pureMarkdown", false);
  const auto seed = qEnvironmentVariable("GUIDANCE_SEED", "48371").toUInt();
  const int steps = qEnvironmentVariable("GUIDANCE_STEPS", "80").toInt();
  QRandomGenerator random(seed);
  fprintf(stderr, "seed=%u steps=%d scale=%s\n", seed, steps, qgetenv("QT_SCALE_FACTOR").constData());
  auto check = [](bool ok, const char *message) {
    if (!ok) {
      fprintf(stderr, "FAIL %s\n", message);
      std::exit(1);
    }
  };
  check(steps > 0 && root.isValid() && otherRoot.isValid(), "test configuration");
  QTimer guard;
  QObject::connect(&guard, &QTimer::timeout, [&] {
    check(!QApplication::activeModalWidget(), "unexpected modal dialog");
  });
  guard.start(100);
  NotebookWindow window(root.path()), other(otherRoot.path());
  check(window.start() && other.start(), "open two notebooks");
  other.show();
  window.resize(1760, 850);
  window.show();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = dynamic_cast<MarkdownSourceEdit *>(window.findChild<QMarkdownTextEdit *>());
  auto *second = other.findChild<QTextEdit *>();
  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  auto *mode = window.menuBar()->cornerWidget()->findChild<QToolButton *>("paintMode");
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  QTimer *autosave = nullptr;
  for (auto *timer : window.findChildren<QTimer *>())
    if (timer->isActive() && !timer->isSingleShot() && timer->interval() == 300000)
      autosave = timer;
  check(editor && bar && mode && autosave, "window controls");
  auto activate = [&](NotebookWindow &target, QWidget *view) {
    target.activateWindow();
    view->setFocus();
    check(QTest::qWaitFor([&] { return view->hasFocus(); }), "switch focus");
  };
  activate(window, page);
  const QString text = "测试alpha中间beta末尾";
  const QString title = "课程讲义第26页";
  const QString href = "讲义%20A.pdf#page=26";
  editor->load("## 标题\n\n" + text + "\n\n[" + title + "](" + href + ")\n\n"
               "> 引用段落\n\n- [ ] 任务\n\n```\na\tb\n```\n\n" + QString("正文\n\n").repeated(45), {});
  page->moveCursor(QTextCursor::End);
  QTest::keyClicks(page, "end");
  editor->fileActions().save->trigger();
  const auto original = page->toPlainText();
  int opened = 0;
  editor->activateLink = [&](const QString &link) {
    check(link == href, "wrong link target");
    ++opened;
  };
  auto point = [&](auto *edit, const QString &label, int offset) {
    auto c = edit->document()->find(label);
    check(!c.isNull(), "missing target");
    c.setPosition(c.selectionStart() + offset);
    auto pos = edit->cursorRect(c).center();
    if (!edit->viewport()->rect().contains(pos)) {
      fprintf(stderr, "offscreen %s position=%d,%d viewport=%dx%d scroll=%d,%d\n",
              qPrintable(label), pos.x(), pos.y(), edit->viewport()->width(), edit->viewport()->height(),
              edit->horizontalScrollBar()->value(), edit->verticalScrollBar()->value());
      // Long source lines can leave the horizontal scroll offset at the old
      // caret. Reveal the target before pressing without changing selection.
      check(!QApplication::mouseButtons(), "target moved during gesture");
      auto *h = edit->horizontalScrollBar();
      edit->viewpoint().scrollAcross(h->value() + pos.x() - edit->viewport()->width() / 2);
      pos = edit->cursorRect(c).center();
    }
    check(edit->viewport()->rect().contains(pos), "target outside view");
    if (c.document() == page->document()) {
      const auto &viewpoint = static_cast<WritingPage *>(page)->viewpoint();
      if (viewpoint.windowed()) {
        check(!viewpoint.caret(c).isEmpty(), "target missing from window after view change");
        check(viewpoint.hit(pos).position() == c.position(), "caret and hit target diverged");
      }
    }
    return pos;
  };
  auto arm = [&](const QString &name) {
    page->moveCursor(QTextCursor::Start);
    for (auto *action : bar->actions()) {
      if (action->text() != name)
        continue;
      auto *tool = bar->widgetForAction(action);
      check(tool && tool->isVisible() && tool->isEnabled(), "format tool unavailable");
      const QPoint pos(8, tool->height() / 2);
      QTest::mouseClick(tool, Qt::LeftButton, {}, pos);
      QTest::mouseDClick(tool, Qt::LeftButton, {}, pos);
      QTest::mouseRelease(tool, Qt::LeftButton, {}, pos);
      app.processEvents();
      check(mode->isVisible() && mode->text() == name, "failed to lock format");
      return;
    }
    check(false, "missing format tool");
  };
  const QStringList styles{"高亮", "文字颜色", "加粗", "斜体", "删除线", "下划线"};
  auto flags = [](const QTextCharFormat &f) {
    return int(f.background().style() != Qt::NoBrush) |
           (int(f.foreground().style() != Qt::NoBrush) << 1) |
           (int(f.fontWeight() >= QFont::Bold) << 2) | (int(f.fontItalic()) << 3) |
           (int(f.fontStrikeOut()) << 4) | (int(f.fontUnderline()) << 5);
  };
  QList<int> expected(text.size(), 0);
  using Marker = QTextBlockFormat::MarkerType;
  bool checked = false;
  auto verify = [&] {
    if (page->toPlainText() != original)
      qWarning() << "expected" << original.left(180) << "got" << page->toPlainText().left(180);
    check(page->toPlainText() == original, "text changed unexpectedly");
    check(page->document()->find("任务").blockFormat().marker() ==
              (checked ? Marker::Checked : Marker::Unchecked), "task state diverged");
    auto c = page->document()->find(text);
    const int start = c.selectionStart();
    for (int j = 0; j < text.size(); ++j) {
      c.setPosition(start + j);
      c.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      const int actual = flags(c.charFormat());
      if (actual != expected[j]) {
        fprintf(stderr, "character %d: got %d expected %d\n", j, actual, expected[j]);
        check(false, "character formatting diverged");
      }
    }
  };
  int style = 0;
  arm(styles[style]);
  // Repeated entries weight the random draw, not the coverage denominator.
  const QStringList operations{"drag", "drag", "drag", "drag", "focus", "focus",
                               "arm", "zoom", "scroll", "history", "source", "readonly",
                               "link", "task", "cancel", "lateCtrl"};
  QStringList trace;
  for (int i = 0; i < steps; ++i) {
    const auto op = random.bounded(int(operations.size()));
    trace.append(operations[op]);
    fprintf(stderr, "%d: ", i);
    auto *view = page->viewport();
    if (op < 4) {
      int a = random.bounded(int(text.size() - 1));
      int b = random.bounded(a + 2, int(text.size()) + 1);
      const int bit = 1 << style;
      bool remove = true;
      for (int j = a; j < b; ++j)
        remove &= bool(expected[j] & bit);
      for (int j = a; j < b; ++j)
        expected[j] = remove ? expected[j] & ~bit : expected[j] | bit;
      if (random.bounded(2))
        std::swap(a, b);
      fprintf(stderr, "drag %d -> %d %s\n", a, b, qPrintable(styles[style]));
      page->viewpoint().scrollTo(0);
      const auto from = point(page, text, a), to = point(page, text, b);
      QTest::mousePress(view, Qt::LeftButton, {}, from);
      QTest::mouseMove(view, (from + to) / 2);
      QTest::mouseMove(view, to);
      QTest::mouseRelease(view, Qt::LeftButton, {}, to);
      check(page->textCursor().selectedText() == text.mid(qMin(a, b), qAbs(a - b)), "drag range");
    } else if (op < 6) {
      const bool hide = random.bounded(2);
      fprintf(stderr, "other window, background autosave, hide=%d\n", hide);
      const auto before = editor->viewPosition();
      activate(other, second);
      if (hide)
        window.hide();
      QTest::keyClicks(second, "work");
      QTest::keyClick(second, Qt::Key_Escape);
      QMetaObject::invokeMethod(autosave, "timeout");
      app.processEvents();
      if (hide)
        window.show();
      activate(window, page);
      check(editor->viewPosition().sameView(before), "background work moved selection or scroll");
    } else if (op == 6) {
      style = random.bounded(int(styles.size()));
      fprintf(stderr, "arm %s\n", qPrintable(styles[style]));
      arm(styles[style]);
    } else if (op == 7) {
      const int zoom = 75 + 25 * random.bounded(6);
      fprintf(stderr, "zoom %d\n", zoom);
      auto *field = window.findChild<QLineEdit *>("zoomPercent");
      QTest::mouseDClick(field, Qt::LeftButton);
      QTest::keyClicks(field, QString::number(zoom));
      QTest::keyClick(field, Qt::Key_Return);
      check(field->text() == QString::number(zoom) + "%", "zoom");
    } else if (op == 8) {
      fprintf(stderr, "scroll and resize\n");
      window.resize(random.bounded(1580, 1960), random.bounded(645, 1040));
      auto *scroll = page->verticalScrollBar();
      page->viewpoint().scrollTo(random.bounded(scroll->maximum() + 1));
    } else if (op == 9) {
      fprintf(stderr, "tab, undo, redo, undo\n");
      auto c = page->document()->find(text);
      c.setPosition(c.selectionStart() + random.bounded(1, int(text.size())));
      page->setTextCursor(c);
      // A windowed edit zooms the projection. Reapplying document zoom
      // during undo can invalidate all target rectangles before the next gesture.
      const auto &viewpoint = static_cast<WritingPage *>(page)->viewpoint();
      const bool windowed = viewpoint.windowed();
      const auto zoom = viewpoint.displayZoom();
      const auto logicalZoom = ZoomMeta::factor(page->document());
      auto checkZoom = [&] {
        if (windowed) {
          check(viewpoint.windowed() && qFuzzyCompare(viewpoint.displayZoom(), zoom),
                "history changed projection zoom");
          check(qFuzzyCompare(ZoomMeta::factor(page->document()), logicalZoom),
                "history zoomed logical document");
        }
      };
      const auto after = original.left(c.position()) + '\t' + original.mid(c.position());
      QTest::keyClick(page, Qt::Key_Tab);
      check(page->toPlainText() == after, "tab");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      checkZoom();
      verify();
      QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
      checkZoom();
      check(page->toPlainText() == after, "redo tab");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      checkZoom();
    } else if (op == 13) {
      const bool cancel = random.bounded(2);
      const bool undo = !cancel && random.bounded(2);
      fprintf(stderr, "task cancel=%d undo=%d\n", cancel, undo);
      page->setTextCursor(page->document()->find(text));
      page->viewpoint().scrollTo(0);
      const auto box = point(page, "任务", 0) - QPoint(10, 0);
      QTest::mousePress(view, Qt::LeftButton, {}, box);
      QTest::mouseRelease(view, Qt::LeftButton, {}, cancel ? point(page, "任务", 1) : box);
      app.processEvents();
      if (!cancel)
        checked = !checked;
      verify();
      if (undo) {
        QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
        checked = !checked;
      }
    } else {
      const bool interrupted = op >= 14;
      const bool raw = op == 10 || (interrupted && random.bounded(2));
      const bool readOnly = op == 11 || (interrupted && random.bounded(2));
      const bool ctrl = random.bounded(2);
      fprintf(stderr, "link op=%d raw=%d readOnly=%d ctrl=%d\n", op, raw, readOnly, ctrl);
      if (readOnly)
        editor->fileActions().readOnly->trigger();
      if (raw)
        editor->showSource(true);
      app.processEvents();
      check(editor->isReadOnly() == readOnly && editor->inSource() == raw, "link view mode");
      auto click = [&](auto *edit) {
        // The source can contain style delimiters inside the formatted text.
        const QString old = raw ? QString("标题") : text;
        const auto &label = raw && edit->document()->find(title).isNull() ? href : title;
        const auto selection = edit->document()->find(interrupted ? old : label);
        check(!selection.isNull(), "missing selection target");
        edit->setTextCursor(selection);
        edit->viewpoint().scrollTo(0);
        const auto pos = point(edit, label, random.bounded(1, int(title.size())));
        if (raw && static_cast<MarkdownSourceEdit *>(source)->linkAt(pos).href != href) {
          fprintf(stderr, "%s\n", qPrintable(source->toPlainText().left(500)));
          check(false, "source link target changed");
        }
        const int before = opened;
        if (op == 14) {
          QTest::mousePress(edit->viewport(), Qt::LeftButton, Qt::ControlModifier, pos);
          QTest::mouseRelease(edit->viewport(), Qt::LeftButton, ctrl ? Qt::ControlModifier : Qt::NoModifier,
                              ctrl ? point(edit, old, 1) : pos);
          check(opened == before && edit->textCursor().selectedText() == old, "cancelled Ctrl-click");
          return;
        }
        if (op == 15) {
          const auto from = point(edit, label, 1), to = point(edit, label, 6);
          QTest::mousePress(edit->viewport(), Qt::LeftButton, {}, ctrl ? from : to);
          QTest::mouseMove(edit->viewport(), (from + to) / 2);
          QTest::mouseMove(edit->viewport(), ctrl ? to : from);
          QTest::mouseRelease(edit->viewport(), Qt::LeftButton, Qt::ControlModifier, ctrl ? to : from);
          check(opened == before, "late Ctrl followed link");
          check(edit->textCursor().hasSelection(), "late Ctrl lost drag selection");
          return;
        }
        QTest::mouseClick(edit->viewport(), Qt::LeftButton, ctrl ? Qt::ControlModifier : Qt::NoModifier, pos);
        check(opened == before + 1, "single link activation");
        if (ctrl)
          check(edit->textCursor().selectedText() == label, "Ctrl-click lost selection");
      };
      if (raw)
        click(source);
      else
        click(page);
      if (readOnly)
        editor->fileActions().readOnly->trigger();
      if (raw)
        editor->showSource(false);
    }
    app.processEvents();
    QCoreApplication::sendPostedEvents(nullptr, QEvent::LayoutRequest);
    check(mode->isVisible() && mode->text() == styles[style], "continuous mode lost");
    check(mode->width() >= mode->sizeHint().width() &&
          mode->parentWidget()->rect().contains(mode->geometry()), "mode label clipped");
    verify();
  }
  editor->fileActions().save->trigger();
  check(window.close() && other.close(), "close");
  NotebookWindow reopened(root.path());
  check(reopened.start(), "reopen");
  page = dynamic_cast<WritingPage *>(reopened.findChild<QTextEdit *>());
  verify();
  fprintf(stderr, "operations=%s\ntrace=%s\n", qPrintable(operations.join(' ')), qPrintable(trace.join(' ')));
  return 0;
}
} // namespace random_interaction_probe
