#include "tests/probe.h"
#include "tests/viewportpixels.h"
#include <QtTest/QTest>
#include <iostream>

namespace inline_exit_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    std::cerr << "FAIL " << reason << '\n';
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir tmp;
  dataDirectory() = tmp.path();
  preferences().setValue("fontSize", 14);
  {
    QMainWindow legacy;
    for (auto name : {"standardToolbar", "insertToolbar", "zoomToolbar", "formatToolbar",
                      "tableToolbar", "codeToolbar", "inlineToolbar", "formulaToolbar"}) {
      if (QString(name) == "formatToolbar")
        legacy.addToolBarBreak();
      auto *bar = legacy.addToolBar(name);
      bar->setObjectName(name);
      bar->addAction("command");
    }
    legacy.resize(1250, 760);
    legacy.show();
    app.processEvents();
    preferences().setValue("toolbars", legacy.saveState());
  }
  NotebookWindow notebook(tmp.path());
  check(notebook.start(), "startup");
  notebook.resize(1250, 760);
  notebook.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : notebook.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(notebook.findChild<QTextEdit *>());
  auto *toolbar = notebook.findChild<QToolBar *>("inlineToolGroup");
  check(page && toolbar && ed, "controls");
  auto trigger = [&](const QString &name) {
    const auto actions = name == "转为正文" ? toolbar->actions() : notebook.findChildren<QAction *>();
    for (auto *action : actions)
      if (action->text() == name && action->isEnabled()) {
        action->trigger();
        app.processEvents();
        return;
      }
    std::cerr << "missing " << name.toStdString() << '\n';
    std::exit(2);
  };
  auto load = [&](const QString &source) {
    ed->load(source, "");
    app.processEvents();
  };
  load("执行 `count++`，再执行 `count--`。");
  page->selectAll();
  app.processEvents();
  auto *formats = notebook.findChild<QToolBar *>("formatToolbar");
  check(formats && toolbar->isVisible() && formats->width() == notebook.width(),
        "selecting inline code keeps the full format row after restoring an old layout");
  for (auto *group : formats->findChildren<QToolBar *>())
    check(notebook.toolBarArea(group) == Qt::NoToolBarArea, "embedded controls never dock independently");
  load("正文");
  notebook.resize(2200, 760);
  auto settle = [&] {
    app.processEvents();
    app.processEvents();
  };
  settle();
  const auto offset = page->viewpoint().offset();
  QToolButton *brush = nullptr;
  for (auto *button : formats->findChildren<QToolButton *>(Qt::FindDirectChildrenOnly))
    if (button->toolTip() == "格式刷")
      brush = button;
  check(brush && brush->isVisible(), "format painter visible");
  auto checkLabel = [&](QWidget *label) {
    const auto center = [formats](QWidget *w) {
      return w->mapTo(formats, QPoint(0, w->height() / 2)).y();
    };
    if (center(label) != center(brush) || label->fontMetrics().ascent() != brush->fontMetrics().ascent())
      qFatal("context text misaligned: center %d vs brush %d, ascent %d vs %d",
             center(label), center(brush), label->fontMetrics().ascent(), brush->fontMetrics().ascent());
  };
  for (auto name : {"inlineToolGroup", "codeToolGroup", "tableToolGroup", "formulaToolGroup"}) {
    auto *group = dynamic_cast<ContextToolBar *>(formats->findChild<QToolBar *>(name));
    check(group && !group->isVisible(), "context initially hidden");
    for (bool active : {true, false}) {
      group->setActive(active);
      settle();
      check(group->isVisible() == active, "context visibility");
      check(page->viewpoint().offset() == offset, "context activation does not scroll the document");
      if (active) {
        const auto shots = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
        if (!shots.isEmpty())
          formats->grab().save(QDir(shots).filePath(QString("%1-%2.png").arg(name).arg(formats->devicePixelRatioF())));
        for (auto *action : group->actions()) {
          auto *control = group->widgetForAction(action);
          check(control && control->isVisible() && group->rect().contains(control->geometry()),
                "context controls fit the original row");
          if (auto *button = qobject_cast<QToolButton *>(control)) {
            if (button->toolButtonStyle() == Qt::ToolButtonTextOnly)
              checkLabel(button);
          }
        }
        if (group->objectName() == "formulaToolGroup") {
          auto *options = group->findChild<QWidget *>("formulaOptions");
          check(options && options->isVisible(), "formula options visible in their context group");
          const auto fields = options->findChildren<QWidget *>(Qt::FindDirectChildrenOnly);
          check(!fields.isEmpty(), "formula options contain fields");
          for (auto *field : fields) checkLabel(field);
        }
      }
    }
  }
  notebook.resize(1250, 760);
  settle();
  // Changing context must preserve both the viewport on screen and the
  // pixels inside it, including when the format row is nearly full.
  load("正文开始 `assets/图.png` 正文结束\n\n位置参照 Reference 123");
  settle();
  auto *viewport = page->viewport();
  const auto reference = page->document()->find("位置参照");
  check(!reference.isNull(), "reference paragraph");
  auto sample = [&] {
    const auto line = page->cursorRect(reference);
    return viewportPixels(viewport, {4., qreal(line.top()), viewport->width()-8., qreal(line.height())});
  };
  const auto line = page->cursorRect(reference);
  const auto ink = sample();
  const auto origin = viewport->mapTo(&notebook, QPoint());
  check(viewport->rect().contains(line) && !ink.isNull(), "visible reference");
  for (auto text : {"assets", "正文结束", "图.png", "正文开始"}) {
    auto hit = page->document()->find(text);
    check(!hit.isNull(), "click target");
    hit.setPosition(hit.selectionStart() + 1);
    QTest::mouseClick(viewport, Qt::LeftButton, {}, page->cursorRect(hit).center());
    settle();
    check(toolbar->isVisible() == hit.charFormat().fontFixedPitch(), "context follows click");
    check(viewport->mapTo(&notebook, QPoint()) == origin, "context moved the viewport");
    check(page->cursorRect(reference) == line && sample() == ink, "stable text within viewport");
  }
  // A sibling can leave the native window showing an arrow while the
  // viewport still reports an I-beam. Move within the same widget so no
  // Enter event can repair the window for us.
  const auto point = viewport->mapTo(&notebook, line.center());
  auto *handle = notebook.windowHandle();
  // A non-interactive Windows desktop receives no physical window entry.
  QEnterEvent enter(point, point, handle->mapToGlobal(point));
  QApplication::sendEvent(handle, &enter);
  QTest::mouseMove(handle, point);
  check(viewport->underMouse() && viewport->cursor().shape() == Qt::IBeamCursor, "body hover");
  handle->setCursor(Qt::ArrowCursor);
  QTest::mouseMove(handle, point + QPoint(2, 0));
  check(handle->cursor().shape() == Qt::IBeamCursor, "window kept arrow over text");
  handle->setCursor(Qt::ArrowCursor);
  QTest::keyClick(page, Qt::Key_Right);
  check(handle->cursor().shape() == Qt::IBeamCursor, "window kept arrow while editing");
  // Entry may be the last pointer event. A direct move can also arrive
  // before Qt has updated the viewport's underMouse flag.
  page->setTextCursor(reference);
  const auto local = line.center();
  auto hover = [&](QEvent::Type type) {
    handle->setCursor(Qt::SplitHCursor);
    const auto global = viewport->mapToGlobal(local);
    if (type == QEvent::Enter) {
      QEnterEvent entry(local, point, global);
      QApplication::sendEvent(viewport, &entry);
    } else {
      QMouseEvent move(type, local, point, global, Qt::NoButton, Qt::NoButton, {});
      QApplication::sendEvent(viewport, &move);
    }
    return handle->cursor().shape() == Qt::IBeamCursor;
  };
  QEvent left(QEvent::Leave);
  QApplication::sendEvent(viewport, &left);
  check(hover(QEvent::MouseMove), "text move depended on a preceding enter");
  check(hover(QEvent::Enter), "text entry depended on a subsequent move");
  QWidget overlay(viewport);
  overlay.setGeometry(QRect(local, QSize(12, 12)));
  overlay.setCursor(Qt::PointingHandCursor);
  overlay.show();
  check(!hover(QEvent::Enter), "parent viewport overrode an overlay pointer");
  overlay.hide();
  check(hover(QEvent::MouseMove), "text pointer did not recover after overlay");
  check(page->textCursor() == reference, "hover changed selection");
  auto typeBody = [&] {
    QInputMethodEvent ime;
    ime.setCommitString("正文");
    QApplication::sendEvent(page, &ime);
    QTest::keyClicks(page, "body");
    app.processEvents();
    const auto body = page->document()->find("正文body");
    check(!body.isNull() && !body.charFormat().fontFixedPitch() &&
              !body.charFormat().hasProperty(MonoMeta::Cjk) &&
              !body.charFormat().hasProperty(MonoMeta::Family), "plain input after exit");
  };
  for (int mode = 0; mode < 5; ++mode) {
    load("`abc`");
    if (mode == 0)
      page->selectAll();
    else
      page->moveCursor(mode == 1 ? QTextCursor::NextCharacter : QTextCursor::End);
    if (mode < 2)
      trigger("退出行内代码");
    else if (mode == 2)
      trigger("行内代码");
    else
      QTest::keyClick(page, Qt::Key_Return, mode == 3 ? Qt::NoModifier : Qt::ShiftModifier);
    typeBody();
    check(page->document()->find("abc").charFormat().fontFixedPitch() &&
              Markdown::write(page->document(), true).contains("`abc`"), "exit preserves code");
    if (mode == 3)
      check(page->document()->blockCount() == 2, "single paragraph break");
  }
  load("`abc中文def`");
  page->moveCursor(QTextCursor::NextCharacter);
  trigger("转为正文");
  check(Formatting::inlineCodeRanges(page->document()->begin()).isEmpty() &&
            page->toPlainText() == "abc中文def", "convert whole code including CJK runs");
  page->undoWithCursor();
  check(page->document()->find("中文").charFormat().fontFixedPitch(), "undo conversion");
  load("`abcd`");
  auto c = page->textCursor();
  c.setPosition(2);
  page->setTextCursor(c);
  QTest::keyClick(page, Qt::Key_Return);
  typeBody();
  check(page->document()->find("ab").charFormat().fontFixedPitch() &&
            page->document()->find("cd").charFormat().fontFixedPitch(),
        "break inside code preserves both halves");
  load("`abc`");
  page->selectAll();
  QTest::keyClick(page, Qt::Key_Backspace);
  typeBody();
  load("`abc中文` end\n\n```cpp\nabc\n```\n");
  auto shaded = [&](bool inlineOn, bool blockOn) {
    auto *doc = page->document();
    const auto first = doc->begin();
    const auto block = doc->lastBlock();
    page->moveCursor(QTextCursor::End);
    page->clearFocus();
    app.processEvents();
    auto shot = page->viewport()->grab().toImage();
    const auto dpr = shot.devicePixelRatio();
    for (auto b : {first, block}) {
      const auto box = page->cursorRect(QTextCursor(b));
      int pixels = 0;
      for (int y = qRound(box.top() * dpr); y < qRound((box.bottom() + 1) * dpr); ++y)
        for (int x = qRound(box.left() * dpr); x < qRound((box.left() + 25) * dpr); ++x)
          pixels += shot.pixelColor(x, y) == QColor("#edf1f6");
      check((pixels > 40 * dpr * dpr) == (b == first ? inlineOn : blockOn), "independent shading pixels");
    }
    const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
    if (!dir.isEmpty())
      shot.save(QDir(dir).filePath(QString("shading-%1-%2.png").arg(inlineOn).arg(blockOn)));
  };
  shaded(true,false);
  const auto plain = Markdown::write(page->document());
  const auto rich = RichDocument::write(page->document());
  trigger("代码底纹");
  shaded(false,false);
  trigger("代码块底纹");
  shaded(false,true);
  check(!preferences().value("codeShading", true).toBool() &&
            preferences().value("codeBlockShading", false).toBool() &&
            Markdown::write(page->document()) == plain && RichDocument::write(page->document()) == rich &&
            !page->history.canUndo(), "global preference is not content or history");
  load("`next`\n\n```\nnext\n```");
  shaded(false,true);
  trigger("代码底纹");
  shaded(true,true);
  trigger("代码块底纹");
  shaded(true,false);
  // Resolve scripts before applying a conversion. Looking only at
  // FontFixedPitch misses an entire row rendered in the first family.
  preferences().setValue("fontQueue", QStringList{"DejaVu Serif"});
  preferences().setValue("englishFontOverride", QString("DejaVu Sans"));
  auto resolved = [&] {
    for (const auto &part : QStringList{"中","western","文","abc"}) {
      auto text = page->document()->find(part);
      const auto fmt = text.charFormat();
      const auto expected = Formatting::isWesternCharacter(part.front()) ? "DejaVu Sans" : "DejaVu Serif";
      if (!text.hasSelection() || fmt.fontFixedPitch() || !FontMeta::inheritedFamily(fmt) ||
          fmt.fontFamilies().toStringList().value(0)!=expected) {
        qWarning()<<part<<expected<<fmt.fontFamilies()<<fmt.fontFixedPitch()<<page->toPlainText();
        check(false,"missing inherited script font after conversion");
      }
    }
  };
  for (bool block : {true,false}) {
    const QString raw = block ? "```cpp\n中western\n文abc\n```" : "`中western文abc`";
    load(raw);
    page->moveCursor(QTextCursor::NextCharacter);
    trigger(block ? "代码块" : "转为正文");
    resolved();
    page->undoWithCursor();
    check(block ? Markdown::code(page->document()->begin())
                : !Formatting::inlineCodeRanges(page->document()->begin()).isEmpty(), "undo code conversion");
    page->redoWithCursor();
    resolved();
    const auto saved = ed->currentMarkdown();
    check(!saved.contains("font-family"),"inherited script fonts became authored CSS");
    load(saved);
    resolved();
  }
  return 0;
}
} // namespace inline_exit_probe
