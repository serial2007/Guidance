#include "tests/probe.h"
#include "tests/testfonts.h"
#include "tests/viewportpixels.h"
#include <QtTest/QTest>

namespace reading_mode_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("reading mode: %s", message);
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir tmp;
  dataDirectory() = tmp.path();
  initializePreferences(preferences());
  TestFonts fonts;
  fonts.apply();
  preferences().setValue("pureMarkdown", false);
  NotebookWindow w(tmp.path());
  check(w.start(), "open");
  w.resize(1380, 860);
  w.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *widget : w.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(w.findChild<QTextEdit *>());
  auto *input = w.findChild<QTextEdit *>("readingEdit");
  auto *manual = w.findChild<QAction *>("createReading");
  auto *automatic = w.findChild<QAction *>("automaticReading");
  auto *mode = w.findChild<QToolButton *>("readingMode");
  auto *autoMode = w.findChild<QToolButton *>("automaticReadingMode");
  auto *size = w.findChild<QComboBox *>("fontSize");
  auto *family = w.findChild<QComboBox *>("fontFamily");
  auto *options = w.findChild<QMenu *>("readingOptions");
  check(page && input && manual && automatic && mode && autoMode && options && size && family, "controls");
  check(options->actions().size() == 2 && options->actions().first()->menu() &&
        options->actions().last()->menu() && !options->actions().contains(automatic), "independent automatic action");
  auto read = [&](QString word) {
    auto c = page->document()->find(word);
    check(!c.isNull(), "base text missing");
    return c.charFormat().stringProperty(Ruby::Reading);
  };
  auto load = [&](QString text) {
    if (automatic->isChecked()) automatic->trigger();
    ed->load(text, {});
    page->moveCursor(QTextCursor::End);
    page->setFocus();
    app.processEvents();
  };
  auto commit = [&](const QString &text) {
    QInputMethodEvent ime;
    ime.setCommitString(text);
    QApplication::sendEvent(page, &ime);
    app.processEvents();
  };
  auto select = [&](QString word) {
    auto found = page->document()->find(word);
    const int start = found.selectionStart(), end = found.selectionEnd();
    found.setPosition(end);
    found.setPosition(start, QTextCursor::KeepAnchor);
    page->setTextCursor(found);
    manual->trigger();
    app.processEvents();
    check(page->textCursor().anchor() == end && page->textCursor().position() == start &&
          page->hasFocus() && !input->isVisible() && !mode->isVisible(), "creation changed body selection or focus");
  };
  auto finish = [&] {
    QTest::keyClick(input, Qt::Key_Escape);
    app.processEvents();
    check(!input->isVisible() && !mode->isVisible(), "escape");
  };
  auto clickReading = [&](QString word) {
    const auto range = page->document()->find(word);
    const auto point = page->viewpoint().readingBounds(range).center() - page->documentOffset();
    QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, point.toPoint());
    app.processEvents();
    check(input->isVisible() && mode->isVisible(), "click existing reading");
  };
  // Compare the composited glyphs, not the rounded child-widget box.
  // Keep the body caret on another line and the draft caret past the sample.
  for (const auto &sound : QStringList{"háng", "きょうごう", "MixかなA"}) {
    const auto source = QStringLiteral("前Aa<ruby>行<rt style=\"color:#dd0000\">%1</rt></ruby>後ABC\n\n末尾").arg(sound);
    load(source);
    const auto base = page->document()->find("行");
    const auto box = page->viewpoint().readingBounds(base).translated(-page->documentOffset());
    auto inkCenter = [&] {
      app.processEvents();
      const auto image = viewportPixels(page->viewport(), box.adjusted(-1, -1, -2, 1));
      QPointF moment;
      qreal weight = 0;
      for (int y = 0; y < image.height(); ++y)
        for (int x = 0; x < image.width(); ++x) {
          const auto rgb = image.pixel(x, y);
          const int ink = qMax(0, qRed(rgb) - qGreen(rgb));
          moment += QPointF(x, y) * ink;
          weight += ink;
        }
      check(weight > 0, "no reading ink in viewport");
      return moment / weight;
    };
    const auto initial = inkCenter();
    clickReading("行");
    QTest::keyClick(input, Qt::Key_End);
    check(QLineF(initial, inkCenter()).length() < 0.25, "opening editor shifted reading ink");
    for (const auto &draft : QStringList{"a", "abc", ""}) {
      QInputMethodEvent preedit(draft, {});
      QApplication::sendEvent(input, &preedit);
      const auto current = inkCenter();
      const auto *layout = input->document()->begin().layout();
      check(layout->preeditAreaText() == draft && input->toPlainText() == sound &&
            layout->lineCount() == 1, "reading preedit wrapped or changed the draft");
      check(QLineF(initial, current).length() < 0.25, "reading preedit shifted existing ink");
    }
    finish();
    check(QLineF(initial, inkCenter()).length() < 0.25 && ed->currentMarkdown() == source,
          "closing editor shifted or rewrote reading");
  }
  load("日本語を競合と学校で ABC123");
  select(page->toPlainText());
  clickReading("日");
  check(input->isVisible() && mode->isVisible() && input->toPlainText() == "に", "per-kanji first editor");
  check(input->font().families().first() == fonts.primary, "kana inherits primary");
  check(read("本") == "ほん" && read("語") == "ご" && read("競") == "きょう" && read("合") == "ごう" &&
        read("学") == "がっ" && read("校") == "こう", "Japanese dictionary");
  check(read("を").isEmpty() && read("ABC").isEmpty() && read("123").isEmpty(), "default Han filter");
  QTest::keyClick(input, Qt::Key_Tab);
  check(input->toPlainText() == "ほん", "tab to next syllable");
  const auto before = page->cursorRect(page->document()->find("校")).x();
  input->selectAll();
  QTest::keyClicks(input, "longlonglonglong");
  check(page->cursorRect(page->document()->find("校")).x() > before, "live width");
  size->activated(size->findText("24"));
  check(qAbs(input->font().pointSizeF() - 24) < .01, "live toolbar size");
  finish();
  const auto md = ed->currentMarkdown();
  if (!md.contains("font-size:24pt") || !md.contains("longlonglonglong"))
    qFatal("not saved: %s", qPrintable(md));
  load("银行");
  preferences().setValue("ruby/language","zh");
  select("行");
  check(read("行") == "háng" && read("银").isEmpty(), "outside context");
  clickReading("行");
  const auto inherited = fonts.primary + "+" + fonts.latin;
  check(input->font().families().first() == fonts.latin && family->currentText() == inherited,
        "pinyin uses Latin override and toolbar reports full choice");
  family->setFocus();
  app.processEvents();
  check(family->currentText() == "<默认>", "reading font source");
  input->setFocus();
  app.processEvents();
  check(input->isVisible() && family->currentText() == inherited, "inspecting font must not end editing");
  finish();
  const auto saved = ed->currentMarkdown();
  check(saved.contains("<rt>háng</rt>") && !saved.contains("font-family"), "inherited family serialized");
  load(saved);
  auto face = [&] { return Ruby::readingFace(page->document()->find("行").charFormat(), page->document()); };
  check(face().font.families().first() == fonts.latin && face().inherited, "pinyin on reopen");
  clickReading("行");
  {
    const auto body = page->toPlainText();
    const auto prior = page->textCursor();
    QAction *all = nullptr;
    for (auto *action : w.findChildren<QAction *>())
      if (action->text() == "全选" && !action->menu()) { all = action; break; }
    check(all && all->isEnabled(), "reading select all action");
    for (bool menu : {false, true}) {
      QTest::keyClick(input, Qt::Key_End);
      if (menu) all->trigger();
      else QTest::keyClick(input, Qt::Key_A, Qt::ControlModifier);
      app.processEvents();
      check(input->hasFocus() && input->isVisible() &&
            input->textCursor().selectedText() == input->toPlainText() &&
            page->textCursor().position() == prior.position() && page->textCursor().anchor() == prior.anchor(),
            menu ? "menu selected the body while editing a reading" : "keyboard selected the wrong reading");
    }
    QTest::keyClicks(QApplication::focusWidget(), "test");
    check(input->toPlainText() == "test" && page->toPlainText() == body, "reading replacement overwrote body");
  }
  input->setPlainText("行hángが");
  check(!input->document()->begin().layout()->formats().isEmpty(), "mixed script live runs");
  finish();
  check(face().runs.size() == 1 && face().runs.first().start == 1 && face().runs.first().length == 4 &&
        face().runs.first().format.fontFamilies().toStringList().first() == fonts.latin, "mixed script reading");
  clickReading("行");
  input->setPlainText("háng");
  family->activated(family->findText(fonts.latin));
  finish();
  check(!face().inherited, "explicit family equal to resolved family");
  preferences().setValue("englishFontOverride", fonts.otherLatin);
  check(face().font.families().first() == fonts.latin, "explicit family changed with preference");
  clickReading("行");
  family->activated(0);
  finish();
  check(face().inherited && face().font.families().first() == fonts.otherLatin, "reset restores inheritance");
  fonts.apply();
  const QString original = "前<ruby>重<rt>旧音</rt></ruby>庆银行后";
  load(original);
  auto region = page->document()->find("重庆银行");
  page->setTextCursor(region);
  QMenu context;
  page->readingMenu(context, {});
  auto *submenu = context.actions().value(0) ? context.actions().first()->menu() : nullptr;
  check(submenu && submenu->title() == "注音", "reading context submenu");
  submenu->actions().first()->trigger();
  app.processEvents();
  check(!input->isVisible() && page->hasFocus() && page->textCursor() == region &&
        read("重") == "chóng" && read("行") == "háng", "regeneration moved cursor");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  app.processEvents();
  check(!input->isVisible() && !mode->isVisible() && !page->history.canUndo() &&
        ed->currentMarkdown() == original && !page->textCursor().hasSelection(),
        "undo generation restores old reading without selection");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier | Qt::ShiftModifier);
  check(read("重") == "chóng" && read("行") == "háng" && !input->isVisible(), "redo generation");
  clickReading("行");
  input->selectAll();
  QTest::keyClicks(input, "manual");
  QTest::keyClick(input, Qt::Key_Z, Qt::ControlModifier);
  check(input->isVisible() && input->toPlainText() == "háng" && read("重") == "chóng", "local draft undo");
  finish();
  options->actions().last()->menu()->actions().first()->trigger();
  load("「自动注音」");
  select("自动注音");
  check(read("自") == "zì" && read("动") == "dòng" && read("注") == "zhù" && read("音") == "yīn",
        "unchanged variants must not switch Chinese to Japanese");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  app.processEvents();
  auto verifyPlain = [&] {
    check(page->toPlainText() == "「自动注音」" && read("动").isEmpty() && !input->isVisible(),
          "undo generated readings leaves base");
    for (const auto &range : page->document()->begin().layout()->formats())
      check(!range.format.hasProperty(Ruby::Padding), "invisible tracked glyph after undo");
  };
  verifyPlain();
  QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
  check(read("动") == "dòng", "redo auto reading");
  QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
  verifyPlain();
  load("競合");
  select("競合");
  check(read("競") == "きょう" && read("合") == "ごう", "Japanese orthographic hint");
  load("日本語の银行で競合");
  select(page->toPlainText());
  check(read("本") == "ほん" && read("银") == "yín" && read("行") == "háng" &&
        read("競") == "きょう" && read("合") == "ごう", "word-level language in a mixed sentence");
  load("東京重庆银行競合");
  select(page->toPlainText());
  check(read("東") == "とう" && read("重") == "chóng" && read("庆") == "qìng" &&
        read("行") == "háng" && read("競") == "きょう", "adjacent Chinese and Japanese words");
  load("日本語の银行で");
  select("行");
  check(read("行") == "háng" && read("银").isEmpty(), "word evidence outside selection");
  load("");
  automatic->trigger();
  commit("日本の米国");
  check(read("米") == "べい", "Japanese compound before deletion");
  QTest::keyClick(page, Qt::Key_Backspace);
  check(page->toPlainText() == "日本の米" && read("米") == "こめ",
        "Japanese compound did not release the standalone noun");
  load("日本語の");
  automatic->trigger();
  commit("重");
  commit("庆");
  check(read("重") == "chóng" && read("庆") == "qìng", "typed simplified character revises whole word");
  load("今日は");
  automatic->trigger();
  QMimeData mixed;
  mixed.setText("重庆银行で競合");
  page->pasteMime(&mixed, PasteMode::Plain);
  check(read("重") == "chóng" && read("行") == "háng" && read("競") == "きょう",
        "pasted mixed language words");
  load("日本語の学校　");
  select("学校");
  check(read("学") == "がっ" && read("校") == "こう" && read("本").isEmpty(),
        "shared characters follow Japanese context outside selection");
  options->actions().last()->menu()->actions().at(1)->trigger();
  load("日本語の学校");
  select("学校");
  check(read("学") == "xué" && read("校") == "xiào", "explicit language overrides context");
  // A long reading expands the cell. The body decoration must cover that
  // entire advance, even when the glyph is painted separately from the line.
  auto checkRule = [&](const QString &word) {
    const auto image = page->viewport()->grab().toImage();
    const auto c = page->document()->find(word);
    check(!c.isNull(), "decorated base missing");
    const auto b = c.block();
    const auto origin = page->document()->documentLayout()->blockBoundingRect(b).topLeft() - page->documentOffset();
    const int start = c.selectionStart() - b.position();
    const auto line = b.layout()->lineForTextPosition(start);
    const auto scale = image.devicePixelRatio();
    const int margin = qFloor((origin.x() + line.cursorToX(0)) * scale);
    const int left = qRound((origin.x() + line.cursorToX(start)) * scale);
    const int right = qRound((origin.x() + line.cursorToX(start + word.size())) * scale);
    int top = qRound((origin.y() + line.y()) * scale);
    // An overline can sit above the ascent. Include the actual stroke
    // in the scan without counting ink from an unrelated annotation.
    const auto format = page->viewpoint().displayFormat(c);
    if (format.fontOverline()) {
      const QFontMetricsF metrics(format.font().resolve(page->viewpoint().displayFont()), page->viewport());
      const auto baseline = origin.y() + line.y() + line.ascent();
      top = qMin(top, qFloor((baseline - metrics.overlinePos() - metrics.lineWidth() / 2) * scale));
    }
    const int bottom = qRound((origin.y() + line.y() + line.height()) * scale);
    check(left >= 0 && right > left && right <= image.width() && top >= 0 && bottom <= image.height(),
          "decoration outside viewport");
    int longest = 0;
    for (int y = top; y < bottom; ++y) {
      for (int x = 0; x < margin - 2; ++x)
        check(qGray(image.pixel(x, y)) >= 160, "stray decoration in the left margin");
      int ink = 0;
      for (int x = left; x < right; ++x)
        ink += qGray(image.pixel(x, y)) < 160;
      longest = qMax(longest, ink);
    }
    check(longest >= right - left - 2, "broken decoration across a padded reading");
  };
  load("");
  automatic->trigger();
  page->setFontPointSize(32);
  page->setFontWeight(QFont::Bold);
  page->setFontItalic(true);
  page->setFontUnderline(true);
  for (const auto &part : QStringList{"日差", "しは", "強", "いは"})
    commit(part);
  check(read("強") == "qiáng" && page->document()->find("強").charFormat().fontUnderline(),
        "automatic reading changed the typed underline");
  checkRule("強");
  for (const auto &rule : QStringList{"underline", "line-through", "overline"}) {
    const auto body = QString("<span data-guidance-block style=\"text-align:center\"></span>"
                              "<span style=\"font-size:24pt;text-decoration:%1\">"
                              "前<ruby>字<rt>long reading</rt></ruby>後</span>").arg(rule);
    load(body);
    for (int delta : {6, -8, 2}) {
      auto *view = page->viewport();
      const auto pos = view->rect().center();
      QWheelEvent wheel(pos, view->mapToGlobal(pos), {}, QPoint(0, delta * 120),
                        Qt::NoButton, Qt::ControlModifier, Qt::NoScrollPhase, false);
      const auto zoom = page->viewpoint().displayZoom();
      QApplication::sendEvent(view, &wheel);
      app.processEvents();
      check(page->viewpoint().displayZoom() != zoom, "zoom ignored");
      checkRule("字");
    }
    check(ed->currentMarkdown() == body && !page->history.canUndo(), "painting rewrote decorated text");
  }
  load("ABC123あア！");
  for (auto *a : options->actions().first()->menu()->actions())
    if (a->isCheckable() && !a->isChecked()) a->trigger();
  select(page->toPlainText());
  clickReading("ABC");
  check(input->isVisible() && read("ABC") == "ABC" && read("123") == "123" && read("あ") == "あ" &&
        read("ア") == "ア" && read("！") == "！", "manual literal slots");
  finish();
  load("");
  automatic->trigger();
  check(autoMode->isVisible() && !autoMode->isCheckable(), "automatic mode indicator");
  QInputMethodEvent preedit("zhong", {});
  QApplication::sendEvent(page, &preedit);
  check(page->toPlainText().isEmpty() && !page->history.canUndo(), "preedit");
  commit("重");
  check(read("重") == "zhòng", "automatic initial reading");
  clickReading("重");
  finish();
  check(autoMode->isVisible() && automatic->isChecked() && page->automaticReading, "automatic mode lost after editing");
  page->moveCursor(QTextCursor::End);
  commit("庆ABC123あア");
  check(read("重") == "chóng" && read("庆") == "qìng" && read("ABC").isEmpty() &&
        read("123").isEmpty() && read("あ").isEmpty() && read("ア").isEmpty(), "revise only generated Han");
  page->undoWithCursor();
  check(page->toPlainText() == "重" && read("重") == "zhòng", "one undo per IME commit");
  page->redoWithCursor();
  check(read("重") == "chóng", "redo contextual reading");
  QTest::keyClick(page, Qt::Key_Escape);
  check(!autoMode->isVisible() && !page->automaticReading, "exit automatic mode");
  auto removal = [&](auto erase) {
    load("");
    automatic->trigger();
    commit("重庆");
    const auto before = ed->currentMarkdown();
    check(read("重") == "chóng", "word before context deletion");
    erase();
    app.processEvents();
    const auto after = ed->currentMarkdown();
    check(page->toPlainText() == "重" && read("重") == "zhòng" &&
          after.contains("<rt>zhòng</rt>") && !after.contains("庆"),
          "deletion did not revise a surviving automatic reading");
    page->undoWithCursor();
    check(read("重") == "chóng" && ed->currentMarkdown() == before,
          "context deletion and reading must undo together");
    page->redoWithCursor();
    check(read("重") == "zhòng" && ed->currentMarkdown() == after,
          "context deletion and reading must redo together");
  };
  removal([&] { QTest::keyClick(page, Qt::Key_Backspace); });
  removal([&] {
    page->moveCursor(QTextCursor::PreviousCharacter);
    QTest::keyClick(page, Qt::Key_Delete);
  });
  removal([&] {
    page->moveCursor(QTextCursor::PreviousCharacter, QTextCursor::KeepAnchor);
    page->cut();
  });
  removal([&] {
    QInputMethodEvent ime;
    ime.setCommitString({}, -1, 1);
    QApplication::sendEvent(page, &ime);
  });
  load("");
  automatic->trigger();
  commit("重，庆");
  page->setTextCursor(page->document()->find("，"));
  QTest::keyClick(page, Qt::Key_Delete);
  check(read("重") == "chóng" && page->textCursor().position() == 1,
        "joining both sides of a selection");
  QTest::keyClick(page, Qt::Key_Return);
  check(read("重") == "zhòng", "splitting the word did not revisit the first paragraph");
  QTest::keyClick(page, Qt::Key_Backspace);
  check(read("重") == "chóng", "erasing the separator did not join the contexts");
  clickReading("重");
  input->setPlainText("custom");
  finish();
  page->moveCursor(QTextCursor::End);
  QTest::keyClick(page, Qt::Key_Backspace);
  check(read("重") == "custom", "deletion overwrote a manually edited reading");
  load("<ruby>重<rt>original</rt></ruby>");
  automatic->trigger();
  commit("庆");
  check(read("重") == "original", "reopened reading changed");
  QTest::keyClick(page, Qt::Key_Backspace);
  check(read("重") == "original", "deletion overwrote a reopened annotation");
  load("重");
  select("重");
  page->moveCursor(QTextCursor::End);
  automatic->trigger();
  commit("庆");
  check(read("重") == "zhòng", "manual reading changed");
  QTest::keyClick(page, Qt::Key_Backspace);
  check(read("重") == "zhòng", "deletion overwrote a toolbar annotation");
  load("重");
  automatic->trigger();
  select("重");
  clickReading("重");
  check(automatic->isChecked() && mode->isVisible(), "manual activation stopped automatic");
  auto *paintMode = w.findChild<QToolButton *>("paintMode");
  for (auto *a : w.findChildren<QAction *>())
    if (a->text() == "格式刷") { a->trigger(); break; }
  check(paintMode && paintMode->isVisible(), "format painter active");
  QTest::keyClick(page, Qt::Key_Escape);
  check(mode->isVisible() && !paintMode->isVisible() && autoMode->isVisible(), "escape painter first");
  QTest::keyClick(page, Qt::Key_Escape);
  check(!mode->isVisible() && !paintMode->isVisible() && autoMode->isVisible(), "escape reading edit second");
  QTest::keyClick(page, Qt::Key_Escape);
  check(!autoMode->isVisible(), "escape automatic third");
  for (auto paste : {PasteMode::Plain, PasteMode::Rich, PasteMode::Markdown}) {
    load("前替后");
    automatic->trigger();
    page->setTextCursor(page->document()->find("替"));
    QMimeData mime;
    mime.setText("银行AB12かな");
    if (paste == PasteMode::Rich)
      mime.setHtml("<b>银行</b>AB12かな");
    if (paste == PasteMode::Markdown)
      mime.setData("text/markdown", QString("**银行**AB12かな\n\n<ruby>重<rt>保留</rt></ruby>庆 `示例`").toUtf8());
    page->pasteMime(&mime, paste);
    app.processEvents();
    check(read("行") == "háng" && read("银") == "yín" && read("AB").isEmpty() && read("12").isEmpty() &&
          read("かな").isEmpty() && read("前").isEmpty() && read("后").isEmpty(), "paste selection scope");
    if (paste == PasteMode::Markdown)
      check(read("重") == "保留" && read("庆") == "qìng" && read("示例").isEmpty(), "paste protects ruby and code");
    page->undoWithCursor();
    check(page->toPlainText() == "前替后" && !page->history.canUndo(), "paste and readings undo together");
  }
  ed->setPureMarkdownMode(true);
  check(!automatic->isEnabled() && !manual->isEnabled() && !page->automaticReading, "Markdown disabled");
  ed->setPureMarkdownMode(false);
  ed->setReadOnly(true);
  check(!automatic->isEnabled() && !manual->isEnabled() && !page->automaticReading, "read-only disabled");
  QTest::keyClick(page, Qt::Key_Escape);
  check(page->isReadOnly(), "escape must not bypass protected read-only");
  ed->setReadOnly(false);
  check(automatic->isEnabled() && manual->isEnabled() && page->automaticReading, "resume on writable rich view");
  const QString example = "ご<ruby>殿<rt>しんがり</rt></ruby>";
  for (const int pos : {2, 1, 0}) {
    load(example);
    QTextCursor here(page->document());
    here.setPosition(pos);
    page->setTextCursor(here);
    const auto word = page->document()->find("殿");
    const auto box = page->viewpoint().readingBounds(word);
    auto checkWidth = [&] {
      auto *layout = word.block().layout();
      const int offset = pos <= 1 ? layout->preeditAreaText().size() : 0;
      const auto row = layout->lineForTextPosition(1 + offset);
      check(row.isValid() && row.cursorToX(2 + offset) - row.cursorToX(1 + offset) + .1 >= box.width(),
            "composition dropped ruby spacing");
      const auto current = page->viewpoint().readingBounds(word);
      check(qAbs(current.center().x() - word.document()->documentLayout()->blockBoundingRect(word.block()).left()
                   - (row.cursorToX(1 + offset) + row.cursorToX(2 + offset)) / 2) < .1, "composition shifted reading");
    };
    checkWidth();
    for (const auto &value : QStringList{"、", "にほん", "日本", "", "、", ""}) {
      QTextCharFormat underline;
      underline.setUnderlineStyle(QTextCharFormat::SingleUnderline);
      QInputMethodEvent update(value, {{QInputMethodEvent::TextFormat, 0, int(value.size()), underline}});
      QApplication::sendEvent(page, &update);
      checkWidth();
      app.processEvents();
      checkWidth();
      check(page->toPlainText() == "ご殿" && !page->history.canUndo(), "preedit changed body");
    }
    check(ed->currentMarkdown() == example, "cancel changed source");
    commit("、");
    check(page->toPlainText() == QString("ご殿").insert(pos, "、") && read("殿") == "しんがり" &&
          read("、").isEmpty(), "punctuation commit changed reading");
    page->undoWithCursor();
    check(ed->currentMarkdown() == example, "undo composition");
  }
  if (!qEnvironmentVariableIsSet("GUIDANCE_WINDOWED_EDIT") ||
      qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1) {
    // A top-of-document test cannot reveal the extra ruby ascent moving
    // a visible line. Exercise a mounted band with text on both sides.
    const auto context = QString("普通的段落用于定位与校验，包含中文和 Latin words 的换行。\n").repeated(800);
    preferences().setValue("ruby/language", "zh");
    ed->load(context + "中间的银行注音与校验。\n" + context, {});
    page->setFocus();
    app.processEvents();
    const int pos = page->document()->find("行注").selectionStart();
    check(pos > 0 && page->viewpoint().windowed(), "long reading document not projected");
    auto *const layout = page->document()->documentLayout();
    auto base = [&] {
      // Undo replaces the paragraph. A QTextCursor held over that edit
      // would follow the removed text instead of identifying the same glyph.
      QTextCursor c(page->document());
      c.setPosition(pos);
      c.setPosition(pos + 1, QTextCursor::KeepAnchor);
      return c;
    };
    page->setTextCursor(base());
    page->alignToViewportTop(base(), page->viewport()->height()/2);
    app.processEvents();
    for (const int delta : {0, 5, -7, 2}) {
      if (delta) {
        auto *view = page->viewport();
        const auto pt = view->rect().center();
        QWheelEvent wheel(pt, view->mapToGlobal(pt), {}, QPoint(0, delta*120),
                          Qt::NoButton, Qt::ControlModifier, Qt::NoScrollPhase, false);
        const auto before = page->viewpoint().displayZoom();
        QApplication::sendEvent(view, &wheel);
        app.processEvents();
        check(page->viewpoint().displayZoom() != before, "long reading zoom ignored");
      }
      page->setTextCursor(base());
      const int y = page->viewpoint().caret(base()).top();
      const int track = page->verticalScrollBar()->value();
      check(track > 0 && y > 0 && y < page->viewport()->height(), "long reading not visible");
      auto verify = [&](const QString &expected, const char *step) {
        app.processEvents();
        app.processEvents();
        auto word = base();
        const auto box = page->viewpoint().readingBounds(word).translated(-page->documentOffset());
        check(word.selectedText() == "行" && word.charFormat().stringProperty(Ruby::Reading) == expected, step);
        check(page->document()->documentLayout() == layout && page->viewpoint().windowed(), step);
        if (!expected.isEmpty()) {
          check(!box.isEmpty() && page->readingAt(box.center()).selectionStart() == pos, step);
          if (input->isVisible())
            check(input->geometry().contains(box.center().toPoint()) &&
                  qAbs(input->font().pointSizeF()-page->viewpoint().readingFont(word).pointSizeF()) < .1, step);
        } else {
          check(box.isEmpty(), step);
        }
        word.setPosition(pos);
        const auto caret = page->viewpoint().caret(word);
        check(qAbs(caret.top()-y) <= 1 && page->verticalScrollBar()->value() == track, step);
        check(page->viewpoint().hit(caret.center()+QPoint(1, 0)).position() == pos, step);
      };
      LayoutTrace::Sample work;
      QScopedValueRollback<LayoutTrace::Sample *> tracing(LayoutTrace::current, &work);
      auto checkRestore = [&] {
        const auto &changed = page->history.restoredBlocks;
        check(changed.size() == 1 && changed.front().first == base().blockNumber() &&
              changed.front().count == 1, "reading history touched unrelated paragraphs");
      };
      manual->trigger();
      verify("háng", "create reading");
      const auto pt = page->viewpoint().readingBounds(base()).center() - page->documentOffset();
      QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, pt.toPoint());
      verify("háng", "open reading");
      check(input->isVisible(), "click long reading");
      input->selectAll();
      QTest::keyClicks(input, "changed");
      verify("háng", "preview reading");
      QTest::keyClick(input, Qt::Key_Z, Qt::ControlModifier);
      verify("háng", "undo reading draft");
      check(input->toPlainText() == "háng", "draft not cancelled");
      input->selectAll();
      QTest::keyClicks(input, "persist");
      finish();
      verify("persist", "commit reading");
      page->setTextCursor(base());
      QMenu menu;
      page->readingMenu(menu, {});
      auto *ruby = menu.actions().isEmpty() ? nullptr : menu.actions().first()->menu();
      check(ruby && ruby->actions().size() >= 2, "clear reading action absent");
      ruby->actions().at(1)->trigger();
      verify({}, "clear reading");
      page->undoWithCursor();
      verify("persist", "undo reading clear");
      checkRestore();
      page->undoWithCursor();
      verify("háng", "undo reading change");
      checkRestore();
      page->undoWithCursor();
      verify({}, "undo reading creation");
      checkRestore();
      page->redoWithCursor();
      verify("háng", "redo reading creation");
      checkRestore();
      page->undoWithCursor();
      verify({}, "undo reading redo");
      checkRestore();
      check(!work.partitions && !work.clones, "reading edit reconstructed the entire document");
    }
  }
  {
    const auto padding = QStringLiteral("plain paragraph\n\n").repeated(64);
    ed->loadFile(padding + "<ruby>術<rt>じゅつ</rt></ruby>です。\n\n" + padding, {});
    const auto target = page->document()->find("術");
    page->setTextCursor(target);
    page->alignToViewportCenter(target);
    app.processEvents();
    clickReading("術");
    for (bool end : {true, false, true}) {
      page->viewpoint().scrollTo(end ? page->verticalScrollBar()->maximum() : 0);
      app.processEvents();
      check(input->isVisible() && page->viewport()->rect().contains(input->geometry()) &&
            input->toPlainText() == "じゅつ", "park the reading draft in the viewport");
      check(end ? input->y() == 0 : input->geometry().bottom() == page->viewport()->height()-1,
            "park at the edge nearest the reading");
    }
    page->alignToViewportCenter(target);
    app.processEvents();
    const auto ruby = page->viewpoint().readingBounds(target).center() - page->documentOffset();
    check(input->geometry().contains(ruby.toPoint()), "reattach draft when the reading returns");
    finish();
  }
  const auto path = tmp.filePath("read-only.md");
  check(MdStore::writeBytes(path, example.toUtf8()), "create mode fixture");
  NotebookWindow file(tmp.path(), path);
  check(file.start(), "open mode fixture");
  file.show();
  app.processEvents();
  auto *body = file.findChild<QTextEdit *>();
  for (auto *a : file.findChildren<QAction *>())
    if (a->text() == "只读模式") { a->trigger(); break; }
  check(body->isReadOnly(), "enable manual read-only");
  QTest::keyClick(body, Qt::Key_Escape);
  check(!body->isReadOnly(), "escape exits manual read-only");
  return 0;
}
} // namespace reading_mode_probe
