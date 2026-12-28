#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace ruby_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("ruby: %s", what);
}

int run(int argc, char **argv) {
  configureFontRendering();
  QApplication app(argc, argv);
#ifdef Q_OS_LINUX
  // Compare ink rather than requested weight. A synthesized face can
  // silently render as regular even though Qt still reports Bold.
  for (const auto &name : QFontDatabase::families(QFontDatabase::SimplifiedChinese)) {
    if (!QFontDatabase::isScalable(name) || QFontDatabase::styles(name).size() != 1)
      continue;
    auto ink = [&](int pixels, bool bold) {
      QFont font(name);
      font.setPixelSize(pixels);
      font.setBold(bold);
      QImage image(5 * pixels, 2 * pixels, QImage::Format_ARGB32_Premultiplied);
      image.fill(Qt::transparent);
      QPainter painter(&image);
      painter.setFont(font);
      painter.drawText(QPoint(0, pixels), "选中文字");
      painter.end();
      qint64 area = 0;
      for (int y = 0; y < image.height(); ++y)
        for (int x = 0; x < image.width(); ++x)
          area += qAlpha(image.pixel(x, y));
      return area;
    };
    if (ink(48, true) <= ink(48, false) * 1.1)
      continue;
    for (int pixels : {64, 96, 128})
      check(ink(pixels, true) > ink(pixels, false) * 1.1, "bold disappeared at large zoom");
    break;
  }
#endif
  QTimer modal;
  QObject::connect(&modal, &QTimer::timeout, [&] {
    if (auto *dialog = app.activeModalWidget())
      qFatal("unexpected prompt: %s", qPrintable(dialog->windowTitle()));
  });
  modal.start(100);
  QTemporaryDir tmp;
  dataDirectory() = tmp.path();
  initializePreferences(preferences());
  TestFonts fonts;
  fonts.apply();
  preferences().setValue("fontSize", 16);
  preferences().setValue("bodyZoomFactor", 1.);
  preferences().setValue("pureMarkdown", false);
  const QString ruby = "<ruby>競合<rt>きょうごう</rt></ruby>";
  for (const auto &indent : {QString("\t"), QString("    ")}) {
    QTextDocument nested;
    const auto task = "- [x] " + ruby + "<ruby>記<rt>き</rt>録<rt>ろく</rt></ruby>";
    Markdown::read(&nested, "- [ ] parent\n" + indent + task + "\n");
    const auto base = nested.find("競合");
    check(!base.isNull() && base.block().textList() && base.block().text() == "競合記録" &&
          base.charFormat().stringProperty(Ruby::Reading) == "きょうごう" &&
          nested.find("録").charFormat().stringProperty(Ruby::Reading) == "ろく", "nested task ruby");
    const auto example = "inline " + ruby + " snippet";
    Markdown::read(&nested, indent + example + "\n");
    const auto annotated = nested.find("競合");
    check(!annotated.isNull() && Markdown::bodyLine(annotated.block()) &&
          annotated.block().text() == indent + "inline 競合 snippet" &&
          annotated.charFormat().stringProperty(Ruby::Reading) == "きょうごう",
          "indented prose preserves its indentation and ruby");
    Markdown::read(&nested, "~~~text\n" + indent + example + "\n~~~");
    const auto literal = nested.find(example);
    check(!literal.isNull() && Markdown::code(literal.block()) && literal.block().text() == indent + example &&
          !literal.charFormat().hasProperty(Ruby::Reading) &&
          !nested.toPlainText().contains(QChar(0xe003)), "only fenced code preserves literal ruby");
  }
  const QString body = "前" + ruby + "後\n同じ" + ruby + ruby + "\n\n"
                       "## 読み方 " + ruby + "\n\n"
                       "| 単語 |\n|---|\n| " + ruby + " |\n\n"
                       "`" + ruby + "`\n\n```html\n" + ruby + "\n```\n";
  const auto path = tmp.filePath("ruby.md");
  check(MdStore::writeBytes(path, body.toUtf8()), "fixture");
  NotebookWindow window(tmp.path(), path);
  check(window.start(), "open");
  window.resize(1150, 820);
  window.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  Editor *editor = nullptr;
  Office *office = nullptr;
  for (auto *w : QApplication::allWidgets()) {
    if (auto *e = dynamic_cast<Editor *>(w)) editor = e;
    if (auto *o = dynamic_cast<Office *>(w)) office = o;
  }
  check(page && editor && office, "editor controls");
  auto checkRun = [&](QTextDocument *doc) {
    auto hit = doc->find("競合");
    check(!hit.isNull() && hit.block().text() == "前競合後", "searchable base");
    const auto f = hit.charFormat();
    check(f.stringProperty(Ruby::Reading) == "きょうごう" && !f.isImageFormat() &&
          f.objectType() == QTextFormat::NoObject && !FormulaMeta::isFormula(f), "native reading");
    check(!doc->find("後").charFormat().hasProperty(Ruby::Reading), "annotation leaked");
    check(doc->toPlainText().count(ruby) == 2, "literal inline and fenced code");
    check(!doc->find("<ruby>").charFormat().hasProperty(Ruby::Reading), "literal tags annotated");
    check(Markdown::tables(doc).size() == 1, "table shape");
    const auto cell = Markdown::tables(doc).first()->cellAt(1,0).firstCursorPosition().block();
    check(cell.text() == "競合" && cell.begin().fragment().charFormat().hasProperty(Ruby::Reading), "table ruby");
    const auto again = doc->find("同じ").block();
    check(again.text() == "同じ競合競合" && again.begin().fragment().text() == "同じ", "distinct groups");
    check(Markdown::write(doc).count(ruby) == 7, "round-trip group count");
  };
  checkRun(page->document());
  check(!page->viewpoint().readingRows(page->document()->begin()).isEmpty(), "reading height");
  auto checkSize = [&](double points) {
    auto *doc = page->document();
    const auto base = doc->find("競合").charFormat();
    const auto readingFont = page->viewpoint().readingFont(doc->find("競合"));
    check(qAbs(readingFont.pointSizeF() - points / 2) < .01 && readingFont.families() == base.font().resolve(doc->defaultFont()).families(),
          "inherited font and size");
  };
  checkSize(16);
  if (!qEnvironmentVariableIsEmpty("GUIDANCE_GRID_SHOTS"))
    page->viewport()->grab().save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/ruby.png");
  for (bool pure : {false, true, false}) {
    editor->setPureMarkdownMode(pure);
    editor->showSource(true);
    app.processEvents();
    check(editor->currentMarkdown() == body, "view rewrote source");
    editor->showSource(false);
    app.processEvents();
    checkRun(page->document());
  }
  preferences().setValue("fontSize", 20);
  office->fontDefaultsChanged();
  checkSize(20);
  for (auto *a : window.findChildren<QAction *>())
    if (a->text() == "放大") {
      a->trigger();
      break;
    }
  app.processEvents();
  checkSize(21);
  check(!page->history.canUndo() && editor->currentMarkdown() == body, "view changes entered history");
  // Click the reading, not the baseline. Two identical annotations must
  // remain distinguishable even after dragging back to the press position.
  auto readingPoint = [&](const QTextCursor &word) {
    const auto b = word.block();
    const auto box = page->document()->documentLayout()->blockBoundingRect(b);
    const auto line = b.layout()->lineForTextPosition(word.selectionStart() - b.position());
    const auto grid = page->viewpoint().readingRows(b);
    check(line.isValid() && grid.size() == b.layout()->lineCount(), "visual line grid");
    const auto row = grid.at(line.lineNumber());
    const auto x = (line.cursorToX(word.selectionStart() - b.position()) +
                    line.cursorToX(word.selectionEnd() - b.position())) / 2;
    const QFontMetricsF fm(page->viewpoint().readingFont(word), page->viewport());
    const auto y = line.y() + line.ascent() - row.readingOffsets.value(word.charFormat().property(Ruby::Group).toULongLong()) + (fm.descent() - fm.ascent()) / 2;
    return (box.topLeft() + QPointF(x,y) - page->documentOffset()).toPoint();
  };
  auto *view = page->viewport();
  auto *input = window.findChild<QTextEdit *>("readingEdit");
  auto *indicator = window.findChild<QToolButton *>("readingMode");
  check(input && indicator, "inline editor controls");
  auto click = [&](QPoint pos, QString value, bool accept) {
    QTest::mouseClick(view, Qt::LeftButton, {}, pos);
    app.processEvents();
    check(input->isVisible() && indicator->isVisible() && !indicator->isCheckable(), "inline editor not opened");
    const auto original = page->toPlainText();
    QTest::keyClick(input, Qt::Key_A, Qt::ControlModifier);
    check(input->textCursor().selectedText() == input->toPlainText(), "selection must stay in reading");
    if (accept) {
      if (value.isEmpty())
        QTest::keyClick(input, Qt::Key_Backspace);
      else {
        QInputMethodEvent ime;
        ime.setCommitString(value);
        QApplication::sendEvent(input, &ime);
      }
      check(input->toPlainText() == value && page->toPlainText() == original, "typing affected base");
    }
    QTest::keyClick(input, Qt::Key_Escape);
    app.processEvents();
    check(!input->isVisible() && !indicator->isVisible(), "exit reading mode");
  };
  const auto firstWord = page->document()->find("競合");
  const auto pos = readingPoint(firstWord);
  check(page->readingAt(pos).selectionStart() == firstWord.selectionStart(), "hit target");
  check(page->readingAt(page->cursorRect(firstWord).center()).isNull(), "base must be editable");
  QTest::mouseMove(view, pos);
  check(view->cursor().shape() == Qt::PointingHandCursor, "reading hover");
  // A lost release must not let the old press consume later free movement.
  QMouseEvent press(QEvent::MouseButtonPress, pos, view->mapToGlobal(pos),
                    Qt::LeftButton, Qt::LeftButton, {});
  QApplication::sendEvent(view, &press);
  const auto basePoint = page->cursorRect(firstWord).center();
  QMouseEvent move(QEvent::MouseMove, basePoint, view->mapToGlobal(basePoint),
                   Qt::NoButton, Qt::NoButton, {});
  QApplication::sendEvent(view, &move);
  check(view->cursor().shape() == Qt::IBeamCursor, "interrupted reading press blocked text hover");
  QTest::mousePress(view, Qt::LeftButton, {}, pos);
  QTest::mouseMove(view, pos + QPoint(30, 0));
  QTest::mouseMove(view, pos);
  QTest::mouseRelease(view, Qt::LeftButton, {}, pos);
  QTest::mouseClick(view, Qt::LeftButton, Qt::ShiftModifier, pos);
  editor->setReadOnly(true);
  check(page->readingAt(pos).isNull(), "read-only click");
  editor->setReadOnly(false);
  click(pos, "cancel", false);
  click(pos, "きょうごう", true);
  check(!page->history.canUndo() && editor->currentMarkdown() == body, "inspecting changed source");
  const auto second = page->document()->find("競合", firstWord.selectionEnd());
  const auto third = page->document()->find("競合", second.selectionEnd());
  const auto oldPoint = readingPoint(third);
  click(oldPoint, "ながいよみかた", true);
  QString changed = body;
  changed.replace(changed.indexOf(ruby, changed.indexOf("同じ") + 2 + ruby.size()), ruby.size(),
                  "<ruby>競合<rt>ながいよみかた</rt></ruby>");
  check(editor->currentMarkdown() == changed, "wrong reading changed or markup lost");
  click(readingPoint(third), "ご", true);
  check(third.charFormat().stringProperty(Ruby::Reading) == "ご", "shorten reading");
  const auto compactPoint = readingPoint(third);
  click(compactPoint, "", true);
  check(!third.charFormat().hasProperty(Ruby::Reading) && third.selectedText() == "競合" &&
        page->readingAt(compactPoint).isNull(), "clearing left a stale reading");
  for (int i = 0; i < 3; ++i)
    page->undoWithCursor();
  check(editor->currentMarkdown() == body && !page->history.canUndo(), "reading undo");
  checkRun(page->document());
  const auto tableWord = Markdown::tables(page->document()).first()->cellAt(1, 0).firstCursorPosition();
  auto tableBase = tableWord;
  tableBase.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
  click(readingPoint(tableBase), "cancel", false);
  auto hit = page->document()->find("競合");
  page->setTextCursor(hit);
  std::unique_ptr<QMimeData> mime(page->selectionMime(true));
  check(mime->text() == "競合", "plain copy");
  check(mime->html().contains(ruby) && mime->data("text/markdown").contains(ruby.toUtf8()), "portable copy");
  QTextDocument copied;
  check(RichDocument::read(&copied, QString::fromUtf8(mime->data("application/x-guidance-rich"))) &&
        copied.find("競合").charFormat().stringProperty(Ruby::Reading) == "きょうごう", "rich copy");
  hit.clearSelection();
  page->setTextCursor(hit);
  QTest::keyClicks(page, "x");
  app.processEvents();
  if (editor->currentMarkdown() != QString(body).replace("後", "x後"))
    qFatal("edit at right edge: %s", qPrintable(editor->currentMarkdown()));
  page->undoWithCursor();
  check(editor->currentMarkdown() == body, "undo");
  editor->fileActions().save->trigger();
  check(window.close(), "close");
  QByteArray bytes;
  check(MdStore::readBytes(path, bytes) && bytes == body.toUtf8(), "byte preservation");

  const QString wide = "前<ruby>競合<rt>とてもながいよみかたです</rt></ruby>後";
  const QString explicitStyle = QString("<ruby style=\"font-family:%1;font-size:18pt\">東京"
                                         "<rt style=\"font-family:%2;font-size:9pt\">とうきょう</rt></ruby>")
                                    .arg(fonts.primary, fonts.latin);
  const QString multi = "<ruby>日<rt>に</rt>本<rt>ほん</rt>語<rt>ご</rt></ruby>";
  editor->setPureMarkdownMode(false);
  editor->load(wide + "\n" + explicitStyle + "\n" + multi, {});
  auto verify = [&] {
    auto *doc = page->document();
    const auto c = doc->find("競合");
    const auto f = c.charFormat();
    const auto b = c.block();
    doc->documentLayout()->blockBoundingRect(b);
    const auto line = b.layout()->lineAt(0);
    const auto readingWidth = QFontMetricsF(Ruby::readingFont(f, doc), page->viewport())
                                  .horizontalAdvance(f.stringProperty(Ruby::Reading));
    const auto allocated = line.cursorToX(c.selectionEnd()) - line.cursorToX(c.selectionStart());
    check(allocated + 0.1 >= readingWidth, "long reading must widen the base");
    check(!f.hasProperty(QTextFormat::FontLetterSpacing), "display tracking leaked into text");
    const auto local = doc->find("東京").charFormat();
    const auto rt = Ruby::readingFont(local, doc);
    check(qAbs(rt.pointSizeF() / ZoomMeta::factor(doc) - 9.) < .01 &&
          rt.families().first() == fonts.latin, "explicit rt font or size changed");
    check(qAbs(ZoomMeta::basePointSize(local) - 18.) < .01 &&
          local.fontFamilies().toStringList().first() == fonts.primary, "explicit base changed");
    check(doc->find("本").charFormat().stringProperty(Ruby::Reading) == "ほん", "multiple rt pairs");
    check(!Markdown::write(doc).contains("letter-spacing"), "layout leaked into markup");
  };
  verify();
  preferences().setValue("fontSize", 14);
  preferences().setValue("fontQueue", QStringList{fonts.otherLatin});
  office->fontDefaultsChanged();
  verify();
  const auto exported = Markdown::write(page->document());
  editor->load(exported, {});
  verify();
  editor->load("前<ruby>注<rt></rt>語<rt>ご</rt></ruby>後", {});
  check(page->toPlainText() == "前注語後" && !page->document()->find("注").charFormat().hasProperty(Ruby::Reading) &&
        page->document()->find("語").charFormat().stringProperty(Ruby::Reading) == "ご", "empty reading");

  // Only the middle visual line carries ruby. The tallest base and
  // tallest reading belong to different words on that line.
  const QString mixed = QString("あ").repeated(34) +
      "<ruby style=\"font-size:26pt\">東<rt style=\"font-size:8pt\">とう</rt></ruby>"
      "<ruby style=\"font-size:14pt\">京<rt style=\"font-size:18pt\">きょう</rt></ruby>" +
      QString("あ").repeated(60);
  editor->load(mixed, {});
  page->setSideLayout(460, 15);
  page->reflowLayout();
  auto block = page->document()->begin();
  const auto grid = page->viewpoint().readingRows(block);
  const auto index = block.layout()->lineForTextPosition(block.text().indexOf("東")).lineNumber();
  check(index > 0 && index + 1 < grid.size(), "expected a wrapped paragraph");
  check(grid[index].height > grid.first().height && grid.first().height == grid.last().height &&
        grid.first().readingOffsets.isEmpty() && grid.last().readingOffsets.isEmpty(), "extra height on plain rows");
  auto *doc = page->document();
  const auto east = doc->find("東"), capital = doc->find("京");
  check(readingPoint(capital).y() > readingPoint(east).y(), "small base must have its own lower reading");
  const auto defaults = ScriptFonts::defaults(doc->defaultFont());
  FontGrid metrics{doc->documentLayout()->paintDevice()};
  auto pairHeight = [&](const QTextCursor &c) {
    const auto f = c.charFormat();
    const auto queue = defaults.metricFamilies(f);
    return metrics.measure(f.font().resolve(doc->defaultFont()), queue).height + 1 +
           metrics.measure(Ruby::readingFont(f, doc), queue).height;
  };
  const auto height = qMax(pairHeight(east), pairHeight(capital));
  check(grid[index].height == qCeil(height * block.blockFormat().doubleProperty(LayoutMeta::BodyLeading) / 100.),
        "each row must reserve the tallest complete pair");
  return 0;
}
} // namespace ruby_probe
