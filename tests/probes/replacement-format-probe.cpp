#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace replacement_format_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  TestFonts fonts;
  fonts.apply();
  preferences().setValue("pureMarkdown", false);
  NotebookWindow window(root.path());
  if (!window.start()) return 1;
  window.resize(1450, 830);
  window.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *family = window.findChild<QComboBox *>("fontFamily");
  if (!editor || !page || !family) qFatal("missing controls");
  editor->setPureMarkdownMode(false);
  int failures = 0;
  auto check = [&](bool ok, QString what) {
    if (!ok) {
      ++failures;
      fprintf(stderr, "FAIL %s\n", qPrintable(what));
    }
  };
  const QString styled = QString("<span style=\"font-family:%1;font-size:19pt;font-weight:700;font-style:italic;"
      "text-decoration:underline line-through;color:#ad2347;background-color:#ffce54\">AB</span>").arg(fonts.otherLatin);
  auto load = [&](QString md) {
    editor->load(md, {});
    page->setFocus();
    app.processEvents();
  };
  auto select = [&](QString word, bool reverse) {
    auto range = page->document()->find(word);
    if (range.isNull()) qFatal("word not found");
    if (reverse) {
      const int first = range.selectionStart();
      range.clearSelection();
      range.setPosition(first, QTextCursor::KeepAnchor);
    }
    page->setTextCursor(range);
  };
  auto ime = [&](QString preedit, QString text) {
    QInputMethodEvent e(preedit, {});
    e.setCommitString(text);
    QApplication::sendEvent(page, &e);
    app.processEvents();
  };
  load(styled);
  const auto expected = page->document()->find("A").charFormat();
  auto extended = expected;
  extended.setProperty(QTextFormat::UserProperty + 900, "extension");
  extended.setProperty(FontMeta::English, QString());
  extended.setVerticalAlignment(QTextCharFormat::AlignSuperScript);
  auto inherited = Prose::Style::inherit(extended);
  check(Prose::Style::complete(extended, inherited), "all authored properties");
  for (const int key : inherited.properties().keys()) {
    auto partial = inherited;
    partial.clearProperty(key);
    check(!Prose::Style::complete(extended, partial), "undetected missing property " + QString::number(key));
  }
  check(expected.fontWeight() >= QFont::Bold && expected.fontItalic() && expected.fontStrikeOut() &&
        expected.fontUnderline() && expected.foreground().color() == QColor("#ad2347") &&
        expected.background().color() == QColor("#ffce54"), "fixture");
  auto verify = [&](const QString &label) {
    app.processEvents();
    const auto found = page->document()->find("X");
    const auto f = found.charFormat();
    check(Prose::Style::complete(expected, f), label + " complete property map");
    check(!found.isNull() && f.fontWeight() == expected.fontWeight() && f.fontItalic() == expected.fontItalic() &&
          f.fontUnderline() == expected.fontUnderline() && f.fontStrikeOut() == expected.fontStrikeOut() &&
          f.foreground() == expected.foreground() && f.background() == expected.background() &&
          f.fontFamilies() == expected.fontFamilies() && Markdown::authoredPointSize(f) == 19, label);
  };
  for (const QString action : {"backspace", "delete", "cut", "word", "line", "each", "multi"}) {
    load(action == "multi" ? styled + "\nplain" : styled);
    page->selectAll();
    if (action == "cut") page->cut();
    else if (action == "word") QTest::keyClick(page, Qt::Key_Backspace, Qt::ControlModifier);
    else if (action == "line") QTest::keyClick(page, Qt::Key_K, Qt::ControlModifier | Qt::ShiftModifier);
    else if (action == "each") {
      page->moveCursor(QTextCursor::End);
      for (int i = 0; i < 2; ++i) QTest::keyClick(page, Qt::Key_Backspace);
    } else QTest::keyClick(page, action == "delete" ? Qt::Key_Delete : Qt::Key_Backspace);
    app.processEvents();
    check(page->document()->isEmpty(), action + " empty");
    QTest::keyClicks(page, "X");
    verify(action);
  }
  for (const QString &raw : QStringList{"`","$","a`","[x](url","```","**oops",
        "```cpp\na\n```","a`\n\nother","```\na\n```\n\nb","b\n\n```\na\n```",
        "~~~\na\n~~~\n\n```\nb\n```","`abc`\n\n$"}) {
    for (const QString action : {"backspace","delete","cut","word","line","ime","empty input"}) {
      load(raw);
      page->selectAll();
      if (action=="cut") page->cut();
      else if (action=="word") QTest::keyClick(page,Qt::Key_Backspace,Qt::ControlModifier);
      else if (action=="line") QTest::keyClick(page,Qt::Key_K,Qt::ControlModifier|Qt::ShiftModifier);
      else if (action=="empty input") page->insertPlainText({});
      else QTest::keyClick(page,action=="delete" ? Qt::Key_Delete : Qt::Key_Backspace);
      app.processEvents();
      const auto label=action+" in "+raw;
      check(page->document()->isEmpty() && !page->textOnly() &&
            !Markdown::verbatim(page->textCursor().block()) &&
            !page->currentCharFormat().fontFixedPitch() &&
            !page->textCursor().blockCharFormat().fontFixedPitch(),label+" left a special owner");
      if (action=="delete") {
        check(editor->currentMarkdown().isEmpty(),label+" stale source");
        check(editor->stepHistory(false) && editor->currentMarkdown()==raw,label+" undo");
        check(editor->stepHistory(true) && editor->currentMarkdown().isEmpty(),label+" redo");
      }
      if (action=="ime") { ime("x",{}); ime({},"X"); }
      else QTest::keyClicks(page,"X");
      app.processEvents();
      const auto saved=editor->currentMarkdown();
      check(!page->document()->find("X").charFormat().fontFixedPitch() &&
            !page->textOnly() && saved=="X",label+" leaked into ["+saved+"]");
    }
  }
  load("bad`\n\nunchanged");
  select("bad`",true);
  QTest::keyClick(page,Qt::Key_Delete);
  check(!page->textOnly() && page->document()->lastBlock().text()=="unchanged",
        "erasing a complete repair row changed its neighbour");
  for (bool reverse : {false, true}) {
    for (const QString action : {"type", "ime", "preedit", "paste", "delete then type"}) {
      const auto original = "L" + styled + "cR";
      load(original);
      select("ABc", reverse);
      if (action == "paste") {
        QMimeData data;
        data.setText("X");
        page->pasteMime(&data, PasteMode::Plain);
      } else if (action == "ime" || action == "preedit") {
        if (action == "preedit") ime("x", {});
        ime({}, "X");
      } else {
        if (action == "delete then type") QTest::keyClick(page, Qt::Key_Delete);
        QTest::keyClicks(page, "X");
      }
      const auto label = action + (reverse ? " backward" : " forward");
      verify(label);
      check(page->toPlainText() == "LXR" && page->document()->find("R").charFormat().fontWeight() < QFont::Bold,
            label + " scope");
      if (action != "delete then type") {
        page->undoWithCursor();
        check(editor->currentMarkdown() == original, label + " undo");
        page->redoWithCursor();
        verify(label + " redo");
      }
    }
  }
  load("L" + styled + "R");
  select("AB", true);
  ime("zhong", {});
  ime({}, {});
  check(page->textCursor().selectedText() == "AB" && !page->history.canUndo() &&
        editor->currentMarkdown() == "L" + styled + "R", "cancelled composition");
  load(styled);
  page->selectAll();
  QTextCharFormat special;
  special.setVerticalAlignment(QTextCharFormat::AlignSuperScript);
  page->mergeCurrentCharFormat(special);
  QTest::keyClicks(page, "X");
  verify("regular properties of superscript");
  check(page->currentCharFormat().verticalAlignment() == QTextCharFormat::AlignNormal, "no superscript leakage");
  auto choose = [&](const QString &face) {
    QTest::mouseClick(family, Qt::LeftButton, {}, {family->width() - 8, family->height() / 2});
    app.processEvents();
    auto *view = family->view();
    const auto index = family->model()->index(family->findText(face), 0);
    check(index.isValid() && view->isVisible(), "font popup");
    view->scrollTo(index, QAbstractItemView::PositionAtCenter);
    app.processEvents();
    const auto at = view->visualRect(index).center();
    QTest::mouseMove(view->viewport(), QPoint(2, 2));
    QTest::mouseMove(view->viewport(), at);
    QTest::mouseClick(view->viewport(), Qt::LeftButton, {}, at);
    check(QTest::qWaitFor([&]{return !view->isVisible();},600), "popup accepted");
    app.processEvents();
  };
  load("abc");
  for (const auto &face : {fonts.otherLatin, fonts.latin, fonts.primary}) {
    page->selectAll();
    choose(face);
    check(page->document()->find("a").charFormat().fontFamilies().toStringList() == QStringList{face} &&
          !FontMeta::inheritedFamily(page->document()->find("a").charFormat()), "first click selection " + face);
  }
  page->moveCursor(QTextCursor::End);
  choose(fonts.otherLatin);
  QTest::keyClicks(page, "X");
  check(page->document()->find("X").charFormat().fontFamilies().toStringList() == QStringList{fonts.otherLatin},
        "first click insertion");
  load(styled);
  page->selectAll();
  QTest::keyClick(page, Qt::Key_Backspace);
  choose("<默认>");
  ime("zhong", {});
  ime({}, "中X");
  const auto restored = page->document()->find("X").charFormat();
  check(FontMeta::inheritedFamily(restored) && restored.fontFamilies().toStringList() == QStringList{fonts.latin}
        && page->document()->find("中").charFormat().fontFamilies().toStringList() == QStringList{fonts.primary},
        "reset after deletion resolves the new script");
  check(restored.fontWeight() == expected.fontWeight() && restored.fontItalic() &&
        restored.fontUnderline() && restored.fontStrikeOut() && restored.foreground() == expected.foreground() &&
        restored.background() == expected.background() && Markdown::authoredPointSize(restored) == 19,
        "resetting the family must not clear other attributes");
  load({});
  QTest::keyClicks(page, "X");
  const auto fresh = page->document()->find("X").charFormat();
  check(FontMeta::inheritedFamily(fresh) && fresh.fontWeight() < QFont::Bold &&
        !fresh.fontItalic() && !fresh.fontStrikeOut() && !fresh.fontUnderline() &&
        Markdown::authoredPointSize(fresh) <= 0, "format leaked to a new document");
  const auto beforeReset = editor->currentMarkdown();
  const auto queue = preferences().value("fontQueue");
  const auto english = preferences().value("englishFontOverride");
  const auto queueMode = preferences().value("useFontQueue");
  editor->setReadOnly(true);
  app.processEvents();
  choose("<默认>");
  check(preferences().value("fontQueue") == queue &&
        preferences().value("englishFontOverride") == english &&
        preferences().value("useFontQueue") == queueMode &&
        editor->currentMarkdown() == beforeReset, "read-only reset must leave preferences and source intact");
  return int(failures != 0);
}
} // namespace replacement_format_probe
