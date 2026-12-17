#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>
#include <iostream>

static void check(bool ok, const char *message) {
  if (!ok) {
    std::cerr << "FAIL " << message << '\n';
    exit(1);
  }
}

int main(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  check(GrammarCheck::check("今天。。", "zh").size() == 1 &&
            GrammarCheck::check("猫がが", "ja").size() == 1 &&
            GrammarCheck::check("a hour, an user, a university", "en").size() ==
                2 &&
            GrammarCheck::check("They\n\nis", "en").isEmpty(),
        "punctuation, particles, articles and paragraph boundaries");
  {
    Diary diary(data.path());
    check(diary.start(), "open");
    diary.show();
    app.processEvents();
    auto *split = qobject_cast<QSplitter *>(diary.centralWidget());
    auto *first =
        diary.menuBar()->findChild<QToolButton *>("firstColumnVisible");
    auto *second =
        diary.menuBar()->findChild<QToolButton *>("secondColumnVisible");
    check(split && first && second && first->isVisible() &&
              second->isVisible() && !first->icon().isNull() &&
              !second->icon().isNull(),
          "menu icons");
    first->click();
    check(split->widget(0)->isHidden() && !split->widget(1)->isHidden(),
          "hide first");
    second->click();
    check(split->widget(1)->isHidden() && split->widget(2)->isVisible(),
          "hide both");
    first->click();
    check(!split->widget(0)->isHidden() && split->widget(1)->isHidden(),
          "show first");
    auto *page = diary.findChild<QTextEdit *>();
    auto *status = diary.findChild<QToolButton *>("grammarStatus");
    QToolButton *mode = nullptr;
    for (auto *button : diary.findChildren<QToolButton *>())
      if (button->toolTip() == "源码")
        mode = button;
    auto action = [&](const QString &name) -> QAction * {
      for (auto *a : diary.findChildren<QAction *>())
        if (a->text() == name)
          return a;
      return nullptr;
    };
    auto *toggle = action("语法检查");
    check(mode && status && page && toggle && !toggle->isChecked(), "controls");
    page->insertPlainText("我的的书。 He are here. ですです");
    toggle->trigger();
    check(status->isVisible() && page->extraSelections().size() == 3,
          "auto check");
    for (const auto &p : QList<QPair<QString, QString>>{
             {"中文", "的的"}, {"英文", "He are"}, {"日文", "ですです"}}) {
      auto *choice = action(p.first);
      check(choice && choice->isCheckable(), "language menu");
      choice->trigger();
      auto issues = page->extraSelections();
      check(issues.size() == 1 &&
                issues.first().cursor.selectedText() == p.second &&
                issues.first().format.background().style() == Qt::NoBrush &&
                issues.first().format.underlineStyle() ==
                    QTextCharFormat::WaveUnderline,
            "language-specific underline");
      status->click();
      check(page->textCursor().selectedText() == p.second, "jump to issue");
    }
    action("英文")->trigger();
    mode->click();
    auto *source = diary.findChild<QMarkdownTextEdit *>();
    source->setPlainText(
        "They is here.\n\n`He are` $\\text{He are}$\n\n```cpp\nHe are\n```");
    QTest::qWait(500);
    check(page->extraSelections().isEmpty() &&
              source->extraSelections().isEmpty() && !status->isVisible(),
          "no checking in source mode");
    mode->click();
    check(QTest::qWaitFor([&] { return page->extraSelections().size() == 1; },
                          2000),
          "restart in visual mode, skip code");
    check(page->extraSelections().first().cursor.selectedText() == "They is",
          "prose only");
    page->document()->find("They is").insertText("They are");
    check(QTest::qWaitFor([&] { return page->extraSelections().isEmpty(); },
                          2000),
          "typing refreshes grammar");
    toggle->trigger();
    check(!status->isVisible(), "disable grammar");
    check(diary.close(), "close");
  }
  {
    Diary diary(data.path());
    check(diary.start(), "reopen");
    diary.show();
    app.processEvents();
    auto *split = qobject_cast<QSplitter *>(diary.centralWidget());
    check(!split->widget(0)->isHidden() && split->widget(1)->isHidden(),
          "saved columns");
    check(preferences().value("grammarLanguage").toString() == "en",
          "saved language");
    for (auto *a : diary.findChildren<QAction *>())
      if (a->text() == "恢复默认布局")
        a->trigger();
    check(split->widget(0)->isVisible() && split->widget(1)->isVisible(),
          "reset layout restores both columns");
    split->setSizes({225, 200, split->sizes().at(2)});
    diary.close();
  }
  {
    Diary diary(data.path());
    check(diary.start(), "reopen custom layout");
    diary.show();
    app.processEvents();
    const auto sizes = qobject_cast<QSplitter *>(diary.centralWidget())->sizes();
    check(sizes[0] == 225 && sizes[1] == 200, "preserve saved column widths");
    diary.close();
  }
  QFile md(data.filePath("standalone.md"));
  check(md.open(QIODevice::WriteOnly), "create md");
  md.close();
  Diary diary(data.path(), md.fileName());
  check(diary.start(), "open markdown");
  diary.show();
  app.processEvents();
  for (const auto *name : {"firstColumnVisible", "secondColumnVisible"})
    check(!diary.findChild<QToolButton *>(name)->isVisible(),
          "hide menu icons in standalone");
  check(diary.close(), "close markdown");
}
