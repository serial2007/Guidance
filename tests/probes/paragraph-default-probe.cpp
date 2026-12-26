#include "tests/probe.h"
#include <QtTest/QTest>

namespace paragraph_default_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("FAIL %s", what);
}

static QAction *action(NotebookWindow &d, const QString &name) {
  for (auto *a : d.findChildren<QAction *>())
    if (a->text() == name)
      return a;
  qFatal("missing action %s", qPrintable(name));
  Q_UNREACHABLE();
}

static void setParagraph(NotebookWindow &d, const QString &scope, QList<int> values, bool cancel = false) {
  auto *a = action(d, "段落和行距…");
  check(a->isEnabled(), "paragraph dialog available");
  QTimer::singleShot(0, &d, [&] {
    auto *dialog = qobject_cast<QDialog *>(QApplication::activeModalWidget());
    check(dialog && dialog->windowTitle() == "段落", "paragraph dialog");
    auto *combo = dialog->findChild<QComboBox *>();
    check(combo && combo->findText(scope) >= 0, "scope available");
    check(combo->findText("设为当前文件默认值") < 0, "no file-specific paragraph preferences");
    combo->setCurrentText(scope);
    auto fields = dialog->findChildren<QSpinBox *>();
    if (values.isEmpty())
      dialog->findChild<QCheckBox *>()->setChecked(true);
    else {
      auto *height = dialog->findChild<QDoubleSpinBox *>();
      check(height && fields.size() + 1 == values.size(), "all paragraph fields");
      for (int i = 0; i < fields.size(); ++i)
        fields[i]->setValue(values[i]);
      height->setValue(values.last());
    }
    if (cancel)
      dialog->reject();
    else
      dialog->accept();
  });
  a->trigger();
  QApplication::processEvents();
}

static QList<int> style(const QTextBlock &block) {
  auto f = LayoutMeta::logicalSpacing(block.blockFormat());
  return {qRound(f.doubleProperty(LayoutMeta::BaseLeft)), qRound(f.doubleProperty(LayoutMeta::BaseRight)),
          qRound(f.textIndent()), qRound(f.topMargin()), qRound(f.bottomMargin()), qRound(f.lineHeight())};
}

int run(int argc, char **argv) {
  qputenv("QT_FORCE_STDERR_LOGGING", "1");
  QApplication app(argc, argv);
  QTemporaryDir root;
  const auto store = root.filePath("library");
  dataDirectory() = store;
  initializePreferences(preferences());
  const auto path = root.filePath("note.md"), other = root.filePath("other.md");
  const QByteArray body = "# Title\n\nalpha\nbeta\n\n- item\n\n```cpp\ncode\n```\n\nend";
  check(QDir().mkpath(store) && MdStore::writeBytes(path, body) &&
        MdStore::writeBytes(other, QString("域名空间是一棵层次树，例如 com、org、edu。").repeated(30).toUtf8()),
        "fixtures");
  const QString global = "设为全局默认值";
  const QList<int> alternate{17, 21, -5, 6, 0, 150}, shared{8, 4, 23, 1, 18, 125};
  const QList<int> custom{0, 0, 0, 0, 3, 115};
  const QList<int> compact{0, 0, 0, 0, 0, 100};
  auto open = [&](NotebookWindow &d) {
    check(d.start(), "open file");
    d.show();
    app.processEvents();
    return dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
  };
  {
    NotebookWindow d(store, path);
    auto *page = open(d);
    auto *doc = page->document();
    auto alpha = doc->find("alpha");
    page->setTextCursor(alpha);
    const auto title = d.windowTitle();
    const auto initial = style(alpha.block());
    check(initial.last() == 125, "unconfigured body line spacing");
    check(page->pureMarkdown, "pure Markdown");
    auto *spacing = d.findChild<QComboBox *>("lineSpacingPercent");
    check(spacing && spacing->isVisible() && spacing->currentText() == "125%",
          "spacing control on the format toolbar");
    spacing->activated(spacing->findText("137.5%"));
    check(LayoutMeta::logicalSpacing(alpha.blockFormat()).lineHeight() == 137.5 &&
          LayoutMeta::logicalSpacing(doc->find("beta").blockFormat()).lineHeight() == 137.5,
          "Markdown spacing is a global preference");
    spacing->activated(spacing->findText("125%"));
    check(style(alpha.block()) == initial, "choose 125%");
    spacing->activated(spacing->findText("137.5%"));
    spacing->activated(0);
    check(spacing->currentText() == "125%" && style(alpha.block()) == initial, "restore built-in global line spacing");
    setParagraph(d, global, shared, true);
    check(style(alpha.block()) == initial, "cancel");
    setParagraph(d, global, shared);
    check(style(alpha.block()) == shared && style(doc->find("beta").block()) == shared,
          "all ordinary paragraphs, including bare line breaks");
    check(page->textCursor().selectedText() == "alpha" && !page->history.canUndo() &&
          title == d.windowTitle(), "view change preserves selection and clean history");
    for (const auto &text : {"Title", "item", "code"})
      check(style(doc->find(text).block()).last() == 125 && style(doc->find(text).block()) != shared,
            "structural blocks follow line height but keep their margins");
    Editor *ed = nullptr;
    for (auto *w : d.findChildren<QWidget *>())
      if ((ed = dynamic_cast<Editor *>(w)))
        break;
    check(ed, "editor");
    ed->showSource(true);
    app.processEvents();
    check(!spacing->isEnabled(), "no paragraph formatting in source");
    check(ed->inSource() && ed->currentMarkdown() == body, "default does not rewrite source");
    ed->showSource(false);
    app.processEvents();
    check(page->isVisible() && style(page->document()->find("alpha").block()) == shared, "source round trip");
    page->moveCursor(QTextCursor::End);
    QTest::keyClick(page, Qt::Key_Return);
    QTest::keyClicks(page, "new");
    check(style(page->textCursor().block()) == shared, "new paragraph");
    spacing->activated(spacing->findText("137.5%"));
    action(d, "保存")->trigger();
    QFile saved(path);
    check(saved.open(QIODevice::ReadOnly) && saved.readAll() == body + "\n\nnew" &&
          !QFile::exists(path + ".html"), "plain Markdown stays portable");
    check(d.close(), "close");
  }
  {
    preferences().setValue("fontSize", 11);
    preferences().setValue("bodyZoomFactor", 2.1);
    NotebookWindow d(store, other);
    auto *page = open(d);
    check(style(page->document()->begin()).mid(0, 5) == shared.mid(0, 5) &&
          LayoutMeta::logicalSpacing(page->document()->begin().blockFormat()).lineHeight() == 137.5,
          "Markdown toolbar changes only global spacing across files");
    setParagraph(d, global, {});
    const auto paragraph = page->document()->begin();
    auto spacing = [&] {
      page->document()->documentLayout()->blockBoundingRect(paragraph);
      const auto *layout = paragraph.layout();
      check(layout->lineCount() > 1, "wrapped paragraph");
      const auto first = layout->lineAt(0), second = layout->lineAt(1);
      return second.y() + second.ascent() - first.y() - first.ascent();
    };
    const auto normal = spacing();
    check(style(paragraph).last() == 125, "restore built-in spacing");
    setParagraph(d, global, {0, 0, 0, 0, 18, 100});
    const auto single = spacing();
    check(normal == qCeil(single * 125 / 100), "built-in wrapped line spacing");
    for (int percent : {110, 115, 150}) {
      setParagraph(d, global, {0, 0, 0, 0, 18, percent});
      check(style(paragraph).last() == percent && spacing() == qCeil(single * percent / 100),
            "global spacing scales the same wrapped baselines");
    }
    setParagraph(d, global, shared);
    check(d.close(), "close other");
  }
  {
    NotebookWindow d(store, path);
    auto *page = open(d);
    check(style(page->document()->find("new").block()) == shared, "reopened file");
    action(d, "Markdown")->trigger();
    page->setTextCursor(QTextCursor(page->document()->find("alpha").block()));
    setParagraph(d, "当前段落", custom);
    check(style(page->textCursor().block()) == custom, "current paragraph overrides default spacing");
    page->setTextCursor(page->document()->find("beta"));
    setParagraph(d, "选中段落", compact);
    action(d, "保存")->trigger();
    check(!QFile::exists(path + ".html"), "explicit spacing stays inline");
    check(d.close(), "close styled file");
  }
  {
    NotebookWindow d(store, path);
    auto *page = open(d);
    auto *doc = page->document();
    check(style(doc->find("alpha").block()) == custom && style(doc->find("beta").block()) == compact &&
          style(doc->find("new").block()) == shared, "explicit spacing, including zero, survives reopening");
    page->setTextCursor(QTextCursor(doc->find("beta").block()));
    setParagraph(d, "当前段落", {});
    check(style(doc->find("beta").block()) == shared, "restore default after explicit zero spacing");
    page->setTextCursor(doc->find("alpha"));
    setParagraph(d, "选中段落", {});
    check(style(doc->find("alpha").block()) == shared, "remove explicit paragraph override");
    action(d, "保存")->trigger();
    check(d.close(), "close reset file");
  }
  {
    NotebookWindow d(store);
    auto *page = open(d);
    Tree *tree = nullptr;
    for (auto *w : d.findChildren<QWidget *>())
      if ((tree = dynamic_cast<Tree *>(w)))
        break;
    check(tree && tree->currentItem(), "notebook");
    auto *first = tree->currentItem();
    first->setText(0, "First");
    auto *second = new Entry(first, "Second");
    second->setData(0, Body, "second");
    setParagraph(d, global, alternate);
    check(style(page->document()->begin()) == alternate, "empty entry");
    page->insertPlainText("first");
    action(d, "保存")->trigger();
    tree->setCurrentItem(second);
    check(style(page->document()->begin()) == alternate, "all entries share one default");
    tree->setCurrentItem(first);
    check(page->toPlainText() == "first" && style(page->document()->begin()) == alternate, "return to saved entry");
    page->undoWithCursor();
    check(page->document()->isEmpty(), "undo inserted text");
    check(style(page->document()->begin()) == alternate, "undo text keeps the global default");
    page->redoWithCursor();
    setParagraph(d, global, shared);
    action(d, "保存")->trigger();
    check(d.close(), "close notebook");
  }
  const auto richPath = root.filePath("spacing.md");
  check(MdStore::writeBytes(richPath, "alpha\nbeta\ngamma"), "toolbar fixture");
  {
    NotebookWindow d(store, richPath);
    auto *page = open(d);
    action(d, "Markdown")->trigger();
    auto *doc = page->document();
    auto *spacing = d.findChild<QComboBox *>("lineSpacingPercent");
    auto alpha = doc->find("alpha");
    page->setTextCursor(alpha);
    setParagraph(d, "选中段落", custom);
    auto range = alpha;
    range.setPosition(doc->find("gamma").block().position(), QTextCursor::KeepAnchor);
    page->setTextCursor(range);
    spacing->setFocus();
    spacing->lineEdit()->selectAll();
    QTest::keyClicks(spacing, "137");
    QTest::keyClick(spacing, Qt::Key_Return);
    app.processEvents();
    check(style(alpha.block()).last() == 137 && style(doc->find("beta").block()).last() == 137 &&
          style(doc->find("gamma").block()) == shared, "numeric entry respects selection boundary");
    page->undoWithCursor();
    check(style(doc->find("alpha").block()) == custom && style(doc->find("beta").block()) == shared,
          "undo as one edit");
    page->redoWithCursor();
    page->setTextCursor(doc->find("beta"));
    check(spacing->currentText() == "137%", "toolbar follows cursor");
    QTimer::singleShot(0, spacing, [&] {
      auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
      check(dialog && dialog->windowTitle() == "行距选项", "spacing dialog");
      for (auto *button : dialog->findChildren<QPushButton *>())
        if (button->text() == "设置为默认") {
          button->click();
          return;
        }
      qFatal("missing default action");
    });
    spacing->activated(1);
    check(style(doc->find("gamma").block()) == QList<int>{8, 4, 23, 1, 18, 137},
          "global line spacing preserves global margins");
    setParagraph(d, global, shared);
    check(style(doc->find("beta").block()) == shared && style(doc->find("alpha").block()).last() == 137,
          "making default clears only the selected paragraph override");
    spacing->activated(spacing->findText("137.5%"));
    alpha = doc->find("alpha");
    page->setTextCursor(alpha);
    spacing->activated(0);
    check(style(alpha.block()) == QList<int>{0, 0, 0, 0, 3, 125} && spacing->currentText() == "125%",
          "reset only line spacing");
    const auto html = RichDocument::write(doc);
    check(!html.left(html.indexOf("alpha")).contains("line-height:") && html.contains("line-height:137.5%"),
          "reset clears CSS, explicit percentage remains");
    action(d, "保存")->trigger();
    check(d.close(), "close toolbar fixture");
  }
  {
    NotebookWindow d(store, richPath);
    auto *page = open(d);
    setParagraph(d, global, alternate);
    auto *doc = page->document();
    check(style(doc->find("alpha").block()) == QList<int>{0, 0, 0, 0, 3, 150} &&
          style(doc->find("beta").block()).mid(0, 5) == alternate.mid(0, 5) &&
          LayoutMeta::logicalSpacing(doc->find("beta").blockFormat()).lineHeight() == 137.5 &&
          style(doc->find("gamma").block()) == alternate, "independent inheritance after reopening");
    check(d.close(), "close reopened toolbar fixture");
  }
  return 0;
}
} // namespace paragraph_default_probe
