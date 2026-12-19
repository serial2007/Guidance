#include "tests/probe.h"
#include <QtTest/QTest>

namespace paragraph_default_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("FAIL %s", what);
}

static QAction *action(Diary &d, const QString &name) {
  for (auto *a : d.findChildren<QAction *>())
    if (a->text() == name)
      return a;
  qFatal("missing action %s", qPrintable(name));
}

static void setParagraph(Diary &d, const QString &scope, QList<int> values, bool cancel = false) {
  auto *a = action(d, "段落和行距…");
  check(a->isEnabled(), "paragraph dialog available");
  QTimer::singleShot(0, &d, [&] {
    auto *dialog = qobject_cast<QDialog *>(QApplication::activeModalWidget());
    check(dialog && dialog->windowTitle() == "段落", "paragraph dialog");
    auto *combo = dialog->findChild<QComboBox *>();
    check(combo && combo->findText(scope) >= 0, "scope available");
    combo->setCurrentText(scope);
    auto fields = dialog->findChildren<QSpinBox *>();
    if (values.isEmpty())
      dialog->findChild<QCheckBox *>()->setChecked(true);
    else {
      check(fields.size() == values.size(), "all paragraph fields");
      for (int i = 0; i < values.size(); ++i)
        fields[i]->setValue(values[i]);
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
  const auto path = root.filePath("note.md"), other = root.filePath("other.md");
  const QByteArray body = "# Title\n\nalpha\nbeta\n\n- item\n\n```cpp\ncode\n```\n\nend";
  check(QDir().mkpath(store) && MdStore::writeBytes(path, body) &&
        MdStore::writeBytes(other, "other"), "fixtures");
  const QString file = "设为当前文件默认值", global = "设为全局默认值";
  const QList<int> local{17, 21, -5, 6, 0, 150}, shared{8, 4, 23, 1, 18, 125};
  const QList<int> custom{0, 0, 0, 0, 3, 100};
  const QList<int> compact{0, 0, 0, 0, 0, 100};
  auto open = [&](Diary &d) {
    check(d.start(), "open file");
    d.show();
    app.processEvents();
    return dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
  };
  {
    Diary d(store, path);
    auto *page = open(d);
    auto *doc = page->document();
    auto alpha = doc->find("alpha");
    page->setTextCursor(alpha);
    const auto title = d.windowTitle();
    const auto initial = style(alpha.block());
    check(page->pureMarkdown, "pure Markdown");
    setParagraph(d, file, local, true);
    check(style(alpha.block()) == initial, "cancel");
    setParagraph(d, file, local);
    check(style(alpha.block()) == local && style(doc->find("beta").block()) == local,
          "all ordinary paragraphs, including bare line breaks");
    check(page->textCursor().selectedText() == "alpha" && !page->history.canUndo() &&
          title == d.windowTitle(), "view change preserves selection and clean history");
    for (const auto &text : {"Title", "item", "code"})
      check(style(doc->find(text).block()) != local, "structural blocks keep their layout");
    setParagraph(d, global, shared);
    check(style(alpha.block()) == local, "file takes precedence");
    Editor *ed = nullptr;
    for (auto *w : d.findChildren<QWidget *>())
      if ((ed = dynamic_cast<Editor *>(w)))
        break;
    check(ed, "editor");
    ed->showSource(true);
    app.processEvents();
    check(ed->inSource() && ed->currentMarkdown() == body, "default does not rewrite source");
    ed->showSource(false);
    app.processEvents();
    check(page->isVisible() && style(page->document()->find("alpha").block()) == local, "source round trip");
    page->moveCursor(QTextCursor::End);
    QTest::keyClick(page, Qt::Key_Return);
    QTest::keyClicks(page, "new");
    check(style(page->textCursor().block()) == local, "new paragraph");
    action(d, "保存")->trigger();
    QFile saved(path);
    check(saved.open(QIODevice::ReadOnly) && saved.readAll() == body + "\nnew" &&
          !QFile::exists(path + ".html"), "plain Markdown stays portable");
    check(d.close(), "close");
  }
  {
    Diary d(store, other);
    auto *page = open(d);
    check(style(page->document()->begin()) == shared, "global default for another file");
    setParagraph(d, global, {});
    check(style(page->document()->begin()).last() == 100, "restore built-in spacing");
    setParagraph(d, global, shared);
    check(d.close(), "close other");
  }
  {
    Diary d(store, path);
    auto *page = open(d);
    check(style(page->document()->find("new").block()) == local, "reopened file");
    action(d, "Markdown")->trigger();
    page->setTextCursor(page->document()->find("alpha"));
    setParagraph(d, "选中段落", custom);
    page->setTextCursor(page->document()->find("beta"));
    setParagraph(d, "选中段落", compact);
    action(d, "保存")->trigger();
    check(QFile::exists(path + ".html"), "explicit spacing gets a companion");
    check(d.close(), "close styled file");
  }
  {
    Diary d(store, path);
    auto *page = open(d);
    setParagraph(d, file, {});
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
    Diary d(store);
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
    setParagraph(d, file, local);
    check(style(page->document()->begin()) == local, "empty entry");
    page->insertPlainText("first");
    action(d, "保存")->trigger();
    tree->setCurrentItem(second);
    check(style(page->document()->begin()) == shared, "entry defaults are isolated");
    tree->setCurrentItem(first);
    check(page->toPlainText() == "first" && style(page->document()->begin()) == local, "return to saved entry");
    page->undoWithCursor();
    check(page->document()->isEmpty(), "undo inserted text");
    check(style(page->document()->begin()) == local, "undo text keeps the entry default");
    page->redoWithCursor();
    action(d, "保存")->trigger();
    check(d.close(), "close notebook");
  }
  return 0;
}
} // namespace paragraph_default_probe
