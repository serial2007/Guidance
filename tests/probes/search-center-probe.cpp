#include "tests/probe.h"
#include <QtTest/QTest>

namespace search_center_probe {
static void check(bool ok, const char *reason) {
  if (!ok)
    qFatal("search-center: %s", reason);
}
template<class T> static T *view(QWidget &window) {
  for (auto *widget : window.findChildren<QWidget *>())
    if (auto *v = dynamic_cast<T *>(widget))
      return v;
  qFatal("missing view");
  Q_UNREACHABLE();
}
static QPushButton *button(QWidget &panel, const QString &text) {
  for (auto *b : panel.findChildren<QPushButton *>())
    if (b->text() == text)
      return b;
  qFatal("missing button %s", qPrintable(text));
  return nullptr;
}
template<class Edit> static void checkCentered(Edit *edit, const QTextCursor &cursor, const char *reason) {
  QTextCursor at = cursor;
  at.setPosition(cursor.selectionStart());
  const QRect rect = edit->cursorRect(at);
  const int center = rect.center().y();
  const int expected = edit->viewport()->height() / 2;
  if (qAbs(center - expected) > qMax(12, rect.height())) {
    fprintf(stderr, "%s: center=%d expected=%d height=%d scroll=%d\n", reason, center, expected,
            rect.height(), edit->verticalScrollBar()->value());
  }
  check(qAbs(center - expected) <= qMax(12, rect.height()), reason);
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  initializePreferences(preferences());
  const QDir book(data.path());
  check(book.mkpath("main/A"), "create library");
  auto save = [&](const QString &name, const QString &body) {
    check(MdStore::writeBytes(book.filePath("main/A/" + name + ".md"), body.toUtf8()), "write fixture");
  };
  const QString target = QStringLiteral("needle目标词");
  QString longBody;
  for (int i = 0; i < 140; ++i) {
    if (i == 88)
      longBody += target + " 结束\n\n";
    else
      longBody += QString("第%1段 填充文字用于滚动测试。\n\n").arg(i);
  }
  const QString overlap = QStringLiteral("哈哈哈哈开头\n\n普通哈哈哈哈\n\n目标 哈哈 结束");
  save("README", "index");
  save("One", longBody);
  save("Two", overlap);
  createTestIndex(book, {QJsonObject{{"kind","first"},{"sourcePath","a"},{"title","A"},{"file","main/A/README.md"}},
      QJsonObject{{"kind","second"},{"owner","a"},{"sourcePath","one"},{"title","One"},{"file","main/A/One.md"}},
      QJsonObject{{"kind","second"},{"owner","a"},{"sourcePath","two"},{"title","Two"},{"file","main/A/Two.md"}}});
  NotebookWindow window(data.path());
  check(window.start("main/A/README.md"), "start");
  window.resize(1320, 800);
  window.show();
  app.processEvents();
  auto action = [&](const QString &name) {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == name)
        return a;
    qFatal("missing action: %s", qPrintable(name));
    Q_UNREACHABLE();
  };
  auto *page = view<WritingPage>(window);
  auto *source = view<QMarkdownTextEdit>(window);
  window.activateWindow();
  check(QTest::qWaitFor([&] { return window.isActiveWindow(); }), "active window");
  // LibrarySearch locates overlapping occurrences at the exact result line.
  action("在文件中搜索…")->trigger();
  app.processEvents();
  auto *input = window.findChild<QLineEdit *>("libraryQuery");
  auto *tree = window.findChild<QTreeWidget *>("libraryResults");
  auto libraryFind = [&](const QString &needle) {
    input->setText(needle);
    QTest::keyClick(input, Qt::Key_Return);
    check(QTest::qWaitFor([&] { return tree->topLevelItemCount() >= 1; }, 5000), "library results");
  };
  libraryFind(QStringLiteral("哈哈"));
  QTreeWidgetItem *group = nullptr;
  for (int i = 0; i < tree->topLevelItemCount(); ++i)
    if (tree->topLevelItem(i)->text(0) == "Two")
      group = tree->topLevelItem(i);
  check(group && group->childCount() == 3, "three overlapping result lines");
  const QStringList lines{overlap.split("\n\n")};
  for (int i = 0; i < group->childCount(); ++i) {
    tree->itemActivated(group->child(i), 0);
    app.processEvents();
    const QString text = page->toPlainText();
    const int expected = text.indexOf("哈哈", i ? text.indexOf(lines[i]) : 0);
    check(page->textCursor().selectionStart() == expected &&
          page->textCursor().selectedText() == QStringLiteral("哈哈"),
          "overlapping occurrence uses Ctrl+F match order");
  }
  // Both search entry points center the match in rendered and source views.
  libraryFind(target);
  QTreeWidgetItem *one = tree->topLevelItem(0)->text(0) == "One" ? tree->topLevelItem(0) : tree->topLevelItem(1);
  check(one->text(0) == "One" && one->childCount() == 1, "one library hit");
  auto *hit = one->child(0);
  tree->itemActivated(hit, 0);
  app.processEvents();
  check(page->textCursor().selectedText() == target, "library rendered selection");
  checkCentered(page, page->textCursor(), "library rendered centered");
  window.windowCommand({{"command","source"}});
  app.processEvents();
  tree->itemActivated(hit, 0);
  app.processEvents();
  check(source->textCursor().selectedText() == target, "library source selection");
  checkCentered(source, source->textCursor(), "library source centered");
  // Local Ctrl+F centers in the active view as well.
  window.windowCommand({{"command","open"},{"arg","one"}});
  window.windowCommand({{"command","render"}});
  page->setFocus();
  check(QTest::qWaitFor([&] { return page->hasFocus(); }), "page focus");
  QTest::keyClick(page, Qt::Key_F, Qt::ControlModifier);
  app.processEvents();
  auto *scope = window.findChild<QComboBox *>("searchScope");
  auto *panel = scope->parentWidget();
  auto fields = panel->findChildren<QLineEdit *>();
  check(fields.size() == 2, "local search fields");
  auto *needle = fields.first();
  needle->setText(target);
  button(*panel, "查找")->click();
  app.processEvents();
  check(page->textCursor().selectedText() == target, "local rendered selection");
  checkCentered(page, page->textCursor(), "local rendered centered");
  QTest::keyClick(needle, Qt::Key_Escape);
  app.processEvents();
  window.windowCommand({{"command","source"}});
  source->setFocus();
  check(QTest::qWaitFor([&] { return source->hasFocus(); }), "source focus");
  QTest::keyClick(source, Qt::Key_F, Qt::ControlModifier);
  app.processEvents();
  needle->setText(target);
  button(*panel, "查找")->click();
  app.processEvents();
  check(source->textCursor().selectedText() == target, "local source selection");
  checkCentered(source, source->textCursor(), "local source centered");
  window.close();
  return 0;
}
} // namespace search_center_probe
