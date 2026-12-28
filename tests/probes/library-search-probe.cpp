#include "tests/probe.h"
#include <QtTest/QTest>

namespace library_search_probe {
static void check(bool ok, const char *reason) {
  if (!ok)
    qFatal("library-search: %s", reason);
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
  save("README", "index");
  save("One", "# introduction\n\n<span style=\"color:red\" title=\"hit\">hit</span> here hit\n\nsecond **hit**");
  save("Two", "private hit");
  createTestIndex(book, {QJsonObject{{"kind","first"},{"sourcePath","a"},{"title","A"},{"file","main/A/README.md"}},
      QJsonObject{{"kind","second"},{"owner","a"},{"sourcePath","one"},{"title","One"},{"file","main/A/One.md"}},
      QJsonObject{{"kind","second"},{"owner","a"},{"sourcePath","two"},{"title","Two"},{"file","main/A/Two.md"},{"private",true}}});
  NotebookWindow window(data.path());
  check(window.start("main/A/README.md"), "start");
  window.resize(1650, 820);
  window.show();
  app.processEvents();
  auto action = [&](const QString &name) {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == name)
        return a;
    qFatal("missing action: %s", qPrintable(name));
    Q_UNREACHABLE();
  };
  auto *outline = window.findChild<QTreeWidget *>("headingOutline");
  if (!outline->isVisible())
    action("大纲")->trigger();
  action("在文件中搜索…")->trigger();
  app.processEvents();
  auto *inner = window.findChild<QSplitter *>("outlineSplit");
  auto *scope = window.findChild<QComboBox *>("libraryScope");
  auto *panel = window.findChild<QWidget *>("librarySearch");
  check(inner && panel && scope && scope->isVisible() && inner->indexOf(panel) == 1 &&
        inner->count() == 3 && inner->widget(0)->isAncestorOf(outline), "search next to outline");
  {
    auto *search = dynamic_cast<LibrarySearch *>(panel);
    const auto needle = QStringLiteral("a\u00a0b");
    const auto raw = QStringLiteral("a b\n\na&nbsp;b\u2028") + needle;
    QTextDocument source;
    source.setPlainText(raw);
    check(search, "library search control");
    const auto found = search->locate({{}, {}, {}, needle, 3, 2}, &source, true);
    check(!found.isNull() && found.selectionStart() == raw.lastIndexOf(needle) &&
          found.selectedText() == needle, "source search keeps nonbreaking spaces and entity offsets");
  }
  check(panel->findChild<QToolBar *>()->height() == 43, "shared header");
  check(outline->isVisible() && panel->x() > inner->widget(0)->x() &&
        panel->x() < inner->widget(2)->x() &&
        outline->mapTo(&window, QPoint()).y() == window.findChild<QLineEdit *>("libraryQuery")->mapTo(&window, QPoint()).y(),
        "search input starts level with outline content");
  auto options = [&](QWidget *pane, const QString &name, const QString &item) {
    QToolButton *more = nullptr;
    for (auto *button : pane->findChildren<QToolButton *>())
      if (button->accessibleName() == name) {
        check(!more, "duplicate sidebar options");
        more = button;
      }
    check(more && more->isVisible() && more->toolTip() == name && more->text().isEmpty() &&
          !more->icon().isNull() && more->size() == Editor::sidebarButtonSize, "sidebar options icon and name");
    check(!more->menu(), "no extra menu arrow");
    QTest::keyClick(more, Qt::Key_Space);
    auto *menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
    check(menu && !menu->actions().isEmpty() && menu->actions().first()->text() == item, "keyboard opens sidebar options");
    menu->close();
    app.processEvents();
  };
  options(inner->widget(0), "大纲选项", "全部展开");
  options(panel, "搜索与索引选项", "区分大小写");
  auto *input = window.findChild<QLineEdit *>("libraryQuery");
  auto *tree = window.findChild<QTreeWidget *>("libraryResults");
  auto *secret = window.findChild<QAction *>("indexPrivate");
  check(input && tree && secret && !secret->isChecked(), "search controls");
  auto find = [&](const QString &needle, int count) {
    input->setText(needle);
    QTest::keyClick(input, Qt::Key_Return);
    check(QTest::qWaitFor([&] { return tree->topLevelItemCount() == count; }, 5000), "result group count");
  };
  input->setText("private");
  find("hit", 1);
  auto *group = tree->topLevelItem(0);
  check(group->text(0) == "One" && group->childCount() == 2, "one preview per line");
  check(group->child(0)->text(0).contains("hit here hit") &&
        !group->child(0)->text(0).contains('<') && !group->child(0)->toolTip(0).contains("color"),
        "preview omits HTML and CSS");
  tree->itemActivated(group->child(0), 0);
  app.processEvents();
  const auto read = window.windowCommand({{"command","read"}});
  check(read["file"].toString() == book.filePath("main/A/One.md") && read["selection"] == "hit" && read["source"] == false,
        "activate matching rendered range");
  tree->itemActivated(group->child(1), 0);
  const auto second = window.windowCommand({{"command","read"}});
  check(second["selection"] == "hit" && second["start"].toInt() > read["end"].toInt() + 8,
        "repeated hits on previous line count separately");
  window.windowCommand({{"command","open"},{"arg","main/A/README.md"}});
  window.windowCommand({{"command","source"}});
  tree->itemActivated(group->child(0), 0);
  const auto raw = window.windowCommand({{"command","read"}});
  check(raw["file"].toString() == book.filePath("main/A/One.md") && raw["source"] == true && raw["selection"] == "hit" &&
        raw["start"].toInt() > 40, "source stays active and skips attribute matches");
  window.windowCommand({{"command","open"},{"arg","main/A/README.md"}});
  window.windowCommand({{"command","render"}});
  tree->itemActivated(group->child(1), 0);
  const auto again = window.windowCommand({{"command","read"}});
  check(again["source"] == false && again["start"] == second["start"],
        "search ignores the destination's saved source view");
  action("私密视图")->trigger();
  check(secret->isEnabled(), "private option enabled");
  NotebookWindow peer(data.path());
  check(peer.start("main/A/README.md"), "open same notebook in another window");
  peer.show();
  app.processEvents();
  for (auto *a : peer.findChildren<QAction *>())
    if (a->text() == "在文件中搜索…")
      a->trigger();
  auto *other = peer.findChild<QAction *>("indexPrivate");
  check(other && other->isEnabled() && !other->isChecked(), "peer privacy control");
  const QDir cache(QDir(QStandardPaths::writableLocation(QStandardPaths::CacheLocation))
                       .filePath("fulltext/" + AppCache::pathId(book.canonicalPath())));
  secret->trigger();
  check(other->isChecked(), "opt in mirrored");
  other->trigger();
  check(!secret->isChecked(), "peer opted out");
  secret->trigger();
  check(QTest::qWaitFor([&] {
    return !QDir(cache.filePath("private")).entryList({"*.idx"}, QDir::Files).isEmpty() &&
           !cache.exists("index.lock");
  }, 5000), "latest opt-in wins across queued purges");
  action("搜索私密词条")->trigger();
  find("hit", 2);
  auto choose = [&](int index, int expected) {
    scope->setCurrentIndex(index);
    scope->activated(index);
    check(QTest::qWaitFor([&] { return tree->topLevelItemCount() == expected; }, 5000), "scoped results");
  };
  choose(LibrarySearch::Current, 1);
  choose(LibrarySearch::Atlas, 2);
  choose(LibrarySearch::Subtree, 1);
  choose(LibrarySearch::Notebook, 2);
  other->trigger();
  check(peer.close(), "close initiating window");
  check(QTest::qWaitFor([&] {
    return !cache.exists("private") && !cache.exists("clear-private.lock");
  }, 5000), "closing peer must not abandon private cleanup");
  action("私密视图")->trigger();
  check(!secret->isChecked() && !secret->isEnabled(), "clear private index preference");
  find("hit", 1);
  check(tree->topLevelItem(0)->text(0) == "One", "drop private results");
  window.activateWindow();
  input->setFocus();
  check(QTest::qWaitFor([&] { return input->hasFocus(); }), "return focus from peer");
  QTest::keyClick(input, Qt::Key_Escape);
  app.processEvents();
  check(panel->isHidden(), "close search with Escape");
  window.close();
  QThreadPool::globalInstance()->waitForDone();
  return 0;
}
} // namespace library_search_probe
