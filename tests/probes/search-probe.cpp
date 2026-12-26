#include "tests/probe.h"
#include <QtTest/QTest>
#include <QProgressBar>

namespace search_probe {
static void check(bool ok, const char *message) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", message);
    std::exit(1);
  }
}
template<class T> static T *named(QWidget &window, const QString &name) {
  for (auto *control : window.findChildren<T *>())
    if (control->text() == name)
      return control;
  qFatal("missing %s", qPrintable(name));
  Q_UNREACHABLE();
}
template<class T> static T *view(QWidget &window) {
  for (auto *widget : window.findChildren<QWidget *>())
    if (auto *v = dynamic_cast<T *>(widget))
      return v;
  qFatal("missing view");
  Q_UNREACHABLE();
}

int run(int argc, char **argv) {
  QTemporaryDir data, config;
  qputenv("XDG_CONFIG_HOME", config.path().toUtf8());
  QApplication app(argc, argv);
  dataDirectory() = data.path();
  initializePreferences(preferences());
  NotebookWindow window(data.path());
  check(window.start(), "start");
  window.resize(1320, 800);
  window.show();
  app.processEvents();
  auto *tree = view<Tree>(window);
  auto *branch = view<Branch>(window);
  auto *editor = view<Editor>(window);
  auto *page = view<WritingPage>(window);
  auto *source = view<QMarkdownTextEdit>(window);
  auto action = [&](const char *name) { named<QAction>(window, name)->trigger(); };
  auto *root = tree->currentItem();
  root->setText(0, "A");
  auto entry = [](Item *parent, const char *name, const char *body) {
    auto *item = new Entry(parent, name);
    item->setData(0, Body, body);
    return item;
  };
  auto *left = entry(root, "L", "left key");
  auto *right = entry(root, "R", "nothing 繁**體**字AbC");
  auto *chapter = entry(nullptr, "Chapter", "chapter **key**");
  auto *child = entry(nullptr, "Child", "child KEY");
  auto *last = entry(nullptr, "Last", "last key 繁体字abc");
  branch->appendEntry(root, chapter);
  branch->appendEntry(root, child, chapter);
  branch->appendEntry(root, last);
  auto *other = entry(tree->invisibleRootItem(), "B", "other key");
  auto *secret = entry(tree->invisibleRootItem(), "C", "private key");
  secret->setData(0, Private, true);
  auto *firstCard = entry(nullptr, "第一张", "象徵甲");
  auto *secondCard = entry(nullptr, "第二张", "象**征**乙");
  secondCard->setData(0, Private, true);
  branch->appendEntry(secret, firstCard);
  branch->appendEntry(secret, secondCard);
  page->insertPlainText("key a key b key c key");
  action("保存");
  check(!last->data(0, EntryFile).toString().isEmpty(), "saved entries");
  page->moveCursor(QTextCursor::Start);
  window.activateWindow();
  page->setFocus();
  check(QTest::qWaitFor([&] { return page->hasFocus(); }), "focus editor for shortcuts");
  auto shortcut = [](Qt::Key key) {
    QTest::keyClick(QApplication::focusWidget(), key, Qt::ControlModifier);
  };
  shortcut(Qt::Key_F);
  auto *scope = window.findChild<QComboBox *>("searchScope");
  auto *notice = window.findChild<QLabel *>("searchNotice");
  auto *cross = named<QCheckBox>(window, "跨文件");
  auto *includePrivate = named<QCheckBox>(window, "包含私密词条");
  auto *matchCase = named<QCheckBox>(window, "区分大小写");
  auto *variants = named<QCheckBox>(window, "简繁通用");
  check(variants->isChecked() && !matchCase->isChecked(), "Chinese and case folding defaults");
  auto *panel = scope->parentWidget();
  const auto fields = panel->findChildren<QLineEdit *>();
  check(fields.size() == 2 && !cross->isChecked() && includePrivate->isHidden(), "local by default");
  auto *needle = fields.first(), *value = fields.last();
  check(needle->hasFocus(), "Ctrl+F focuses search");
  shortcut(Qt::Key_F);
  check(panel->isHidden() && page->hasFocus(), "Ctrl+F from search returns to the document");
  shortcut(Qt::Key_F);
  auto click = [&](const char *name) { named<QPushButton>(*panel, name)->click(); };
  auto next = [&] { click("下一个"); };
  auto prev = [&] { click("上一个"); };
  needle->setText("key");
  QTest::keyClick(needle, Qt::Key_Home);
  check(needle->cursorPosition() == 0, "Home in search stays in the input");
  QTest::keyClick(needle, Qt::Key_End);
  check(needle->cursorPosition() == 3, "End in search stays in the input");
  QTest::keyClick(needle, Qt::Key_F3, Qt::ShiftModifier);
  check(page->textCursor().selectionStart() == 18 && notice->text().contains("回绕到末尾"), "wrap back");
  QTest::keyClick(needle, Qt::Key_F3);
  check(page->textCursor().selectionStart() == 0 && notice->text().contains("回绕到开头"), "wrap forward");
  QTest::keyClick(needle, Qt::Key_Return, Qt::ShiftModifier);
  check(page->textCursor().selectionStart() == 18, "Shift+Enter finds previous match");
  QTest::keyClick(needle, Qt::Key_Escape);
  check(panel->isHidden() && page->hasFocus(), "Escape returns to editor");
  QTest::keyClick(page, Qt::Key_F3);
  check(panel->isVisible() && page->textCursor().selectionStart() == 0, "F3 resumes search");
  next();
  check(page->textCursor().selectionStart() == 6 && notice->text().isEmpty(), "old message cleared");
  page->setTextCursor(page->document()->find("key b key"));
  scope->setCurrentText("选区");
  next();
  check(page->textCursor().selectionStart() == 6, "start of scope");
  prev();
  check(page->textCursor().selectionStart() == 12 && notice->text().contains("回绕"), "selection wrap");
  shortcut(Qt::Key_H);
  check(value->hasFocus() && needle->text() == "key", "switch to replace without losing the query");
  value->setText("longer");
  click("替换");
  check(page->textCursor().selectionStart() == 6 && notice->text().contains("回绕"), "replace and wrap");
  click("全部替换");
  check(page->toPlainText() == "key a longer b longer c key", "selection retained");
  needle->setText("longer");
  value->setText("key");
  click("全部替换");
  check(page->toPlainText() == "key a key b key c key" && notice->text().contains("2 处"), "live bounds");
  cross->click();
  check(cross->isChecked() && !matchCase->isChecked() && includePrivate->isVisible() &&
        !includePrivate->isChecked() && !includePrivate->isEnabled(), "private search disabled outside private view");
  includePrivate->click();
  needle->setText("象徵");
  click("查找");
  check(notice->text().contains("找不到") && tree->currentItem() == root, "cannot search hidden notes");
  action("私密视图");
  check(includePrivate->isEnabled() && !includePrivate->isChecked(), "public search still defaults to public");
  needle->setText("key");
  page->moveCursor(QTextCursor::End);
  QTest::keyClick(needle, Qt::Key_Return);
  check(branch->current() == child && page->textCursor().selectedText() == "KEY" &&
        notice->text().contains("A/Chapter/Child") && !notice->text().contains("回绕"), "nested inorder");
  next();
  check(branch->current() == chapter && page->textCursor().selectedText() == "key", "parent after first child");
  next();
  check(branch->current() == last, "manual order");
  next();
  check(tree->currentItem() == other && !branch->current(), "next root");
  value->setText("changed");
  click("替换");
  check(tree->currentItem() == left && notice->text().contains("回绕") &&
        notice->text().contains("切换") && notice->text().contains("已替换") &&
        other->data(0, Body).toString().contains("changed"), "single replacement and wrap past private");
  needle->setText("changed");
  prev();
  check(tree->currentItem() == other && notice->text().contains("回绕到末尾"), "reverse forest wrap");
  action("撤销");
  check(page->toPlainText() == "other key", "unsaved single replacement can be undone after navigation");
  needle->setText("key");
  tree->setCurrentItem(secret);
  check(includePrivate->isChecked(), "manual navigation into a private entry updates default");
  page->moveCursor(QTextCursor::End);
  next();
  check(tree->currentItem() == left && notice->text().contains("回绕") && includePrivate->isChecked(),
        "search from a private entry can wrap to public entries without resetting the checkbox");
  prev();
  check(tree->currentItem() == secret, "reverse search returns to private entry");
  cross->click();
  branch->setCurrentItem(firstCard);
  cross->click();
  check(includePrivate->isChecked(), "second column inherits owner privacy on search start");
  needle->setText("象徵");
  page->moveCursor(QTextCursor::End);
  click("查找");
  check(branch->current() == secondCard && page->textCursor().selectedText() == "象征" &&
        !notice->text().contains("回绕"), "find next private sibling across mixed styles and scripts");
  prev();
  check(branch->current() == firstCard && page->textCursor().selectedText() == "象徵", "previous private sibling");
  includePrivate->click();
  value->setText("含义");
  click("替换");
  check(notice->text().contains("找不到") && page->toPlainText() == "象徵甲",
        "unchecked search skips selected private text and wraparound");
  click("全部替换");
  check(notice->text().contains("0 处"), "exclude private entries in bulk");
  needle->setText("key");
  prev();
  check(tree->currentItem() == other && !includePrivate->isChecked(), "leave excluded private subtree");
  needle->setText("第二张");
  click("查找");
  check(notice->text().contains("找不到"), "skip private title");
  includePrivate->click();
  click("查找");
  check(branch->current() == secondCard && notice->text().contains("匹配词条名"), "opt in from public entry");
  tree->setCurrentItem(other);
  tree->setCurrentItem(secret);
  scope->setCurrentText("当前图鉴及其子项");
  needle->setText("象徵");
  next();
  next();
  check(branch->current() == firstCard && notice->text().contains("回绕"), "private subtree stays anchored");
  click("全部替换");
  check(notice->text().contains("2 处") && page->toPlainText() == "含义甲" &&
        secondCard->data(0, Body).toString().contains("含义"), "opted-in bulk replacement includes private siblings");
  action("私密视图");
  check(!includePrivate->isEnabled() && includePrivate->isChecked(), "disabled, remembered private search");
  check(notice->text().isEmpty() && needle->text().isEmpty() && value->text().isEmpty(),
        "exit clears private query, replacement and result path");
  check(tree->currentItem() == tree->recentPage && !page->toPlainText().contains("含义"),
        "exit hides active private result");
  tree->setCurrentItem(root);
  check(cross->isChecked() && scope->currentText() == "当前图鉴及其子项" &&
        includePrivate->isVisible() && includePrivate->isChecked() && !includePrivate->isEnabled(),
        "return from recent restores disabled private preference and subtree scope");
  scope->setCurrentText("整个日记本");
  if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS")) {
    app.processEvents();
    const int y = panel->mapTo(&window, QPoint()).y();
    window.grab(QRect(0, y - 5, window.width(), panel->height() + 50))
        .save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/search.png");
  }
  needle->setText("第二张");
  click("查找");
  check(notice->text().contains("找不到"), "checked but disabled skips private titles");
  needle->setText("含义");
  value->setText("不可写入");
  next();
  check(notice->text().contains("找不到"), "checked but disabled skips private bodies");
  click("全部替换");
  check(notice->text().contains("0 处") && secondCard->data(0, Body).toString().contains("含义"),
        "disabled private option never authorizes replacement");
  action("私密视图");
  check(includePrivate->isEnabled() && includePrivate->isChecked(), "explicit choice survives private view toggle");
  includePrivate->click();
  tree->setCurrentItem(secret);
  check(!includePrivate->isChecked(), "explicit exclusion wins over private entry default");
  tree->setCurrentItem(root);
  needle->setText("key");
  scope->setCurrentText("当前图鉴及其子项");
  matchCase->click();
  page->moveCursor(QTextCursor::End);
  page->insertPlainText(" saved");
  action("保存");
  check(page->history.canUndo(), "saved entry retains a real undo step");
  next();
  check(branch->current() == chapter, "case sensitive across files");
  next();
  next();
  check(tree->currentItem() == left && notice->text().contains("回绕"), "anchored subtree");
  auto lock = MdStore::tryWriteLock(data.filePath(last->data(0, EntryFile).toString()));
  check(bool(lock), "external lock");
  value->setText("new");
  // Even a small subtree can contain long entries. Cancel only after all
  // previews have been scanned, before acquiring a lock or applying hits.
  {
    const auto before = page->toPlainText();
    const auto anchor = page->textCursor().anchor(), position = page->textCursor().position();
    const auto revision = page->document()->revision();
    const auto oldRoot = root->data(0, Body), oldChapter = chapter->data(0, Body);
    const auto *saved = static_cast<Entry *>(root);
    const auto *history = saved->history.get();
    const auto *rollback = named<QAction>(window, "回滚到启动版本");
    const auto file = data.filePath(root->data(0, EntryFile).toString());
    const QByteArray external = "external key a key b key c key";
    check(history && !history->body.past.isEmpty() && !saved->bodyDirty && rollback->isEnabled(),
          "inactive entry has saved history and a startup snapshot");
    {
      auto writer = MdStore::tryWriteLock(file);
      check(writer && MdStore::writeBytes(file, external), "external update to an unlocked entry");
    }
    const bool undo = page->history.canUndo(), redo = page->history.canRedo();
    bool canceled = false;
    QTimer::singleShot(0, &window, [&] {
      auto *p = window.findChild<QProgressDialog *>("guidanceBatchProgress");
      check(p && p->isVisible(), "cross-file progress in a small subtree");
      QObject::connect(p->findChild<QProgressBar *>(), &QProgressBar::valueChanged, p, [&, p](int n) {
        if (n == p->maximum()) {
          canceled = true;
          p->cancel();
        }
      }, Qt::QueuedConnection);
    });
    click("全部替换");
    app.processEvents();
    QByteArray bytes;
    check(canceled && notice->text().contains("已取消") && tree->currentItem() == left &&
          page->toPlainText() == before && page->document()->revision() == revision &&
          page->textCursor().anchor() == anchor && page->textCursor().position() == position &&
          page->history.canUndo() == undo && page->history.canRedo() == redo &&
          saved->history.get() == history && !history->body.past.isEmpty() && rollback->isEnabled() &&
          MdStore::readBytes(file, bytes) && bytes == external &&
          root->data(0, Body) == oldRoot && chapter->data(0, Body) == oldChapter,
          "late cross-file cancellation leaves local and remote entries untouched");
  }
  click("全部替换");
  check(tree->currentItem() == left && page->toPlainText() == "left new" &&
        notice->text().contains("6 处") && notice->text().contains("3 个文件") &&
        notice->text().contains("跳过 1"), "bulk result and lock");
  action("保存");
  check(root->data(0, Body).toString().startsWith("external ") &&
        root->data(0, Body).toString().count("new") == 4 &&
        chapter->data(0, Body).toString().contains("new") &&
        last->data(0, Body).toString() == "last key 繁体字abc" && other->data(0, Body).toString() == "other key" &&
        child->data(0, Body).toString() == "child KEY" && right->data(0, Body).toString().startsWith("nothing"),
        "bulk respects subtree, locks and case");
  tree->setCurrentItem(root);
  action("撤销");
  check(page->toPlainText().count("key") == 4, "one undo for other file");
  lock.reset();
  needle->setText("繁体字abc");
  next();
  check(branch->current() == last, "case sensitive skips traditional mixed case");
  matchCase->click();
  prev();
  check(tree->currentItem() == right && page->textCursor().selectedText() == "繁體字AbC",
        "reverse search across rich runs preserves original text");
  variants->click();
  prev();
  check(branch->current() == last && page->textCursor().selectedText() == "繁体字abc",
        "exact Chinese independent of case");
  variants->click();
  needle->setText("繁體字ABC");
  value->setText("中文Test");
  click("全部替换");
  check(notice->text().contains("2 处") && notice->text().contains("2 个文件") &&
        right->data(0, Body).toString().contains("中文Test") && page->toPlainText().endsWith("中文Test"),
        "cross-file batch writes literal replacement");
  tree->setCurrentItem(root);
  editor->showSource(true);
  needle->setText("**new**");
  next();
  check(branch->current() == chapter && source->textCursor().selectedText() == "**new**", "source syntax");
  action("只读模式");
  needle->setText("key");
  next();
  check(branch->current() == last && source->isReadOnly() && !named<QPushButton>(*panel, "替换")->isEnabled(),
        "read-only navigation");
  needle->setText("missing");
  next();
  check(branch->current() == last && notice->text().contains("找不到"), "no match stays put");
  action("只读模式");
  scope->setCurrentText("整个日记本");
  child->setText(0, "心理学：聚光燈效應");
  secret->setText(0, "聚光灯效应");
  tree->setCurrentItem(other);
  check(editor->inSource(), "manual navigation during a cross-file search keeps source mode");
  source->insertPlainText("聚光灯效应");
  source->moveCursor(QTextCursor::Start);
  needle->setText("聚光灯效应");
  auto *find = named<QPushButton>(*panel, "查找");
  check(find->isVisible() && find->x() > needle->x(), "visible search button to the right");
  find->click();
  check(branch->current() == child && chapter->isExpanded() && !source->textCursor().hasSelection() &&
        notice->text().contains("A/Chapter/心理学：聚光燈效應") && notice->text().contains("匹配词条名"),
        "title-only match before body mentions, skip private title");
  next();
  check(tree->currentItem() == other && source->textCursor().selectedText() == "聚光灯效应",
        "next from title reaches body");
  prev();
  check(branch->current() == child && notice->text().contains("匹配词条名"), "reverse to title");
  value->setText("换");
  click("全部替换");
  check(child->text(0) == "心理学：聚光燈效應" && notice->text().contains("1 处"),
        "replace only body mentions");
  needle->setText("聚光灯");
  QTest::keyClick(needle, Qt::Key_Return);
  check(notice->text().contains("当前词条") && notice->text().contains("匹配词条名"), "current title");
  variants->click();
  click("查找");
  check(notice->text().contains("找不到"), "literal title search skips private entries");
  variants->click();
  needle->setText("chapter");
  click("查找");
  check(branch->current() == chapter && notice->text().contains("匹配词条名"), "title before own body");
  next();
  check(source->textCursor().selectedText() == "chapter", "same entry body after title");
  prev();
  check(notice->text().contains("匹配词条名"), "previous from first body hit reaches title");
  cross->click();
  check(scope->currentText() == "选区", "separate local scope restored");
  scope->setCurrentText("当前文件");
  QTextDocument rich;
  Markdown::read(&rich, "key middle key");
  QTextCharFormat color;
  color.setForeground(Qt::red);
  color.setProperty(WebMeta::LocalColors, true);
  rich.find("middle").mergeCharFormat(color);
  editor->load("key middle key", RichDocument::write(&rich));
  needle->setText("key");
  value->clear();
  click("全部替换");
  check(source->toPlainText() == " middle ", "delete all in source");
  editor->showSource(false);
  check(page->document()->find("middle").charFormat().foreground().color() == Qt::red,
        "source bulk preserves unrelated CSS");
  page->moveCursor(QTextCursor::Start);
  scope->setCurrentText("选区");
  needle->setText("middle");
  click("全部替换");
  check(page->toPlainText().contains("middle") && notice->text().contains("请先选中"), "empty scope cannot broaden");
  scope->setCurrentText("当前文件");
  editor->showSource(true);
  editor->load("😀檔案.A+B[1] 档案.a+b[1] 檔案Xaab1", {});
  needle->setText("档案.a+b[1]");
  source->setFocus();
  QTest::keyClick(source, Qt::Key_F3);
  check(source->textCursor().selectionStart() == 2 && source->textCursor().selectedText() == "檔案.A+B[1]",
        "literal metacharacters and UTF-16 offsets");
  matchCase->click();
  value->setText("結果Ab");
  click("替换");
  check(source->textCursor().selectedText() == "档案.a+b[1]" && !source->toPlainText().contains("結果"),
        "case toggle revalidates current selection");
  needle->setText("檔案.a+b[1]");
  click("替换");
  check(source->toPlainText() == "😀檔案.A+B[1] 結果Ab 檔案Xaab1", "single replacement across variants");
  editor->load("发 發 髮 发", {});
  source->setTextCursor(source->document()->find("發 髮"));
  scope->setCurrentText("选区");
  needle->setText("发");
  value->setText("替换");
  click("全部替换");
  check(source->toPlainText() == "发 替换 替换 发", "many-to-one matches within selection");
  scope->setCurrentText("当前文件");
  // Short inputs can still expand into a large document or contain many
  // matches. Neither case should bypass the final cancellation checkpoint.
  for (bool raw : {true, false}) {
    editor->showSource(raw);
    for (int count : {40, 768}) {
      const auto tiny = QStringLiteral("key ").repeated(count).trimmed();
      editor->loadFile(tiny, {});
      app.processEvents();
      auto *doc = raw ? source->document() : page->document();
      const int revision = doc->revision();
      needle->setText("key");
      value->setText(count == 40 ? QString(1024, 'x') : QStringLiteral("a"));
      bool canceled = false;
      QTimer::singleShot(0, &window, [&] {
        auto *p = window.findChild<QProgressDialog *>("guidanceBatchProgress");
        if (!p || !p->isVisible())
          return;
        canceled = true;
        p->cancel();
      });
      click("全部替换");
      app.processEvents();
      check(canceled && notice->text().contains("已取消") && doc->revision() == revision &&
            editor->currentMarkdown() == tiny && !editor->hasPendingEdits(),
            "dense or expanding replacement is cancellable before any write");
    }
  }
  const auto large = QStringLiteral("保留🌱 key 一行原始内容 abcdefg\n\n").repeated(2000);
  for (bool raw : {true, false}) {
    editor->showSource(raw);
    editor->loadFile(large, {});
    app.processEvents();
    auto *doc = raw ? source->document() : page->document();
    auto range = doc->find("key");
    range.setPosition(range.anchor()+120);
    range.setPosition(7, QTextCursor::KeepAnchor);
    if (raw) source->setTextCursor(range); else page->setTextCursor(range);
    const auto text = doc->toRawText();
    const auto old = editor->currentMarkdown();
    const auto revision = doc->revision();
    const auto undo = page->history.canUndo();
    const auto redo = page->history.canRedo();
    needle->setText("key");
    value->setText("other");
    const int expectedAnchor = range.anchor(), expectedPosition = range.position();
    for (int phase : {0, 1, 2}) {
      bool canceled = false;
      QTimer::singleShot(0, &window, [&] {
        if (auto *p = window.findChild<QProgressDialog *>("guidanceBatchProgress")) {
          if (!phase) {
            canceled = p->isVisible();
            p->cancel();
            return;
          }
          // Stop between scanning and style preparation, or after both
          // have finished but before any replacement can be published.
          auto *bar = p->findChild<QProgressBar *>();
          check(bar, "replacement progress bar");
          QObject::connect(bar, &QProgressBar::valueChanged, p, [&, p](int n) {
            if (n == (phase == 1 ? p->maximum()/2 : p->maximum())) {
              canceled = p->isVisible();
              p->cancel();
            }
          }, Qt::QueuedConnection);
        }
      });
      click("全部替换");
      app.processEvents();
      const auto now = raw ? source->textCursor() : page->textCursor();
      check(canceled && notice->text().contains("已取消"), "cancel visible replacement progress");
      check(doc->revision() == revision && doc->toRawText() == text && editor->currentMarkdown() == old &&
            now.anchor() == expectedAnchor && now.position() == expectedPosition && !editor->hasPendingEdits() &&
            page->history.canUndo() == undo && page->history.canRedo() == redo, "cancel preserves document state");
    }
    QTimer::singleShot(0, &window, [value] { value->setText("changed during preflight"); });
    click("全部替换");
    check(doc->revision() == revision && editor->currentMarkdown() == old &&
          notice->text().contains("已取消"), "stale replacement plan is discarded");
    value->setText("other");
    click("全部替换");
    check(doc->toPlainText().count("other") == 2000 && !doc->toPlainText().contains("key"), "large replacement");
    const auto replacedText = doc->toRawText(), replacedMarkdown = editor->currentMarkdown();
    action("撤销");
    check(doc->toRawText() == text && editor->currentMarkdown() == old, "replacement undo is atomic");
    action("重做");
    check(doc->toRawText() == replacedText && editor->currentMarkdown() == replacedMarkdown,
          "replacement redo is atomic");
    action("撤销");
    check(doc->toRawText() == text && editor->currentMarkdown() == old, "replacement second undo is atomic");
  }
  editor->showSource(true);
  window.activateWindow();
  source->setFocus();
  check(QTest::qWaitFor([&] { return source->hasFocus(); }), "focus after progress");
  scope->setCurrentText("选区");
  variants->click();
  cross->click();
  includePrivate->click();
  scope->setCurrentText("当前词条及子词条");
  click("关闭");
  shortcut(Qt::Key_H);
  check(panel->isVisible(), "Ctrl+H opens replace from source");
  shortcut(Qt::Key_H);
  check(panel->isHidden() && source->hasFocus(), "Ctrl+H from replace returns to source");
  action("查找");
  check(matchCase->isChecked() && !variants->isChecked() && cross->isChecked() &&
        includePrivate->isChecked() && scope->currentIndex() == 1, "reopen search with all options");
  action("私密视图");
  const auto path = data.filePath("single.md");
  check(MdStore::writeBytes(path, "key"), "standalone fixture");
  NotebookWindow single(data.path(), path);
  check(single.start(), "standalone start");
  named<QAction>(single, "查找")->trigger();
  check(!named<QCheckBox>(single, "跨文件")->isEnabled(), "standalone has no notebook traversal");
  check(single.findChild<QComboBox *>("searchScope")->currentText() == "选区", "standalone uses local scope");
  QTemporaryDir second;
  NotebookWindow reopened(second.path());
  check(reopened.start(), "second notebook");
  named<QAction>(reopened, "查找")->trigger();
  auto *remembered = named<QCheckBox>(reopened, "包含私密词条");
  check(named<QCheckBox>(reopened, "区分大小写")->isChecked() &&
        !named<QCheckBox>(reopened, "简繁通用")->isChecked() &&
        named<QCheckBox>(reopened, "跨文件")->isChecked() &&
        remembered->isChecked() && !remembered->isEnabled() &&
        reopened.findChild<QComboBox *>("searchScope")->currentText() == "当前图鉴及其子项",
        "new notebook restores preferences without enabling private search");
  return 0;
}
} // namespace search_probe
