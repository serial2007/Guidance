#include "document/edit.h"
#include "tests/probe.h"
#include <iostream>

namespace notebook_store_probe {
static void check(bool ok, const char *message) {
  if (!ok) {
    std::cerr << "FAIL " << message << '\n';
    exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  auto encoded = [](const QByteArray &bytes) {
    return SourceEdit::Edit::imported(QString::fromUtf8(bytes)).encode(QStringConverter::Utf8, false).value();
  };
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  const QDir dir(temp.path());
  check(dir.mkpath("main"), "create entries");
  auto write = [&](QString path, QByteArray bytes) {
    QFile f(dir.filePath(path));
    check(f.open(QIODevice::WriteOnly) && f.write(bytes) == bytes.size(),
          "write");
  };
  auto read = [&](QString path) {
    QFile f(dir.filePath(path));
    check(f.open(QIODevice::ReadOnly), "read");
    return f.readAll();
  };
  const QString title = "中 [ab] (1) & 2";
  const auto first = MdStore::allocateAtlas(dir, title, {("main/" + title + "/README.md").toCaseFolded()});
  const auto folder = MdStore::childFolder(first, true);
  check(dir.mkpath(folder), "create nested folder");
  const auto b = MdStore::allocateEntryFile(MdStore::entryBaseName("NUL"), {}, folder);
  QJsonArray items{QJsonObject{{"title", title},
                               {"file", first},
                               {"kind", "first"},
                               {"sourcePath", "f0"},
                               {"private", true}},
                   QJsonObject{{"title", "NUL"},
                               {"file", b},
                               {"kind", "second"},
                               {"sourcePath", "s0"},
                               {"owner", "f0"}}};
  createTestIndex(dir, items);
  const auto old = read("notebook.json");
  const QString body =
      "第一行\r\n\r\n![](assets/a.png)\r\n\r\n`![](assets/example.png)`";
  write(first, body.toUtf8());
  write("main/" + title + ".md", "external");
  {
    QJsonArray current;
    check(MdStore::readIndex(dir.filePath("notebook.json"), current) && current.size() == 1 &&
          read("notebook.json") == old && dir.exists(first), "deleted files disappear without rewriting metadata");
  }
  QTextDocument doc;
  doc.setHtml("<b>原始</b>");
  MdStore::SaveBatch initial;
  QString reason;
  QByteArray rev;
  check(initial.stageEntry(dir, b, SourceEdit::Edit::imported("**原始**"), false, rev, reason) &&
        initial.commit(reason), "write styled entry");
  preferences().setValue("lastEntryFile", b);
  bool privateView = false;
  auto openPrivateChild = [&](NotebookWindow &d) {
    Tree *tree = nullptr;
    Branch *branch = nullptr;
    for (auto *view : d.findChildren<QTreeWidget *>()) {
      if (auto *t = dynamic_cast<Tree *>(view))
        tree = t;
      if (auto *b = dynamic_cast<Branch *>(view))
        branch = b;
    }
    check(tree && branch && tree->currentItem()==tree->recentPage && !branch->current() &&
              d.windowTitle().contains("最近的文件") &&
              preferences().value("lastEntryFile") == ":recent",
          "private target is not restored");
    QAction *privacy = nullptr;
    for (auto *action : d.findChildren<QAction *>())
      if (action->text() == "私密视图")
        privacy = action;
    check(privacy && privacy->isChecked() == privateView && tree->entryAt(0)->isHidden() != privateView,
          "private visibility follows the process-wide setting");
    privacy->setChecked(true);
    privateView = true;
    Item *owner = nullptr;
    for (int i = 0; i < tree->entryCount(); ++i)
      if (Tree::isPrivate(tree->entryAt(i)))
        owner = tree->entryAt(i);
    check(owner, "find private owner");
    tree->setCurrentItem(owner);
    branch->selectItem(branch->topLevelItem(0));
  };
  {
    NotebookWindow d(temp.path());
    check(d.start(), "open");
    const auto index = QJsonDocument::fromJson(read("notebook.json")).object();
    QJsonArray records;
    check(MdStore::readIndex(dir.filePath("notebook.json"), records), "read atlas metadata");
    check(index["version"].toString() == MdStore::Version && records.size() == 2 &&
              records.first().toObject()["private"].toBool() &&
              records.last().toObject()["owner"] == first &&
              !dir.exists("notebook.md"),
          "JSON still manages structure");
    const auto a = records.first().toObject()["file"].toString();
    check(b == folder + "/_NUL.md" && read(b) == "**原始**",
          "plain markdown, Windows-safe name");
    check(!dir.exists(b + ".html"), "no companion or body version header");
    check(read("main/" + title + ".md") == "external" && a.endsWith("-2/README.md"),
          "do not overwrite user markdown");
    check(read(a) == body.toUtf8(),
          "relative image path, literal code, CRLF");
    openPrivateChild(d);
    check(d.findChild<QTextEdit *>()->toPlainText() == "原始",
          "manual selection");
    Editor *editor = nullptr;
    for (auto *widget : d.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    check(editor, "editor");
    const auto overrides = MdStore::metadataFiles(dir, records);
    QMap<QString, QByteArray> before;
    for (const auto &file : overrides) before.insert(file, read(file));
    editor->showSource(true);
    d.findChild<QComboBox *>("sourceLineEnding")->setCurrentText("CRLF");
    editor->fileActions().save->trigger();
    check(read(b) == "**原始**" && MdStore::metadataFiles(dir, records) == overrides &&
          QFileInfo::exists(AppCache::endingFile(dir.filePath(b))), "single line preference in local cache only");
    for (const auto &file : overrides)
      check(read(file) == before.value(file), "line ending preference modified metadata");
    editor->showSource(false);
    d.close();
  }
  {
    NotebookWindow d(temp.path());
    check(d.start(), "reopen");
    openPrivateChild(d);
    auto *page = d.findChild<QTextEdit *>();
    check(page->document()->find("原始").charFormat().fontWeight() >=
              QFont::Bold,
          "restore rich formatting");
    check(d.findChild<QComboBox *>("sourceLineEnding")->currentText() == "CRLF",
          "single-line ending preference");
    d.close();
  }
  auto header = [](const QByteArray &rev) {
    return "<!-- Guidance file version=\"20261220\" sha256=\"" + rev + "\" -->\n";
  };
  write(b + ".html", header(rev) + RichDocument::write(&doc).toUtf8());
  write(b, "\xef\xbb\xbf外部编辑\r\n\r\n第二段");
  {
    NotebookWindow d(temp.path());
    check(d.start(), "reopen external edits");
    openPrivateChild(d);
    auto *page = d.findChild<QTextEdit *>();
    check(page->toPlainText().contains("外部编辑") &&
              !page->toPlainText().contains("原始"),
          "Markdown overrides stale rich formatting");
    auto *warning = d.findChild<QLabel *>("styleWarning");
    check(warning && warning->text().contains("签名"), "warn about detached formatting");
    const auto damaged = read(b + ".html");
    QAction *save = nullptr;
    for (auto *a : d.findChildren<QAction *>()) {
      if (a->text() == "自动保存")
        check(!a->isChecked() && !a->isEnabled(), "automatic saves disabled for damaged entry");
      if (a->text() == "保存")
        save = a;
    }
    page->insertPlainText("编辑");
    check(save, "manual save available");
    save->trigger();
    check(read(b + ".html") == damaged, "manual save preserves damaged file");
    check(d.close(), "save");
    auto bytes = read(b);
    check(bytes.startsWith("\xef\xbb\xbf") && bytes.contains("编辑") &&
              bytes.contains("\r\n") &&
              !bytes.replace("\r\n", "").contains('\n'),
          "entry retains BOM and CRLF");
    check(QFile::remove(dir.filePath(b + ".html")), "remove stale fixture before normal saves");
    auto current = read(b);
    QTextDocument repaired;
    repaired.setPlainText(QString::fromUtf8(current));
    write(b + ".html", header(MdStore::hash(current)) + RichDocument::write(&repaired).toUtf8());
  }
  {
    const auto original = read(b);
    const auto cache = read(b + ".html");
    auto revision = MdStore::hash(original);
    MdStore::SaveBatch batch;
    QString error;
    check(batch.stageEntry(dir, b, SourceEdit::Edit::imported("新正文"), false, revision,
                           error) &&
              batch.stageAuxiliary(dir.filePath("missing/notebook.json"), old, error),
          "stage changes");
    check(!batch.commit(error) && read(b) == original &&
              read(b + ".html") == cache,
          "late write failure restores body and cache");
  }
  {
    const QString occupied = "main/刚创建.md";
    const auto original = read(b);
    MdStore::SaveBatch batch;
    QString error;
    check(
        batch.stage(dir.filePath(b), encoded(QByteArray("local edit")), error) &&
            batch.stage(dir.filePath(occupied), encoded(QByteArray("new entry")), error),
        "prepare a new name");
    write(occupied, "created externally");
    check(!batch.commit(error) && read(occupied) == "created externally" &&
              read(b) == original,
          "late name collision rolls back earlier writes");
  }
  {
    NotebookWindow d(temp.path());
    check(d.start(), "open for conflict");
    openPrivateChild(d);
    auto *page = d.findChild<QTextEdit *>();
    auto *tree =
        d.findChild<QSplitter *>()->widget(0)->findChild<QTreeWidget *>();
    check(tree && tree->topLevelItemCount() == 2, "loose files outside atlas directories are not atlases");
    auto *root = tree->currentItem();
    const auto before = read("notebook.json");
    const auto firstFile = root->data(0, EntryFile).toString();
    const auto original = read(b);
    root->setText(0, "改名");
    page->insertPlainText("未保存");
    write(b, "external edit");
    bool conflict = false;
    QTimer::singleShot(0, [&] {
      if (auto *box =
              qobject_cast<QMessageBox *>(QApplication::activeModalWidget())) {
        conflict = box->text().contains("外部修改");
        box->accept();
      }
    });
    check(!d.close() && conflict && read(b) == "external edit" &&
              read("notebook.json") == before && !dir.exists("main/改名/README.md") &&
              root->data(0, EntryFile).toString() == firstFile,
          "conflict prevents partial rename and preserves external edit");
    write(b, original);
    check(MdStore::writeBytes(dir.filePath(firstFile), "another external edit"),
          "external editor replaces file by atomic rename");
    check(d.close() && read(firstFile) == "another external edit" &&
              dir.exists("main/改名/README.md") && read("main/改名/_NUL.md").contains("未保存"),
          "retry saves edits without deleting externally changed old path");
  }
  {
    NotebookWindow d(temp.path());
    check(d.start(), "reopen after rename");
    openPrivateChild(d);
    auto *tree =
        d.findChild<QSplitter *>()->widget(0)->findChild<QTreeWidget *>();
    auto *root = tree->currentItem();
    check(root->text(0) == "改名" &&
              root->data(0, EntryFile) == "main/改名/README.md",
          "index follows renamed body");
    dir.mkpath("main/目标");
    write("main/目标/留存.txt", "occupied");
    root->setText(0, "目标");
    QAction *save = nullptr, *rollback = nullptr;
    for (auto *a : d.findChildren<QAction *>()) {
      if (a->text() == "保存")
        save = a;
      if (a->text() == "回滚到启动版本")
        rollback = a;
    }
    check(save && rollback, "actions");
    save->trigger();
    check(read("main/目标/留存.txt") == "occupied" &&
              dir.exists("main/目标-2/README.md") && !dir.exists("main/改名/README.md"),
          "rename clears only unchanged old file");
    const auto saved = read("notebook.json");
    write("main/改名/README.md", "external replacement");
    bool refused = false;
    QTimer::singleShot(0, [&] {
      auto *box =
          qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
      check(box && box->button(QMessageBox::Yes), "rollback confirmation");
      box->button(QMessageBox::Yes)->click();
      QTimer::singleShot(0, [&] {
        if (auto *warning = qobject_cast<QMessageBox *>(
                QApplication::activeModalWidget())) {
          refused = warning->text().contains("外部修改");
          warning->accept();
        }
      });
    });
    rollback->trigger();
    check(refused && read("main/改名/README.md") == "external replacement" &&
              read("notebook.json") == saved && dir.exists("main/目标-2/README.md"),
          "rollback cannot overwrite a replacement at the old path");
    check(d.close(), "close after rejected rollback");
  }
  // A sibling rename does not edit Markdown or migrate an older cache.
  // The adjacent HTML is either signed for this body or owned by someone else.
  for (bool valid : {true, false}) {
    QTemporaryDir root;
    dataDirectory() = root.path();
    QDir book(root.path());
    const auto home = QStringLiteral("main/Root/README.md");
    const auto from = QStringLiteral("main/Root/Old.md");
    const auto occupied = QStringLiteral("main/Root/New.md.html");
    const auto source = QByteArray("\xef\xbb\xbf**CSMA/CD**\r\n\n正文  ");
    QTextDocument parsed;
    Markdown::read(&parsed, QString::fromUtf8(source));
    const auto cache = header(MdStore::hash(valid ? source : QByteArray("other"))) + RichDocument::write(&parsed).toUtf8();
    check(book.mkpath("main/Root") && MdStore::writeBytes(book.filePath(home), "root") &&
          MdStore::writeBytes(book.filePath(from), source) &&
          MdStore::writeBytes(book.filePath(MdStore::richFile(from)), cache) &&
          MdStore::writeBytes(book.filePath(occupied), "user HTML"), "prepare sibling rename");
    createTestIndex(book, QJsonArray{
        QJsonObject{{"title","Root"},{"file",home},{"kind","first"},{"sourcePath","f0"},{"parent",""}},
        QJsonObject{{"title","Old"},{"file",from},{"kind","second"},{"sourcePath","s0"},{"owner","f0"}}});
    NotebookWindow window(root.path());
    check(window.start(from), "open sibling");
    Branch *branch = nullptr;
    for (auto *view : window.findChildren<QTreeWidget *>())
      if ((branch = dynamic_cast<Branch *>(view)))
        break;
    check(branch && branch->current(), "selected sibling");
    branch->current()->setText(0, "New");
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == "全部保存")
        action->trigger();
    const auto to = branch->current()->data(0, EntryFile).toString();
    QByteArray bytes;
    check(to == "main/Root/New-2.md" && !book.exists(from) &&
          MdStore::readBytes(book.filePath(to), bytes) && bytes == source &&
          MdStore::readBytes(book.filePath(occupied), bytes) && bytes == "user HTML" &&
          MdStore::readBytes(book.filePath(MdStore::richFile(valid ? to : from)), bytes) && bytes == cache &&
          !book.exists(MdStore::richFile(valid ? from : to)), "rename only matching companion");
    check(window.close(), "close sibling");
  }
  return 0;
}
} // namespace notebook_store_probe
