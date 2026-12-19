#include "tests/probe.h"
#include <iostream>

namespace migration_probe {
static void check(bool ok, const char *message) {
  if (!ok) {
    std::cerr << "FAIL " << message << '\n';
    exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  const QDir dir(temp.path());
  check(dir.mkpath("entries"), "create entries");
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
  QJsonArray items{QJsonObject{{"title", title},
                               {"file", "entries/a.json"},
                               {"kind", "first"},
                               {"id", "f0"},
                               {"private", true}},
                   QJsonObject{{"title", "NUL"},
                               {"file", "entries/b.json"},
                               {"kind", "second"},
                               {"id", "s0"},
                               {"owner", "f0"}}};
  const auto old =
      QJsonDocument(QJsonObject{{"format", 4}, {"items", items}}).toJson();
  const QString body =
      "第一行\r\n\r\n![](assets/a.png)\r\n\r\n`![](assets/example.png)`";
  write("diary.json", old);
  write("entries/a.json", QJsonDocument(QJsonObject{{"body", body}}).toJson());
  write("entries/" + title + ".md", "external");
  {
    NotebookWindow d(temp.path());
    QTimer::singleShot(0, [] {
      if (auto *box =
              qobject_cast<QMessageBox *>(QApplication::activeModalWidget()))
        box->accept();
    });
    check(!d.start() && read("diary.json") == old &&
              dir.exists("entries/a.json"),
          "missing entry aborts migration before changing files");
  }
  QTextDocument doc;
  doc.setHtml("<b>原始</b>");
  const auto legacy =
      QJsonDocument(QJsonObject{{"body", "**原始**"},
                                {"rich", RichDocument::write(&doc)},
                                {"eol", "CRLF"}})
          .toJson();
  write("entries/b.json", legacy);
  preferences().setValue("lastEntryFile", "entries/b.json");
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
          "private migration target is not restored");
    QAction *privacy = nullptr;
    for (auto *action : d.findChildren<QAction *>())
      if (action->text() == "私密视图")
        privacy = action;
    check(privacy && privacy->isChecked() == privateView && tree->entryAt(0)->isHidden() != privateView,
          "private visibility follows the process-wide setting");
    privacy->setChecked(true);
    privateView = true;
    tree->setCurrentItem(tree->entryAt(0));
    branch->selectItem(branch->topLevelItem(0));
  };
  QString b;
  {
    NotebookWindow d(temp.path());
    check(d.start(), "migrate");
    const auto index = QJsonDocument::fromJson(read("diary.json")).object();
    const auto records = index["items"].toArray();
    check(index["format"].toInt() == 5 && records.size() == 2 &&
              records.first().toObject()["private"].toBool() &&
              records.last().toObject()["owner"] == "f0" &&
              !dir.exists("diary.md"),
          "JSON still manages structure");
    const auto a = records.first().toObject()["file"].toString();
    b = records.last().toObject()["file"].toString();
    check(b == "entries/_NUL.md" && read(b) == "**原始**",
          "plain markdown, Windows-safe name");
    check(read("entries/" + title + ".md") == "external" && a.endsWith("-2.md"),
          "do not overwrite user markdown");
    check(read(a) ==
              QString(body).replace("](assets/a", "](../assets/a").toUtf8(),
          "relative image path, literal code, CRLF");
    check(read(".legacy-json/diary.json") == old &&
              read(".legacy-json/entries/b.json") == legacy &&
              !dir.exists("entries/b.json"),
          "old bytes retained");
    openPrivateChild(d);
    check(d.findChild<QTextEdit *>()->toPlainText() == "原始",
          "manual selection after migration");
    d.close();
  }
  {
    NotebookWindow d(temp.path());
    check(d.start(), "reopen migration");
    openPrivateChild(d);
    auto *page = d.findChild<QTextEdit *>();
    check(page->document()->find("原始").charFormat().fontWeight() >=
              QFont::Bold,
          "restore rich formatting");
    check(d.findChild<QComboBox *>("sourceLineEnding")->currentText() == "CRLF",
          "single-line ending preference");
    d.close();
  }
  write(b, "\xef\xbb\xbf外部编辑\r\n\r\n第二段");
  {
    NotebookWindow d(temp.path());
    check(d.start(), "reopen external edits");
    openPrivateChild(d);
    auto *page = d.findChild<QTextEdit *>();
    check(page->toPlainText().contains("外部编辑") &&
              !page->toPlainText().contains("原始"),
          "Markdown overrides stale rich formatting");
    page->insertPlainText("编辑");
    check(d.close(), "save");
    auto bytes = read(b);
    check(bytes.startsWith("\xef\xbb\xbf") && bytes.contains("编辑") &&
              bytes.contains("\r\n") &&
              !bytes.replace("\r\n", "").contains('\n'),
          "entry retains BOM and CRLF");
  }
  {
    const auto original = read(b);
    const auto cache = read("entries/.rich/_NUL.html");
    auto revision = MdStore::hash(original);
    MdStore::SaveBatch batch;
    QString error;
    check(batch.stageEntry(dir, b, "新正文", "<b>新正文</b>", false, revision,
                           error) &&
              batch.stage(dir.filePath("missing/diary.json"), old, error),
          "stage changes");
    check(!batch.commit(error) && read(b) == original &&
              read("entries/.rich/_NUL.html") == cache,
          "late write failure restores body and cache");
  }
  {
    const QString occupied = "entries/刚创建.md";
    const auto original = read(b);
    MdStore::SaveBatch batch;
    QString error;
    check(
        batch.stage(dir.filePath(b), QByteArray("local edit"), error) &&
            batch.stage(dir.filePath(occupied), QByteArray("new entry"), error),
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
    check(tree && tree->topLevelItemCount() == 2, "recent and one entry");
    auto *root = tree->topLevelItem(1);
    const auto before = read("diary.json");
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
              read("diary.json") == before && !dir.exists("entries/改名.md") &&
              root->data(0, EntryFile).toString() == firstFile,
          "conflict prevents partial rename and preserves external edit");
    write(b, original);
    check(MdStore::writeBytes(dir.filePath(firstFile), "another external edit"),
          "external editor replaces file by atomic rename");
    check(d.close() && read(firstFile) == "another external edit" &&
              dir.exists("entries/改名.md") && read(b).contains("未保存"),
          "retry saves edits without deleting externally changed old path");
  }
  {
    NotebookWindow d(temp.path());
    check(d.start(), "reopen after rename");
    openPrivateChild(d);
    auto *tree =
        d.findChild<QSplitter *>()->widget(0)->findChild<QTreeWidget *>();
    auto *root = tree->topLevelItem(1);
    check(root->text(0) == "改名" &&
              root->data(0, EntryFile) == "entries/改名.md",
          "index follows renamed body");
    write("entries/目标.md", "occupied");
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
    check(read("entries/目标.md") == "occupied" &&
              dir.exists("entries/目标-2.md") && !dir.exists("entries/改名.md"),
          "rename clears only unchanged old file");
    const auto saved = read("diary.json");
    write("entries/改名.md", "external replacement");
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
    check(refused && read("entries/改名.md") == "external replacement" &&
              read("diary.json") == saved && dir.exists("entries/目标-2.md"),
          "rollback cannot overwrite a replacement at the old path");
    check(d.close(), "close after rejected rollback");
  }
  return 0;
}
} // namespace migration_probe
