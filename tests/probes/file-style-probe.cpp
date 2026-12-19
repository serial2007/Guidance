#include "tests/probe.h"
#include <QtTest/QTest>

namespace file_style_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("FAIL %s", what);
}

static QAction *action(NotebookWindow &d, const QString &name) {
  for (auto *a : d.findChildren<QAction *>())
    if (a->text() == name)
      return a;
  qFatal("missing action %s", qPrintable(name));
  return nullptr;
}

static QByteArray read(const QString &name) {
  QFile file(name);
  check(file.open(QIODevice::ReadOnly), "open file");
  return file.readAll();
}

int run(int argc, char **argv) {
  QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc, argv);
  QTemporaryDir root;
  const auto store = root.filePath("library");
  dataDirectory() = store;
  check(QDir().mkpath(store), "library");
  preferences().setValue("fontColor", "#c01234");
  for (const auto &ext : QStringList{"md", "txt"}) {
    const QDir folder(root.filePath(ext));
    check(folder.mkpath("."), "folder");
    const auto path = folder.filePath("笔记." + ext);
    const auto style = path + ".html";
    check(MdStore::writeBytes(path, "alpha $x$"), "fixture");
    {
      NotebookWindow d(store, path);
      check(d.start(), "start");
      d.show();
      app.processEvents();
      auto *page = dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
      check(page && page->pureMarkdown, "starts in Markdown");
      action(d, "Markdown")->trigger();
      page->moveCursor(QTextCursor::End);
      QTest::keyClicks(page, " beta");
      action(d, "保存")->trigger();
      check(!QFile::exists(style), "no companion for unstyled text");
      page->selectAll();
      action(d, "文字颜色")->trigger();
      action(d, "保存")->trigger();
      const auto body = read(path), html = read(style);
      check(body.contains("alpha $x$ beta") && !body.contains("span") &&
            !body.contains("guidance-") && !body.contains("#c01234"), "portable text");
      check(html.contains("<html") && html.contains("#c01234"), "HTML style saved");
      check(QDir(folder.filePath("assets")).entryList({"formula-*.svg"}, QDir::Files).size() == 1 &&
            !QDir(store + "/assets").exists(), "doc-local formula assets");
      check(d.close(), "close");
    }
    {
      NotebookWindow d(store, path);
      check(d.start(), "reopen");
      auto *page = dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
      check(!page->pureMarkdown &&
            page->document()->find("alpha").charFormat().foreground().color() == QColor("#c01234") &&
            page->document()->find(QString(QChar::ObjectReplacementCharacter)).charFormat()
                .foreground().color() == QColor("#c01234"), "restore text and formula styles");
      check(folder.mkpath("copy"), "new directory");
      const auto copy = folder.filePath("copy/second." + ext);
      QTimer::singleShot(0, &d, [copy] {
        auto *dialog = qobject_cast<QFileDialog *>(QApplication::activeModalWidget());
        check(dialog, "save as");
        dialog->setDirectory(QFileInfo(copy).absolutePath());
        dialog->selectFile(copy);
        dialog->findChild<QLineEdit *>("fileNameEdit")->setText(QFileInfo(copy).fileName());
        QMetaObject::invokeMethod(dialog, "accept");
      });
      action(d, "另存为…")->trigger();
      check(read(copy) == read(path) && QFileInfo::exists(copy + ".html") &&
            !QDir(folder.filePath("copy/assets")).entryList({"formula-*.svg"}, QDir::Files).isEmpty(),
            "save as moves styles and assets");
      page->selectAll();
      action(d, "清除选中格式")->trigger();
      action(d, "保存")->trigger();
      check(!QFileInfo::exists(copy + ".html") && QFileInfo::exists(style), "clear removes only copy style");
      check(d.close(), "close copy");
    }
    check(MdStore::writeBytes(path, "external update"), "external edit");
    NotebookWindow newer(store, path);
    check(newer.start(), "load changed");
    auto *page = dynamic_cast<WritingPage *>(newer.findChild<QTextEdit *>());
    check(page->pureMarkdown && page->toPlainText() == "external update", "ignore stale HTML");
  }
  const auto inlineStyle = root.filePath("old.md");
  check(MdStore::writeBytes(inlineStyle, "<span style=\"color:#c01234\">red</span>"), "inline CSS");
  {
    NotebookWindow d(store, inlineStyle);
    check(d.start(), "load CSS");
    action(d, "Markdown")->trigger();
    action(d, "保存")->trigger();
    check(read(inlineStyle).trimmed() == "red" && read(inlineStyle + ".html").contains("#c01234"),
          "split CSS on explicit save");
  }
  const auto linkOnly = root.filePath("link.md");
  check(MdStore::writeBytes(linkOnly, "[双语 link](page.md \"title\")"), "link fixture");
  {
    NotebookWindow d(store, linkOnly);
    check(d.start(), "open link");
    action(d, "Markdown")->trigger();
    auto *page = d.findChild<QTextEdit *>();
    page->selectAll();
    action(d, "增大字号")->trigger();
    action(d, "保存")->trigger();
    check(read(linkOnly).trimmed() == QByteArray("[双语 link](page.md \"title\")") &&
          QFileInfo::exists(linkOnly + ".html"), "custom link size saved separately from Markdown");
  }
  {
    NotebookWindow d(store, linkOnly);
    check(d.start(), "reopen link");
    auto *page = d.findChild<QTextEdit *>();
    const auto f = page->document()->find("link").charFormat();
    check(f.anchorHref()=="page.md" && f.toolTip()=="title" && !f.fontUnderline() &&
          f.fontPointSize()>page->document()->defaultFont().pointSizeF(), "link style round trip");
  }
  const auto other = root.filePath("other.md");
  const auto custom = root.filePath("custom.md");
  check(MdStore::writeBytes(custom, "<span style=\"letter-spacing:3px;--custom:abc\">styled</span>\nend"),
        "custom CSS fixture");
  {
    NotebookWindow d(store, custom);
    check(d.start(), "open styled source");
    action(d, "Markdown")->trigger();
    action(d, "源码")->trigger();
    auto *source = d.findChild<QMarkdownTextEdit *>();
    source->moveCursor(QTextCursor::Start);
    source->insertPlainText("new\n");
    action(d, "保存")->trigger();
    check(read(custom) == "new\nstyled\nend" && QFileInfo::exists(custom + ".html"),
          "source save separates CSS");
    check(d.close(), "close source");
  }
  {
    NotebookWindow d(store, custom);
    check(d.start(), "reopen styled source");
    auto *page = d.findChild<QTextEdit *>();
    check(page->document()->find("styled").charFormat().fontLetterSpacing() == 3 &&
          !page->document()->find("new").charFormat().hasProperty(InlineMeta::ExtraCss),
          "custom style stays in place after disk round trip");
    action(d, "源码")->trigger();
    auto *source = d.findChild<QMarkdownTextEdit *>();
    check(source->toPlainText().contains("--custom:abc"), "unknown CSS retained");
    source->selectAll();
    source->insertPlainText("end");
    action(d, "保存")->trigger();
    check(read(custom) == "end" && !QFileInfo::exists(custom + ".html"), "deletion removes saved styles");
  }
  check(MdStore::writeBytes(other + ".html", "unrelated"), "unrelated file");
  MdStore::SaveBatch batch;
  MdStore::FileStyle style{"new style", {}};
  QString error;
  check(!batch.stageFileStyle(other, {}, style, error) && read(other + ".html") == "unrelated",
        "protect unrelated HTML");
  return 0;
}
} // namespace file_style_probe
