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
      const auto body = read(path);
      check(body.contains("alpha") && body.contains("$x$") && body.contains("beta") &&
            body.contains("color:#c01234") && !body.contains("version=") &&
            !QFile::exists(style), "single styled document");
      Formula::flushAssets();
      check(!folder.exists("assets") && !QDir(store + "/assets").exists() &&
            QFileInfo::exists(Formula::cachePath(Formula::cacheName("x", false))),
            "formula cached outside documents");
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
      check(read(copy) == read(path) && !QFileInfo::exists(copy + ".html") &&
            !folder.exists("copy/assets"), "save as copies styles without formula files");
      const auto original = read(copy);
      auto colored = [&] {
        return page->document()->find("alpha").charFormat().foreground().color() == QColor("#c01234");
      };
      action(d, "Markdown")->trigger();
      check(!colored(), "hide companion");
      action(d, "保存")->trigger();
      check(read(copy) == original, "view switch preserves source bytes");
      page->moveCursor(QTextCursor::End);
      page->insertPlainText(" tail");
      action(d, "保存")->trigger();
      check(read(copy).contains("#c01234") && read(copy).contains("tail"), "preserve hidden style on edit");
      action(d, "全文格式化为 Markdown")->trigger();
      check(read(copy).contains("#c01234"), "conversion is an edit");
      action(d, "保存")->trigger();
      check(!read(copy).contains("#c01234") && !QFile::exists(copy + ".html"), "save conversion");
      page->undoWithCursor();
      action(d, "保存")->trigger();
      check(!colored() && read(copy).contains("#c01234"), "undo restores hidden style");
      page->redoWithCursor();
      action(d, "Markdown")->trigger();
      check(!colored(), "redo clears style");
      page->undoWithCursor();
      check(colored(), "undo restores visible style");
      page->selectAll();
      action(d, "清除选中格式")->trigger();
      action(d, "保存")->trigger();
      check(!read(copy).contains("#c01234") && read(path).contains("#c01234"), "clear removes only copy style");
      check(d.close(), "close copy");
    }
    const auto revision = MdStore::hash(read(path));
    const auto prefix = QByteArray("<!-- Guidance file version=\"") + MdStore::Version + "\"";
    QTextDocument legacy;
    legacy.setPlainText("alpha");
    const auto saved = prefix + " sha256=\"" + revision + "\" -->\n" + RichDocument::write(&legacy).toUtf8();
    const auto future = QByteArray(saved).replace(0, prefix.size(), "<!-- Guidance file version=\"20990101\"");
    check(MdStore::writeBytes(style, future), "future format");
    const auto compatible = MdStore::readFileStyle(path, revision);
    check(compatible.problem.isEmpty() && !compatible.html.isEmpty(), "version alone is informational");
    const auto broken = future.chopped(2);
    check(MdStore::writeBytes(style, broken), "damaged trailer");
    auto unsupported = MdStore::readFileStyle(path, revision);
    check(unsupported.html.isEmpty() && !unsupported.problem.isEmpty(), "ignore damaged HTML");
    unsupported.html = "replacement";
    MdStore::SaveBatch batch;
    QString error;
    check(batch.retireStyle(path, unsupported, error) && batch.commit(error) && read(style) == broken,
          "protect damaged HTML from overwrite");
    {
      NotebookWindow d(store, path);
      check(d.start(), "open with corrupted style");
      auto *page = dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
      check(d.findChild<QLabel *>("styleWarning") && page->pureMarkdown &&
            !action(d, "Markdown")->isEnabled() && !action(d, "自动保存")->isChecked(),
            "damaged HTML warns and disables styling and autosave");
      page->insertPlainText("edited");
      action(d, "保存")->trigger();
      check(read(style) == broken && read(path).contains("edited"), "only save Markdown");
    }
    check(MdStore::writeBytes(style, saved) && MdStore::writeBytes(path, "external update"), "external edit");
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
    action(d, "保存")->trigger();
    check(read(inlineStyle) == "<span style=\"color:#c01234\">red</span>" &&
          !QFileInfo::exists(inlineStyle + ".html"), "clean save leaves inline CSS in place");
    auto *page = d.findChild<QTextEdit *>();
    page->moveCursor(QTextCursor::End);
    page->insertPlainText("!");
    action(d, "保存")->trigger();
    check(read(inlineStyle).contains("red!") && read(inlineStyle).contains("#c01234") && !QFile::exists(inlineStyle + ".html"),
          "save edited rich text inline");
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
    check(read(linkOnly).contains("href=\"page.md\"") && read(linkOnly).contains("font-size:") &&
          !QFileInfo::exists(linkOnly + ".html"), "custom link size saved in place");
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
    action(d, "源码")->trigger();
    auto *source = d.findChild<QMarkdownTextEdit *>();
    source->moveCursor(QTextCursor::Start);
    source->insertPlainText("new\n");
    action(d, "保存")->trigger();
    check(read(custom) == "new\n<span style=\"letter-spacing:3px;--custom:abc\">styled</span>\nend" &&
          !QFileInfo::exists(custom + ".html"), "source save preserves raw CSS");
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
  check(batch.retireStyle(other, style, error) && batch.commit(error) && read(other + ".html") == "unrelated",
        "protect unrelated HTML");
  return 0;
}
} // namespace file_style_probe
