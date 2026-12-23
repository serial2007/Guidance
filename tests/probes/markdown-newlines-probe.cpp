#include "tests/probe.h"
#include <cstdio>
#include <cstdlib>
#include <QtTest/QTest>

namespace markdown_newlines_probe {
static void check(bool ok, const char *why) {
  if (!ok) {
    std::fprintf(stderr, "FAIL markdown newlines: %s\n", why);
    std::exit(1);
  }
}

static QString dumpBlocks(QTextDocument &doc) {
  QString result;
  for (auto b = doc.begin(); b.isValid(); b = b.next()) {
    if (!result.isEmpty())
      result += " | ";
    result += "'" + b.text() + "' h" +
              QString::number(b.blockFormat().boolProperty(BlockMeta::HardBreak));
  }
  return result;
}

static QString readFile(const QString &path) {
  QFile file(path);
  check(file.open(QIODevice::ReadOnly), "open saved file");
  return QString::fromUtf8(file.readAll());
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());

  const QString mixed =
      "alpha\nbeta\n\n"
      "gamma\n\n\n"
      "delta\n\n\n\n"
      "epsilon\n\n"
      "zeta\n\n\n\n\n"
      "eta";
  {
    QTextDocument doc;
    Markdown::read(&doc, mixed);
    const QStringList expected{"alpha", "beta", "gamma", "", "delta", "", "",
                              "epsilon", "zeta", "", "", "", "eta"};
    check(doc.blockCount() == expected.size(), "mixed paragraph count");
    int number = 0;
    for (auto b = doc.begin(); b.isValid(); b = b.next(), ++number) {
      check(b.text() == expected.at(number), "mixed paragraph text");
      if (number >= 0 && number + 1 < expected.size()) {
        const bool hard = b.blockFormat().boolProperty(BlockMeta::HardBreak);
        if (number == 0)
          check(hard, "single LF keeps its hard break");
        if (number == 1 || number == 7)
          check(!hard, "two LFs remain an ordinary paragraph separator");
        if (number == 2 || number == 3 || number == 4 || number == 5 ||
            number == 6 || number == 8 || number == 9 || number == 10 ||
            number == 11)
          check(hard, "empty runs keep hard-break property");
      }
    }
    check(Markdown::write(&doc, true) == mixed, "mixed pure Markdown round trip");
    check(Markdown::write(&doc, false) == mixed, "mixed rich Markdown round trip");
    check(!Markdown::write(&doc, false).contains("data-guidance-block"),
          "no rich-mode placeholder for empty paragraph");
  }
  {
    const QString legacy =
        "left\n<span data-guidance-block style=\"\"></span>\nright";
    QTextDocument doc;
    Markdown::read(&doc, legacy);
    check(doc.blockCount() == 3 && doc.begin().text() == "left" &&
              doc.begin().next().text().isEmpty() &&
              doc.lastBlock().text() == "right",
          "legacy placeholder still parses as one empty paragraph");
    check(Markdown::write(&doc, true) == "left\n\n\nright" &&
              Markdown::write(&doc, false) == "left\n\n\nright",
          "legacy placeholder writes as unified newlines");
    check(dumpBlocks(doc).contains("h1 | '' h1"),
          "legacy placeholder retains empty paragraph boundary");
  }

  // Keep original mixed separators untouched through an unrelated edit.
  {
    preferences().setValue("pureMarkdown", true);
    const QString path = root.filePath("mixed.md");
    check(MdStore::writeBytes(path, mixed.toUtf8()), "write mixed fixture");
    NotebookWindow window(root.path(), path);
    check(window.start(), "open mixed fixture");
    window.resize(1100, 720);
    window.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget)))
        break;
    check(page && editor, "mixed editor");
    editor->setPureMarkdownMode(true);
    app.processEvents();
    QTextCursor cursor = page->document()->find("delta");
    check(!cursor.isNull(), "locate mixed target");
    cursor.setPosition(cursor.selectionStart() + 5);
    cursor.insertText("!");
    app.processEvents();
    QString expected = mixed;
    expected.replace("delta", "delta!");
    editor->fileActions().save->trigger();
    app.processEvents();
    check(readFile(path) == expected, "mixed edit keeps untouched separators");
    window.close();
  }

  // New paragraphs use two LFs and save cleanly under strict Edit grants.
  {
    preferences().setValue("pureMarkdown", true);
    const QString path = root.filePath("split.md");
    const QString original = "left\n\nright";
    check(MdStore::writeBytes(path, original.toUtf8()), "write split fixture");
    NotebookWindow window(root.path(), path);
    check(window.start(), "open split fixture");
    window.resize(1100, 720);
    window.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget)))
        break;
    check(page && editor, "split editor");
    editor->setPureMarkdownMode(true);
    app.processEvents();
    QTextCursor cursor = page->document()->find("left");
    check(!cursor.isNull(), "locate split target");
    cursor.setPosition(cursor.selectionStart() + 4);
    page->setTextCursor(cursor);
    QTest::keyClick(page, Qt::Key_Return);
    QTest::keyClick(page, Qt::Key_Return);
    QInputMethodEvent commit;
    commit.setCommitString("mid");
    QApplication::sendEvent(page, &commit);
    app.processEvents();
    editor->fileActions().save->trigger();
    app.processEvents();
    const QString saved = readFile(path);
    check(saved.contains("mid") && saved.contains("\n\n\nmid"),
          "two returns create one empty paragraph before new text");
    check(!saved.contains("data-guidance-block"), "saved source has no placeholder");
    window.close();
  }

  // Rich-text editing must save, reopen and keep an empty paragraph intact.
  {
    preferences().setValue("pureMarkdown", false);
    const QString path = root.filePath("rich-split.md");
    check(MdStore::writeBytes(path, QStringLiteral("<span style=\"font-weight:700\">left</span>\n\nright").toUtf8()),
          "write rich split fixture");
    QString saved;
    {
      NotebookWindow window(root.path(), path);
      check(window.start(), "open rich split fixture");
      window.resize(1100, 720);
      window.show();
      app.processEvents();
      auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
      Editor *editor = nullptr;
      for (auto *widget : window.findChildren<QWidget *>())
        if ((editor = dynamic_cast<Editor *>(widget)))
          break;
      check(page && editor, "rich split editor");
      editor->setPureMarkdownMode(false);
      app.processEvents();
      QTextCursor cursor = page->document()->find("left");
      check(!cursor.isNull(), "locate rich split target");
      cursor.setPosition(cursor.selectionStart() + 4);
      page->setTextCursor(cursor);
      QTest::keyClick(page, Qt::Key_Return);
      QTest::keyClick(page, Qt::Key_Return);
      QInputMethodEvent commit;
      commit.setCommitString("mid");
      QApplication::sendEvent(page, &commit);
      app.processEvents();
      editor->fileActions().save->trigger();
      app.processEvents();
      saved = readFile(path);
      QTextDocument parsed;
      Markdown::read(&parsed, saved);
      check(parsed.blockCount() == 4 && parsed.begin().text() == "left" &&
                parsed.begin().next().text().isEmpty() &&
                parsed.begin().next().next().text() == "mid" &&
                parsed.lastBlock().text() == "right" &&
                !saved.contains("data-guidance-block style=\"\""),
            "rich split saves one empty paragraph without placeholder");
      window.close();
    }
    {
      NotebookWindow window(root.path(), path);
      check(window.start(), "reopen rich split fixture");
      window.resize(1100, 720);
      window.show();
      app.processEvents();
      auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
      Editor *editor = nullptr;
      for (auto *widget : window.findChildren<QWidget *>())
        if ((editor = dynamic_cast<Editor *>(widget)))
          break;
      check(page && editor, "reopened rich split editor");
      QTextCursor cursor = page->document()->find("right");
      check(!cursor.isNull(), "locate reopened rich target");
      cursor.setPosition(cursor.selectionStart() + 5);
      cursor.insertText("!");
      app.processEvents();
      editor->fileActions().save->trigger();
      app.processEvents();
      const QString after = readFile(path);
      QTextDocument reparsed;
      Markdown::read(&reparsed, after);
      check(reparsed.blockCount() == 4 && reparsed.begin().text() == "left" &&
                reparsed.begin().next().text().isEmpty() &&
                reparsed.begin().next().next().text() == "mid" &&
                reparsed.lastBlock().text() == "right!" &&
                !after.contains("data-guidance-block style=\"\""),
            "rich reopen edit keeps empty paragraph and saves");
      window.close();
    }
  }

  // Rich mode must keep the same newline count across save and reopen.
  {
    QTextDocument doc;
    QTextCursor cursor(&doc);
    cursor.insertText("left");
    cursor.insertBlock();
    auto empty = cursor.blockFormat();
    empty.setProperty(BlockMeta::EmptyParagraph, true);
    cursor.setBlockFormat(empty);
    cursor.insertBlock();
    cursor.insertText("mid");
    cursor.insertBlock();
    cursor.insertText("right");
    check(Markdown::write(&doc, false) == "left\n\n\nmid\n\nright",
          "rich mode serializes an empty paragraph with three LFs");
    const auto rich = RichDocument::write(&doc);
    QTextDocument reopened;
    check(RichDocument::read(&reopened, rich), "rich companion reopens");
    check(reopened.blockCount() == 4 &&
              Markdown::write(&reopened, false) == "left\n\n\nmid\n\nright",
          "rich companion preserves the empty paragraph count");
  }

  // Existing files using the legacy rich placeholder keep that spelling.
  {
    preferences().setValue("pureMarkdown", false);
    const QString path = root.filePath("legacy.md");
    const QString legacy =
        "left\n<span data-guidance-block style=\"\"></span>\nright";
    check(MdStore::writeBytes(path, legacy.toUtf8()), "write legacy fixture");
    NotebookWindow window(root.path(), path);
    check(window.start(), "open legacy fixture");
    window.resize(1100, 720);
    window.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget)))
        break;
    check(page && editor, "legacy editor");
    check(page->document()->blockCount() == 3, "legacy document has empty paragraph");
    editor->fileActions().save->trigger();
    app.processEvents();
    check(readFile(path) == legacy, "untouched legacy source is not rewritten");
    QTextCursor cursor = page->document()->find("right");
    check(!cursor.isNull(), "locate legacy target");
    cursor.setPosition(cursor.selectionStart() + 5);
    cursor.insertText("!");
    app.processEvents();
    editor->fileActions().save->trigger();
    app.processEvents();
    check(readFile(path) ==
              "left\n<span data-guidance-block style=\"\"></span>\nright!",
          "editing next paragraph preserves legacy placeholder spelling");
    window.close();
  }
  return 0;
}
} // namespace markdown_newlines_probe
