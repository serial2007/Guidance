#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace continuation_export_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  initializePreferences(preferences());
  TestFonts().apply();
  Editor editor;
  auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  if (!page) return 1;

  // Use the editor's actual mixed-script runs. Reading the retained source
  // alone would miss whitespace introduced only when a new export is needed.
  int failures = 0;
  const auto numbered = QStringLiteral("1.  条目\n\n    ");
  auto verify = [&](const QString &prefix, const QString &content, const QString &plain = {}) {
    editor.loadFile(prefix + content, {});
    auto *doc = page->document();
    const auto before = doc->toRawText();
    const auto format = doc->lastBlock().blockFormat();
    for (bool pure : {false, true}) {
      const auto expected = prefix + (pure && !plain.isNull() ? plain : content);
      auto output = Markdown::write(doc, pure);
      // Quotes and fenced code can end with a paragraph separator.
      while (output.endsWith('\n')) output.chop(1);
      if (output != expected || doc->toRawText() != before) {
        qWarning() << "continuation export" << pure << "expected" << expected << "got" << output;
        ++failures;
        continue;
      }
      QTextDocument reopened;
      Markdown::read(&reopened, output);
      const auto last = reopened.lastBlock();
      const auto after = last.blockFormat();
      if (reopened.toRawText() != before || after.indent() != format.indent() ||
          after.headingLevel() != format.headingLevel() ||
          after.intProperty(QTextFormat::BlockQuoteLevel) != format.intProperty(QTextFormat::BlockQuoteLevel) ||
          Markdown::code(last) != Markdown::code(doc->lastBlock())) {
        qWarning() << "continuation structure changed" << output;
        ++failures;
      }
    }
  };
  verify(numbered, "含A与数字（7）");
  verify("- 条目\n\n  ", "甲    乙  丙丁");
  verify("1.  外层\n\t1.  内层\n\n        ", "首A尾");
  verify("> 1.  条目\n> \n>     ", "首A[链接](note.md)尾");
  verify(numbered, "前**强调**后");
  verify(numbered, "前`sum    += 4`和[链接A](note.md)后");
  verify(numbered, "<span data-guidance-block style=\"line-height:75%\"></span>"
                   "前<span style=\"color:#ff0000\">红</span>后", "前红后");
  // The long-line writer's synthetic heading must never reach the source.
  verify(numbered, QStringLiteral("中A文（7）").repeated(16) + "    尾");
  verify(numbered, "```cpp\n    int x = 4;\n    ```");
  // A fence on the item line shields its payload from prose hard breaks
  // and table parsing. The first normal line after the fence is prose again.
  verify("- ", "```cpp\n  a\n  b    \n  c\n  ```\n\n上文\n下文");
  verify("> - ", "~~~text\n>   a\n>   b\n>   ~~~");
  verify("- ", "```md\n  | A | B |\n  |---|---|\n  | 1 | 2 |\n  ```");
  const auto open = QStringLiteral("1. ```cpp\n   a\n   b\n\n");
  if (SourceFormat::prepareTables(open + "上文\n下文", "header", "break") != open + "上文break  \n下文") {
    qWarning() << "unclosed item fence leaked into the next paragraph";
    ++failures;
  }
  // Inline HTML can be the first content of an item. The same list
  // must own the following sibling after parsing and repeated export.
  for (const auto &marker : QStringList{"- ", "1. "}) {
    QTextDocument doc;
    auto text = marker + "<b>甲</b>DEF<b>乙</b>\n" + marker + "另一项";
    for (int pass = 0; pass < 2; ++pass) {
      Markdown::read(&doc, text);
      if (!doc.begin().textList() || doc.begin().textList() != doc.lastBlock().textList() ||
          doc.toPlainText() != "甲DEF乙\n另一项" || doc.find("乙").charFormat().fontWeight() < QFont::Bold)
        return 7;
      text = Markdown::write(&doc);
    }
  }
  verify(numbered, "甲<br/>DNS和ARP");
  verify(numbered, "<span style=\"font-size:24pt;color:#ff0000\"><ruby>中<rt>zhong</rt></ruby></span>",
                   "<ruby>中<rt>zhong</rt></ruby>");
  // Force a structural export before editing the source. Merely opening
  // the source may reuse its original bytes without exercising the writer.
  const auto style = QStringLiteral("<span data-guidance-block style=\"line-height:75%\"></span>");
  const auto stable = style + "服务原语（4）中    间　空格";
  const auto prefix = "2.  " + style + "标题\n\n    " + style;
  editor.loadFile(prefix + "简述\n\n    " + stable + "\n\n    " + style + "DNS和ARP的比较", {});
  auto first = page->document()->find("简述");
  first.setPosition(first.selectionStart());
  page->setTextCursor(first);
  QTest::keyClick(page, Qt::Key_Return);
  auto *source = editor.findChild<QMarkdownTextEdit *>();
  if (!source) return 2;
  QString expected;
  for (int pass = 0; pass < 3; ++pass) {
    editor.showSource(true);
    auto raw = source->toPlainText();
    if (!raw.contains(stable) || !raw.contains(style + "DNS和ARP") ||
        (pass && raw != expected)) return 3;
    const auto at = raw.indexOf("比较");
    if (at < 0) return 4;
    QTextCursor cursor(source->document());
    cursor.setPosition(at);
    editor.setEditingCursor(cursor);
    QInputMethodEvent input;
    input.setCommitString("协议");
    QApplication::sendEvent(source, &input);
    expected = raw.insert(at, "协议");
    editor.showSource(false);
    if (editor.currentMarkdown() != expected ||
        !page->toPlainText().contains("DNS和ARP的" + QStringLiteral("协议").repeated(pass+1) + "比较"))
      return 5;
    const auto text = page->document()->toRawText();
    editor.loadFile(expected, {});
    if (text != page->document()->toRawText()) return 6;
  }
  // Enter after a list and its final prose paragraph must preserve both
  // the earlier source spelling and the newly inserted terminal boundary.
  for (const auto &lf : {QStringLiteral("\n"), QStringLiteral("\r\n")}) {
    for (int n = 0; n <= 2; ++n) {
      const auto base = QString(prefix + "DNS和ARP\n\n最末段落").replace("\n", lf) + lf.repeated(n);
      editor.loadFile(base, {});
      page->moveCursor(QTextCursor::End);
      const auto before = page->document()->toRawText();
      QTest::keyClick(page, Qt::Key_Return);
      const auto after = page->document()->toRawText();
      const auto saved = editor.currentMarkdown();
      if (after != before + QChar(QChar::ParagraphSeparator) || saved != base + lf ||
          editor.hasPendingEdits()) {
        qWarning() << "terminal edit" << n << lf << base << saved;
        return 8;
      }
      if (!editor.stepHistory(false) || editor.currentMarkdown() != base ||
          !editor.stepHistory(true) || editor.currentMarkdown() != saved) return 9;
      editor.loadFile(saved, {});
      if (page->document()->toRawText() != after) return 10;
    }
  }
  return failures ? 1 : 0;
}
} // namespace continuation_export_probe
