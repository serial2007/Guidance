#include "tests/probe.h"

namespace code_alignment_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("code alignment: %s", what);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  {
    const auto language = QStringLiteral("中 文\t&copy;|~`<a>\\\"");
    QTextDocument doc;
    QTextCursor c(&doc);
    auto *grid = c.insertTable(1,1);
    c = grid->cellAt(0,0).firstCursorPosition();
    c.setBlockFormat(Markdown::openFence("`",language));
    c.insertText("body");
    const auto cell=Markdown::codeCellSource(grid->cellAt(0,0));
    QTextDocument read;
    Markdown::read(&read,"| title | peer |\n|---|---|\n| "+cell+" | end |");
    const auto body=read.find("body");
    check(body.currentTable() && Markdown::code(body.block()) &&
          body.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)==language,
          "a code cell must preserve the label without splitting the table");
  }
  const auto file = temp.filePath("code.md");
  const QString input =
      "本文 `plain` 此处\n\n`inline`\n\n\t`spaced`  `pair`\t\n\n"
      "- `item` `code`\n\n> `quote`\n\n## `title`\n\n"
      "<span data-guidance-block style=\"text-align:right\"></span>`explicit`\n\n"
      "```cpp\nint value = 1;\n```\n\n"
      "| 中 | 右 |\n|:---:|---:|\n| `centered` | `right` |\n| 普通 | 正文 |\n"
      "| <pre><code class=\"language-cpp\">int x;</code></pre> | "
      "<pre><code class=\"language-cpp\">int y;</code></pre> |";
  check(MdStore::writeBytes(file, input.toUtf8()), "fixture");
  for (int pass : {0, 1}) {
    NotebookWindow window(temp.path(), file);
    check(window.start(), "open");
    window.resize(1380, 780);
    window.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    Editor *editor = nullptr;
    for (auto *w : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(w)))
        break;
    check(editor && page, "editor");
    auto verify = [&](bool justify) {
      app.processEvents();
      auto *doc = page->document();
      for (const auto &needle : {"inline", "spaced", "item", "quote", "title", "explicit",
                                 "int value", "centered", "right", "int x;", "int y;"}) {
        const auto hit = doc->find(needle);
        check(!hit.isNull(), needle);
        const auto b = hit.block();
        const auto line = b.layout()->lineAt(0);
        if (b.blockFormat().alignment() != Qt::AlignLeft || !line.isValid() ||
            qAbs(line.cursorToX(0) - line.x()) > .1)
          qFatal("expected left-aligned code: %s", needle);
      }
      check(doc->find("本文").blockFormat().alignment() == (justify ? Qt::AlignJustify : Qt::AlignLeft),
            "mixed paragraph did not follow body preference");
      check(doc->find("普通").blockFormat().alignment().testFlag(Qt::AlignHCenter) &&
            doc->find("正文").blockFormat().alignment().testFlag(Qt::AlignRight), "non-code cells");
      check(Markdown::columnAlignment(Markdown::tables(doc).first()) == "CR", "stored column alignment");
      if (!page->pureMarkdown)
        check(LayoutMeta::logicalAlignment(doc->find("explicit").blockFormat()).alignment() == Qt::AlignRight,
              "explicit paragraph alignment lost");
    };
    for (bool pure : {false, true, false}) {
      editor->setPureMarkdownMode(pure);
      for (bool justify : {true, false, true}) {
        auto *action = window.findChild<QAction *>(justify ? "defaultBodyJustify" : "defaultBodyLeft");
        check(action, "alignment menu");
        action->trigger();
        window.resize(justify ? 1060 : 1350, 780);
        verify(justify);
      }
      for (auto *action : window.findChildren<QAction *>()) {
        if (action->text() == "放大" || action->text() == "缩小") {
          action->trigger();
          verify(true);
        }
      }
      editor->showSource(true);
      editor->showSource(false);
      verify(true);
    }
    if (!pass) {
      const auto saved = Markdown::write(page->document());
      check(window.close() && MdStore::writeBytes(file, saved.toUtf8()), "serialize");
    } else {
      auto *table = Markdown::tables(page->document()).first();
      Markdown::alignCells(table, 0, 1, Qt::AlignLeft);
      Markdown::alignCells(table, 1, 1, Qt::AlignHCenter);
      page->reflowLayout();
      check(Markdown::columnAlignment(table) == "LC", "column edits must replace hidden alignment");
      check(page->document()->find("right").blockFormat().alignment() == Qt::AlignLeft,
            "column edit moved code");
      editor->fileActions().save->trigger();
      check(window.close(), "close");
    }
  }
  return 0;
}
} // namespace code_alignment_probe
