#include "tests/probe.h"
#include "editor/externalrows.h"
#include <QtTest/QTest>

namespace unchanged_file_probe {
static void check(bool ok, const char *why) {
  if (!ok)
    qFatal("unchanged file: %s", why);
}

static void externalRows() {
  using namespace Logical::ExternalRows;
  auto expect = [](const QString &a, const QString &b, QList<Change> wanted, bool closed = false) {
    const auto diff = closed ? closedChanges(QStringView(a).split(u'\n'), QStringView(b).split(u'\n'))
                             : changes(a, b);
    check(diff && diff->size() == wanted.size(), "external change count");
    auto rows = a.split(u'\n');
    const auto other = b.split(u'\n');
    for (int i = int(wanted.size()) - 1; i >= 0; --i) {
      const auto c = diff->at(i), w = wanted.at(i);
      check(c.before == w.before && c.removed == w.removed && c.after == w.after && c.added == w.added,
            "external physical row ranges");
      rows.remove(c.before, c.removed);
      for (int j = 0; j < c.added; ++j)
        rows.insert(c.before + j, other.at(c.after + j));
    }
    check(rows.join(u'\n') == b, "external edits did not reconstruct text");
  };
  expect("", "", {});
  expect("", "正文", {{0, 1, 0, 1}});
  expect("head", "head\n", {{1, 0, 1, 1}});
  expect("a\nr\nr\nb", "a\nr\nb", {{2, 1, 2, 0}});
  expect("a\n\nz", "a\n\n\nz", {{2, 0, 2, 1}});
  const auto gap = QStringLiteral("原样 \t \n").repeated(12000);
  const auto old = "head\nleft\n" + gap + "right\ntail";
  expect(old, "head\nchanged\n" + gap + "other\ntail", {{1, 1, 1, 1}, {12002, 1, 12002, 1}});
  const auto inserted = "head\nnew\nleft\n" + gap + "edited\ntail";
  expect(old, inserted, {{1, 0, 1, 1}, {12002, 1, 12003, 1}});
  expect(inserted, old, {{1, 1, 1, 0}, {12003, 1, 12002, 1}});
  QString numbered;
  for (int i = 0; i < 500; ++i)
    numbered += QString::number(i) + u'\n';
  expect(numbered + "extra\ntail", "added\n" + numbered + "tail",
         {{0, 0, 0, 1}, {500, 1, 501, 0}});
  check(!changes("old\nsame\nsame\nendOld", "new\nsame\nendNew"), "ambiguous interior deletion");
  check(!changes(QStringLiteral("a\n").repeated(200), QStringLiteral("b\n").repeated(200)),
        "large replacement accepted as sparse");
  expect("a\n\nb", "a\n\nnew\n\nb", {{2, 1, 2, 3}}, true);
  expect("a\n\nnew\n\nb", "a\n\nb", {{2, 3, 2, 1}}, true);
  expect("a\n\nb", "a\n\nb\n\nnew", {{2, 1, 2, 3}}, true);
  expect("a\nb\nc\nd\n\nf\ng", "A\nb\nC\nd\n\nf\nG", {{0, 4, 0, 4}, {5, 2, 5, 2}}, true);
  check(!closedChanges(QStringView(old).split(u'\n'), QStringView(inserted).split(u'\n')),
        "unbounded paragraph expansion");
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  externalRows();
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("paragraph/global", QVariantList{0, 0, 0, 0, 18, 125});
  preferences().setValue("bodyZoomFactor", 1.6409772321269165);
  preferences().setValue("editorMarginPreset", 3);
  // One physical line: no paragraph break to isolate a delimiter, stray
  // backslash, object or script change from the text which follows it.
  const QString stress = QStringLiteral(
      R"md(数据链路层①**CSMA/CD（带冲突检测的载波监听多路访问）**TCP/IP 与 A**CSMA/CD（带冲突检测的载波监听多路访问）**2；)md"
      R"md(原样 \*\*CSMA/CD（带冲突检测的载波监听多路访问）*\*，**左半边\*\*、\*\*右半边**、***粗斜体***、****连续****，)md"
      R"md(~~**嵌套删除线**~~、[第~~26~~页 **链路**](课件%20A.pdf#page=26 "第 26 页")、)md"
      R"md(\[括号\]、1~2、3~4、snake_case_name，``反引号 ` 与 **标记**、\*、$x$、a|b``，)md"
      R"md(C:\Users\demo\a_b.md、https://example.org/a_b?q=42、$x_i^2+\frac{1}{2}$、)md"
      "A\tB\t中文　English  802.3/IPv6 e\u0301 \U0001f469\u200d\U0001f4bb，"
      R"md(中文（A）**紧邻****下一组**，\_字面量\_，\\*奇偶斜线\\\*，**未闭合)md"
      "  ");
  const QString sample = "# 第 2 章\n\n" + stress + QStringLiteral(R"md(

**CSMA/CD（带冲突检测的载波监听多路访问）**是共享信道访问协议。
\*\*CSMA/CD（带冲突检测的载波监听多路访问）*\*
**未闭合（不要修正）* 与 \* 原样保留
`**这里是代码**`  [第26页](网络.pdf#page=26)

数据链路层提供的基本功能包括：

- 数据链路管理（链路的建立、维护和释放）
- 帧定界（成帧和帧同步）
- 流量控制
- 差错控制
- 数据区分（区分业务数据与控制信息）
- 透明传输
- 寻址和介质访问控制。

>  多余的空格和空行也属于原文


~~~cpp
int x = 1; // **原样**
~~~
)md");
  for (const QString &suffix : QStringList{"", "\n<span data-guidance-block style=\"text-align:left\"></span>原样\n",
                                           "\n\t制表符\n\n| 甲 | 乙 |\n|---|---|\n| $x$ | **丙** |\n"}) {
    const auto file = root.filePath("check.md");
    const auto original = sample + suffix;
    auto bytes = QByteArray("\xef\xbb\xbf") + QString(original).replace("\n", "\r\n").toUtf8();
    if (suffix.isEmpty())
      bytes.remove(bytes.indexOf("\r\n"), 1); // Mixed endings must survive a view-only round trip.
    check(MdStore::writeBytes(file, bytes), "write fixture");
    auto unchanged = [&](const char *stage) {
      QByteArray actual;
      if (!MdStore::readBytes(file, actual) || actual != bytes) {
        int i = 0;
        while (i < qMin(bytes.size(), actual.size()) && actual[i] == bytes[i])
          ++i;
        qFatal("%s: first changed byte %d, expected %s, got %s", stage, i, bytes.mid(i, 80).data(), actual.mid(i, 80).data());
      }
    };
    for (int pass = 0; pass < 2; ++pass) {
      NotebookWindow w(root.path(), file);
      check(w.start(), "open");
      w.resize(1320, 820);
      w.show();
      QTest::qWait(40);
      auto *page = dynamic_cast<WritingPage *>(w.findChild<QTextEdit *>());
      auto *source = w.findChild<QMarkdownTextEdit *>();
      Editor *editor = nullptr;
      for (auto *widget : w.findChildren<QWidget *>())
        if ((editor = dynamic_cast<Editor *>(widget)))
          break;
      check(page && source && editor, "editor");
      auto action = [&](const QString &label) {
        for (auto *a : w.findChildren<QAction *>())
          if (a->objectName() == label || a->text() == label) {
            a->trigger();
            app.processEvents();
            return;
          }
        qFatal("missing action %s", qPrintable(label));
      };
      auto verify = [&](const char *stage) {
        unchanged(stage);
        if (editor->currentMarkdown().toUtf8() != bytes.mid(3))
          qFatal("%s: in-memory source changed", stage);
        if (editor->inSource() && source->toPlainText() != original)
          qFatal("%s: source widget changed", stage);
        if (w.windowTitle().contains('*') || page->history.canUndo())
          qFatal("%s: view change counted as an edit", stage);
        action("保存");
        unchanged(stage);
      };
      verify("open");
      if (!pass) {
        page->setTextCursor(page->document()->find("CSMA/CD"));
        w.resize(790, 660);
        action("放大");
        action("缩小");
        verify("select and resize");
        for (int i = 0; i < 2; ++i) {
          action("Markdown");
          action("defaultBodyLeft");
          action("defaultBodyJustify");
          verify("change body defaults");
          editor->showSource(true);
          source->selectAll();
          action("Markdown");
          action("Markdown");
          action("放大");
          action("缩小");
          verify("source");
          editor->showSource(false);
          editor->setReadOnly(true);
          action("两端对齐");
          editor->setReadOnly(false);
          QTest::qWait(40);
          verify("return from source");
        }
      }
      check(w.close(), "close");
      unchanged("closed");
    }
  }
  // Apply several independent edits to the *same* physical paragraph.
  // The oracle edits the original UTF-16 string directly. No Markdown
  // reader, writer, whitespace normalization or content search in the result.
  for (bool pure : {false, true}) {
    const auto file = root.filePath("one-line.md");
    QString expected = "开头标记：" + stress + "对照甲乙丙丁；对照甲乙丙丁；段尾标记";
    check(MdStore::writeBytes(file, expected.toUtf8()), "write stress paragraph");
    NotebookWindow w(root.path(), file);
    check(w.start(), "open stress paragraph");
    w.resize(930, 700);
    w.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(w.findChild<QTextEdit *>());
    Editor *editor = nullptr;
    for (auto *widget : w.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget)))
        break;
    check(page && editor, "stress editor");
    editor->setPureMarkdownMode(pure);
    auto edit = [&](QString label, int occurrence, int offset, int removed, QString insert) {
      QTextCursor c(page->document());
      qsizetype index = -1;
      for (int n=0; n<=occurrence; ++n) {
        c = page->document()->find(label, c);
        index = expected.indexOf(label, index + 1);
        check(!c.isNull() && index >= 0, "missing target in stress paragraph");
      }
      const auto pos = c.selectionStart() + offset;
      c.setPosition(pos);
      c.setPosition(pos + removed, QTextCursor::KeepAnchor);
      c.insertText(insert);
      expected.replace(index + offset, removed, insert);
      app.processEvents();
    };
    auto verify = [&](const char *why) {
      editor->fileActions().save->trigger();
      QByteArray bytes;
      check(MdStore::readBytes(file, bytes), "read after edit");
      if (bytes != expected.toUtf8()) {
        auto actual = QString::fromUtf8(bytes);
        int i = 0;
        while (i < qMin(expected.size(), actual.size()) && actual[i] == expected[i])
          ++i;
        qFatal("%s pure=%d at %d, expected [%s] got [%s]", why, pure, i, qPrintable(expected.mid(i,64)), qPrintable(actual.mid(i,64)));
      }
    };
    edit("开头标记", 0, 0, 0, "新增");
    edit("甲乙丙丁", 1, 1, 2, "重复");
    edit("段尾标记", 0, 4, 0, "同段尾");
    verify("multiple edits");
    edit("带冲突检测", 1, 1, 2, "冲突检测与");
    verify("inside emphasis");
    edit("原样", 0, 1, 1, "");
    edit("链路", 1, 1, 0, "接");
    verify("deletion and link edit");
    edit("English", 0, 2, 2, "文");
    verify("mixed script edit");
    check(w.close(), "close stress paragraph");
  }
  // A real edit to either neighbour must not rewrite the untouched line.
  for (bool pure : {false, true}) {
    const auto path = root.filePath("neighbours.md");
    auto text = "第一段\n\n" + stress + "\n\n最后一段";
    check(MdStore::writeBytes(path, text.toUtf8()), "write neighbours");
    NotebookWindow w(root.path(), path);
    check(w.start(), "open neighbours");
    w.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(w.findChild<QTextEdit *>());
    Editor *editor = nullptr;
    for (auto *widget : w.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget)))
        break;
    check(page && editor, "editor");
    editor->setPureMarkdownMode(pure);
    for (const QString &target : {"最后一段", "第一段"}) {
      auto cursor = page->document()->find(target);
      check(!cursor.isNull(), "neighbour");
      cursor.clearSelection();
      page->setTextCursor(cursor);
      page->insertPlainText("abc");
      app.processEvents();
      text.replace(target, target + "abc");
      editor->fileActions().save->trigger();
      QByteArray bytes;
      if (!MdStore::readBytes(path, bytes) || bytes != text.toUtf8())
        qFatal("sibling edit rewrote stress paragraph, pure=%d: %s", pure, bytes.constData());
    }
    check(w.close(), "close neighbours");
  }
  // Visible offsets must never land in a tag, URL or an identical sibling.
  for (bool pure : {false, true}) {
    Editor editor;
    editor.setPureMarkdownMode(pure);
    auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
    check(page, "editing surface");
    const QString label = "alpha";
    for (const QString &pattern : QStringList{
             "**%1**", "~~%1~~", "`%1`", "[%1](https://example.org/alpha?q=alpha)",
             "<span style=\"font-weight:700\">%1</span>", "__%1__", "\\*%1\\*"}) {
      const QString unit = "前 " + pattern.arg(label) + " 后";
      const QString input = unit + "；" + unit + "\n\n" + unit;
      for (int index : {0, 1, 2}) {
        editor.load(input, {});
        auto *doc = page->document();
        QTextCursor c(doc);
        for (int n = 0; n <= index; ++n)
          c = doc->find(label, c);
        check(!c.isNull(), "missing duplicate");
        c.setPosition(c.selectionStart() + 2);
        c.insertText("中");
        const auto saved = editor.currentMarkdown();
        QString expected = input;
        expected.insert(index * (unit.size() + 1) + (index == 2 ? 1 : 0) +
                        unit.indexOf(label) + 2, "中");
        if (saved != expected)
          qFatal("duplicate %d, pure=%d: expected %s, got %s", index, pure, qPrintable(expected), qPrintable(saved));
        const auto visible = doc->toRawText();
        editor.load(saved, {});
        check(page->document()->toRawText() == visible, "reopened different characters");
      }
    }
  }
  return 0;
}
} // namespace unchanged_file_probe
