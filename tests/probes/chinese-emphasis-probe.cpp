#include "tests/probe.h"

namespace chinese_emphasis_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  auto check = [](bool ok, const char *reason) { if (!ok) qFatal("emphasis: %s", reason); };
  const QString original = "Linux 位于 " + QString(QChar(96)) + "/dev" + QChar(96) +
      "。**逻辑设备表（LUT）**保存，*斜体（A）*文字，~~删除（B）~~文字。";
  {
    const auto fcfs = QStringLiteral("**先来先服务（FCFS）**按进入就绪队列的顺序分配 CPU。");
    QTextDocument doc;
    Markdown::read(&doc, fcfs);
    check(doc.toPlainText() == "先来先服务（FCFS）按进入就绪队列的顺序分配 CPU。" &&
          doc.find("先来先服务（FCFS）").charFormat().fontWeight() >= QFont::Bold &&
          doc.find("按进入").charFormat().fontWeight() < QFont::Bold &&
          Markdown::write(&doc) == fcfs, "render punctuation flanking without rewriting FCFS");
    for (const auto &mark : QStringList{"*", "**", "***", "_", "~", "~~"}) {
      Markdown::read(&doc, "前" + mark + "（示例）" + mark + "后，正常**加粗**文本");
      const auto f = doc.find("（示例）").charFormat();
      check(doc.toPlainText() == "前（示例）后，正常加粗文本" &&
            (f.fontWeight() >= QFont::Bold) == (mark == "**" || mark == "***") &&
            f.fontItalic() == (mark == "*" || mark == "***") &&
            f.fontUnderline() == (mark == "_") && f.fontStrikeOut() == mark.startsWith('~') &&
            doc.find("加粗").charFormat().fontWeight() >= QFont::Bold &&
            doc.find("后").charFormat().fontWeight() < QFont::Bold, "CJK emphasis boundaries");
    }
    Markdown::read(&doc, "前~单线~后，前~~双线~~后，_下划线_，`~~原样~~`");
    check(doc.toPlainText() == "前单线后，前双线后，下划线，~~原样~~" &&
          doc.find("单线").charFormat().fontStrikeOut() && doc.find("双线").charFormat().fontStrikeOut() &&
          !doc.find("后").charFormat().fontStrikeOut() && doc.find("下划线").charFormat().fontUnderline() &&
          !doc.find("原样").charFormat().fontStrikeOut(), "CJK strikethrough without punctuation");
    // A brush drag can end between digits in a linked title. Both the
    // emphasis and the link must survive saving and reopening the file.
    const QString link = "[课~~**程讲义第2**~~6页](lecture.pdf#page=26)";
    for (bool pure : {false, true}) {
      Markdown::read(&doc, link);
      const auto marked = doc.find("程讲义第2").charFormat();
      check(doc.toPlainText() == "课程讲义第26页" && marked.fontStrikeOut() &&
            marked.fontWeight() >= QFont::Bold && marked.anchorHref() == "lecture.pdf#page=26" &&
            !doc.find("6页").charFormat().fontStrikeOut() && Markdown::write(&doc, pure) == link,
            "partial strikethrough in a mixed link");
      Markdown::read(&doc, "~~**123**~~");
      check(Markdown::write(&doc, pure) == "~~**123**~~", "nested strike closes in reverse order");
    }
    Markdown::read(&doc, "A~~BC~~D 1~~23~~4 1~2，3~4 snake_case_name 课**讲义（ABC）**6页");
    check(doc.toPlainText() == "ABCD 1234 1~2，3~4 snake_case_name 课讲义（ABC）6页" &&
          doc.find("BC").charFormat().fontStrikeOut() && doc.find("23").charFormat().fontStrikeOut() &&
          doc.find("讲义（ABC）").charFormat().fontWeight() >= QFont::Bold,
          "intraword strikes preserve ranges and identifiers");
    const QString ranges = "1~2，3~4，~~删除~~，5~6，[7~8](a.md) 和 `9~10`";
    Markdown::read(&doc, ranges);
    check(doc.toPlainText() == "1~2，3~4，删除，5~6，7~8 和 9~10" &&
          !doc.find("2，3").charFormat().fontStrikeOut() && doc.find("删除").charFormat().fontStrikeOut() &&
          doc.find("7~8").charFormat().anchorHref() == "a.md" && doc.find("9~10").charFormat().fontFixedPitch() &&
          Markdown::write(&doc) == ranges, "numeric ranges next to strike, link and literal code");
    // A label cannot consume a destination or reference in its host.
    // Keep a compact spelling only if its complete scope is known.
    for (const QString &raw : QStringList{"[7~8~9](note)", "[[A 12]](note)", "[[例]](note)",
                                        "[&#91;n&#93;(other)](note)", "[a&#126;b](note)"}) {
      Markdown::read(&doc,raw);
      const auto shown=doc.toPlainText();
      const auto encoded=Markdown::write(&doc);
      Markdown::read(&doc,encoded);
      check(doc.toPlainText()==shown && doc.begin().begin().fragment().charFormat().anchorHref()=="note",
            "complete label recovers one target");
      const auto embedded=Markdown::writeOwner(doc.begin(),doc.lastBlock(),false);
      Markdown::read(&doc,embedded+"\n\n[A 12]: other\n[例]: other\n[n]: other");
      check(doc.begin().text()==shown && doc.begin().begin().fragment().charFormat().anchorHref()=="note",
            "embedded label cannot bind to a definition outside the edit");
    }
    const auto label = QStringLiteral("CSMA/CD（带冲突检测的载波监听多路访问）");
    for (const auto &tail : {"协议", "2", "TCP/IP"}) {
      const auto source = "**" + label + "**" + tail;
      Markdown::read(&doc, source);
      check(doc.toPlainText() == label + tail && doc.find(label).charFormat().fontWeight() >= QFont::Bold &&
            Markdown::write(&doc, true) == source && Markdown::write(&doc) == source, "bilingual bold label");
    }
    for (const auto &marker : QStringList{"*", "**", "***"}) {
      for (const auto &source : QStringList{"left ~~alpha~~ post", "前~alpha~后", "[~~alpha~~](a.md)"}) {
        Markdown::read(&doc, source);
        QTextCharFormat inner;
        inner.setFontWeight(marker.size() > 1 ? QFont::Bold : QFont::Normal);
        inner.setFontItalic(marker.size() != 2);
        doc.find("lp").mergeCharFormat(inner);
        const auto text = doc.toPlainText();
        const auto saved = Markdown::write(&doc, true);
        check(saved.contains("~~a" + marker + "lp" + marker + "ha~~"), "shared strike around nested stars");
        Markdown::read(&doc, saved);
        const auto middle = doc.find("lp").charFormat();
        check(doc.toPlainText() == text && middle.fontStrikeOut() && doc.find("ha").charFormat().fontStrikeOut() &&
              middle.fontItalic() == inner.fontItalic() && middle.fontWeight() == inner.fontWeight() &&
              middle.isAnchor() == source.startsWith('[') && Markdown::write(&doc, true) == saved,
              "nested emphasis survives reopening");
      }
    }
    const auto longLabel = QString("调度").repeated(700) + "（FCFS）";
    Markdown::read(&doc, "**" + longLabel + "**按进入");
    check(doc.find(longLabel).charFormat().fontWeight() >= QFont::Bold && doc.toPlainText() == longLabel + "按进入",
          "render long CJK emphasis");
    const auto protectedText = QStringLiteral(R"md(`**服务（A）**按`  \*\*服务（A）\*\*按  snake_case_name

```
**服务（A）**按
```

[**服务（A）**按](test.md))md");
    Markdown::read(&doc, protectedText);
    check(doc.toPlainText().count("**服务（A）**按") == 3 && doc.toPlainText().contains("snake_case_name") &&
          doc.lastBlock().text() == "服务（A）按" && doc.lastBlock().begin().fragment().charFormat().isAnchor() &&
          !doc.toPlainText().contains("<!---->"), "literal, code and link boundaries");
  }
  for (int mask = 1; mask < 8; ++mask) {
    QTextCharFormat style;
    if (mask & 1) style.setFontWeight(QFont::Bold);
    if (mask & 2) style.setFontItalic(true);
    if (mask & 4) style.setFontStrikeOut(true);
    QTextDocument doc;
    QTextCursor c(&doc);
    c.insertText("前");
    c.insertText("  中断驱动 I/O ");
    c.setPosition(1, QTextCursor::KeepAnchor);
    c.mergeCharFormat(style);
    c.movePosition(QTextCursor::End);
    c.insertText("后", QTextCharFormat());
    c.insertText(" \t　", style);
    c.insertText("尾", QTextCharFormat());
    const QString stars((mask & 1 ? 2 : 0) + (mask & 2 ? 1 : 0), '*');
    const QString strike = mask & 4 ? "~~" : "";
    const auto expected = "前  " + strike + stars + "中断驱动 I/O" + stars + strike + " 后 \t　尾";
    for (bool pure : {true, false})
      check(Markdown::write(&doc, pure) == expected, "emphasis excludes edge whitespace only");
    check(doc.find("I/O ").charFormat() == style, "export preserves live typing style");
  }
  const auto question = "1. 在单用户 PC 上，考虑下列 I/O 场景。（a）鼠标。（b）磁带机。" +
      QString("测试文字").repeated(8) + "（c）磁盘。" + QString("中断驱动").repeated(8) + "应采用哪种方式？";
  const auto answer = "答：（a）用中断和事件缓冲队列。" + QString("中文测试").repeated(20);
  const auto spool = QStringLiteral("SPOOLing（外部设备联机并行操作，假脱机）");
  for (bool pure : {false, true}) {
    for (const auto &sample : {question.mid(3), answer, QString("中").repeated(77) + "CPU  可运行其他任务"}) {
      QTextDocument doc;
      QTextCursor c(&doc);
      for (auto ch : sample) {
        QTextCharFormat f;
        f.setProperty(FontMeta::AutoFamily, true);
        f.setFontFamilies({ch.unicode() < 128 ? "Latin" : "CJK"});
        c.insertText(ch, f);
      }
      check(Markdown::write(&doc, pure) == sample, "font boundaries never introduce spaces or drop letters");
    }
    const auto source = "**" + question + "**\n\n" + answer + "\n\n**中文**测试。**" + spool + "**";
    auto saved = source;
    for (int pass = 0; pass < 3; ++pass) {
      QTextDocument doc;
      Markdown::read(&doc, saved);
      check(doc.begin().text() == question && doc.begin().next().text() == answer &&
            doc.lastBlock().text() == "中文测试。" + spool &&
            doc.find("应采用").charFormat().fontWeight() >= QFont::Bold &&
            doc.find(spool).charFormat().fontWeight() >= QFont::Bold, "reopen long emphasis and adjacent text");
      saved = Markdown::write(&doc, pure);
      check(saved == source, "stable delimiters and spaces after repeated writes");
    }
    QTextDocument split;
    QTextCursor c(&split);
    QTextCharFormat f;
    f.setFontWeight(QFont::Bold);
    const auto lead = QString("输入输出。").repeated(14);
    c.insertText(lead, f);
    f.setFontItalic(false);
    f.setProperty(FontMeta::AutoSize, true);
    f.setProperty(FontMeta::AutoFamily, true);
    c.insertText("SPOOLing", f);
    f.setFontFamilies({"CJK"});
    c.insertText(spool.mid(8), f);
    c.insertText("。", QTextCharFormat());
    const auto expected = "**" + lead + spool + "**。";
    auto exported = Markdown::write(&split, pure);
    for (int pass = 0; pass < 3; ++pass) {
      check(exported == expected, "adjacent bold fragments have only one delimiter pair");
      QTextDocument reopened;
      Markdown::read(&reopened, exported);
      check(reopened.toPlainText() == lead + spool + "。" &&
            reopened.find(spool).charFormat().fontWeight() >= QFont::Bold,
            "no literal stars introduced by reloading bold text");
      exported = Markdown::write(&reopened, pure);
    }
    const auto stars = QStringLiteral("\\*").repeated(4);
    const auto existing = stars + spool + stars;
    QTextDocument literal;
    Markdown::read(&literal, existing);
    check(literal.toPlainText() == "****" + spool + "****" && Markdown::write(&literal, pure) == existing,
          "existing escaped stars remain literal");
  }
  const auto pool = QString("缓冲区").repeated(17) + "链入 emq，链入 inq，等待输出的链入 outq。" +
      QString("循环缓冲").repeated(20) + "收容输入 hin、提取输入 sin、收容输出 hout 或提取输出 sout。";
  const auto semaphore = QString("互斥信号量MS ").repeated(5) +
      "`Getbuf(type)`先等待RS，再等待MS，摘取队首，释放MS。`Putbuf(type,buf)`先取得MS，把缓冲区挂入队尾，"
      "释放MS 后增加RS。不能占住队列互斥权再等待队列中出现资源。";
  for (const auto &prefix : {QString("- "), QString("\t- "), QString("> "), QString("> > ")}) {
    QTextDocument doc;
    Markdown::read(&doc, prefix + answer);
    check(Markdown::write(&doc, true).trimmed() == (prefix + answer).trimmed(),
          "long list and quote retain structural markers without wrapping");
  }
  const auto escaped = QStringLiteral(R"md(前\*\*中文\*\*后 \~文字\~ \_测试\_ `\*`

```
\*文字\*
```)md");
  QTextDocument literal;
  Markdown::read(&literal, escaped);
  check(literal.begin().text() == "前**中文**后 ~文字~ _测试_ \\*" &&
        literal.lastBlock().text() == "\\*文字\\*", "escapes respect inline and block code");
  QTemporaryDir tmp;
  dataDirectory() = tmp.path();
  initializePreferences(preferences());
  for (bool raw : {false, true}) {
    const auto file = tmp.filePath(raw ? "source.md" : "preview.md");
    check(MdStore::writeBytes(file, original.toUtf8()), "fixture");
    NotebookWindow window(tmp.path(), file);
    check(window.start(), "open");
    window.show();
    app.processEvents();
    auto *doc = window.findChild<QTextEdit *>()->document();
    check(doc->begin().blockFormat().alignment() == Qt::AlignJustify, "mixed prose justified");
    check(doc->find("逻辑设备表（LUT）").charFormat().fontWeight() >= QFont::Bold &&
          doc->find("斜体（A）").charFormat().fontItalic() && doc->find("删除（B）").charFormat().fontStrikeOut() &&
          !doc->toPlainText().contains("） 保存"), "styled rendering without inserted spaces");
    auto run = [&](const QString &name) {
      for (auto *a : window.findChildren<QAction *>())
        if (a->text() == name) { a->trigger(); app.processEvents(); return; }
      qFatal("missing action");
    };
    QByteArray saved;
    if (raw)
      run("源码");
    check(MdStore::readBytes(file, saved) && saved == original.toUtf8(), "no write on read");
    run("保存");
    run("保存");
    check(MdStore::readBytes(file, saved) && saved == original.toUtf8(), "explicit saves preserve source bytes");
    if (raw) {
      auto *source = window.findChild<QMarkdownTextEdit *>();
      check(source->toPlainText() == original, "save leaves source untouched");
      source->moveCursor(QTextCursor::End);
      source->insertPlainText("末尾");
      run("保存");
      check(MdStore::readBytes(file, saved) && saved == (original + "末尾").toUtf8(),
            "editing source does not trigger repairs");
    } else {
      Editor *editor = nullptr;
      for (auto *widget : window.findChildren<QWidget *>())
        if ((editor = dynamic_cast<Editor *>(widget)))
          break;
      check(editor, "editor");
      const auto mixed = pool + "\n\n" + semaphore;
      auto value = mixed;
      for (int pass = 0; pass < 4; ++pass) {
        editor->load(value, {});
        doc = window.findChild<QTextEdit *>()->document();
        check(doc->find("Putbuf(type,buf)").charFormat().fontFixedPitch(), "inline code reopens");
        value = Markdown::write(doc, pass % 2 == 0);
        check(value == mixed, "no extra spaces around Latin runs or inside code");
      }
    }
    check(window.close(), "close");
  }
  return 0;
}
} // namespace chinese_emphasis_probe
