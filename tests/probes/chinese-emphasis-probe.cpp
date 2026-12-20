#include "tests/probe.h"

namespace chinese_emphasis_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  auto check = [](bool ok, const char *reason) { if (!ok) qFatal("emphasis: %s", reason); };
  const QString original = "Linux 位于 " + QString(QChar(96)) + "/dev" + QChar(96) +
      "。**逻辑设备表（LUT）**保存，*斜体（A）*文字，~~删除（B）~~文字。";
  const auto fixed = QString(original).replace("**保存", "** 保存").replace("*文字", "* 文字")
                                       .replace("~~文字", "~~ 文字");
  check(SourceFormat::repairEmphasis(original) == fixed && SourceFormat::repairEmphasis(fixed) == fixed,
        "canonical edges");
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
  QTextDocument old;
  old.setPlainText("抽象。**逻辑设备表（LUT）**保存");
  check(RichDocument::repairCachedEmphasis(&old, old.toPlainText()) &&
        old.toPlainText() == "抽象。逻辑设备表（LUT） 保存" &&
        old.find("逻辑设备表").charFormat().fontWeight() >= QFont::Bold, "previous cached literal");
  const auto tick = QString(QChar(96));
  const auto protectedText = tick + original.mid(original.indexOf("。")) + tick +
      "\n~~~cpp\n" + original + "\n~~~\n$**甲）**乙$\n$$\n*甲）*乙\n$$\n"
      "\\*\\*甲）\\*\\*乙\n[a](file:///目录/**甲）**乙)\n中文**正常**中文\n5~10 和 20~30";
  check(SourceFormat::repairEmphasis(protectedText) == protectedText, "code, math, escape, URL, range");
  for (QString mark : {"~", "~~", "*", "**", "***", "_", "__"}) {
    for (const auto &gap : {QString("甲）\n乙"), QString("长").repeated(200) + "）"}) {
      const auto source = mark + gap + mark + "丙";
      QTextDocument doc;
      Markdown::read(&doc, source);
      check(SourceFormat::repairEmphasis(source) == source && doc.toPlainText().count(mark) == 2,
            "long or multiline delimiters stay literal");
    }
  }
  for (const auto &sample : {QString("普通正文，无标记。\n").repeated(100000), original.repeated(20000),
                             QString("*x ").repeated(300000)}) {
    QElapsedTimer timer;
    timer.start();
    const auto result = SourceFormat::repairEmphasis(sample, true);
    qInfo() << "emphasis chars" << sample.size() << "elapsed ms" << timer.elapsed();
    check(!result.isEmpty(), "benchmark");
  }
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
    check(doc->find("逻辑设备表").charFormat().fontWeight() >= QFont::Bold &&
          doc->find("斜体").charFormat().fontItalic() && doc->find("删除").charFormat().fontStrikeOut() &&
          !doc->toPlainText().contains('*') && !doc->toPlainText().contains('~'), "render styles");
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
    check(MdStore::readBytes(file, saved) && saved == fixed.toUtf8(), "idempotent save");
    if (raw)
      check(window.findChild<QMarkdownTextEdit *>()->toPlainText() == fixed, "source updated");
    if (!raw) {
      auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
      auto paste = [&](const QString &plain, const QString &html = {}) {
        page->selectAll();
        QMimeData mime;
        mime.setText(plain);
        if (!html.isEmpty())
          mime.setHtml(html);
        page->pasteMime(&mime, WritingPage::Paste::Rich);
        app.processEvents();
      };
      paste("*斜体（A）*文字");
      check(doc->find("斜体").charFormat().fontItalic(), "plain clipboard italic");
      const auto body = QStringLiteral("抽象。**设备（LUT）**保存，*斜体*，~~删除（B）~~文字");
      const auto web = "<section><p><strong>介绍</strong></p><p style='text-align:left'>" + body +
                       "</p><p>结束</p></section>";
      for (bool rich : {false, true}) {
        if (rich)
          run("Markdown");
        paste("介绍\n" + body + "\n结束", web);
        check(doc->find("设备").charFormat().fontWeight() >= QFont::Bold &&
              doc->find("斜体").charFormat().fontItalic() && doc->find("删除").charFormat().fontStrikeOut() &&
              doc->find("设备").blockFormat().alignment() == Qt::AlignJustify &&
              !doc->toPlainText().contains('*'), "structured clipboard styles and alignment");
      }
      run("保存");
      check(MdStore::readBytes(file, saved) && !saved.contains("\\*"), "pasted markup saved");
    }
    check(window.close(), "close");
  }
  return 0;
}
} // namespace chinese_emphasis_probe
