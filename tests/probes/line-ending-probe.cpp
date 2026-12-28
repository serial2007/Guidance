#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace line_ending_probe {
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
  const auto file = temp.filePath("换行 中文.md");
  const QByteArray plain =
      "# 标题  \n\n段落 **文字**\n\n```cpp\nint n = 1;\n```\n\n末行";
  const QByteArray bom = "\xef\xbb\xbf";
  auto disk = [&] {
    QFile f(file);
    check(f.open(QIODevice::ReadOnly), "read");
    return f.readAll();
  };
  check(MdStore::writeBytes(file, "one line"), "single-line fixture");
  for (const auto &expected : QStringList{"LF", "CRLF", "LF"}) {
    NotebookWindow window(temp.path(), file);
    check(window.start(), "single-line open");
    auto *ending = window.findChild<QComboBox *>("sourceLineEnding");
    check(ending && ending->currentText() == expected, "cross-platform default and local preference");
    for (auto *b : window.findChildren<QToolButton *>())
      if (b->toolTip() == "源码" && b->isCheckable() && !b->isChecked())
        b->click();
    const auto cached = AppCache::endingFile(file);
    ending->setCurrentText(expected == "LF" ? "CRLF" : "LF");
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == "保存")
        a->trigger();
    check(disk() == "one line" && QFileInfo::exists(cached) == (expected == "LF") &&
          !QDir(temp.path()).exists("assets"), "single-line setting must only change local cache");
    check(window.close(), "single-line close");
  }
  for (bool crlf : {true, false}) {
    const auto encode = [&](QByteArray input, bool windows) {
      if (windows)
        input.replace("\n", "\r\n");
      return (crlf ? bom : QByteArray()) + input;
    };
    QFile f(file);
    check(f.open(QIODevice::WriteOnly), "write");
    f.write(encode(plain, crlf));
    f.close();
    NotebookWindow d(temp.path(), file);
    check(d.start(), "open");
    d.resize(1400, 750);
    d.show();
    app.processEvents();
    auto *selector = d.findChild<QComboBox *>("sourceLineEnding");
    auto *source = d.findChild<QMarkdownTextEdit *>();
    auto *page = d.findChild<QTextEdit *>();
    QToolButton *mode = nullptr;
    QAction *save = nullptr;
    for (auto *b : d.findChildren<QToolButton *>())
      if (b->toolTip() == "源码" && b->isCheckable())
        mode = b;
    for (auto *a : d.findChildren<QAction *>())
      if (a->text() == "保存")
        save = a;
    check(mode && save && source && page && selector, "controls");
    check(!selector->isVisible(), "hidden in visual mode");
    mode->click();
    app.processEvents();
    check(selector->isVisible() &&
              selector->currentText() == (crlf ? "CRLF" : "LF"),
          "detect line endings");
    check(source->toPlainText().toUtf8() == plain,
          "source unchanged except newline normalization");
    auto cursor = source->document()->find("段落");
    source->setTextCursor(cursor);
    for (bool windows : {!crlf, crlf}) {
      selector->setCurrentText(windows ? "CRLF" : "LF");
      check(d.windowTitle().contains('*'), "conversion marks dirty");
      check(source->textCursor().selectedText() == "段落",
            "conversion preserves selection");
      save->trigger();
      check(disk() == encode(plain, windows),
            "byte exact conversion with BOM and no trailing newline");
    }
    source->moveCursor(QTextCursor::End);
    QApplication::clipboard()->setText("\r\nA\nB\r\n");
    QTest::keyClick(source, Qt::Key_V, Qt::ControlModifier);
    save->trigger();
    check(disk() == encode(plain + "\nA\nB\n", crlf), "mixed paste normalized");
    mode->click();
    app.processEvents();
    check(!selector->isVisible(), "hidden again");
    page->moveCursor(QTextCursor::End);
    page->insertPlainText("Z");
    save->trigger();
    auto bytes = disk();
    check(bytes.contains("Z") && bytes.contains('\n') &&
              bytes ==
                  encode(RawCode::normalized(QString::fromUtf8(bytes)).toUtf8(),
                         crlf),
          "visual save respects original newline and BOM");
    check(d.close(), "close");
  }
  // Both deletions leave the same normalized Markdown. Only the actual
  // selection tells us which of the two physical line endings survived.
  auto mixed = [&](bool crlfFirst, int row, bool backward) {
    const QByteArray first = crlfFirst ? "\r\n" : "\n", second = crlfFirst ? "\n" : "\r\n";
    const auto prefix = bom + "head" + first, suffix = "tail" + second;
    const auto original = prefix + "same" + first + "same" + second + suffix;
    const auto kept = row == 1 ? second : first;
    const auto deleted = prefix + "same" + kept + suffix;
    check(MdStore::writeBytes(file, original), "mixed fixture");
    NotebookWindow window(temp.path(), file);
    check(window.start(), "open mixed endings");
    window.show();
    app.processEvents();
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    auto *source = window.findChild<QMarkdownTextEdit *>();
    check(editor && source, "mixed source editor");
    editor->showSource(true);
    app.processEvents();
    check(source->toPlainText() == "head\nsame\nsame\ntail\n", "load mixed source");
    auto save = [&](const QByteArray &expected, const char *stage) {
      editor->fileActions().save->trigger();
      const auto actual = disk();
      if (actual != expected)
        qWarning() << stage << crlfFirst << row << backward << expected.toHex() << actual.toHex();
      check(actual == expected, stage);
    };
    const auto block = source->document()->findBlockByNumber(row);
    QTextCursor cursor(backward ? block.next() : block);
    cursor.setPosition((backward ? block : block.next()).position(), QTextCursor::KeepAnchor);
    editor->setEditingCursor(cursor);
    check(source->textCursor().anchor() == cursor.anchor() && source->textCursor().position() == cursor.position() &&
          source->textCursor().selectedText() == QStringLiteral("same\u2029"), "select exact duplicate");
    QTest::keyClick(source, Qt::Key_Delete);
    check(source->toPlainText() == "head\nsame\ntail\n", "delete one identical source line");
    save(deleted, "preserve surviving line ending");
    check(editor->stepHistory(false), "undo duplicate deletion");
    save(original, "restore both line endings");
    check(editor->stepHistory(true), "redo duplicate deletion");
    save(deleted, "redo keeps the same physical line");

    // The initial tie selects the first separator for new lines. Splitting
    // the surviving line must not convert its existing separator.
    cursor = QTextCursor(source->document()->findBlockByNumber(1));
    cursor.movePosition(QTextCursor::NextCharacter, QTextCursor::MoveAnchor, 2);
    editor->setEditingCursor(cursor);
    QTest::keyClick(source, Qt::Key_Return);
    const auto split = prefix + "sa" + first + "me" + kept + suffix;
    save(split, "new break uses preference, surviving break keeps spelling");
    check(editor->stepHistory(false), "undo second edit");
    save(deleted, "undo split retains surviving line ending");
    check(editor->stepHistory(true), "redo second edit");
    save(split, "redo split restores both line endings");
    check(window.close(), "close mixed endings");
  };
  for (bool crlfFirst : {false, true})
    for (int row : {2, 1})
      for (bool backward : {false, true})
        mixed(crlfFirst, row, backward);
  {
    const auto raw = QStringLiteral("甲\u00a0乙\u2028丙\r\n丁\u2029戊\n己");
    check(MdStore::writeBytes(file, raw.toUtf8()), "write Unicode separators");
    NotebookWindow window(temp.path(), file);
    check(window.start(), "open Unicode separators");
    Editor *editor = nullptr;
    for (auto *widget : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(widget))) break;
    auto *source = window.findChild<QMarkdownTextEdit *>();
    check(editor && source, "Unicode separator editor");
    editor->showSource(true);
    source->moveCursor(QTextCursor::End);
    const auto addition = QStringLiteral("\u00a0庚\u2028辛");
    source->insertPlainText(addition);
    auto verify = [&](const QString &expected) {
      editor->fileActions().save->trigger();
      check(disk() == expected.toUtf8(), "source preserves soft breaks, real paragraphs and mixed endings");
    };
    verify(raw + addition);
    check(editor->stepHistory(false), "undo mixed Unicode input");
    verify(raw);
    check(editor->stepHistory(true), "redo mixed Unicode input");
    verify(raw + addition);
    check(window.close(), "close Unicode separators");
  }
  std::cerr << "ok\n";
  return 0;
}
} // namespace line_ending_probe
