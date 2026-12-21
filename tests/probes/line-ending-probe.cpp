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
  std::cerr << "ok\n";
  return 0;
}
} // namespace line_ending_probe
