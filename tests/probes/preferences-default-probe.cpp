#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace preferences_default_probe {
static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("FAIL %s", what);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  QFile empty(dir.filePath("empty.ini"));
  check(empty.open(QIODevice::WriteOnly), "create existing empty profile");
  empty.close();
  QSettings existing(empty.fileName(), QSettings::IniFormat);
  initializePreferences(existing);
  check(existing.allKeys().isEmpty(), "do not seed an existing empty profile");
  auto &settings = preferences();
  initializePreferences(settings);
  check(defaultPasteMode() == PasteMode::Markdown, "new profile pastes Markdown");
  check(settings.value("cursorBlink").toBool(), "cursor blink enabled in a new profile");
  check(settings.value("fontSize").toDouble() == 12 &&
        settings.value("fontQueue").toStringList() == QStringList{"宋体"} &&
        settings.value("englishFontOverride") == "Times New Roman" &&
        settings.value("codeFont") == "Courier New", "font defaults");
  check(codeWrapMode() == CodeWrap::Scroll && !settings.value("sourceWrap").toBool() &&
        settings.value("codeLineNumbers").toBool() && settings.value("codeBlockShading").toBool() &&
        !settings.value("codeShading").toBool(), "code defaults");
  check(!settings.contains("window") && !settings.contains("lastEntryFile") &&
        !settings.contains("recentFonts"), "no personal state");
  auto verifyZoom = [&](int body, int source, int formula, double points) {
    NotebookWindow window(dir.path());
    check(window.start(), "start");
    window.show();
    app.processEvents();
    Editor *editor = nullptr;
    for (auto *w : window.findChildren<QWidget *>())
      if ((editor = dynamic_cast<Editor *>(w)))
        break;
    auto *page = window.findChild<QTextEdit *>();
    auto *zoom = window.findChild<QLineEdit *>("zoomPercent");
    check(editor && page && zoom && zoom->text() == QString::number(body) + "%" &&
          qAbs(page->document()->defaultFont().pointSizeF() - points * body / 100) < 0.01,
          "body zoom and base size");
    editor->showSource(true);
    check(zoom->text() == QString::number(source) + "%", "source zoom");
    editor->showSource(false);
    editor->load("$x$", "");
    page->moveCursor(QTextCursor::Start);
    QTest::keyClick(page, Qt::Key_Right);
    auto *label = window.findChild<QLineEdit *>("formulaZoomPercent");
    auto *input = window.findChild<QPlainTextEdit *>("formulaSource");
    check(label && label->isVisible() && label->text() == QString::number(formula) + "%" &&
          input && qAbs(input->font().pointSizeF() - 12.0 * formula / 100) < 0.01,
          "formula zoom relative to 12pt");
    QTest::keyClick(input, Qt::Key_Escape);
    check(window.close(), "close");
  };
  verifyZoom(100, 100, 100, 12);
  const TestFonts fonts;
  const QStringList queue{fonts.primary, fonts.mono};
  settings.setValue("fontQueue", queue);
  settings.setValue("englishFontOverride", fonts.latin);
  settings.sync();
  {
    QSettings reopened(settings.fileName(), QSettings::IniFormat);
    initializePreferences(reopened);
    check(reopened.value("fontQueue").toStringList() == queue &&
          reopened.value("englishFontOverride") == fonts.latin, "preserve saved custom fonts on startup");
  }
  verifyZoom(100, 100, 100, 12);
  check(qApp->property("guidanceFontQueue").toStringList() == queue &&
        qApp->property("guidanceEnglishFont") == fonts.latin, "editor uses saved custom fonts");
  settings.setValue("bodyZoomFactor", 1.78);
  settings.setValue("sourceZoomFactor", 1.89);
  settings.setValue("zoom", 7);
  settings.setValue("formulaEditorFontSize", 18);
  settings.setValue("fontSize", 14);
  settings.remove("fontQueue");
  settings.remove("englishFontOverride");
  settings.setValue("codeFont", "Hack");
  settings.setValue("codeWrap", true);
  settings.setValue("sourceWrap", true);
  settings.setValue("codeShading", true);
  settings.setValue("codeBlockShading", false);
  settings.setValue("codeLineNumbers", false);
  settings.setValue("markdownOutlineWidth", 312);
  settings.setValue("cursorBlink", false);
  settings.sync();
  initializePreferences(settings);
  check(!settings.value("cursorBlink", true).toBool(), "preserve disabled cursor blink");
  check(!settings.contains("fontQueue") && !settings.contains("englishFontOverride") &&
        settings.value("codeFont") == "Hack", "preserve system font and custom code font");
  check(codeWrapMode() == CodeWrap::Wrap && settings.value("sourceWrap").toBool() &&
        settings.value("codeShading").toBool() && !settings.value("codeBlockShading").toBool() &&
        !settings.value("codeLineNumbers").toBool() && settings.value("markdownOutlineWidth") == 312,
        "preserve code and layout choices");
  verifyZoom(178, 189, 150, 14);
  return 0;
}
} // namespace preferences_default_probe
