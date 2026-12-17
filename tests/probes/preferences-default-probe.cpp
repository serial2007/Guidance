#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>

static void check(bool ok, const char *what) {
  if (!ok)
    qFatal("FAIL %s", what);
}

int main(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  auto &settings = preferences();
  initializePreferences(settings);
  check(settings.value("fontSize").toDouble() == 12 &&
        settings.value("fontQueue").toStringList() == QStringList{"宋体"} &&
        settings.value("englishFontOverride") == "Times New Roman" &&
        settings.value("codeFont") == "Courier New", "font defaults");
  check(codeWrapMode() == CodeWrap::Scroll && !settings.value("sourceWrap").toBool() &&
        settings.value("codeLineNumbers").toBool() && settings.value("codeBlockShading").toBool() &&
        !settings.value("codeShading").toBool(), "code defaults");
  check(!settings.contains("window") && !settings.contains("lastEntryFile") &&
        !settings.contains("recentFonts"), "no personal state");
  settings.setValue("bodyZoomFactor", 1.78);
  settings.setValue("sourceZoomFactor", 1.89);
  settings.setValue("zoom", 7);
  settings.setValue("formulaEditorFontSize", 17);
  settings.setValue("codeShading", true);
  initializePreferences(settings);
  check(settings.value("codeShading").toBool(), "preserve user choice");
  Diary window(dir.path());
  check(window.start(), "start");
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = window.findChild<QTextEdit *>();
  auto *zoom = window.findChild<QLineEdit *>("zoomPercent");
  check(editor && page && zoom && zoom->text() == "100%" &&
        qAbs(page->document()->defaultFont().pointSizeF() - 12) < 0.01, "body starts at 12pt / 100%");
  editor->showSource(true);
  check(zoom->text() == "100%", "source starts at 100%");
  editor->showSource(false);
  editor->load("$x$", "");
  page->moveCursor(QTextCursor::Start);
  QTest::keyClick(page, Qt::Key_Right);
  auto *formula = window.findChild<QLineEdit *>("formulaZoomPercent");
  auto *input = window.findChild<QPlainTextEdit *>("formulaSource");
  check(formula && formula->isVisible() && formula->text() == "100%" && input &&
        qAbs(input->document()->defaultFont().pointSizeF() - 12) < 0.01,
        "formula starts at 12pt / 100%");
  settings.setValue("fontSize", 14);
  initializePreferences(settings);
  check(settings.value("fontSize").toDouble() == 14, "preserve future custom font size");
}
