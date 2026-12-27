#include "tests/probe.h"

namespace code_scroll_baseline_probe {
int run(int argc, char **argv) {
  qputenv("GUIDANCE_WINDOWED_EDIT", "0");
  QApplication app(argc, argv);
  QTemporaryDir home;
  dataDirectory() = home.path();
  initializePreferences(preferences());
  preferences().setValue("codeWrap", "scroll");
  preferences().setValue("bodyZoomFactor", 1.3554348339251194);
  preferences().setValue("paragraph/justify", false);
  Editor editor;
  editor.resize(920, 640);
  editor.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  if (!page) qFatal("Missing writing page");
  const auto code = "~~~cpp\n" + QString("x").repeated(150) + "\n~~~\n\n";
  for (const auto &next : {"Line after code", "- List item", "<ruby>行<rt>háng</rt></ruby>中文"}) {
    editor.loadFile(code + next + "\n\nLast", {});
    app.processEvents();
    auto baseline = [&] {
      const auto row = page->document()->begin().next();
      const auto line = page->viewpoint().lineBox(QTextCursor(row));
      if (line.number < 0 || !row.previous().blockFormat().hasProperty(LayoutMeta::ScrollGap))
        qFatal("Missing scroll track or following line");
      return line.bounds.top() + line.ascent;
    };
    const auto first = baseline();
    page->reflowLayout();
    app.processEvents();
    if (qAbs(first - baseline()) > 0.01)
      qFatal("A second layout changed the baseline below a code scrollbar");
  }
  return 0;
}
} // namespace code_scroll_baseline_probe
