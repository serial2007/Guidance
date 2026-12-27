#include "tests/probe.h"

namespace table_object_fit_probe {
static void check(bool ok, const char *reason) {
  if (!ok) qFatal("Table object fit: %s", reason);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir home;
  dataDirectory() = home.path();
  initializePreferences(preferences());
  preferences().setValue("bodyZoomFactor", 1.3554348339251194);
  preferences().setValue("fontSize", 11.0);
  QImage photo(320, 80, QImage::Format_RGB32);
  photo.fill(Qt::red);
  check(photo.save(home.filePath("red.png")), "test image");
  const QString image = "![photo](red.png)";
  const QString formula = "$H" + QString("+H").repeated(12) + "$";
  for (bool windowed : {false, true}) {
    qputenv("GUIDANCE_WINDOWED_EDIT", windowed ? "1" : "0");
    Editor editor;
    editor.setAssetDirectory(home.path());
    editor.resize(1000, 620);
    editor.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
    check(page, "writing page");
    page->setSideLayout(820, 16);
    for (bool fitTable : {false, true}) for (bool fitImage : {false, true}) {
      preferences().setValue("fitLargeTables", fitTable);
      preferences().setValue("fitLargeImages", fitImage);
      for (const auto &content : {image, formula, image + " " + formula}) {
        const auto source = "| First | Middle | Last |\n|---|---|---|\n| A | " + content + " | B |\n";
        auto inspect = [&] {
          check(page->viewpoint().windowed() == windowed, "layout mode");
          auto *table = page->document()->find("Middle").currentTable();
          check(table, "missing grid");
          const auto grid = page->viewpoint().tableGeometry(table);
          check(grid.columns.size() == 3, "unpublished grid");
          const auto block = table->cellAt(1, 1).firstCursorPosition().block();
          const auto right = page->cursorRect(table->cellAt(1, 2).firstCursorPosition()).left();
          const auto room = grid.columns[1] - 2 * grid.format.cellPadding() - 2;
          int objects = 0;
          for (auto it = block.begin(); !it.atEnd(); ++it) {
            const auto frag = it.fragment();
            if (!frag.charFormat().isImageFormat()) continue;
            ++objects;
            QTextCursor c(block);
            c.setPosition(frag.position());
            const auto box = page->viewpoint().lineBox(c, 1);
            c.setPosition(frag.position() + 1, QTextCursor::KeepAnchor);
            const auto shown = page->viewpoint().displayFormat(c).toImageFormat();
            check(box.number >= 0 && shown.width() > 0 && box.bounds.left() + shown.width() < right,
                  "object crosses into the next cell");
            check(shown.width() <= room + 0.5, "object crosses its column boundary");
            if (!FormulaMeta::isFormula(shown)) {
              const auto full = photo.width() * page->viewpoint().displayZoom();
              const auto expected = fitTable && fitImage ? qMin(full, room) : full;
              check(qAbs(shown.width() - expected) < 0.1 && qAbs(shown.width() - 4 * shown.height()) < 0.1,
                    "image lost its requested size or aspect ratio");
            }
          }
          check(objects == (content == image || content == formula ? 1 : 2), "missing inline object");
          check(editor.currentMarkdown() == source && !page->history.canUndo(), "layout edited source");
          return grid.columns;
        };
        editor.load(source, {});
        app.processEvents();
        const auto initial = inspect();
        for (int i = 0; i < 3; ++i) {
          page->reflowLayout();
          app.processEvents();
          check(inspect() == initial, "fitting fed a displayed size back into the column width");
        }
        if (content == image && fitTable) {
          page->setFitLargeImages(!fitImage);
          app.processEvents();
          check(page->viewpoint().tableGeometry(page->document()->find("Middle").currentTable()).columns != initial,
                "switching image fit retained the previous column constraint");
          page->setFitLargeImages(fitImage);
          app.processEvents();
          check(inspect() == initial, "toggling image fit changed the logical size");
        }
        editor.load(source, {});
        app.processEvents();
        check(inspect() == initial, "cold and warm geometry differ");
      }
    }
  }
  return 0;
}
} // namespace table_object_fit_probe
