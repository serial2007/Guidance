#include "tests/probe.h"
#include <QBackingStore>

namespace interface_palette_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}

static void checkDockDamage(NotebookWindow &window, Editor *editor) {
  if (QGuiApplication::platformName() != "windows") return;
  const auto bars = editor->toolbars();
  auto *format = window.findChild<QToolBar *>("formatToolbar");
  auto *zoom = window.findChild<QLineEdit *>("zoomPercent");
  auto *button = window.findChild<QToolButton *>("fontColorButton");
  check(format && zoom && button && format->testAttribute(Qt::WA_StaticContents), "native dock fixture");
  auto pixels = [&] {
    // grab() would paint again and hide stale pixels from the last resize.
    auto *store = window.backingStore();
    auto *image = store ? dynamic_cast<QImage *>(store->paintDevice()) : nullptr;
    check(image, "Windows raster backing store");
    int bottom = 0;
    for (auto *bar : bars)
      if (bar->isVisible()) bottom = qMax(bottom, bar->geometry().bottom()+1);
    return image->copy(0, 0, image->width(), qRound(bottom*window.devicePixelRatioF()));
  };
  auto verify = [&] {
    qApp->processEvents();
    qApp->processEvents();
    const auto resized = pixels();
    for (auto *bar : bars) bar->update();
    qApp->processEvents();
    check(!resized.isNull() && resized == pixels(), "retained toolbar differs from a full repaint");
  };
  const auto initial = window.size();
  // At high logical DPI with automatic scaling disabled, Qt's native
  // overflow icon can rasterize differently on first use even without
  // static contents. Warm it once, then test the full transition again.
  window.resize(846, initial.height());
  qApp->processEvents();
  window.resize(initial);
  qApp->processEvents();
  for (int width : {1234, 1129, 1117, 846, 1148, 1420}) {
    window.resize(width, initial.height());
    verify();
  }
  const auto point = button->rect().center();
  QEnterEvent enter(point, button->mapTo(&window, point), button->mapToGlobal(point));
  QApplication::sendEvent(button, &enter);
  check(button->underMouse(), "native dock hover");
  window.resize(1387, initial.height());
  verify();
  QEvent leave(QEvent::Leave);
  QApplication::sendEvent(button, &leave);
  zoom->setFocus(Qt::TabFocusReason);
  check(window.focusWidget() == zoom, "native dock keyboard focus");
  window.resize(1391, initial.height());
  verify();
  zoom->clearFocus();
  for (bool source : {true, false}) {
    editor->showSource(source);
    window.resize(source ? 1127 : 1345, initial.height());
    verify();
  }
  int steps = 0;
  for (const auto *name : {"放大", "缩小"})
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == name && action->isEnabled()) {
        action->trigger();
        ++steps;
        verify();
        break;
      }
  check(steps == 2, "native dock zoom actions");
  window.resize(initial);
  verify();
  const auto palette = window.palette();
  auto translucent = palette;
  translucent.setColor(QPalette::Window, QColor(40, 50, 60, 120));
  window.setPalette(translucent);
  qApp->processEvents();
  check(!format->testAttribute(Qt::WA_StaticContents), "transparent background needs a fresh dock");
  window.setPalette(palette);
  qApp->processEvents();
  check(format->testAttribute(Qt::WA_StaticContents), "opaque dock can be retained again");
}

int run(int argc, char **argv) {
  if (!qEnvironmentVariableIsSet("QT_SCALE_FACTOR"))
    qputenv("QT_SCALE_FACTOR", "1.25");
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  applyCursorBlink(false);
  const auto shots = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  auto desktop = [&](bool dark) {
    QPalette p(dark ? QColor("#202326") : QColor("#eff0f1"));
    const QColor text(dark ? "#fcfcfc" : "#232629");
    for (auto role : {QPalette::WindowText, QPalette::Text, QPalette::ButtonText})
      p.setColor(role, text);
    p.setColor(QPalette::Base, QColor(dark ? "#141618" : "#ffffff"));
    p.setColor(QPalette::Link, QColor(dark ? "#1d99f3" : "#2980b9"));
    p.setColor(QPalette::Highlight, QColor(dark ? "#1b4155" : "#3daee9"));
    app.setPalette(p);
    app.processEvents();
  };
  desktop(true);
  applyInterfaceStyle("Fusion");
  NotebookWindow window(root.path());
  check(window.start(), "open notebook");
  window.resize(1420, 730);
  if (qEnvironmentVariableIsSet("GUIDANCE_LATENCY_HIDDEN"))
    window.setAttribute(Qt::WA_DontShowOnScreen);
  window.show();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = window.findChild<QTextEdit *>();
  auto *source = window.findChild<QMarkdownTextEdit *>();
  auto *bar = window.menuBar();
  auto *file = bar->actions().first()->menu();
  check(editor && page && source && file, "editor widgets");
  const QString sample = "## 标题\n\n正文 [链接](paper.md) **Bold** `code`\n\n- [ ] 任务\n\n```cpp\nint a = 1;\n```";
  editor->load(sample, {});
  page->clearFocus();
  app.processEvents();
  auto lightPaper = [](QWidget *view) {
    const auto p = view->palette();
    check(p.base().color() == Qt::white && p.text().color() == Qt::black, "paper and text");
    check(p.highlight() == Markdown::paperPalette().highlight(), "selection");
  };
  auto inspect = [&](bool dark) {
    app.processEvents();
    for (auto *widget : QList<QWidget *>{bar, file, window.findChild<QToolBar *>("formatToolbar"),
                                         window.findChild<QTreeWidget *>()}) {
      check(widget, "missing desktop control");
      if ((widget->palette().window().color().lightness() < 128) != dark)
        fprintf(stderr, "%s dark=%d widget=%s desktop=%s\n", widget->metaObject()->className(), dark,
                qPrintable(widget->palette().window().color().name()), qPrintable(app.palette().window().color().name()));
      check((widget->palette().window().color().lightness() < 128) == dark, "desktop background");
      check((widget->palette().windowText().color().lightness() > 128) == dark, "desktop text");
    }
    lightPaper(page);
    lightPaper(page->viewport());
    lightPaper(source);
    check(page->document()->find("链接").charFormat().foreground() == page->palette().link(), "link ink");
    if (!dark)
      return;
    int icons = 0;
    for (auto *action : window.findChildren<QAction *>()) {
      if (action->icon().isNull())
        continue;
      const auto image = action->icon().pixmap(16, 16, QIcon::Normal).toImage();
      int bright = 0;
      for (int y = 0; y < image.height(); ++y)
        for (int x = 0; x < image.width(); ++x) {
          const auto pixel = image.pixelColor(x, y);
          bright += pixel.alpha() > 96 && pixel.lightness() > 180;
        }
      if (bright < 4)
        fprintf(stderr, "icon: %s\n", qPrintable(action->text()));
      check(bright >= 4, "light action glyph");
      ++icons;
    }
    check(icons >= 25, "toolbar and menu icons");
  };
  auto checkMenuEdge = [&] {
    // A larger navigation corner leaves the menu actions shorter than the bar.
    const int previous = bar->minimumHeight();
    bar->setMinimumHeight(bar->sizeHint().height() + 5);
    app.processEvents();
    const auto first = bar->actionGeometry(bar->actions().first());
    const auto end = bar->actionGeometry(bar->actions().last()).right() + 20;
    check(first.bottom() + 1 < bar->height() && end < bar->width(), "tall Fusion menu fixture");
    const auto image = bar->grab().toImage();
    const auto scale = image.devicePixelRatio();
    if (!shots.isEmpty())
      image.save(shots + "/fusion-menu.png");
    const int blank = qRound(end * scale);
    const auto background = image.pixelColor(blank, image.height() / 2);
    bool separator = false;
    for (int y = qFloor((first.bottom() - 1) * scale); y < image.height(); ++y) {
      const auto color = image.pixelColor(blank, y);
      separator |= color != background;
      for (int x = 1; x < blank; ++x)
        check(image.pixelColor(x, y) == color, "Fusion menu draws a second line below individual labels");
    }
    check(separator, "Fusion menu retains a continuous bottom separator");
    bar->setMinimumHeight(previous);
    app.processEvents();
  };
  inspect(true);
  checkMenuEdge();
  const auto paper = page->viewport()->grab().toImage();
  desktop(false);
  inspect(false);
  checkMenuEdge();
  check(paper == page->viewport()->grab().toImage(), "same document pixels on light desktop");
  desktop(true);
  inspect(true);
  if (!shots.isEmpty()) {
    window.grab().save(shots + "/dark-window.png");
    file->popup(bar->mapToGlobal(QPoint(0, bar->height())));
    app.processEvents();
    file->grab().save(shots + "/dark-menu.png");
    file->hide();
  }
  editor->setFileLayout(true);
  editor->showSource(true);
  app.processEvents();
  lightPaper(source->viewport());
  lightPaper(source->findChild<LineNumArea *>());
  if (!shots.isEmpty())
    window.grab().save(shots + "/dark-source.png");
  editor->showSource(false);
  app.processEvents();
  lightPaper(page->viewport());
  if (QStyleFactory::keys().contains("Windows", Qt::CaseInsensitive)) {
    desktop(false);
    applyInterfaceStyle("Windows");
    app.processEvents();
    const auto image = bar->grab().toImage();
    if (!shots.isEmpty())
      image.save(shots + "/windows-menu.png");
    const int end = qRound((bar->actionGeometry(bar->actions().last()).right() + 30) * image.devicePixelRatio());
    check(end < image.width(), "blank area after menus");
    bool continuous = false;
    for (int y = image.height() - qCeil(2 * image.devicePixelRatio()); y < image.height(); ++y) {
      const auto edge = image.pixelColor(end, y);
      if (edge.lightness() >= bar->palette().window().color().lightness() - 10)
        continue;
      int x = 1;
      while (x < end && image.pixelColor(x, y) == edge)
        ++x;
      continuous |= x == end;
    }
    check(continuous, "Windows separator spans menu items and empty space");
    checkDockDamage(window, editor);
    applyInterfaceStyle("Fusion");
    app.processEvents();
    check(!window.findChild<QToolBar *>("formatToolbar")->testAttribute(Qt::WA_StaticContents),
          "changing style drops native dock reuse");
    inspect(false);
  }
  return 0;
}
}
