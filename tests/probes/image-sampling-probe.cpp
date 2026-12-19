#include "tests/probe.h"

namespace image_sampling_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  const QByteArray requested = argc > 1 ? QByteArray(argv[1]) : QByteArray("1");
  qputenv("QT_SCALE_FACTOR", requested);
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  WritingPage page;
  page.resize(560, 360);
  page.show();
  const auto dpr = page.viewport()->devicePixelRatioF();
  check(qAbs(dpr - requested.toDouble()) < 0.01, "requested scale actually active");
  auto sample = [&](int pixels, int width, bool dark) {
    QImage input(pixels, pixels, QImage::Format_RGB32);
    for (int y = 0; y < pixels; ++y)
      for (int x = 0; x < pixels; ++x)
        input.setPixel(x, y, qRgb(((x+y)&1) ? (dark ? 128 : 255) : 0, 0, 255));
    auto *doc = new QTextDocument;
    doc->setBaseUrl(QUrl::fromLocalFile(root.path() + "/"));
    const QUrl url = doc->baseUrl().resolved(QUrl("pattern.png"));
    doc->addResource(QTextDocument::ImageResource, url, input);
    QTextImageFormat format;
    format.setName(url.toString());
    format.setWidth(width);
    format.setHeight(width);
    QTextCursor(doc).insertImage(format);
    page.adoptDocument(doc);
    page.reflowLayout();
    app.processEvents();
    const auto shot = page.viewport()->grab().toImage();
    int solid = 0, mixed = 0;
    for (int y = 0; y < shot.height(); ++y)
      for (int x = 0; x < shot.width(); ++x) {
        const auto p = shot.pixel(x,y);
        if (qGreen(p) != 0 || qBlue(p) != 255)
          continue;
        const int red = qRed(p);
        const int peak = dark ? 128 : 255;
        if (red > peak/8 && red < 7*peak/8)
          ++mixed;
        else
          ++solid;
      }
    fprintf(stderr, "DPR %g from %d to %g: solid %d mixed %d\n", dpr, pixels, width*dpr, solid, mixed);
    check(qAbs(solid+mixed-width*width*dpr*dpr) < 4*width*dpr, "physical dimensions");
    check(doc->resource(QTextDocument::ImageResource, url).value<QImage>() == input,
          "display scaling preserves the original");
    if (pixels == qRound(width*dpr))
      check(mixed == 0, "native physical pixels remain sharp");
    else if (pixels > width*dpr)
      check(mixed > 10*solid, "fine patterns survive shrinking without moire");
    else
      check(mixed > solid, "smooth interpolation on enlargement");
  };
  sample(qRound(80*dpr), 80, false);
  sample(512, 80, false);
  sample(16, 96, true);

  // Measure actual pixel coverage, including the antialiased edge, as
  // the same rule passes through every fractional device-pixel phase.
  auto *doc = new QTextDocument;
  Markdown::read(doc, QString("before\n\n---\n\nafter\n\n").repeated(12));
  page.adoptDocument(doc);
  QPalette colors = page.palette();
  colors.setColor(QPalette::Base, Qt::white);
  colors.setColor(QPalette::WindowText, Qt::black);
  page.setPalette(colors);
  const auto rule = doc->begin().next();
  check(Markdown::horizontalRule(rule), "Markdown rule");
  for (int maxWidth : {0, 320}) {
    page.setSideLayout(maxWidth, 16);
    app.processEvents();
    const auto column = page.textColumn();
    const auto left = column.left() * dpr, right = (column.right() + 1) * dpr;
    check(column.left() == page.cursorRect(QTextCursor(doc->begin())).left(), "body margin");
    for (int scroll = 0; scroll < 8; ++scroll) {
      page.verticalScrollBar()->setValue(scroll);
      check(page.verticalScrollBar()->value() == scroll, "scroll position");
      const auto image = page.viewport()->grab().toImage();
      const int y = qRound(page.cursorRect(QTextCursor(rule)).center().y() * dpr);
      int reference = -1;
      for (int x = 0; x < image.width(); ++x) {
        int coverage = 0, peak = 0, peakY = -1;
        for (int row = y - 4; row <= y + 4; ++row) {
          const int ink = 255 - qGray(image.pixel(x, row));
          coverage += ink;
          if (ink > peak) {
            peak = ink;
            peakY = row;
          }
        }
        // Allow Qt's square pen cap and a partially covered end pixel.
        if (x < left - 2 || x >= right + 2)
          check(!coverage, "no rule ink in either page margin");
        if (x < left + 1 || x >= right - 1)
          continue;
        if (reference < 0)
          reference = peakY;
        if (qAbs(coverage - 255 * dpr) > 3 || peak < 254 || peakY != reference) {
          fprintf(stderr, "DPR %g scroll %d at %d,%d: coverage %d peak %d\n",
                  dpr, scroll, x, y, coverage, peak);
          check(false, "continuous level rule with stable thickness while scrolling");
        }
      }
    }
  }
  return 0;
}
} // namespace image_sampling_probe
