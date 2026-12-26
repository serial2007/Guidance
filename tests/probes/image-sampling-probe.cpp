#include "tests/probe.h"
#include <QtTest/QTest>

namespace image_sampling_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    std::exit(1);
  }
}

static void wrappedImage(WritingPage &page) {
  auto *doc = new QTextDocument;
  QImage image(240, 80, QImage::Format_RGB32);
  image.fill(Qt::blue);
  QTextCursor insert(doc);
  insert.insertImage(image, "wrapped.png");
  insert.insertText("following text");
  page.adoptDocument(doc);
  page.setSideLayout(image.width(), 16);
  QApplication::processEvents();

  // Both caret positions can be at the left margin, on different lines.
  // Use the visible image itself as the hit target.
  const auto *layout = doc->begin().layout();
  check(layout->lineCount() > 1 && layout->lineAt(1).textStart() == 1, "soft wrap just after image");
  auto *view = page.viewport();
  const auto center = page.cursorRect(QTextCursor(doc)).topLeft() + image.rect().center();
  const auto shot = view->grab().toImage();
  check(shot.pixelColor(center * shot.devicePixelRatio()) == QColor(Qt::blue), "visible image center");
  const auto hit = page.objectAt(center);
  check(!hit.isNull() && hit.selectionStart() == 0 && hit.selectionEnd() == 1, "wrapped image hit test");
  QTest::mouseClick(view, Qt::LeftButton, {}, center);
  check(page.textCursor().selectionStart() == 0 && page.textCursor().selectionEnd() == 1,
        "wrapped image click selects only the object");
}

static void grips(WritingPage &page, double dpr) {
  QPalette palette = page.palette();
  for (auto role : {QPalette::Active, QPalette::Inactive, QPalette::Disabled}) {
    palette.setColor(role, QPalette::Base, Qt::white);
    palette.setColor(role, QPalette::Highlight, QColor(0, 90, 235));
  }
  page.setPalette(palette);
  auto *doc = new QTextDocument;
  QImage white(153, 93, QImage::Format_RGB32);
  white.fill(Qt::white);
  QTextCursor insert(doc);
  insert.insertText("above\n\n");
  const int index = insert.position();
  insert.insertImage(white, "probe-white.png");
  insert.insertText(QStringLiteral("\nbelow").repeated(30));
  page.adoptDocument(doc);
  page.reflowLayout();
  auto *view = page.viewport();
  auto imageRect = [&] {
    QTextCursor cursor(doc);
    cursor.setPosition(index);
    const auto a = page.cursorRect(cursor);
    cursor.setPosition(index+1);
    const auto b = page.cursorRect(cursor);
    return QRect(a.left(), a.top(), b.left()-a.left(), qMax(a.height(), b.height()));
  };
  for (int phase = 0; phase < 4; ++phase) {
    page.setSideLayout(0, 16+phase);
    page.viewpoint().scrollTo(phase);
    QApplication::processEvents();
    const auto box = imageRect();
    check(view->rect().contains(box.adjusted(-8, -8, 8, 8)), "visible frame");
    QTest::mouseClick(view, Qt::LeftButton, Qt::NoModifier, box.center());
    QApplication::processEvents();
    check(page.textCursor().selectionStart() == index && page.textCursor().selectionEnd() == index+1,
          "image click selected the wrong object");
    const auto armed = view->grab().toImage();
    for (const auto &point : {box.topLeft(), box.topRight(), box.bottomLeft(), box.bottomRight()}) {
      QTest::mouseMove(view, point);
      const bool down = point == box.topLeft() || point == box.bottomRight();
      check(view->cursor().shape() == (down ? Qt::SizeFDiagCursor : Qt::SizeBDiagCursor), "grip hit test");
    }
    page.clearImageSelection();
    const auto plain = view->grab().toImage();
    check(page.textCursor().selectionStart() == index && page.textCursor().selectionEnd() == index+1,
          "clearing grips changed the text selection");
    // The underlying image stays selected. Subtract its tint to isolate
    // the blue overlay. Use the channel with most contrast because the
    // active selection tint can differ between the two layouts.
    auto strip = [&](bool horizontal, double start, double end, int along) {
      const double left = start*dpr, right = end*dpr;
      double sum = 0, error = 0;
      for (int i = qFloor(left)-2; i < qCeil(right)+2; ++i) {
        const QPoint pos = horizontal ? QPoint(qRound(along*dpr), i) : QPoint(i, qRound(along*dpr));
        const auto base = plain.pixelColor(pos), fill = armed.pixelColor(pos);
        const auto blue = page.palette().highlight().color();
        int contrast = 0, difference = 0;
        for (auto channel : {&QColor::red, &QColor::green, &QColor::blue}) {
          const int delta = (base.*channel)() - (blue.*channel)();
          if (qAbs(delta) > qAbs(contrast)) {
            contrast = delta;
            difference = (base.*channel)() - (fill.*channel)();
          }
        }
        check(qAbs(contrast) >= 24, "contrast against the selected image");
        const double coverage = double(difference)/contrast;
        const auto want = qMax(0., qMin(i+1., right)-qMax(double(i), left));
        error = qMax(error, qAbs(coverage-want));
        sum += coverage;
      }
      if (error > .035 || qAbs(sum-(right-left)) > .045) {
        qWarning() << "image edge" << phase << box << horizontal << start << end << along << dpr << sum << error;
        check(false, "fractional coverage and thickness of the image frame or its grips");
      }
    };
    strip(false, box.left(), box.left()+1, box.center().y());
    strip(false, box.right(), box.right()+1, box.center().y());
    strip(true, box.top(), box.top()+1, box.center().x());
    strip(true, box.bottom(), box.bottom()+1, box.center().x());
    for (const auto &point : {box.topLeft(), box.topRight(), box.bottomLeft(), box.bottomRight()}) {
      const int signX = point.x() == box.left() ? 1 : -1;
      const int signY = point.y() == box.top() ? 1 : -1;
      strip(false, point.x()-3, point.x()+4, point.y()-signY*2);
      strip(true, point.y()-3, point.y()+4, point.x()-signX*2);
    }
  }
  const auto box = imageRect();
  QTest::mouseClick(view, Qt::LeftButton, Qt::NoModifier, box.center());
  const auto start = box.bottomRight(), end = start + QPoint(24, 14);
  QTest::mousePress(view, Qt::LeftButton, Qt::NoModifier, start);
  QTest::mouseMove(view, end);
  QTest::mouseRelease(view, Qt::LeftButton, Qt::NoModifier, end);
  QApplication::processEvents();
  check(imageRect().width() >= box.width()+16, "resize from the painted grip");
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
      page.viewpoint().scrollTo(scroll);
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
  grips(page, dpr);
  wrappedImage(page);
  return 0;
}
} // namespace image_sampling_probe
