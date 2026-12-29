#include "document/formula.h"
#include <QXmlStreamReader>

namespace formula_stretch_probe {
static void check(bool ok, const char *reason) {
  if (!ok)
    qFatal("%s", reason);
}

// Compare the actual glyphs, independently of table parsing and cell
// transforms. A valid SVG or the right bounding box can still lose text.
static QStringList outlines(const QString &svg) {
  QXmlStreamReader xml(svg);
  QStringList result;
  while (!xml.atEnd()) {
    xml.readNext();
    if (xml.isStartElement() && xml.name() == u"path")
      result.append(xml.attributes().value("d").toString());
  }
  check(!xml.hasError() && !result.isEmpty(), "missing or invalid formula outlines");
  return result;
}

static void checkArrayContents() {
  for (bool display : {false, true}) {
    const auto svg = [display](const QString &source) { return Formula::mathjaxSvg(source, display); };
    const auto table = [&](const QString &spec, const QString &body) {
      return svg("\\begin{array}" + spec + "\n" + body + "\n\\end{array}");
    };
    const QString rows = "1,2,3\\\\\n2,4,5";
    QStringList expected;
    for (auto ch : QStringLiteral("1,2,32,4,5"))
      expected += outlines(svg(QString(ch)));
    check(outlines(table("{c}", rows)) == expected, "array changed digits or punctuation");
    // BaseMethods.Array always calls GetArgument when no alignment was
    // supplied by the environment. Ungrouped arguments take one token.
    check(table({}, rows) == table("{1}", rows.mid(1)), "ungrouped array argument");
    check(table("c", rows) == table("{c}", rows), "single-letter array argument");
    check(table("\\alpha", rows) == table("{\\alpha}", rows), "control sequence argument");
    check(table("{c}", "a\\\\\n[1,2]") == table("{c}", "a\\\\{[1,2]}"), "new row read as spacing");
    for (const QString first : {"1,2,3", "0", "{1,2,3}", "{c+1}", "[1,2]", "x&y&z",
                                "\\alpha", "\\sqrt[3]{x}", "\\frac{a}{b}", "\\text{中文}"}) {
      const auto body = first + "\\\\\n2,4,5";
      const auto reference = table("{c}", body);
      QStringList cells;
      for (const auto &cell : first.split('&'))
        cells += outlines(svg(cell));
      check(outlines(reference) == cells + outlines(svg("2,4,5")), "array lost cell contents");
    }
    const QString cells = "1&2&3\\\\4&5&6";
    check(table("{l:r:c}", cells) != table("{l|r|c}", cells), "dashed column separators");
    check(table("{l|r|c}", cells) != table("{ccc}", cells), "array lost column separators");
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  checkArrayContents();
  const auto formula = QStringLiteral(
      R"(D_p(g)=\omega^{p(16k+r)}=\underbrace{\omega^{pr}}_{\text{seed RAM}}\cdot)"
      R"(\underbrace{(\omega^{16p})^k}_{\text{KCM 查找表}})");
  auto render = [](const QString &tex, int width) {
    const auto svg = Formula::mathjaxSvg(tex, true);
    const auto box = QSvgRenderer(svg.toUtf8()).viewBoxF();
    check(!box.isEmpty(), "empty formula");
    return Formula::renderSvgImage(svg, {width, qRound(width * box.height() / box.width())});
  };
  for (int width : {700, 1400}) {
    const auto image = render(formula, width);
    // Scan only the long brace, between the expression and the caption.
    for (int x = width * 80 / 100; x < width * 96 / 100; ++x) {
      bool ink = false;
      for (int y = image.height() * 53 / 100; y < image.height() * 69 / 100; ++y)
        ink |= qAlpha(image.pixel(x, y)) > 20;
      check(ink, "gap across right underbrace");
    }
    if (auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS"); !dir.isEmpty())
      image.save(QDir(dir).filePath("brace-" + QString::number(width) + ".png"));
  }
  for (const QString env : {"bmatrix", "pmatrix", "Bmatrix", "vmatrix", "Vmatrix"}) {
    const auto image = render("\\begin{" + env + "}" + QString("a&b\\\\").repeated(6) +
                              "a&b\\end{" + env + "}", 320);
    for (int y = image.height() / 10; y < image.height() * 9 / 10; ++y) {
      bool left = false, right = false;
      for (int x = 0; x < image.width() / 5; ++x) {
        left |= qAlpha(image.pixel(x, y)) > 20;
        right |= qAlpha(image.pixel(image.width() - 1 - x, y)) > 20;
      }
      check(left && right, qPrintable("gap in " + env));
    }
  }
  // Old assets still contain nested viewports. Both the vector overlay
  // and the clipboard bitmap must work without rewriting them.
  const QByteArray legacy = R"xml(<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 150">
<svg width="800" height="720" x="200" y="-300" viewBox="200 -300 800 720"><path data-c="E154" d="M-10 0V120H410V0H-10Z" transform="scale(3,1)"></path></svg></svg>)xml";
  QFile file(temp.filePath("legacy.svg"));
  check(file.open(QIODevice::WriteOnly) && file.write(legacy) == legacy.size(), "legacy file");
  file.close();
  QTextDocument doc;
  doc.setBaseUrl(QUrl::fromLocalFile(temp.path() + "/"));
  QTextImageFormat f;
  f.setName("legacy.svg");
  f.setProperty(FormulaMeta::Source, formula);
  QImage vector(120, 15, QImage::Format_ARGB32_Premultiplied);
  vector.fill(Qt::transparent);
  QPainter p(&vector);
  check(Formula::paintFormulaVector(&doc, f, &p, vector.rect(), Qt::black), "legacy vector");
  p.end();
  const auto bitmap = Formula::renderSvgImage(QString::fromUtf8(legacy), vector.size());
  for (const auto &image : {vector, bitmap}) {
    for (int x = 0; x < 120; ++x)
      if (qAbs(x - 20) > 3 && qAbs(x - 100) > 3)
        check((qAlpha(image.pixel(x, 5)) > 128) == (x >= 20 && x < 100), "legacy connector extent");
  }
  Formula::shutdown();
  return 0;
}
} // namespace formula_stretch_probe
