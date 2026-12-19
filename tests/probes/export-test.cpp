#include "tests/probe.h"
#include <iostream>

namespace export_test {
int run(int argc, char **argv) {
  QTemporaryDir root;
  qputenv("XDG_CONFIG_HOME", root.path().toUtf8());
  qputenv("XDG_DATA_HOME", root.path().toUtf8());
  QApplication app(argc, argv);
  dataDirectory() = root.path();
  NotebookWindow window(root.path());
  if (!window.start())
    return 1;
  window.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!page)
    return 2;
  QImage image(120, 60, QImage::Format_ARGB32);
  image.fill(QColor("#ef9135"));
  QApplication::clipboard()->setImage(image);
  page->pasteRich();
  auto cursor = page->textCursor();
  cursor.insertBlock();
  page->setTextCursor(cursor);
  page->insertTextAsMarkdown("inline $x^2$ and text", true);
  auto *doc = page->document();
  Office::prepareExportResources(doc);
  int photos = 0, formulas = 0;
  for (auto b = doc->begin(); b.isValid(); b = b.next())
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto cf = it.fragment().charFormat();
      if (!cf.isImageFormat())
        continue;
      const auto url = doc->baseUrl().resolved(QUrl(cf.toImageFormat().name()));
      auto resource = doc->resource(QTextDocument::ImageResource, url).value<QImage>();
      if (resource.isNull())
        return 3;
      if (FormulaMeta::isFormula(cf)) {
        if (resource.width() < 3 * cf.toImageFormat().width())
          return 4;
        ++formulas;
      } else if (resource.convertToFormat(image.format()) == image) {
        ++photos;
      }
    }
  if (photos != 1 || formulas != 1)
    return 5;
  page->selectAll();
  page->copyRich();
  const auto html = QApplication::clipboard()->mimeData()->html();
  if (html.count("data:image/png;base64,") != 2 || html.contains("assets/"))
    return 6;
  for (double scale : {1.0, 0.75}) {
    QPrinter pdf(QPrinter::HighResolution);
    pdf.setOutputFormat(QPrinter::PdfFormat);
    pdf.setOutputFileName(root.filePath("export.pdf"));
    Office::printPdfScaled(doc, pdf, scale);
    QFile file(pdf.outputFileName());
    if (pdf.printerState() == QPrinter::Error || !file.open(QIODevice::ReadOnly))
      return 7;
    const auto bytes = file.readAll();
    if (!bytes.startsWith("%PDF-") || !bytes.contains("/Image") ||
        !bytes.trimmed().endsWith("%%EOF"))
      return 8;
  }
  std::cerr << "ok\n";
  return 0;
}
} // namespace export_test
