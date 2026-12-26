#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QPrintPreviewWidget>
#include <iostream>

namespace export_test {

// The first heading and all complex objects are outside the installed
// window. A selection spanning pages must not limit a document print.
static void fullDocument(NotebookWindow &window, WritingPage *page, const QTemporaryDir &root,
                         const QString &shots) {
  Editor *editor = nullptr;
  Office *office = nullptr;
  for (auto *widget : window.findChildren<QWidget *>()) {
    if (auto *e = dynamic_cast<Editor *>(widget))
      editor = e;
    if (auto *o = dynamic_cast<Office *>(widget))
      office = o;
  }
  if (!editor || !office)
    qFatal("missing export controls");
  const auto photo = root.filePath("offscreen.png");
  QImage image(63, 31, QImage::Format_RGB32);
  image.fill(QColor("#427ec4"));
  if (!image.save(photo))
    qFatal("cannot write offscreen image");
  const auto filler = QString("One complete paragraph.\n\n").repeated(128);
  const auto markdown = "# PrintStart\n\n" + filler + "## PrintMiddle\n\n" + filler +
      "## PrintObjects\n\n| Field | Value |\n| --- | --- |\n| TableTail | Complete |\n\n"
      "<ruby>明日<rt>あした</rt></ruby>\n\n"
      "FormulaTail $x^2+17$\n\n![PhotoTail](" + QUrl::fromLocalFile(photo).toString() +
      ")\n\n```text\nCodeTail\n```\n\n# PrintEnd\n";
  window.resize(960, 620);
  editor->load(markdown, "");
  page->reflowLayout();
  QApplication::processEvents();
  auto *doc = page->document();
  auto selection = doc->find("PrintMiddle");
  if (!selection.hasSelection())
    qFatal("missing middle heading");
  selection.setPosition(3);
  selection.setPosition(doc->find("PrintMiddle").selectionEnd(), QTextCursor::KeepAnchor);
  page->setTextCursor(selection);
  page->alignToViewportTop(selection, page->viewport()->height()/2);
  QApplication::processEvents();
  auto *layout = doc->documentLayout();
  auto *screen = dynamic_cast<Rendering::ViewportLayout *>(layout);
  if (page->wantsWindow() && !screen)
    qFatal("missing windowed layout for export");
  const auto band = screen ? screen->blocks() : Rendering::BlockRange{};
  const auto measured = screen ? screen->measuredCount() : 0;
  if (screen && (!band.first || !band.contains(selection.blockNumber()) ||
                 band.end >= doc->find("PrintObjects").blockNumber()))
    qFatal("export objects must be outside the installed window (%d-%d)", band.first, band.end);
  const auto text = doc->toRawText();
  const int revision = doc->revision();
  const int scroll = page->verticalScrollBar()->value();
  const auto caret = page->cursorRect();
  auto checkActive = [&] {
    if (page->document() != doc || doc->documentLayout() != layout ||
        doc->revision() != revision || doc->toRawText() != text ||
        page->textCursor().anchor() != selection.anchor() ||
        page->textCursor().position() != selection.position() ||
        page->verticalScrollBar()->value() != scroll || page->cursorRect() != caret ||
        (screen && (screen->blocks().first != band.first || screen->blocks().end != band.end ||
                    screen->measuredCount() != measured)))
      qFatal("export disturbed document, selection, caret or projected blocks");
  };
  auto paper = Office::exportDocument(doc, Office::ExportTarget::Pdf);
  ExportLayout::paginate(paper.get(), QSizeF(520, 660));
  const auto table = paper->find("TableTail");
  const auto reading = paper->find("明日");
  const auto code = paper->find("CodeTail");
  if (dynamic_cast<Rendering::ViewportLayout *>(paper->documentLayout()) ||
      paper->toRawText() != text || paper->pageCount() < 4 ||
      !table.currentTable() || !Markdown::code(code.block()) ||
      Ruby::rows(reading.blockFormat()).isEmpty() ||
      !paper->documentLayout()->blockBoundingRect(paper->lastBlock()).isValid())
    qFatal("incomplete paper document: pages %d table %d code %d reading %d",
           paper->pageCount(), !!table.currentTable(), Markdown::code(code.block()),
           int(Ruby::rows(reading.blockFormat()).size()));
  checkActive();
  auto web = Office::exportDocument(doc, Office::ExportTarget::Html);
  const auto html = Ruby::toHtml(web.get());
  if (!html.contains("PrintStart") || !html.contains("PrintEnd") || !html.contains("TableTail") ||
      !html.contains("CodeTail") || !html.contains("あした") ||
      !html.contains("data:image/png;base64,") || !html.contains("offscreen.png"))
    qFatal("incomplete HTML from windowed document");
  auto odt = Office::exportDocument(doc);
  if (odt->toRawText() != text || Markdown::tables(odt.get()).size() != 1)
    qFatal("incomplete ODT export source");
  checkActive();
  QPrinter printer(QPrinter::HighResolution);
  printer.setOutputFormat(QPrinter::PdfFormat);
  printer.setOutputFileName(root.filePath("print.pdf"));
  QList<PdfOutline::Mark> marks;
  if (!Office::printPdfScaled(doc, printer, 1., &marks) || marks.size() != 4 ||
      marks.first().page != 0 || marks[1].page <= 0 || marks.last().page <= marks[1].page)
    qFatal("incomplete print pagination");
  checkActive();
  QFile pdf(root.filePath("complete.pdf"));
  if (!Office::exportPdf(doc, pdf.fileName(), printer.pageLayout(), 1., "Full") ||
      !pdf.open(QIODevice::ReadOnly))
    qFatal("cannot save full PDF");
  const auto bytes = pdf.readAll();
  if (bytes.count("/Dest [") != 4 || !bytes.contains("/Subtype /Image") || !bytes.contains("/ca 0"))
    qFatal("PDF lacks offscreen heading, photo or transparent formula text");
  if (!shots.isEmpty()) {
    QFile::copy(pdf.fileName(), QDir(shots).filePath("complete.pdf"));
    QFile::copy(printer.outputFileName(), QDir(shots).filePath("print.pdf"));
  }
  checkActive();
  int previewPages = 0;
  for (auto *action : window.findChildren<QAction *>()) {
    if (action->text() != "打印预览")
      continue;
    QTimer::singleShot(0, &window, [&] {
      auto *dialog = qobject_cast<QPrintPreviewDialog *>(QApplication::activeModalWidget());
      if (!dialog)
        qFatal("missing print preview dialog");
      auto *preview = dialog->findChild<QPrintPreviewWidget *>();
      if (preview)
        previewPages = preview->pageCount();
      dialog->reject();
    });
    action->trigger();
    break;
  }
  if (previewPages < 4)
    qFatal("print preview has only %d pages", previewPages);
  checkActive();
  editor->showSource(true);
  auto *source = office->activeDocument();
  if (!editor->inSource() || source == doc || !source->toPlainText().contains("PrintEnd"))
    qFatal("source pane not loaded");
  QTextCursor edit(source);
  edit.movePosition(QTextCursor::End);
  edit.insertText("\n\n# UnsavedSourceTail\n");
  const auto raw = source->toRawText();
  const auto sourceRevision = source->revision();
  auto snapshot = office->sourceForExport();
  if (!snapshot || snapshot->find("UnsavedSourceTail").isNull() ||
      snapshot->find("PrintStart").isNull() || !editor->inSource() ||
      source->revision() != sourceRevision || raw != source->toRawText())
    qFatal("source export must include unsaved source without switching or rewriting the pane");
  auto sourcePaper = Office::exportDocument(snapshot.get(), Office::ExportTarget::Pdf);
  ExportLayout::paginate(sourcePaper.get(), QSizeF(520, 660));
  if (Ruby::rows(sourcePaper->find("明日").blockFormat()).isEmpty() ||
      sourcePaper->find("UnsavedSourceTail").isNull())
    qFatal("missing source-mode reading or unsaved heading");
}

int run(int argc, char **argv) {
  QTemporaryDir root;
  qputenv("XDG_CONFIG_HOME", root.path().toUtf8());
  qputenv("XDG_DATA_HOME", root.path().toUtf8());
  QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc, argv);
  dataDirectory() = root.path();
  TestFonts().apply();
  {
    const auto path = root.filePath("关于同步.v2.md");
    if (!MdStore::writeBytes(path, "test"))
      return 9;
    NotebookWindow file(root.path(), path);
    if (!file.start())
      return 10;
    file.show();
    app.processEvents();
    for (const QString type : {"pdf", "epub", "odt", "html", "txt", "md"}) {
      QString suggested;
      auto inspect = [&] {
        auto *dialog = qobject_cast<QFileDialog *>(app.activeModalWidget());
        if (!dialog)
          qFatal("missing export dialog for %s", qPrintable(type));
        suggested = QFileInfo(dialog->selectedFiles().value(0)).fileName();
        dialog->reject();
      };
      for (auto *action : file.findChildren<QAction *>()) {
        if (action->text() != type.toUpper() + "…")
          continue;
        QTimer::singleShot(0, &file, [&] {
          if (type == "pdf") {
            auto *scale = qobject_cast<QDialog *>(app.activeModalWidget());
            if (!scale)
              qFatal("missing PDF scale dialog");
            scale->accept();
            QTimer::singleShot(0, &file, inspect);
          } else {
            inspect();
          }
        });
        action->trigger();
        break;
      }
      if (suggested != "关于同步.v2." + type)
        qFatal("unexpected %s name: %s", qPrintable(type), qPrintable(suggested));
    }
    file.close();
  }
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
  if (html.count("data:image/png;base64,") != 1 || html.contains("assets/") ||
      !QTextDocumentFragment::fromHtml(html).toPlainText().contains("$x^2$") ||
      QApplication::clipboard()->image().convertToFormat(image.format()) != image)
    return 6;
  page->moveCursor(QTextCursor::End);
  page->textCursor().insertBlock();
  page->insertTextAsMarkdown("\n\n每个 Java 对象有一把锁。调用同步实例方法必须先获得该对象锁。"
                             "竞争失败者留在入口集合。同步块可以缩小需要保护的代码范围。\n\n"
                             "生产者不能进入。`wait()` 把调用线程放入等待集合，并释放该对象锁。"
                             "`notify()` 移出一个等待者，`notifyAll()` 移出所有等待者。", true);
  auto end = page->textCursor();
  for (const QSize size : {QSize(2000, 480), QSize(300, 2400)}) {
    end.insertBlock();
    QImage large(size, QImage::Format_RGB32);
    large.fill(Qt::green);
    QPainter p(&large);
    p.fillRect(large.width()-32, 0, 32, large.height(), Qt::red);
    p.fillRect(0, large.height()-32, large.width(), 32, Qt::blue);
    p.end();
    const auto path = root.filePath(QString("fixture-%1.png").arg(size.width()));
    if (!large.save(path))
      qFatal("cannot create export image");
    end.insertImage(QUrl::fromLocalFile(path).toString());
  }
  page->reflowLayout();
  const auto revision = doc->revision();
  auto copy = Office::exportDocument(doc);
  ExportLayout::paginate(copy.get(), QSizeF(360, 520));
  int seen = 0, baselines = 0;
  for (auto b = copy->begin(); b.isValid(); b = b.next()) {
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto f = it.fragment().charFormat().toImageFormat();
      const auto name = QUrl(f.name()).fileName();
      if (!name.startsWith("fixture-"))
        continue;
      const double ratio = name == "fixture-2000.png" ? 2000./480 : 300./2400;
      if (f.width() <= 0 || f.height() <= 0 || f.width() > 360 || f.height() > 520 ||
          qAbs(f.width() / f.height() - ratio) > .04)
        qFatal("export size %g x %g", f.width(), f.height());
      ++seen;
    }
    const auto step = LayoutMeta::bodyStep(b);
    if (!step)
      continue;
    for (int i = 1; i < b.layout()->lineCount(); ++i) {
      const auto a = b.layout()->lineAt(i - 1), z = b.layout()->lineAt(i);
      const auto pitch = z.y() + z.ascent() - a.y() - a.ascent();
      if (pitch > 2 * step)
        continue;
      if (qAbs(pitch - step) > .1)
        qFatal("uneven PDF baseline: %g instead of %d", pitch, step);
      ++baselines;
    }
  }
  if (seen != 2 || !baselines || doc->revision() != revision)
    qFatal("export fixture: %d images, %d baseline intervals", seen, baselines);
  QPrinter printer(QPrinter::HighResolution);
  printer.setOutputFormat(QPrinter::PdfFormat);
  const auto shots = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  {
    QTextDocument math;
    QTextCursor c(&math);
    c.insertText("Inline ");
    // The screen can still have approximate geometry from deferred
    // formula loading. Printing must resolve it on the clone only.
    auto estimate = Formula::makeFormat("x^2", false, 13, 1);
    const auto exactWidth = estimate.width();
    estimate.setProperty(FormulaMeta::WidthAt10, 2.);
    estimate.setWidth(3.);
    c.insertImage(estimate);
    auto exact = Office::exportDocument(&math, Office::ExportTarget::Pdf);
    auto formula = exact->begin().begin();
    ++formula;
    if (formula.atEnd() ||
        qAbs(formula.fragment().charFormat().toImageFormat().width() - exactWidth) > .01 ||
        c.charFormat().toImageFormat().width() != 3.)
      qFatal("paper formula did not resolve its intrinsic geometry independently");
    c.insertText(" after");
    c.insertBlock();
    auto fraction = Formula::makeFormat(R"(\frac{\alpha_1}{b+2})", true, 22, 1);
    fraction.setForeground(QColor("#b52030"));
    c.insertImage(fraction);
    c.insertBlock();
    auto *table = c.insertTable(1, 1);
    table->cellAt(0, 0).firstCursorPosition().insertImage(Formula::makeFormat("a+b=c", false, 16, 1));
    QFile file(root.filePath("math.pdf"));
    if (!Office::exportPdf(&math, file.fileName(), printer.pageLayout(), 1., "公式") ||
        !file.open(QIODevice::ReadOnly))
      qFatal("formula PDF export failed");
    if (!shots.isEmpty())
      QFile::copy(file.fileName(), QDir(shots).filePath("math.pdf"));
    const auto bytes = file.readAll();
    if (bytes.contains("/Subtype /Image") || !bytes.contains("/ca 0"))
      qFatal("formula PDF must contain vector graphics and a transparent text layer");
  }
  QTextDocument outlined;
  outlined.setMarkdown("# 开篇 & **导读**\n\n正文\n\n### 小节\n\n" +
                       QString("Paragraph\n\n").repeated(100) +
                       "## 小节\n\n末段\n\n# 结尾\n\n```\n# not a title\n```");
  for (double scale : {1.0, 0.75, 1.64}) {
    for (const auto &sample : {doc, &outlined}) {
      const bool images = sample == doc;
      const auto name = QString("%1-%2.pdf").arg(images ? "export" : "outline").arg(scale);
      QFile file(root.filePath(name));
      if (!Office::exportPdf(sample, file.fileName(), printer.pageLayout(), scale, "文档") ||
          !file.open(QIODevice::ReadOnly))
        qFatal("PDF export failed");
      if (!shots.isEmpty())
        QFile::copy(file.fileName(), QDir(shots).filePath(name));
      const auto bytes = file.readAll();
      if (!bytes.startsWith("%PDF-") || (images && !bytes.contains("/Image")) ||
          !bytes.trimmed().endsWith("%%EOF") || !bytes.contains("/PageMode /UseOutlines") ||
          bytes.count("/Dest [") != (images ? 1 : 4))
        qFatal("missing PDF navigation or images");
    }
  }
  fullDocument(window, page, root, shots);
  std::cerr << "ok\n";
  return 0;
}
} // namespace export_test
