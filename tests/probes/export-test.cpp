#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QPrintPreviewWidget>
#include <iostream>

namespace export_test {

// Keep the files consumed by export-output.py paired with the current run.
// In particular, never silently inspect a screenshot directory's old PDF.
static void keepOutput(const QString &shots, const QString &path, bool media = true) {
  QFile file(path);
  if (!file.open(QIODevice::ReadOnly))
    qFatal("cannot read export output %s", qPrintable(path));
  const auto bytes = file.readAll();
  if (!bytes.startsWith("%PDF-") || !bytes.trimmed().endsWith("%%EOF") ||
      (media && (!bytes.contains("/Subtype /Image") || !bytes.contains("/ca 0"))))
    qFatal("incomplete PDF, image or formula layer in %s", qPrintable(path));
  if (!shots.isEmpty() && !MdStore::writeBytes(QDir(shots).filePath(QFileInfo(file).fileName()), bytes))
    qFatal("cannot retain export output %s", qPrintable(path));
}

// The source cursor stays at the very top. An edit in an unvisited block
// changes the meaning of later, equally unvisited text all the way to EOF.
static void dirtyOutput(Editor *editor, Office *office, WritingPage *page, const QTemporaryDir &root,
                        const QString &shots) {
  auto *source = dynamic_cast<MarkdownSourceEdit *>(editor->findChild<QMarkdownTextEdit *>());
  if (!source)
    qFatal("missing source pane for dirty export");
  for (const QString &mode : QStringList{"body", "insert", "delete"}) {
    const bool raw = mode != "body", fenced = mode == "insert";
    const QString opener = "~~~text\n";
    QString markdown = "# DirtyStart\n\n";
    // Trigger windowed source highlighting without adding 10,000 paper rows.
    if (raw)
      markdown += QString(10000, '\n');
    QStringList expected{"DirtyStart"};
    int at = 0;
    for (int i = 0; i < 128; ++i) {
      if (i == 64) {
        at = int(markdown.size());
        if (mode == "delete")
          markdown += opener;
        markdown += "## DirtyMiddle\n\n**DirtyBold**\n\n";
        expected << (fenced ? "## DirtyMiddle" : "DirtyMiddle") << (fenced ? "**DirtyBold**" : "DirtyBold");
      }
      const auto name = QString("DirtyRow%1").arg(i, 3, 10, QChar('0'));
      markdown += name + "\n\n";
      expected << (!raw && i == 64 ? "DirtyEdited" : name);
    }
    markdown += "# DirtyEnd";
    expected << (fenced ? "# DirtyEnd" : "DirtyEnd");
    editor->load(markdown, {});
    editor->showSource(raw);
    QApplication::processEvents();
    auto *active = office->activeDocument();
    const auto original = active->toRawText();
    if (editor->inSource() != raw || editor->hasPendingEdits())
      qFatal("incorrect initial pane for %s", qPrintable(mode));
    if (raw) {
      source->setTextCursor(active->find("DirtyStart"));
      source->verticalScrollBar()->setValue(0);
      source->viewport()->repaint();
      QTextCursor c(active);
      c.setPosition(at);
      if (!fenced)
        c.setPosition(at + opener.size(), QTextCursor::KeepAnchor);
      c.insertText(fenced ? opener : QString());
    } else {
      page->setTextCursor(active->find("DirtyRow064"));
      page->insertPlainText("DirtyEdited");
      page->setTextCursor(active->find("DirtyEdited"));
      page->alignToViewportTop(page->textCursor(), page->viewport()->height()/2);
    }
    QApplication::processEvents();
    const auto text = active->toRawText();
    const auto *layout = active->documentLayout();
    const auto *screen = dynamic_cast<const Rendering::ViewportLayout *>(layout);
    const auto band = screen ? screen->blocks() : Rendering::BlockRange{};
    const auto measured = screen ? screen->measuredCount() : 0;
    const auto selection = office->activeCursor();
    const int anchor = selection.anchor(), position = selection.position();
    const auto revision = active->revision();
    auto *bar = raw ? source->verticalScrollBar() : page->verticalScrollBar();
    const int scroll = bar->value();
    const auto *hidden = raw ? page->document() : source->document();
    const int hiddenRevision = hidden->revision();
    auto checkSession = [&] {
      if (!editor->hasPendingEdits() || editor->inSource() != raw || office->activeDocument() != active ||
          active->documentLayout() != layout || active->revision() != revision || active->toRawText() != text ||
          (raw ? page->document() : source->document()) != hidden || hidden->revision() != hiddenRevision ||
          anchor == position || office->activeCursor().anchor() != anchor || office->activeCursor().position() != position ||
          bar->value() != scroll || (screen && (screen->blocks().first != band.first ||
          screen->blocks().end != band.end || screen->measuredCount() != measured)))
        qFatal("export disturbed the %s editing session", qPrintable(mode));
      if (raw && (!source->syntaxWindow() || !source->viewpoint().visibleBlocks().contains(0) ||
                  !active->find("DirtyMiddle").block().layout()->formats().isEmpty() ||
                  !active->lastBlock().layout()->formats().isEmpty()))
        qFatal("export visited the dirty source suffix");
    };
    if (!raw && ((page->wantsWindow() && !screen) || (screen && (!band.first ||
        !band.contains(selection.blockNumber()) || band.end >= active->blockCount()))))
      qFatal("body export must start in a partial projection");
    checkSession();
    auto snapshot = office->sourceForExport();
    if (bool(snapshot) != raw)
      qFatal("wrong export source");
    auto *doc = raw ? snapshot.get() : active;
    auto checkFormat = [&](QTextDocument *out) {
      const auto middle = out->find("DirtyMiddle"), bold = out->find("DirtyBold"), end = out->find("DirtyEnd");
      if (out->toPlainText().split('\n', Qt::SkipEmptyParts) != expected ||
          out->find("DirtyStart").blockFormat().headingLevel() != 1 ||
          Markdown::code(middle.block()) != fenced || Markdown::code(bold.block()) != fenced ||
          Markdown::code(end.block()) != fenced || middle.blockFormat().headingLevel() != (fenced ? 0 : 2) ||
          end.blockFormat().headingLevel() != (fenced ? 0 : 1) ||
          (bold.charFormat().fontWeight() >= QFont::Bold) == fenced)
        qFatal("stale or truncated %s export", qPrintable(mode));
    };
    checkFormat(doc);
    auto paper = Office::exportDocument(doc, Office::ExportTarget::Pdf);
    checkFormat(paper.get());
    checkSession();
    const auto path = root.filePath("dirty-" + mode);
    QPrinter printer(QPrinter::HighResolution);
    printer.setOutputFormat(QPrinter::PdfFormat);
    printer.setOutputFileName(path + "-print.pdf");
    QList<PdfOutline::Mark> marks;
    if (!Office::printPdfScaled(doc, printer, 1., &marks) || marks.size() != (fenced ? 1 : 3) ||
        marks.first().title != "DirtyStart" || marks.first().page != 0 ||
        (!fenced && (marks[1].title != "DirtyMiddle" || marks.last().title != "DirtyEnd" ||
                     marks[1].page <= 0 || marks.last().page <= marks[1].page)))
      qFatal("dirty print headings in %s", qPrintable(mode));
    keepOutput(shots, printer.outputFileName(), false);
    checkSession();
    const auto file = path + "-export.pdf";
    if (!Office::exportPdf(doc, file, printer.pageLayout(), 1., mode))
      qFatal("dirty export failed");
    keepOutput(shots, file, false);
    checkSession();
    if (!editor->stepHistory(false) || office->activeDocument()->toRawText() != original ||
        !editor->stepHistory(true) || office->activeDocument()->toRawText() != text)
      qFatal("export consumed %s undo or redo", qPrintable(mode));
  }
}

static QString printFixture(const QString &photo, const QString &seed = {}) {
  QString markdown = "# PrintStart\n\n";
  for (int i = 0; i < 256; ++i) {
    if (i == 128)
      markdown += "## PrintMiddle\n\n";
    if (seed.isEmpty())
      markdown += "One complete paragraph.";
    else {
      markdown += QString("Body%1").arg(i, 3, 10, QChar('0'));
      if (i < Formula::MathJaxPool::ParallelThreshold - 1)
        markdown += " $a_{" + QString::number(i) + "}+" + seed + "$";
    }
    markdown += "\n\n";
  }
  const QString equation = "x^2+" + (seed.isEmpty() ? QString("17") : seed);
  return markdown +
      "## PrintObjects\n\n| Field | Value |\n| --- | --- |\n| TableTail | Complete |\n\n"
      "<ruby>明日<rt>あした</rt></ruby>\n\n"
      "FormulaTail $" + equation + "$\n\n![PhotoTail](" + QUrl::fromLocalFile(photo).toString() +
      ")\n\n```text\nCodeTail\n```\n\n# PrintEnd\n";
}

// Start each writer with its own never-seen set of equations. A real
// interactive import leaves their exact sizes pending until the event loop
// delivers a batch. Print before that callback, without scrolling to the tail.
static void coldOutput(Editor *editor, WritingPage *page, const QTemporaryDir &root,
                       const QString &shots, const QString &photo, bool print) {
  const auto seed = QString::number(QRandomGenerator::global()->generate64());
  const auto tail = "x^2+" + seed;
  const auto path = root.filePath(print ? "cold-print.pdf" : "cold-export.pdf");
  QPrinter printer(QPrinter::HighResolution);
  printer.setOutputFormat(QPrinter::PdfFormat);
  printer.setOutputFileName(path);
  editor->load(printFixture(photo, seed), "");
  auto *doc = page->document();
  QTextCursor selection(doc);
  const auto middle = doc->find("PrintMiddle").selectionEnd();
  if (middle < 4)
    qFatal("missing middle heading in cold export fixture");
  selection.setPosition(3);
  selection.setPosition(middle, QTextCursor::KeepAnchor);
  page->setTextCursor(selection);
  page->alignToViewportTop(selection, page->viewport()->height()/2);
  auto *screen = dynamic_cast<Rendering::ViewportLayout *>(doc->documentLayout());
  const auto band = screen ? screen->blocks() : Rendering::BlockRange{};
  const auto measured = screen ? screen->measuredCount() : 0;
  if ((page->wantsWindow() && !screen) ||
      (screen && (!band.contains(selection.blockNumber()) ||
                  band.end >= doc->find("PrintObjects").blockNumber())) ||
      !Formula::pending(doc, tail, false) ||
      Formula::formulaSvgCache().contains(Formula::renderKey(tail, false)) ||
      QFile::exists(Formula::cachePath(Formula::cacheName(tail, false))))
    qFatal("export must start with a cold, offscreen equation");
  const auto revision = doc->revision();
  const auto scroll = page->verticalScrollBar()->value();
  const auto caret = page->cursorRect();
  const auto text = doc->toRawText();
  if (!(print ? Office::printPdfScaled(doc, printer, 1.)
               : Office::exportPdf(doc, path, printer.pageLayout(), 1., "Cold")))
    qFatal("cannot write cold export");
  if (page->document() != doc || doc->revision() != revision || doc->toRawText() != text ||
      !Formula::pending(doc, tail, false) || page->verticalScrollBar()->value() != scroll ||
      page->cursorRect() != caret || page->textCursor().anchor() != selection.anchor() ||
      page->textCursor().position() != selection.position() ||
      (screen && (screen != doc->documentLayout() || screen->blocks().first != band.first ||
                  screen->blocks().end != band.end || screen->measuredCount() != measured)))
    qFatal("cold export changed the active document or its viewport");
  keepOutput(shots, path);
}

// Export must not inherit the width or padding of a particular screen.
static void tableGeometry(WritingPage *page) {
  for (bool relative : {false, true}) {
    QTextDocument doc;
    QTextTableFormat authored;
    authored.setAlignment(Qt::AlignRight);
    authored.setLeftMargin(4);
    authored.setTopMargin(7);
    authored.setRightMargin(6);
    authored.setBottomMargin(11);
    authored.setCellPadding(3);
    if (relative) {
      authored.setWidth(QTextLength(QTextLength::PercentageLength, 85));
      authored.setColumnWidthConstraints({QTextLength(QTextLength::PercentageLength, 30),
                                          QTextLength(QTextLength::PercentageLength, 70)});
    } else {
      Markdown::setColumnSizes(authored, {320, 410});
    }
    auto *table = QTextCursor(&doc).insertTable(1, 2, authored);
    for (const int width : {420, 360}) {
      QHash<QTextTable *, int> origins;
      double overflow = 0;
      page->fitColumnWidths(&doc, {table}, width, 20, origins, overflow);
      page->arrangeTableMargins(&doc, {table}, origins, width, 20, 0);
      const auto screen = table->format();
      if (screen.width() == authored.width() || screen.leftMargin() == authored.leftMargin())
        qFatal("table was not fitted to the screen");
      auto paper = Office::exportDocument(&doc, Office::ExportTarget::Pdf);
      const auto restored = Markdown::tables(paper.get()).first()->format();
      if (restored.width() != authored.width() ||
          restored.columnWidthConstraints() != authored.columnWidthConstraints() ||
          restored.alignment() != authored.alignment() || restored.cellPadding() != authored.cellPadding() ||
          restored.leftMargin() != 4 || restored.rightMargin() != 6 ||
          restored.topMargin() != 7 || restored.bottomMargin() != 11 ||
          restored.hasProperty(TableMeta::BaseMargins) || table->format() != screen)
        qFatal("screen geometry leaked into exported table");
    }
  }
}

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
  window.resize(960, 620);
  for (bool print : {true, false})
    coldOutput(editor, page, root, shots, photo, print);
  editor->load(printFixture(photo), "");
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
  keepOutput(shots, pdf.fileName());
  keepOutput(shots, printer.outputFileName());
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
  const auto sourceFile = root.filePath("unsaved.pdf");
  if (!Office::exportPdf(snapshot.get(), sourceFile, printer.pageLayout(), 1., "Source") ||
      !editor->inSource() || source->revision() != sourceRevision || source->toRawText() != raw)
    qFatal("unsaved source export changed the active pane");
  keepOutput(shots, sourceFile);
  dirtyOutput(editor, office, page, root, shots);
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
  tableGeometry(page);
  fullDocument(window, page, root, shots);
  std::cerr << "ok\n";
  return 0;
}
} // namespace export_test
