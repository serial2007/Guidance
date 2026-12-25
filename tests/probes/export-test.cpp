#include "tests/probe.h"
#include <iostream>

namespace export_test {
int run(int argc, char **argv) {
  QTemporaryDir root;
  qputenv("XDG_CONFIG_HOME", root.path().toUtf8());
  qputenv("XDG_DATA_HOME", root.path().toUtf8());
  QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc, argv);
  dataDirectory() = root.path();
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
    c.insertImage(Formula::makeFormat("x^2", false, 13, 1));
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
  std::cerr << "ok\n";
  return 0;
}
} // namespace export_test
