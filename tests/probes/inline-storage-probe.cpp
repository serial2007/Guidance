#include "tests/probe.h"

namespace inline_storage_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("inline storage: %s", message);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  QTextDocument doc, reopened;
  const QString marker = "<span data-guidance-block style=\"text-align:center\"></span>";
  Markdown::read(&doc, marker + "![插图|320x180](assets/p.png)\n\n" +
                       marker + "[图注](course.pdf#page=5)\n\n" +
                       QString(QChar(0x60)) + marker + QString(QChar(0x60)));
  check(doc.begin().blockFormat().alignment() == Qt::AlignHCenter &&
        doc.find("图注").blockFormat().alignment() == Qt::AlignHCenter &&
        doc.find("图注").charFormat().anchorHref() == "course.pdf#page=5" &&
        doc.lastBlock().text() == marker, "image/caption alignment and inline code");
  const auto out = Markdown::write(&doc);
  check(!out.contains("version=") && !out.contains("<!--Guidance:"), "no document header or HTML copy");

  Markdown::read(&doc, "| A | B | C |\n|---|---|---|\n| left | | - [x] |\n| 1 | 2 | [ ] |");
  auto *table = Markdown::tables(&doc).value(0);
  check(table && table->columns() == 3, "grid");
  const auto plainGrid = Markdown::write(&doc);
  check(!plainGrid.contains("<style") && !plainGrid.contains("guidance-tables"),
        "an unstyled table is only Markdown");
  table->cellAt(1,1).firstCursorPosition().insertText("visible");
  auto cell = table->cellAt(1, 0);
  auto cf = cell.format();
  cf.setBackground(QColor("#ffe0b2"));
  cell.setFormat(cf);
  for (int i = 0; i < 2; ++i) {
    const auto styled = Markdown::write(i ? &reopened : &doc);
    check(styled.contains("<style") && styled.contains("background-color: #ffe0b2") &&
          !styled.contains("grid-column:") && !styled.contains("display: none") && !styled.contains("guidance-tables"),
          "cell CSS is beside the GFM table");
    QString incoming=styled;
    if (!i) incoming.replace("background-color: #ffe0b2","grid-column: 1 / span 2; background-color: #ffe0b2");
    Markdown::read(&reopened, incoming);
    auto *grid = Markdown::tables(&reopened).value(0);
    check(grid && grid->rows() == 3 && grid->columns() == 3 &&
          grid->cellAt(1, 0).columnSpan() == 1 && grid->cellAt(1,1).firstCursorPosition().block().text()=="visible" &&
          grid->cellAt(1, 0).format().background().color() == QColor("#ffe0b2"), "independent cell and fill");
    for (int row : {1, 2}) {
      const auto task = grid->cellAt(row, 2).firstCursorPosition().block();
      using M = QTextBlockFormat::MarkerType;
      check(task.textList() && task.blockFormat().marker() == (row == 1 ? M::Checked : M::Unchecked),
            "clickable table task");
    }
  }

  const QString gridText = "| one | two |\n|---|---|\n| A | B |";
  Markdown::read(&doc, gridText + "\n\nbetween\n\n" + gridText);
  auto grids = Markdown::tables(&doc);
  check(grids.size() == 2, "two grids");
  Markdown::layoutTable(grids[0], {100, 110}, 5);
  Markdown::layoutTable(grids[1], {90, 180}, 0);
  Markdown::setRowExtra(grids[1], 1, 13.5);
  auto right = grids[1]->format();
  right.setAlignment(Qt::AlignRight);
  grids[1]->setFormat(right);
  const auto pair = Markdown::write(&doc);
  check(pair.count("<style") == 2 && pair.contains("padding: 5px") && pair.contains("padding: 0px") &&
        pair.contains("margin-left: auto") && pair.contains("width: 180px") &&
        pair.contains("padding-block: 6.75px") && !pair.contains("<!--guidance-"), "standard table rules");
  Markdown::read(&reopened, pair.mid(pair.lastIndexOf("<style")));
  grids = Markdown::tables(&reopened);
  check(grids.size() == 1 && Markdown::baseWidths(grids.first()) == QList<int>{90, 180} &&
        Markdown::basePadding(grids.first()) == 0 && Markdown::rowExtra(grids.first(), 1) == 13.5 &&
        grids.first()->format().alignment() == Qt::AlignRight, "independent stylesheet moves with table");
  check(!Markdown::write(&reopened, true).contains("<style"), "pure tables have no stylesheet");
  Markdown::read(&reopened, "~~~~md\n" + pair + "\n~~~~");
  check(Markdown::tables(&reopened).isEmpty() && reopened.toPlainText().contains("padding-block: 6.75px"),
        "fenced CSS example remains literal");

  doc.setPlainText("中英 English");
  QTextCharFormat font;
  const QStringList queue{"宋体", "Example, fallback"};
  font.setProperty(FontMeta::Queue, queue);
  font.setProperty(FontMeta::English, "Times New Roman");
  doc.find("中英 English").mergeCharFormat(font);
  QTextImageFormat image;
  image.setName("assets/preview.png");
  image.setProperty(ImageMeta::Original, "assets/original.png");
  image.setProperty(ImageMeta::Rotation, 90.);
  QTextCursor caret(&doc);
  caret.movePosition(QTextCursor::End);
  caret.insertImage(image);
  const auto source = Markdown::write(&doc);
  Markdown::read(&reopened, source);
  const auto restored = reopened.find("English").charFormat();
  check(restored.property(FontMeta::Queue).toStringList() == queue &&
        restored.stringProperty(FontMeta::English) == "Times New Roman", "font queue");
  const auto photo = reopened.find(QString(QChar::ObjectReplacementCharacter)).charFormat();
  check(photo.stringProperty(ImageMeta::Original) == "assets/original.png" &&
        photo.doubleProperty(ImageMeta::Rotation) == 90 &&
        MdStore::imageAssets(source) == QSet<QString>{"assets/original.png", "assets/preview.png"},
        "rotated image retains both files");
  doc.setPlainText("甲乙丙丁");
  QTextCharFormat strike;
  strike.setFontStrikeOut(true);
  doc.find("甲乙丙").mergeCharFormat(strike);
  QTextCharFormat bold;
  bold.setFontWeight(QFont::Bold);
  doc.find("乙丙丁").mergeCharFormat(bold);
  Markdown::read(&reopened, Markdown::write(&doc));
  check(reopened.toPlainText() == doc.toPlainText() &&
        reopened.find("乙").charFormat().fontStrikeOut() &&
        reopened.find("乙").charFormat().fontWeight() >= QFont::Bold, "overlapping formatting");
  // The boundary space can inherit either neighbour's style or its own.
  QList<QTextCharFormat> styles(7);
  styles[1].setFontWeight(QFont::Bold);
  styles[2].setForeground(Qt::red);
  styles[3].setFontItalic(true);
  styles[4].setProperty(FontMeta::AutoFamily, true);
  styles[4].setFontFamilies({"SimSun"});
  styles[5].setFontFixedPitch(true);
  styles[6].setAnchor(true);
  styles[6].setAnchorHref("abc");
  for (const auto &left : std::as_const(styles))
    for (const auto &space : std::as_const(styles))
      for (const auto &right : std::as_const(styles)) {
        QTextDocument mixed;
        QTextCursor c(&mixed);
        c.insertText("中文", left);
        c.insertText(" ", space);
        c.insertText("CPU", right);
        c.insertText(" 测试", left);
        const auto saved = Markdown::write(&mixed);
        Markdown::read(&reopened, saved);
        if (reopened.toPlainText() != mixed.toPlainText())
          qFatal("boundary space lost in %s: %s", qPrintable(saved), qPrintable(reopened.toPlainText()));
      }

  const auto path = root.filePath("mixed.md");
  check(MdStore::writeBytes(path, QString(R"(中文<span style="color:#ff0000">CPU</span>测试)").toUtf8()),
        "create styled file");
  for (int pass = 0; pass < 2; ++pass) {
    NotebookWindow window(root.path(), path);
    check(window.start(), "open styled file");
    auto *page = window.findChild<QTextEdit *>();
    auto *body = page->document();
    auto cpu = body->find("CPU");
    check(!cpu.isNull() && cpu.charFormat().foreground().color() == QColor(Qt::red), "styled CPU");
    if (!pass) {
      const auto f = cpu.charFormat();
      const auto start = cpu.selectionStart();
      cpu.setPosition(cpu.selectionEnd());
      cpu.insertText(" ", f);
      cpu.setPosition(start);
      cpu.insertText("  ", f);
      app.processEvents();
    }
    check(body->toPlainText() == "中文  CPU 测试", "edited spaces on both sides of a styled run");
    bool saved = false;
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == "保存") {
        action->trigger();
        saved = true;
        break;
      }
    QByteArray bytes;
    check(saved && MdStore::readBytes(path, bytes) && !bytes.contains("white-space:pre-wrap") &&
          !bytes.contains("<!---->") && !bytes.contains("&#x20;") && !QFile::exists(path + ".html"),
          "display-only formatting leaked to disk");
    Markdown::read(&reopened, QString::fromUtf8(bytes));
    check(reopened.toPlainText() == "中文  CPU 测试", "serialized spaces");
    check(window.close(), "close styled file");
  }
  return 0;
}
} // namespace inline_storage_probe
