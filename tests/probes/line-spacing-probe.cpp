#include "tests/probe.h"
#include <QtTest/QTest>

namespace line_spacing_probe {
int run(int argc, char **argv) {
  qputenv("QT_FORCE_STDERR_LOGGING", "1");
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  applyInterfaceStyle("Fusion");
  NotebookWindow window(root.path());
  if (!window.start())
    return 1;
  window.resize(1450, 900);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *spacing = window.findChild<QComboBox *>("lineSpacingPercent");
  if (!editor || !page || !spacing || !spacing->isEditable() ||
      spacing->itemText(0) != "<默认>" || spacing->itemText(1) != "行距选项…")
    qFatal("missing editable spacing menu");
  auto choose = [&](const QString &text) {
    const int i = spacing->findText(text);
    if (i < 0)
      qFatal("missing preset %s", qPrintable(text));
    spacing->setCurrentIndex(i);
    spacing->activated(i);
    app.processEvents();
  };
  auto options = [&](const QString &button, double percent, bool checked) {
    bool opened = false;
    QTimer::singleShot(0, spacing, [&] {
      auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
      if (!dialog || dialog->windowTitle() != "行距选项")
        qFatal("expected standalone spacing dialog");
      auto *inherit = dialog->findChild<QCheckBox *>();
      auto *value = dialog->findChild<QDoubleSpinBox *>();
      if (!inherit || inherit->text() != "使用默认行距" || !value ||
          inherit->isChecked() != checked || value->isEnabled() == checked)
        qFatal("incorrect inheritance state");
      opened = true;
      if (button.isEmpty()) {
        dialog->reject();
        return;
      }
      inherit->setChecked(!percent);
      if (percent)
        value->setValue(percent);
      for (auto *b : dialog->findChildren<QPushButton *>())
        if (b->text() == button && b->isEnabled()) {
          b->click();
          return;
        }
      qFatal("missing dialog action %s", qPrintable(button));
    });
    choose("行距选项…");
    if (!opened)
      qFatal("spacing options not opened");
  };
  const QString text = QString("中文 English ").repeated(30);
  const QString md = "sample\n\nbody " + text + "\n\nexisting " + text +
      "\n\nindented " + text + "\n\n- bullet " + text +
      "\n- second\n\n1. numbered " + text + "\n\n> quote " + text +
      "\n\n| head | value |\n|---|---|\n| cell " + text + " | 1 |\n\n```cpp\n"
      "firstCode\nsecondCode\n" + QString("longCode ").repeated(50) + "\n```\n\nend";
  editor->setPureMarkdownMode(false);
  if (spacing->itemText(3) != "50%" || spacing->itemText(spacing->count() - 1) != "300%" ||
      spacing->findText("75%") < 0)
    qFatal("preset range must be independent of manual input");
  for (const auto *number : {"0.05", "50", "69.875", "70", "301", "400.25", "999.99", "1000"}) {
    editor->load("first\nsecond", {});
    const auto value = QString(number).toDouble();
    spacing->setFocus();
    spacing->lineEdit()->selectAll();
    QTest::keyClicks(spacing, number);
    QTest::keyClick(spacing, Qt::Key_Return);
    app.processEvents();
    const auto saved = editor->currentMarkdown();
    if (!saved.contains(QString("line-height:%1%").arg(number)))
      qFatal("manual spacing %s lost: %s", number, qPrintable(saved));
    editor->load(saved, {});
    auto b = page->document()->begin();
    if (LayoutMeta::logicalSpacing(b.blockFormat()).lineHeight() != value ||
        LayoutMeta::bodyStep(b) < 1 || spacing->currentText() != QString(number) + "%" ||
        !Markdown::paragraphStyle(b.next()).isEmpty())
      qFatal("reopened manual spacing %s changed", number);
  }
  for (const auto *invalid : {"0", "0%", "-1", "0.0499%", "0.01", "1000.001", "1001%"}) {
    spacing->setEditText(invalid);
    if (spacing->lineEdit()->hasAcceptableInput())
      qFatal("accepted invalid spacing %s", invalid);
  }
  editor->load("manual", {});
  options("保存", 50.125, true);
  if (spacing->currentText() != "50.125%")
    qFatal("dialog rounded manual spacing");
  editor->load(md, {});
  page->setSideLayout(520, 24);
  auto *doc = page->document();
  auto *table = Markdown::tables(doc).first();
  Markdown::layoutTable(table, {240, 90}, 4);
  // A saved paragraph's old margin can differ from today's zoom-dependent gap.
  auto existing = doc->find("existing");
  auto saved = LayoutMeta::logicalSpacing(existing.blockFormat());
  saved.setLineHeight(115, QTextBlockFormat::ProportionalHeight);
  saved.setBottomMargin(18);
  existing.setBlockFormat(saved);
  page->setTextCursor(doc->find("indented"));
  for (auto *a : window.findChildren<QAction *>())
    if (a->text() == "中文首行缩进")
      a->trigger();
  if (!doc->find("indented").blockFormat().textIndent())
    qFatal("missing first-line indent");
  page->reflowLayout();
  if (spacing->currentText() != "125%" || LayoutMeta::logicalSpacing(existing.blockFormat()).lineHeight() != 125)
    qFatal("new and legacy paragraphs must use the built-in 125%% spacing");
  auto baseline = [&](QTextBlock b, int index) {
    const auto rect = doc->documentLayout()->blockBoundingRect(b);
    if (index >= b.layout()->lineCount())
      qFatal("missing row for %s", qPrintable(b.text().left(16)));
    const auto line = b.layout()->lineAt(index);
    return rect.top() + line.y() + line.ascent();
  };
  auto measure = [&] {
    app.processEvents();
    QMap<QString, qreal> gaps;
    for (const auto *name : {"body", "existing", "indented", "bullet", "numbered", "quote", "cell", "firstCode"}) {
      const auto b = doc->find(name).block();
      if (!b.isValid())
        qFatal("missing %s", name);
      const auto rows = page->viewpoint().visibleBlocks();
      if (page->viewpoint().windowed() && (!rows.contains(b.blockNumber()) ||
          (Markdown::code(b) && !rows.contains(b.blockNumber()+1))))
        page->alignToViewportTop(QTextCursor(b), 32);
      const auto next = Markdown::code(b) ? baseline(b.next(), 0) : baseline(b, 1);
      gaps[name] = next - baseline(b, 0);
    }
    return gaps;
  };
  auto setDefault = [&](double value) {
    page->setTextCursor(doc->find("sample"));
    choose(formatFontSizeValue(value) + "%");
    options("设置为默认", value, false);
    return measure();
  };
  const auto single = setDefault(100);
  const auto larger = setDefault(150);
  qInfo() << "100%" << single << "150%" << larger;
  if (RichDocument::write(doc).section("sample", 0, 0).contains("line-height:"))
    qFatal("setting a default left local CSS on the selection");
  for (auto it = single.begin(); it != single.end(); ++it)
    if (qAbs(larger[it.key()] - 1.5 * it.value()) > 1)
      qFatal("default did not scale %s", qPrintable(it.key()));
  if (setDefault(100) != single)
    qFatal("default got baked into document formatting");
  options({}, 0, true);
  options("保存", 70, true);
  if (spacing->currentText() != "70%" || !Markdown::paragraphStyle(page->textCursor().block()).contains("line-height:70%"))
    qFatal("local spacing not saved");
  options("保存", 0, false);
  if (spacing->currentText() != "100%" || Markdown::paragraphStyle(page->textCursor().block()).contains("line-height"))
    qFatal("checkbox did not restore inheritance");
  options("设置为默认", 112.5, true);
  const auto fractional = measure();
  for (auto it = single.begin(); it != single.end(); ++it)
    if (qAbs(fractional[it.key()] - 1.125 * it.value()) > 1)
      qFatal("fractional spacing lost for %s", qPrintable(it.key()));
  for (const auto *name : {"sample", "bullet", "cell", "firstCode", "longCode"}) {
    page->setTextCursor(doc->find(name));
    const auto target = page->textCursor().block();
    if (page->viewpoint().windowed() && !page->viewpoint().visibleBlocks().contains(target.blockNumber()))
      page->alignToViewportTop(QTextCursor(target), 20);
    if (spacing->currentText() != "112.5%" || LayoutMeta::logicalSpacing(page->viewpoint().displayBlockFormat(target)).lineHeight() != 112.5)
      qFatal("incorrect toolbar height for %s", name);
  }
  const auto rich = RichDocument::write(doc);
  editor->load(md, rich);
  doc = page->document();
  Markdown::layoutTable(Markdown::tables(doc).first(), {240, 90}, 4);
  page->reflowLayout();
  const auto reopened = setDefault(150);
  for (auto it = larger.begin(); it != larger.end(); ++it)
    if (qAbs(reopened[it.key()] - it.value()) > 1)
      qFatal("old default persisted on %s", qPrintable(it.key()));
  auto *bar = window.findChild<QToolBar *>("formatToolbar");
  for (auto *size : bar->findChildren<QComboBox *>()) {
    if (size->findText("10.5") < 0)
      continue;
    choose("112.5%");
    page->setFocus();
    app.processEvents();
    size->setEditText("23.9");
    auto *spacingEdit = spacing->lineEdit();
    if (size->lineEdit()->height() != spacingEdit->height() ||
        size->lineEdit()->mapTo(bar, QPoint()).y() != spacingEdit->mapTo(bar, QPoint()).y())
      qFatal("font and spacing text fields are not aligned");
    spacingEdit->deselect();
    size->lineEdit()->deselect();
    const auto image = bar->grab().toImage();
    const auto shots = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
    if (!shots.isEmpty())
      image.save(QDir(shots).filePath("line-spacing.png"));
    // Compare the ink of the same digit, excluding the Chinese prefix and frame.
    auto digitBottom = [&](QLineEdit *field) {
      const auto text = static_cast<ElidedLineEdit *>(field)->displayLabel();
      const int index = text.indexOf('2');
      if (index < 0)
        qFatal("missing digit in %s", qPrintable(text));
      const auto pos = field->mapTo(bar, QPoint());
      const QFontMetricsF fm(field->font());
      const auto scale = image.devicePixelRatio();
      const auto start = pos.x() + fm.horizontalAdvance(text.left(index));
      const auto width = fm.horizontalAdvance('2');
      const int left = qRound((start + 0.2 * width) * scale);
      const int right = qRound((start + 0.8 * width) * scale);
      for (int y = qFloor((pos.y() + field->height()) * scale) - 1; y >= pos.y() * scale; --y)
        for (int x = left; x < right; ++x)
          if (image.pixelColor(x, y).lightness() < 128)
            return y;
      qFatal("no visible digit in %s", qPrintable(text));
      Q_UNREACHABLE();
    };
    const auto fontY = digitBottom(size->lineEdit()), spacingY = digitBottom(spacingEdit);
    if (fontY != spacingY)
      qFatal("digit baselines differ: font %d, spacing %d", fontY, spacingY);
    return 0;
  }
  qFatal("missing font size control");
  Q_UNREACHABLE();
}
} // namespace line_spacing_probe
