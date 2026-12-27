#pragma once
#include "editor/choicebox.h"
#include "editor/cursorhost.h"
#include "editor/documentprogress.h"
#include "editor/blocksummary.h"
#include "editor/batchprogress.h"
#include "editor/formattoolbar.h"
#include "document/readings.h"
#include "editor/exportlayout.h"
#include "editor/formulalayout.h"
#include "editor/officecontrols.h"
#include "editor/grammarcheck.h"
#include "storage/pdfoutline.h"
#include <QPdfWriter>
#include <optional>
#include <tuple>

class Office : public QWidget {
public:
  Logical::BlockSummary blockSummary;
  using Matches = QVector<Logical::Span>;
  template<class Advance>
  static bool collectMatches(QTextDocument *doc, const SearchPattern &pattern, int start, int end,
                             Matches &hits, Advance advance) {
    for (auto b = doc->findBlock(start); b.isValid() && b.position() < end; b = b.next()) {
      const int base = b.position();
      auto text = b.text();
      text.replace(QChar::Nbsp, QChar::Space); // QTextDocument::find semantics
      int from = qMax(0, start-base), length = 0;
      while (from < text.size()) {
        const auto pos = pattern.findIn(text, from, &length);
        if (pos < 0 || length <= 0 || base+pos+length > end)
          break;
        from = int(pos) + length;
        hits.append({base+int(pos), base+from});
        if (!(hits.size() % 128) && !advance(base+from))
          return false;
      }
      if (!advance(qMin(end, base+b.length())))
        return false;
    }
    return advance(end);
  }
  struct FileSearch {
    enum Target { BodyOnly, TitlesOnly, Both };
    const SearchPattern &pattern;
    QString rootId;
    bool backwards, includePrivate;
    // Called only after opening a matching file with a write lock.
    std::function<int(Matches, int)> replaceAll;
    Target target = BodyOnly;
    std::function<bool()> beginCommit;
    // Called with a read-only preview before any entry is modified.
    std::function<bool(QTextDocument *)> prepare;
  };
  struct FileResult {
    QString title;
    bool wrapped = false, titleHit = false, canceled = false;
    int replacements = 0, files = 0, skipped = 0;
  };
  std::function<QString()> currentEntryId, currentEntryName;
  std::function<bool()> currentIsAtlas, currentEntryPrivate;
  std::function<FileResult(const FileSearch &)> searchFiles;
  std::function<SourceFormat::Origins *()> sourceOrigins;
  std::function<void()> paragraphDefaultsChanged, fontDefaultsChanged;
  void refreshDefaultFonts() {
    preferences().sync();
    for (auto *widget : QApplication::allWidgets())
      if (auto *office = dynamic_cast<Office *>(widget); office && office->fontDefaultsChanged) {
        office->fontDefaultsChanged();
        office->sync();
      }
  }
  QTextBlockFormat paragraphDefault() const {
    const auto values = preferences().value("paragraph/global").toList();
    // A spacing-only preference leaves the automatic margins zoom-dependent.
    if (values.size() == 1) {
      QTextBlockFormat f;
      f.setLineHeight(Markdown::lineHeightOrDefault(values.first().toDouble()), QTextBlockFormat::ProportionalHeight);
      f.setProperty(LayoutMeta::ParagraphDefault, true);
      return f;
    }
    if (values.size() != 6)
      return {};
    auto f = Markdown::paragraphFormat(qBound(0, values[0].toInt(), 500),
                                       qBound(0, values[1].toInt(), 500),
                                       qBound(-200, values[2].toInt(), 500),
                                       qBound(0, values[3].toInt(), 500),
                                       qBound(0, values[4].toInt(), 500),
                                        Markdown::lineHeightOrDefault(values[5].toDouble()));
    f.setProperty(LayoutMeta::ParagraphDefault, true);
    return f;
  }

private:
  void setDefaultAlignment(bool justify) {
    preferences().setValue("paragraph/justify", justify);
    refreshParagraphDefaults();
  }
  void alignColumns(Qt::Alignment alignment) {
    const auto c = page->textCursor();
    auto *table = c.currentTable();
    if (!table || !canFormatBody())
      return;
    int row, rows, col, cols;
    c.selectedTableCells(&row, &rows, &col, &cols);
    if (cols < 1) {
      const auto cell = table->cellAt(c);
      col = cell.column();
      cols = cell.columnSpan();
    }
    Markdown::alignCells(table, col, cols, alignment);
    if (reflowPage)
      reflowPage();
  }
  void saveParagraphDefault(const QVariantList &values) {
    if (values.isEmpty())
      preferences().remove("paragraph/global");
    else
      preferences().setValue("paragraph/global", values);
    refreshParagraphDefaults();
  }
  void refreshParagraphDefaults() {
    preferences().sync();
    for (auto *widget : QApplication::allWidgets())
      if (auto *office = dynamic_cast<Office *>(widget); office && office->paragraphDefaultsChanged) {
        office->paragraphDefaultsChanged();
        office->sync();
      }
  }
  Rendering::BodyEdit *page;
  Formatting *formatting;
  QMenuBar *menus = new GuidanceMenuBar;
  FlowToolBar *standard = new FlowToolBar("常用");
  FlowToolBar *formatBar = nullptr, *extraBar = nullptr, *zoomBar = nullptr;
  QToolBar *tableBar = nullptr, *codeBar = nullptr, *inlineBar = nullptr;
  ContextToolBar *formulaBar = new ContextToolBar;
  QHash<QToolBar *, QAction *> visibilityChecks;
  FormatComboBox *family = new FormatComboBox, *size = new FormatComboBox;
  FormatComboBox *lineSpacing = new FormatComboBox("行距 ");
  ToolbarComboBox *styles = new ToolbarComboBox;
  QLabel *status = new EditorStatusLabel;
  QAction *wordCountAction = nullptr;
  int countStart = 0, countEnd = 0;
  QString linkLocation;
  QToolButton *grammarStatus = new StatusTextButton;
  QToolButton *grammarPrevious = new StatusTextButton, *grammarNext = new StatusTextButton,
              *grammarCollapse = new StatusTextButton;
  QAction *grammarAction = nullptr;
  bool grammarOff = true;
  const bool grammarAvailable = !GrammarCheck::command().isEmpty();
  QLineEdit *findText = new QLineEdit, *replacement = new QLineEdit;
  QCheckBox *matchCase = new QCheckBox("区分大小写");
  QCheckBox *chineseVariants = new QCheckBox("简繁通用");
  SearchPattern searchPattern;
  QCheckBox *crossFiles = new QCheckBox("跨文件");
  QCheckBox *includePrivate = new QCheckBox("包含私密词条");
  ChoiceBox *searchScope = new ChoiceBox;
  QLabel *searchNotice = new QLabel;
  QTextCursor rangeStart, rangeEnd;
  QString scopeRoot;
  bool searchingFiles = false, atTitle = false, freshSearch = true;
  bool replaceMode = false;
  QWidget *search = new SearchPanel;
  QTextCharFormat brush;
  double brushPoints = 0;
  bool markdownBrush = false;
  QTextListFormat::Style brushList = QTextListFormat::ListStyleUndefined;
  int brushIndent = 1, brushQuote = 0, brushHeading = 0;
  std::function<void(int)> paintHeading;
  QAction *copyFormat = nullptr;
  QAction *insertTable = nullptr;
  QAction *fontColorAction = nullptr, *highlightAction = nullptr;
  bool plainEditing = false;
  QList<QAction *> writeActions;
  QList<QWidget *> replaceControls;
  QList<QToolButton *> painterButtons;
  QAction *painter = nullptr;
  QAction *zhIndent = nullptr;
  QAction *markdownModeAction = nullptr;
  QAction *centerObjects = nullptr;
  QToolButton *markdownModeButton = nullptr;
  QList<QAction *> pureDisabledActions, viewFormatActions;
  // A repeating tool and the sampled format brush share one selection mode.
  // Keep this separate from QAction::checked, which describes the selection.
  QAction *paintAction = nullptr;
  QSet<QObject *> paintButtons;
  QPointer<QToolButton> firstPaintClick;
  QTextCharFormat typingBeforeClick;
  QToolButton *paintIndicator = nullptr;
  QShortcut *cancelPaint = nullptr;
  bool painterLocked = false;
  QActionGroup *alignments = new QActionGroup(this);
  std::unique_ptr<QPrinter> printDevice;
  QPrinter &printer() {
    if (!printDevice)
      printDevice = std::make_unique<QPrinter>(QPrinter::HighResolution);
    return *printDevice;
  }
  QFont defaultFont() const { return page->document()->defaultFont(); }
  static QIcon image(QString name, QIcon fallback = {}) {
    // Keep the coloured Oxygen artwork, but use thin Breeze line icons only
    // for monochrome text-formatting controls.
    static const QStringList breezeIcons = {
        "format-text-bold", "format-text-italic", "format-text-underline",
        "format-text-strikethrough", "format-text-superscript",
        "format-text-subscript", "format-justify-left", "format-justify-center",
        "format-justify-right", "format-justify-fill", "format-indent-less",
        "format-indent-more", "format-indent-first-line", "format-line-spacing-double",
        "format-line-spacing-normal", "format-line-spacing-triple",
        "format-font-size-less", "format-font-size-more",
        "draw-eraser", "draw-text"};
    const QString oxygen = ":/icons/oxygen/" + name + ".png";
    QIcon light;
    if (!breezeIcons.contains(name) && QFile::exists(oxygen))
      light = QIcon(oxygen);
    QFile file(":/icons/breeze/" + name + ".svg");
    if (file.open(QIODevice::ReadOnly))
      return InterfaceIcon::svg(file.readAll(), 16, light);
    return light.isNull() ? QIcon::fromTheme(name, fallback) : light;
  }
  static QIcon colorIcon(bool highlight, const QColor &color) {
    return InterfaceIcon::pair(colorIcon(highlight, color, Qt::black),
                               colorIcon(highlight, color, Qt::white));
  }
  static QIcon colorIcon(bool highlight, const QColor &color, const QColor &ink) {
    QPixmap pixmap(64, 64);
    pixmap.setDevicePixelRatio(4);
    pixmap.fill(Qt::transparent);
    QPainter p(&pixmap);
    p.setRenderHint(QPainter::Antialiasing);
    if (highlight) {
      p.setPen(QPen(ink, 1.25, Qt::SolidLine, Qt::RoundCap, Qt::RoundJoin));
      p.drawPolygon(QPolygonF{{4,7},{10.5,0.5},{14,4},{7.5,10.5}});
      p.setPen(Qt::NoPen);
      p.setBrush(ink);
      p.drawPolygon(QPolygonF{{4.5,7.5},{7,10},{5,12},{1,12}});
    } else {
      p.setPen(QPen(ink, 1.7, Qt::SolidLine, Qt::FlatCap, Qt::MiterJoin));
      p.drawPolyline(QPolygonF{{3,11.5},{7.5,1},{8.5,1},{13,11.5}});
      p.drawLine(QLineF(5,8,11,8));
    }
    p.setRenderHint(QPainter::Antialiasing, false);
    p.fillRect(QRect(0,13,16,3), color);
    p.end();
    return QIcon(pixmap);
  }
  void setupColorButton(QAction *action, QMenu *formatMenu, bool highlight) {
    (highlight ? highlightAction : fontColorAction) = action;
    action->setCheckable(true);
    connect(action, &QAction::triggered, this, &Office::sync);
    auto *button = qobject_cast<QToolButton *>(formatBar->widgetForAction(action));
    const QString key = highlight ? "highlightColor" : "fontColor";
    const QString title = highlight ? "高亮颜色" : "字体颜色";
    button->setObjectName(key + "Button");
    button->setPopupMode(QToolButton::MenuButtonPopup);
    auto *menu = new QMenu(button);
    button->setMenu(menu);
    action->setIcon(colorIcon(highlight, Formatting::textColor(highlight)));
    auto choose = [this, action, key, highlight](const QColor &color) {
      if (!action->isEnabled() || plainEditing)
        return;
      if (color.isValid()) {
        preferences().setValue(key, color.name());
        action->setIcon(colorIcon(highlight, color));
        if (action == paintAction)
          paintIndicator->setIcon(action->icon());
      }
      if (editingReading()) {
        setReadingStyle(highlight ? "background-color" : "color", color.isValid() ? color.name() : QString());
        return;
      }
      formatting->applyColor(highlight, color);
      sync();
      page->setFocus();
    };
    menu->addAction(highlight ? "无颜色" : "自动", this, [choose] { choose({}); });
    menu->addSeparator();
    auto *palette = new QWidgetAction(menu);
    auto *tiles = new QWidget;
    auto *grid = new QGridLayout(tiles);
    grid->setContentsMargins(6, 4, 6, 4);
    grid->setSpacing(1);
    const QStringList colors = {
        "#ffffff", "#e7e6e6", "#bfbfbf", "#a5a5a5", "#808080", "#595959", "#404040", "#000000",
        "#ffcccc", "#ffe0b2", "#fff2cc", "#d9ead3", "#ccffff", "#cfe2f3", "#d9d2e9", "#f4cccc",
        "#ff6666", "#ffb347", "#ffff66", "#92d050", "#66e0da", "#66b2ff", "#b4a7d6", "#ff99cc",
        "#ff0000", "#ff9900", "#ffff00", "#00ff00", "#00ffff", "#0070c0", "#7030a0", "#ff00ff",
        "#c00000", "#c65911", "#bf9000", "#008000", "#008080", "#0000ff", "#4c2682", "#c00060",
        "#800000", "#843c0c", "#806000", "#385723", "#005050", "#002060", "#3a165b", "#800040"};
    int i = 0;
    for (const auto &name : colors) {
      auto *tile = new QToolButton(tiles);
      tile->setFixedSize(21, 21);
      tile->setToolTip(name);
      tile->setAccessibleName(name);
      tile->setStyleSheet(QString(
          "QToolButton { background:%1; border:1px solid #bdbdbd; }"
          "QToolButton:hover, QToolButton:focus { border:2px solid #2270b5; }").arg(name));
      grid->addWidget(tile, i/8, i%8);
      ++i;
      connect(tile, &QToolButton::clicked, menu, [menu, choose, name] {
        menu->close();
        choose(QColor(name));
      });
    }
    palette->setDefaultWidget(tiles);
    menu->addAction(palette);
    menu->addSeparator();
    auto custom = [this, choose, highlight, title] {
      const auto color = QColorDialog::getColor(Formatting::textColor(highlight), page, title);
      if (color.isValid())
        choose(color);
    };
    menu->addAction("其他颜色…", this, custom);
    pureDisabledActions << formatMenu->addAction(title + "…", this, custom);
  }
  static void decorate(QAction *action, const QString &name) {
    action->setIcon(image(name, action->icon()));
    action->setToolTip(action->text() +
                       (action->shortcut().isEmpty()
                            ? ""
                            : " (" + action->shortcut().toString() + ")"));
  }
  bool parseScriptFont(const QString &text, QStringList &primary,
                       QString &english, bool allowSingle = false) const {
    primary.clear();
    english.clear();
    const QString trimmed = text.trimmed();
    const int sep = trimmed.lastIndexOf('+');
    const bool hasEnglish = sep > 0;
    const bool hasComma = trimmed.contains(',');
    if (!allowSingle && !hasEnglish && !hasComma)
      return false;
    const QString queuePart =
        hasEnglish ? trimmed.left(sep) : trimmed;
    const auto installed = QFontDatabase::families();
    auto resolve = [&](const QString &raw) {
      const QString name = raw.trimmed();
      if (name.isEmpty())
        return QString();
      for (const auto &candidate : installed)
        if (candidate.compare(name, Qt::CaseInsensitive) == 0)
          return candidate;
      return QString();
    };
    for (const QString &part : queuePart.split(',')) {
      if (part.trimmed().isEmpty())
        return false;
      const QString resolved = resolve(part);
      if (resolved.isEmpty())
        return false;
      if (!primary.contains(resolved))
        primary << resolved;
    }
    if (primary.isEmpty())
      return false;
    if (hasEnglish) {
      const QString resolvedEnglish = resolve(trimmed.mid(sep + 1));
      if (resolvedEnglish.isEmpty())
        return false;
      english = resolvedEnglish;
    }
    return true;
  }
  void rememberRecentFont(const QString &value) {
    if (value.isEmpty())
      return;
    auto recent = preferences().value("recentFonts").toStringList();
    recent.removeAll(value);
    recent.prepend(value);
    preferences().setValue("recentFonts", recent.mid(0, 10));
    preferences().sync();
    // Never replace a live popup model from a delayed activation.
    recentFontsChanged = true;
  }
  bool recentFontsChanged = false;
  bool showingCodeFonts = false;
  bool pendingCodeFonts = false;
  bool useDefaults() const {
    return page->isReadOnly() || (markdownModeAction && markdownModeAction->isChecked());
  }
  void fillFonts(bool expand = false) {
    if (family->selecting() && !expand) {
      recentFontsChanged = true;
      return;
    }
    recentFontsChanged = false;
    QSignalBlocker block(family);
    auto value = family->currentText();
    auto recent = preferences().value("recentFonts").toStringList();
    showingCodeFonts = !useDefaults() && formatting->codeOnly();
    // Probing glyph advances for every installed family takes hundreds of
    // milliseconds. Only the font picker needs the full dual-width list.
    pendingCodeFonts = showingCodeFonts && !expand && !family->hasFocus() &&
                       monospaceFamilies(true).isEmpty();
    auto installed = showingCodeFonts && !pendingCodeFonts
                         ? monospaceFamilies() : QFontDatabase::families();
    if (pendingCodeFonts) {
      const auto current = codeFontFamily();
      installed.removeIf([&](const QString &name) {
        return name != current && !QFontDatabase::isFixedPitch(name);
      });
    }
    family->clear();
    family->addItem("<默认>");
    family->addItem("字体选项…");
    family->insertSeparator(family->count());
    bool recentAdded = false;
    for (const auto &s : recent) {
      QStringList primary;
      QString english;
      if (installed.contains(s) || (!showingCodeFonts && parseScriptFont(s, primary, english))) {
        family->addItem(s);
        recentAdded = true;
      }
    }
    if (recentAdded)
      family->insertSeparator(family->count());
    for (const auto &s : installed)
      if (!recent.contains(s))
        family->addItem(s);
    family->setCurrentText(value);
  }
  double defaultPointSize() const {
    return preferences().value("fontSize", QFontInfo(QApplication::font()).pointSizeF()).toDouble();
  }
  void changeFont(bool changeSize, const QString &chosen = QString()) {
    if (plainEditing || !acceptFormatChoice(page->isReadOnly(), chosen.trimmed() == "<默认>"))
      return;
    if (editingReading()) {
      const auto value = chosen.trimmed();
      if (value == "<默认>")
        setReadingStyle(changeSize ? "font-size" : "font-family", {});
      else if (changeSize && value.toDouble() >= 5 && value.toDouble() <= 200)
        setReadingStyle("font-size", value + "pt");
      else if (!changeSize && QFontDatabase::hasFamily(value))
        setReadingStyle("font-family", value);
      return;
    }
    if (useDefaults()) {
      const auto value = (chosen.isEmpty() ? (changeSize ? size : family)->currentText() : chosen).trimmed();
      if (changeSize) {
        const auto points = value.toDouble();
        if (value == "<默认>")
          preferences().remove("fontSize");
        else if (points >= 5 && points <= 200)
          preferences().setValue("fontSize", points);
        else
          return;
      } else {
        QStringList queue;
        QString english;
        if (value != "<默认>") {
          if (!parseScriptFont(value, queue, english, true))
            return;
          rememberRecentFont(value);
        }
        preferences().setValue("useFontQueue", queue.size() > 1);
        Formatting::saveDefaultFamily(queue, english);
      }
      page->setFocus();
      refreshDefaultFonts();
      return;
    }
    auto c = page->textCursor();
    if (!changeSize && formatting->codeOnly()) {
      const auto input = chosen.trimmed();
      const auto &fonts = monospaceFamilies();
      const auto index = fonts.indexOf(input, 0, Qt::CaseInsensitive);
      if (index >= 0 || input == "<默认>") {
        const auto name = fonts.value(index);
        const auto old = c.charFormat().stringProperty(MonoMeta::Family);
        if (c.hasSelection() || old != name) {
          formatting->changeCodeFamily(name);
          if (reflowPage)
            reflowPage();
        }
      }
      page->setFocus();
      sync();
      return;
    }
    if (!changeSize && chosen.trimmed() == "<默认>") {
      formatting->applyDefaultFont();
      sync();
      if (reflowPage)
        reflowPage();
      page->viewport()->update();
      page->setFocus();
      return;
    }
    const QString sizeText =
        changeSize && !chosen.isEmpty() ? chosen : size->currentText();
    const bool resetSize = sizeText.trimmed() == "<默认>";
    const double points = resetSize ? 0 : sizeText.toDouble();
    if (changeSize && !resetSize && (points < 5 || points > 200))
      return;
    QString name = (chosen.isEmpty() ? family->currentText() : chosen).trimmed();
    if (!changeSize) {
      QStringList primary;
      QString english;
      if (parseScriptFont(name, primary, english)) {
        rememberRecentFont(ScriptFonts{primary, english}.displayName());
        if (c.hasSelection()) {
          formatting->applyFontConfig(primary, english);
        } else if (!Markdown::code(c.block()) &&
                   !formatting->cursorInInlineCode(c) &&
                   Markdown::supportsScriptFont(Formatting::textInputFormat(page))) {
          auto f = Formatting::textInputFormat(page);
          f.setFontFamilies(primary);
          f.setProperty(FontMeta::Queue, primary);
          f.setProperty(FontMeta::English, english);
          f.clearProperty(FontMeta::AutoFamily);
          f.clearProperty(FontMeta::MissingFamilies);
          page->setCurrentCharFormat(f);
        }
        page->viewport()->update();
        page->setFocus();
        return;
      }
      const auto installed = QFontDatabase::families();
      QString resolved;
      for (const auto &candidate : installed)
        if (candidate == name ||
            candidate.compare(name, Qt::CaseInsensitive) == 0) {
          resolved = candidate;
          break;
        }
      if (resolved.isEmpty())
        return;
      name = resolved;
      rememberRecentFont(name);
    }
    if (changeSize)
      formatting->applyTextSize(points);
    else
      formatting->changeText([&](QTextCharFormat &f) {
        f.setFontFamilies({name});
        f.clearProperty(FontMeta::AutoFamily);
        f.clearProperty(FontMeta::MissingFamilies);
        f.clearProperty(FontMeta::Queue);
        f.clearProperty(FontMeta::English);
      });
    if (changeSize) {
      if (!resetSize)
        size->setCurrentText(formatFontSizeValue(points));
      if (size->lineEdit()) {
        size->lineEdit()->setCursorPosition(0);
        size->lineEdit()->deselect();
      }
    }
    if (reflowPage && (changeSize || c.hasSelection()))
      reflowPage();
    page->viewport()->update();
    page->setFocus();
  }
  void saveLineSpacing(double percent) {
    auto values = preferences().value("paragraph/global").toList();
    if (values.size() == 6)
      values.last() = percent ? percent : Markdown::DefaultLineHeight;
    else
      values = percent ? QVariantList{percent} : QVariantList{};
    saveParagraphDefault(values);
  }
  void applyLineSpacing(double percent) {
    const auto c = page->textCursor();
    if (plainEditing || c.isNull() || !acceptFormatChoice(page->isReadOnly(), percent == 0))
      return;
    if (useDefaults()) {
      saveLineSpacing(percent);
      return;
    }
    auto *doc = page->document();
    const int end = qMax(c.selectionStart(), c.selectionEnd() - 1);
    QTextCursor edit(doc);
    edit.beginEditBlock();
    QList<Markdown::FormatChange> changes;
    for (auto b = doc->findBlock(c.selectionStart()); b.isValid() && b.position() <= end; b = b.next()) {
      if (Markdown::standaloneFormula(b) || Markdown::horizontalRule(b))
        continue;
      auto f = LayoutMeta::storedSpacing(b.blockFormat());
      LayoutMeta::setLineSpacing(f, percent);
      QTextCursor(b).setBlockFormat(f);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        auto cf = frag.charFormat();
        const auto css = cf.stringProperty(InlineMeta::ExtraCss);
        if (!css.contains("line-height", Qt::CaseInsensitive))
          continue;
        const auto rest = SourceFormat::withoutProperty(css, "line-height");
        if (rest.isEmpty())
          cf.clearProperty(InlineMeta::ExtraCss);
        else
          cf.setProperty(InlineMeta::ExtraCss, rest);
        changes.append({frag.position(), frag.position() + frag.length(), cf});
      }
    }
    Markdown::setFormats(edit, changes);
    edit.endEditBlock();
    if (reflowPage)
      reflowPage();
    sync();
  }
  double defaultLineSpacing() const {
    const auto value = paragraphDefault().lineHeight();
    return value > 0 ? value : Markdown::DefaultLineHeight;
  }
  void lineSpacingOptions() {
    const bool global = useDefaults();
    const auto c = page->textCursor();
    const auto current = LayoutMeta::localLineSpacing(c.document()->findBlock(c.selectionStart()).blockFormat());
    const auto base = defaultLineSpacing();
    QDialog dialog(this);
    dialog.setWindowTitle("行距选项");
    QFormLayout form(&dialog);
    auto *inherit = new QCheckBox("使用默认行距");
    auto *value = new LineSpacingBox;
    value->setSuffix("%");
    value->setValue(global || !current ? base : current);
    form.addRow("行距", inherit);
    form.addRow("", value);
    auto *buttons = new QDialogButtonBox(QDialogButtonBox::Cancel);
    auto *save = buttons->addButton("保存", QDialogButtonBox::AcceptRole);
    auto *makeDefault = buttons->addButton("设置为默认", QDialogButtonBox::ActionRole);
    form.addRow(buttons);
    save->setDefault(true);
    connect(buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
    connect(save, &QPushButton::clicked, &dialog, &QDialog::accept);
    connect(makeDefault, &QPushButton::clicked, &dialog, [&] { dialog.done(2); });
    double custom = value->value();
    connect(inherit, &QCheckBox::toggled, &dialog, [&](bool checked) {
      if (checked)
        custom = value->value();
      value->setValue(checked ? (global ? Markdown::DefaultLineHeight : base) : custom);
      value->setDisabled(checked);
      makeDefault->setDisabled(checked);
    });
    inherit->setChecked(!global && !current);
    const int result = dialog.exec();
    if (!result)
      return;
    if (result == 2 && !global) {
      saveLineSpacing(value->value());
      applyLineSpacing(0);
    } else {
      applyLineSpacing(inherit->isChecked() ? 0 : value->value());
    }
  }
  void buildLineSpacing() {
    lineSpacing->setObjectName("lineSpacingPercent");
    lineSpacing->setAccessibleName("行距");
    lineSpacing->setCompleter(nullptr);
    lineSpacing->setValidator(new FormatNumberValidator(Markdown::MinLineHeight, Markdown::MaxLineHeight, lineSpacing, true));
    lineSpacing->addItems({"<默认>", "行距选项…"});
    lineSpacing->insertSeparator(lineSpacing->count());
    lineSpacing->addItems({"50%", "62.5%", "75%", "87.5%", "100%", "112.5%", "125%",
                           "137.5%", "150%", "175%", "200%", "250%", "300%"});
    auto choose = [this](QString text) {
      if (text == "行距选项…") {
        lineSpacingOptions();
      } else if (text == "<默认>") {
        applyLineSpacing(0);
      } else {
        if (text.endsWith('%'))
          text.chop(1);
        const double value = text.toDouble();
        if (Markdown::validLineHeight(value))
          applyLineSpacing(value);
      }
      page->setFocus();
      sync();
    };
    lineSpacing->onChoice(choose);
  }
  void paragraph() {
    if (page->isReadOnly() || plainEditing)
      return;
    const auto cursor = page->textCursor();
    QDialog dialog(this);
    dialog.setWindowTitle("段落");
    QFormLayout layout(&dialog);
    enum Scope { Selection, Global };
    ChoiceBox scope;
    if (!markdownModeAction->isChecked() && !Formatting::protectedBlocks(cursor))
      scope.addItem(cursor.hasSelection() ? "选中段落" : "当前段落", Selection);
    scope.addItem("设为全局默认值", Global);
    layout.addRow("应用范围", &scope);
    auto field = [&](QString name, int low = 0, int high = 500) {
      auto *spin = new QSpinBox;
      spin->setRange(low, high);
      layout.addRow(name, spin);
      return spin;
    };
    auto *left = field("左缩进"), *right = field("右缩进");
    auto *first = field("首行缩进", -200);
    auto *before = field("段前间距"), *after = field("段后间距");
    auto *height = new LineSpacingBox;
    layout.addRow("行距 (%)", height);
    QCheckBox reset;
    layout.addRow(&reset);
    QLabel note;
    layout.addRow(&note);
    auto display = [&](QTextBlockFormat f) {
      if (f.isEmpty() || (f.boolProperty(LayoutMeta::ParagraphDefault) &&
                          !f.hasProperty(QTextFormat::BlockBottomMargin))) {
        auto standard = Markdown::standardParagraphFormat(page->document());
        standard.merge(f);
        f = standard;
      }
      f = LayoutMeta::logicalSpacing(f);
      left->setValue(qRound(f.hasProperty(LayoutMeta::BaseLeft) ?
                                f.doubleProperty(LayoutMeta::BaseLeft) : f.leftMargin()));
      right->setValue(qRound(f.hasProperty(LayoutMeta::BaseRight) ?
                                 f.doubleProperty(LayoutMeta::BaseRight) : f.rightMargin()));
      first->setValue(qRound(f.textIndent()));
      before->setValue(qRound(f.topMargin()));
      after->setValue(qRound(f.bottomMargin()));
      height->setValue(f.lineHeight() > 0 ? f.lineHeight() : Markdown::DefaultLineHeight);
    };
    bool edited = false;
    auto refresh = [&] {
      const int target = scope.currentData().toInt();
      reset.setText(target == Global ? "恢复初始值" : "使用默认值");
      note.setText(target == Global ? "行距适用于正文、标题、列表、引用、表格和代码块。" : QString());
      note.setVisible(!note.text().isEmpty());
      for (auto *spin : {left, right, first, before, after})
        spin->setEnabled(!reset.isChecked());
      height->setEnabled(!reset.isChecked());
      // Allow setting the values first and choosing their scope afterwards.
      if (edited && !reset.isChecked())
        return;
      if (reset.isChecked())
        display(target == Global ? QTextBlockFormat{} : paragraphDefault());
      else
        display(target == Selection ? cursor.blockFormat() : paragraphDefault());
      edited = false;
    };
    connect(&scope, &QComboBox::currentIndexChanged, &dialog, [&] {
      reset.setChecked(false);
      refresh();
    });
    connect(&reset, &QCheckBox::toggled, &dialog, refresh);
    refresh();
    for (auto *spin : {left, right, first, before, after})
      connect(spin, &QSpinBox::valueChanged, &dialog, [&] { edited = true; });
    connect(height, &QDoubleSpinBox::valueChanged, &dialog, [&] { edited = true; });
    QDialogButtonBox ok(QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
    layout.addRow(&ok);
    connect(&ok, &QDialogButtonBox::accepted, &dialog, &QDialog::accept);
    connect(&ok, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
    if (!dialog.exec())
      return;
    const int target = scope.currentData().toInt();
    if (target != Selection) {
      QVariantList values;
      if (!reset.isChecked())
        values = {left->value(), right->value(), first->value(), before->value(), after->value(), height->value()};
      saveParagraphDefault(values);
      return;
    }
    auto style = Markdown::paragraphFormat(left->value(), right->value(), first->value(),
                                            before->value(), after->value(), height->value());
    LayoutMeta::setParagraphFields(style, reset.isChecked() ? 0 : LayoutMeta::All);
    LayoutMeta::setLineSpacing(style, reset.isChecked() ? 0 : height->value());
    QTextCursor edit(page->document());
    edit.beginEditBlock();
    const int end = qMax(cursor.selectionStart(), cursor.selectionEnd() - 1);
    for (auto b = page->document()->findBlock(cursor.selectionStart());
         b.isValid() && b.position() <= end; b = b.next()) {
      auto f = LayoutMeta::storedSpacing(b.blockFormat());
      f.clearProperty(BlockMeta::ChineseIndent);
      f.clearProperty(LayoutMeta::LineSpacing);
      f.clearProperty(LayoutMeta::ParagraphFields);
      f.merge(style);
      if (reset.isChecked())
        f = Markdown::withoutParagraphDefault(f, page->document());
      QTextCursor(b).setBlockFormat(f);
    }
    edit.endEditBlock();
    if (reflowPage)
      reflowPage();
  }
  void openFile() {
    auto name = QFileDialog::getOpenFileName(
        this, "在光标处插入文档", {},
        "文档或代码 (*.md *.markdown *.txt *.html *.htm *.v *.sv *.vh *.svh "
        "*.vhd *.vhdl *.sh *.bash *.zsh *.py *.c *.h *.cpp *.hpp *.cc *.cxx "
        "*.js *.ts *.rs *.go *.java *.sql *.css *.json *.xml *.yaml *.yml "
        "*.cmake Makefile Dockerfile *.ps1 *.bat *.kt *.cs *.rb *.lua *.php "
        "*.swift *.toml *.jsx *.tsx *.vue *.cu *.asm *.m *.r *.scala *.dart);;"
        "所有文件 (*)");
    if (name.isEmpty() || (canOpenDocument && !canOpenDocument(name)))
      return;
    QFile file(name);
    if (!file.open(QIODevice::ReadOnly)) {
      QMessageBox::warning(this, "读取失败", file.errorString());
      return;
    }
    auto content = RawCode::normalized(QString::fromUtf8(file.readAll()));
    auto suffix = QFileInfo(file).suffix().toLower();
    const auto codeLanguage = RawCode::fileLanguage(QFileInfo(file));
    if (activeDocument && activeDocument() != page->document()) {
      auto c = activeCursor();
      c.insertText(codeLanguage.isEmpty() || preferences().value("insertAsSource", false).toBool()
                       ? content : RawCode::fenced(content, codeLanguage));
      setActiveCursor(c);
      return;
    }
    const bool insertSource =
        preferences().value("insertAsSource", false).toBool();
    if (suffix == "txt" && codeLanguage.isEmpty()) {
      if (!insertSource) {
        const QString detected = RawCode::detect(content);
        if (!detected.isEmpty() && insertCodeBlock) {
          insertCodeBlock(content, detected);
          return;
        }
      }
      Rendering::insertText(page, content);
      return;
    }
    if (suffix.startsWith("htm")) {
      QTextDocument doc;
      doc.setDefaultFont(page->document()->defaultFont());
      doc.setHtml(content);
      if (!acceptTableFragment(page, page->textCursor(), doc))
        return;
      for (auto *table : Markdown::tables(&doc))
        Markdown::normalizeTable(table);
      page->textCursor().insertFragment(QTextDocumentFragment(&doc));
      if (reflowPage)
        reflowPage();
      return;
    }
    if (insertSource) {
      Rendering::insertText(page, content);
      if (reflowPage)
        reflowPage();
      return;
    }
    if (!codeLanguage.isEmpty()) {
      if (insertCodeBlock)
        insertCodeBlock(content, codeLanguage);
      else
        Rendering::insertText(page, content);
      if (reflowPage)
        reflowPage();
      return;
    }
    if (suffix != "md" && suffix != "markdown") {
      const QString detected = RawCode::detect(content);
      if (!detected.isEmpty() && insertCodeBlock) {
        insertCodeBlock(content, detected);
        return;
      }
    }
    QTextDocument doc;
    const double zoom = ZoomMeta::factor(page->document());
    double base = page->document()->defaultFont().pointSizeF();
    if (base <= 0.1)
      base = 11.0;
    if (zoom > 0.01)
      base /= zoom;
    Formula::readMarkdown(
        &doc, content,
        [base, zoom](const QString &source, bool display, double storedFont) {
          const double font = storedFont > 0.1 ? storedFont : base;
          return Formula::makeFormat(source, display, font, zoom);
        });
    if (!acceptTableFragment(page, page->textCursor(), doc))
      return;
    page->textCursor().insertFragment(QTextDocumentFragment(&doc));
    if (reflowPage)
      reflowPage();
  }
public:
  bool askScaleDialog(const QString &title, const QString &key,
                      double &scale) {
    QDialog options(this);
    options.setWindowTitle(title);
    auto *layout = new QFormLayout(&options);
    auto *scaleSpin = new QDoubleSpinBox;
    scaleSpin->setRange(25.0, 400.0);
    scaleSpin->setDecimals(0);
    scaleSpin->setSingleStep(5.0);
    scaleSpin->setSuffix(" %");
    scaleSpin->setValue(
        qBound(25.0, preferences().value(key, 100.0).toDouble(), 400.0));
    layout->addRow("缩放比例", scaleSpin);
    auto *buttons =
        new QDialogButtonBox(QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
    layout->addRow(buttons);
    connect(buttons, &QDialogButtonBox::accepted, &options, &QDialog::accept);
    connect(buttons, &QDialogButtonBox::rejected, &options, &QDialog::reject);
    if (options.exec() != QDialog::Accepted)
      return false;
    scale = scaleSpin->value() / 100.0;
    preferences().setValue(key, scaleSpin->value());
    preferences().sync();
    return true;
  }
  enum class ExportTarget { Odt, Html, Pdf };
  static void prepareExportResources(QTextDocument *doc, ExportTarget target = ExportTarget::Odt) {
    if (!doc)
      return;
    Formula::flushAssets();
    for (auto b = doc->begin(); b.isValid(); b = b.next())
      for (auto i = b.begin(); !i.atEnd(); ++i) {
        const auto format = i.fragment().charFormat();
        if (!format.isImageFormat())
          continue;
        const QString src = format.toImageFormat().name().trimmed();
        if (src.isEmpty() || src.startsWith("data:", Qt::CaseInsensitive))
          continue;
        const QUrl url(src);
        const QUrl resolved =
            url.isRelative() ? doc->baseUrl().resolved(url) : url;
        if (FormulaMeta::isFormula(format)) {
          if (target == ExportTarget::Pdf)
            continue;
          const auto imgFmt = format.toImageFormat();
          const QSize target(qMax(1, qRound(imgFmt.width() * 4)),
                             qMax(1, qRound(imgFmt.height() * 4)));
          const QImage formulaImage = Formula::displayImage(doc, format, target);
          if (!formulaImage.isNull()) {
            doc->addResource(QTextDocument::ImageResource, url, formulaImage);
            doc->addResource(QTextDocument::ImageResource, resolved,
                             formulaImage);
            doc->setProperty("guidanceFormulaResourcesDirty", true);
          }
          continue;
        }
        if (!resolved.isLocalFile())
          continue;
        const QImage image(resolved.toLocalFile());
        if (image.isNull())
          continue;
        doc->addResource(QTextDocument::ImageResource, url, image);
        doc->addResource(QTextDocument::ImageResource, resolved, image);
      }
  }
  static QString exportLocalImagePath(QTextDocument *doc,
                                      const QString &src) {
    if (src.startsWith("assets/"))
      return doc->baseUrl().resolved(QUrl(src)).toLocalFile();
    const QUrl url(src);
    if (url.isLocalFile())
      return url.toLocalFile();
    if (url.isRelative() && doc->baseUrl().isValid())
      return doc->baseUrl().resolved(url).toLocalFile();
    if (QFileInfo::exists(src))
      return src;
    return {};
  }
  // A source pane can be newer than its hidden rich-text counterpart.
  // Never switch panes, flush edits or reuse a screen projection for print.
  std::function<std::unique_ptr<QTextDocument>()> sourceForExport;
  static std::unique_ptr<QTextDocument> exportDocument(const QTextDocument *doc, ExportTarget target = ExportTarget::Odt) {
    // Clone the entire logical document, including all offscreen frames.
    // Only the clone owns a native paper layout. Pending formula estimates
    // and line boxes from the viewport are deliberately not copied.
    DocumentProgress::Scope progress("正在准备导出内容…", 4);
    auto copy = Markdown::cloneDocument(doc);
    progress.set(1);
    copy->setBaseUrl(doc->baseUrl());
    copy->setProperty("guidanceZoomFactor", ZoomMeta::factor(doc));
    copy->setProperty("guidanceBasePoints", doc->property("guidanceBasePoints"));
    ExportLayout::resetCanvas(copy.get());
    copy->setLayoutEnabled(true);
    FormulaLayout::align(copy.get());
    progress.set(2);
    if (target == ExportTarget::Pdf)
      new ExportLayout::PdfImages(copy->documentLayout());
    else
      Formula::embedForExport(copy.get(), target == ExportTarget::Html);
    progress.set(3);
    prepareExportResources(copy.get(), target);
    return copy;
  }
  static bool printPdfScaled(const QTextDocument *doc, QPagedPaintDevice &pdf, double scale,
                             QList<PdfOutline::Mark> *marks = nullptr) {
    DocumentProgress::Scope progress("正在准备分页…", 2);
    auto copy = exportDocument(doc, ExportTarget::Pdf);
    progress.set(1);
    const int dpi = pdf.logicalDpiY();
    const QRectF pagePixels = pdf.pageLayout().paintRectPixels(dpi);
    const qreal pageW = qMax(1.0, pagePixels.width());
    const qreal pageH = qMax(1.0, pagePixels.height());
    auto *layout = copy->documentLayout();
    const QPaintDevice *sourceDevice = layout->paintDevice();
    const qreal sourceDpiX =
        sourceDevice ? qMax(1, sourceDevice->logicalDpiX()) : 96;
    const qreal sourceDpiY =
        sourceDevice ? qMax(1, sourceDevice->logicalDpiY()) : 96;
    const qreal combinedX = (pdf.logicalDpiX() / sourceDpiX) * scale;
    const qreal combinedY = (pdf.logicalDpiY() / sourceDpiY) * scale;
    // Keep QTextDocument::print's 2 cm inner margins and page numbers.
    // Paginate once at the requested scale, before drawing any pages.
    const auto margin = std::min({dpi * 20. / 25.4, pageW / 5, pageH / 5});
    // Qt paginates on a 1/64-pixel grid. Use that exact height for clipping
    // too, or the top scanline of the next page can leak onto this page.
    const QSizeF pageDoc((pageW - 2 * margin) / combinedX,
                         qFloor((pageH - 2 * margin) / combinedY * 64) / 64.);
    ExportLayout::paginate(copy.get(), pageDoc);
    const int pageCount = copy->pageCount();
    progress.phase("正在输出页面…", pageCount);
    if (marks) {
      const auto headings = Markdown::headings(copy.get());
      const auto height = pdf.pageLayout().fullRectPoints().height();
      for (const auto &h : headings) {
        const auto *lines = h.block.layout();
        const auto y = layout->blockBoundingRect(h.block).top() +
                       (lines->lineCount() ? lines->lineAt(0).y() : 0.);
        const int index = qBound(0, qFloor(y / pageDoc.height()), pageCount - 1);
        const auto offset = (y - index * pageDoc.height()) * combinedY;
        const auto top = height - (pagePixels.top() + margin + offset) * 72. / dpi;
        marks->append({h.title, h.parent, index, qBound(0., top, qreal(height))});
      }
    }
    QPainter painter;
    if (!painter.begin(&pdf))
      return false;
    const auto ranges = pdf.pageRanges();
    bool first = true;
    QAbstractTextDocumentLayout::PaintContext ctx;
    ctx.palette.setColor(QPalette::Text, Qt::black);
    for (int i = 0; i < pageCount; ++i) {
      progress.set(i);
      if (!ranges.isEmpty() && !ranges.contains(i + 1))
        continue;
      if (!first && !pdf.newPage())
        return false;
      first = false;
      painter.save();
      painter.translate(margin, margin);
      painter.scale(combinedX, combinedY);
      painter.translate(0, -i * pageDoc.height());
      const QRectF view(QPointF(0, i * pageDoc.height()), pageDoc);
      ctx.clip = view.adjusted(0, 0, 0, -1. / 64);
      painter.setClipRect(view);
      layout->draw(&painter, ctx);
      Ruby::draw(painter, copy.get(), view);
      painter.restore();
      painter.setFont(copy->defaultFont());
      painter.drawText(QRectF(margin, pageH - margin, pageW - 2 * margin, margin),
                       Qt::AlignRight | Qt::AlignVCenter, QString::number(i + 1));
    }
    return painter.end();
  }
  static bool exportPdf(const QTextDocument *doc, const QString &name, const QPageLayout &layout,
                        double scale, const QString &title) {
    QTemporaryFile temp;
    if (!temp.open())
      return false;
    QList<PdfOutline::Mark> marks;
    {
      QPdfWriter pdf(&temp);
      pdf.setPageLayout(layout);
      pdf.setTitle(title);
      if (!printPdfScaled(doc, pdf, scale, &marks))
        return false;
      if (marks.isEmpty())
        marks.append({title, -1, 0, qreal(layout.fullRectPoints().height())});
    }
    return PdfOutline::save(temp, name, marks);
  }
  void exportFile(QString type) {
    double pdfScale = 1.0;
    if (type == "pdf") {
      if (!askScaleDialog("导出 PDF", "pdfExportScale", pdfScale))
        return;
    }
    const auto stem = MdStore::exportBaseName(currentEntryName ? currentEntryName() : QString());
    auto name = QFileDialog::getSaveFileName(this, "导出当前词条", stem + "." + type, "*." + type);
    if (name.isEmpty())
      return;
    if (!name.endsWith("." + type, Qt::CaseInsensitive))
      name += "." + type;
    auto lock = MdStore::tryWriteLock(name);
    if (!lock) {
      QMessageBox::warning(this, "导出失败", "文件正在使用或不可写：\n" + name);
      return;
    }
    DocumentProgress::Scope progress("正在导出文档…", 4, this);
    const bool formatted = type == "html" || type == "odt" || type == "pdf";
    auto source = formatted && sourceForExport ? sourceForExport() : nullptr;
    auto *doc = source ? source.get() : page->document();
    progress.set(1);
    std::unique_ptr<QTextDocument> copy;
    if (type == "html" || type == "odt") {
      copy = exportDocument(doc, type == "html" ? ExportTarget::Html : ExportTarget::Odt);
      doc = copy.get();
    }
    if (type == "pdf") {
      const bool ok = exportPdf(doc, name, printer().pageLayout(), pdfScale, stem);
      progress.close();
      if (!ok)
        QMessageBox::warning(this, "导出失败", name);
      return;
    }
    progress.set(2);
    QSaveFile file(name);
    bool ok = file.open(QIODevice::WriteOnly);
    if (ok && type == "odt") {
      // Qt's ODF writer converts pixels at 96 dpi and emits fixed image frames.
      const auto mm = printer().pageLayout().paintRect(QPageLayout::Millimeter).size();
      ExportLayout::fitImages(doc, (mm - QSizeF(40, 40)) * (96. / 25.4));
      QByteArray data;
      QBuffer buffer(&data);
      QTextDocumentWriter writer(&buffer, "ODF");
      ok = writer.write(doc);
      progress.set(3);
      if (ok) ok = file.write(data) == data.size();
    } else if (ok) {
      QString result = type == "html" ? Ruby::toHtml(doc) : exportText(type == "md");
      if (type == "html") {
        result.replace("</head>", "<style>" + ImageMeta::exportCss + "</style></head>");
        QMimeDatabase mimeDb;
        DocumentProgress::Scope resources("正在嵌入图片…", doc->blockCount(), this);
        for (auto b = doc->begin(); b.isValid(); b = b.next()) {
          if (!(b.blockNumber() % 128)) resources.set(b.blockNumber());
          for (auto i = b.begin(); !i.atEnd(); ++i) {
            auto format = i.fragment().charFormat();
            if (!format.isImageFormat())
              continue;
            const QString src = format.toImageFormat().name();
            if (src.isEmpty() || src.startsWith("data:", Qt::CaseInsensitive))
              continue;
            const QString path = exportLocalImagePath(doc, src);
            if (path.isEmpty())
              continue;
            QFile imageFile(path);
            if (!imageFile.open(QIODevice::ReadOnly))
              continue;
            QByteArray bytes = imageFile.readAll();
            if (bytes.isEmpty())
              continue;
            QString mime = mimeDb.mimeTypeForFile(path).name();
            if (!mime.startsWith("image/"))
              mime = QStringLiteral("image/png");
            result.replace("src=\"" + src + "\"",
                           "src=\"data:" + mime + ";base64," +
                               QString::fromLatin1(bytes.toBase64()) + "\"");
          }
        }
      }
      progress.set(3);
      auto bytes = result.toUtf8();
      ok = file.write(bytes) == bytes.size();
    }
    ok = ok && file.commit();
    progress.close();
    if (!ok)
      QMessageBox::warning(this, "导出失败", file.errorString());
  }
  bool selectionOnly() const { return !crossFiles->isChecked() && searchScope->currentIndex() == 1; }
  bool searchPrivateEntries() const {
    return includePrivate->isEnabled() && includePrivate->isChecked();
  }
  void restorePrivateSearch() {
    // Use the starting entry's privacy only until the user chooses a value.
    const QSignalBlocker block(includePrivate);
    const bool initial = includePrivate->isEnabled() && crossFiles->isChecked() &&
                         currentEntryPrivate && currentEntryPrivate();
    includePrivate->setChecked(preferences().value("search/includePrivate", initial).toBool());
  }
  void setPrivateView(bool on) {
    includePrivate->setEnabled(on);
    restorePrivateSearch();
    resetSearchHit();
    includePrivate->setToolTip(on ? "在所选范围内查找和替换时包含私密图鉴、词条及其子项。"
                                  : "请先开启「文件 → 私密视图」。");
    if (!on) {
      // Clear the line edits' undo stacks as well as the last matching path.
      findText->setText({});
      replacement->setText({});
      showLinkLocation({});
    }
  }
  bool searchCurrentEntry() const {
    return !crossFiles->isChecked() || searchPrivateEntries() || !currentEntryPrivate();
  }
  FileResult scanFiles(bool backwards, FileSearch::Target target, std::function<int(Matches, int)> replace = {},
                       std::function<bool()> beginCommit = {}) {
    QScopedValueRollback<bool> guard(searchingFiles, true);
    const auto pattern = searchPattern;
    return searchFiles({pattern, scopeRoot, backwards, searchPrivateEntries(), std::move(replace), target, std::move(beginCommit)});
  }
  void resetSearchHit() {
    atTitle = false;
    freshSearch = true;
    searchNotice->clear();
  }
  void captureScope() {
    resetSearchHit();
    rangeStart = rangeEnd = {};
    scopeRoot.clear();
    if (searchScope->currentIndex() != 1)
      return;
    if (crossFiles->isChecked()) {
      scopeRoot = currentEntryId();
      return;
    }
    const auto c = activeCursor();
    if (!c.hasSelection() || c.hasComplexSelection())
      return;
    // Keep independent live boundaries when the editor selects a hit or
    // replaces either end of the range with a longer or shorter string.
    rangeStart = rangeEnd = c;
    rangeStart.setPosition(c.selectionStart());
    rangeStart.setKeepPositionOnInsert(true);
    rangeEnd.setPosition(c.selectionEnd());
  }
  bool readyToSearch() {
    if (findText->text().isEmpty())
      return false;
    if (selectionOnly() && (rangeStart.isNull() || rangeStart.document() != activeDocument() ||
                            rangeStart.position() >= rangeEnd.position())) {
      captureScope();
      if (rangeStart.isNull()) {
        searchNotice->setText("请先选中一段连续文本");
        return false;
      }
    }
    if (crossFiles->isChecked() && (!currentEntryId || currentEntryId().isEmpty() ||
                                    (searchScope->currentIndex() == 1 && scopeRoot.isEmpty()))) {
      searchNotice->setText("请先选择图鉴或词条");
      return false;
    }
    searchPattern.set(findText->text(), chineseVariants->isChecked(), matchCase->isChecked());
    return true;
  }
  int firstPosition() const { return selectionOnly() ? rangeStart.position() : 0; }
  int lastPosition() const {
    return selectionOnly() ? rangeEnd.position() : activeDocument()->characterCount() - 1;
  }
  struct ReplacementPlan {
    Matches hits;
    struct FormatRun {
      int first;
      std::optional<QTextCharFormat> value;
    };
    QVector<FormatRun> formats;
    std::optional<SourceFormat::Origins> mapped;
  };
  // All potentially interruptible work happens against the original revision.
  // Keep logical offsets and format values only, never a cursor across events.
  template<class Advance>
  bool prepareMatches(ReplacementPlan &plan, const QString &value, Advance advance) {
    const auto &hits = plan.hits;
    auto *doc = activeDocument();
    if (doc == page->document()) {
      for (int i = 0; i < hits.size(); ++i) {
        if (!(i % 128) && !advance(i))
          return false;
        const auto hit = hits[i];
        QTextCursor range(doc);
        range.setPosition(hit.first);
        range.setPosition(hit.end, QTextCursor::KeepAnchor);
        auto format = Formatting::replacementFormat(range);
        if (plan.formats.isEmpty() || plan.formats.constLast().value != format)
          plan.formats.append({i, std::move(format)});
      }
    } else if (const auto *origins = sourceOrigins()) {
      plan.mapped = *origins;
      if (!remapMatches(*plan.mapped, hits, value.size(), advance))
        return false;
    }
    return true;
  }
  // The source mapping is a sorted sequence of surviving runs. Subtract
  // all disjoint matches in one merge instead of rebuilding it per match.
  template<class Advance>
  static bool remapMatches(SourceFormat::Origins &origins, const Matches &hits, int length, Advance advance) {
    // A sparse replacement should not enumerate every surviving style
    // run in the article. Apply the small set from the end in source coordinates.
    if (hits.size() <= 64 || origins.runs.isEmpty()) {
      if (!origins.runs.isEmpty())
        for (auto it = hits.crbegin(); it != hits.crend(); ++it)
          origins.replace(it->first, it->length(), length);
      return true;
    }
    QList<SourceFormat::Origins::Run> result;
    int i = 0, shift = 0, work = 0;
    for (const auto &run : std::as_const(origins.runs)) {
      if (!(work++ % 128) && !advance(i))
        return false;
      int pos = run.start;
      const int end = pos + run.length;
      auto keep = [&](int stop) {
        if (stop > pos)
          result.append({pos + shift, run.original + pos-run.start, stop-pos});
      };
      while (i < hits.size() && hits[i].first < end) {
        if (!(work++ % 128) && !advance(i))
          return false;
        const auto hit = hits[i];
        keep(hit.first);
        pos = qMax(pos, hit.end);
        if (hit.end > end)
          break;
        shift += length - hit.length();
        ++i;
      }
      keep(end);
    }
    origins.runs = std::move(result);
    return true;
  }
  // No event delivery, document scans or style resolution after publication starts.
  int applyMatches(QTextCursor &c, ReplacementPlan &plan, const QString &value) {
    if (plan.hits.isEmpty())
      return 0;
    auto edit = c;
    edit.beginEditBlock();
    int delta = 0, run = -1;
    for (int i = 0; i < plan.hits.size(); ++i) {
      const auto hit = plan.hits[i];
      if (run+1 < plan.formats.size() && plan.formats[run+1].first == i)
        ++run;
      c.setPosition(hit.first + delta);
      c.setPosition(hit.end + delta, QTextCursor::KeepAnchor);
      if (run >= 0 && plan.formats[run].value)
        c.insertText(value, *plan.formats[run].value);
      else
        c.insertText(value);
      delta = c.position() - hit.end;
    }
    edit.endEditBlock();
    if (plan.mapped)
      *sourceOrigins() = std::move(*plan.mapped);
    return plan.hits.size();
  }
  bool planMatches(ReplacementPlan &plan, const QString &value) {
    const int start = firstPosition(), end = lastPosition();
    QPointer<QTextDocument> doc = activeDocument();
    const auto revision = doc->revision();
    const auto pattern = searchPattern;
    std::optional<BatchProgress> progress;
    auto current = [&] {
      return doc && doc == activeDocument() && doc->revision() == revision && !page->isReadOnly() &&
             start == firstPosition() && end == lastPosition();
    };
    auto advance = [&](int pos, bool force = false) {
      if (!progress && (end-start >= 32768 || plan.hits.size() >= 512 ||
                        qint64(plan.hits.size()) * value.size() >= 32768)) {
        progress.emplace(window(), "正在查找替换位置…", 2000, true);
        force = true;
      }
      return (!progress || progress->advance(pos, force)) && current();
    };
    if (!advance(0, true) || !collectMatches(doc, pattern, start, end, plan.hits, [&](int position) {
          return advance(int(qint64(position-start)*1000 / qMax(1, end-start)));
        }))
      return false;
    if (progress)
      progress->setLabel("正在准备替换内容和格式…");
    if (!advance(1000, true))
      return false;
    if (!plan.hits.isEmpty() && !prepareMatches(plan, value, [&](int i) {
          return advance(1000 + int(qint64(i)*999 / plan.hits.size()));
        }))
      return false;
    return (!progress || progress->finish()) && current();
  }
  void find(bool backwards = false, bool replace = false, bool preferTitle = false) {
    if (!readyToSearch() || (replace && page->isReadOnly()))
      return;
    const QString needle = findText->text();
    auto c = activeCursor();
    const bool titles = crossFiles->isChecked() && !replace;
    const bool fromTitle = std::exchange(atTitle, false) && c.position() == 0 && !c.hasSelection();
    const bool first = std::exchange(freshSearch, false);
    const bool here = searchCurrentEntry();
    const auto currentTitle = titles && here ? currentEntryName() : QString();
    const bool matchesTitle = titles && here && searchPattern.contains(currentTitle);
    auto showTitle = [&](const QString &title, QStringList notice, bool changed) {
      atTitle = true;
      setActiveCursor(QTextCursor(activeDocument()));
      const bool atlas = currentIsAtlas && currentIsAtlas();
      notice << (changed ? "已切换到：" : atlas ? "当前图鉴：" : "当前词条：") + title
             << (atlas ? "匹配图鉴名" : "匹配词条名");
      searchNotice->setText(notice.join(" · "));
    };
    // A new query can locate an entry without opening every file that
    // happens to mention it. Subsequent navigation follows notebook order.
    if (titles && first && preferTitle) {
      if (matchesTitle)
        return showTitle(currentTitle, {}, false);
      const auto result = scanFiles(false, FileSearch::TitlesOnly);
      if (result.titleHit)
        return showTitle(result.title, result.wrapped ? QStringList{"已回绕到开头"} : QStringList{}, true);
    }
    const bool inside = c.selectionStart() >= firstPosition() && c.selectionEnd() <= lastPosition();
    bool replaced = false;
    if (here && replace && inside && c.hasSelection() && !c.hasComplexSelection() &&
        searchPattern.matches(c.selectedText())) {
      ReplacementPlan plan;
      plan.hits.append({c.selectionStart(), c.selectionEnd()});
      const auto value = replacement->text();
      prepareMatches(plan, value, [](int) { return true; });
      applyMatches(c, plan, value);
      jumpActive(c);
      replaced = true;
    }
    const auto boundary = [&] { return backwards ? lastPosition() : firstPosition(); };
    int start = backwards ? c.selectionStart() : c.selectionEnd();
    if (!inside || (selectionOnly() && c.selectionStart() == firstPosition() &&
                    c.selectionEnd() == lastPosition() && !searchPattern.matches(c.selectedText())))
      start = boundary();
    auto locate = [&](int pos) {
      const auto hit = searchPattern.find(activeDocument(), pos, backwards);
      return !hit.isNull() && hit.selectionStart() >= firstPosition() && hit.selectionEnd() <= lastPosition()
                 ? hit : QTextCursor{};
    };
    auto hit = !here || (backwards && fromTitle) ? QTextCursor{} : locate(start);
    QStringList notice;
    if (replaced)
      notice << "已替换 1 处";
    if (hit.isNull()) {
      // The title is one logical hit immediately before the file's body.
      if (backwards && !fromTitle && matchesTitle)
        return showTitle(currentTitle, notice, false);
      FileResult result;
      if (crossFiles->isChecked())
        result = scanFiles(backwards, titles ? FileSearch::Both : FileSearch::BodyOnly);
      if (result.wrapped || result.title.isEmpty())
        notice << (backwards ? "已回绕到末尾" : "已回绕到开头");
      if (result.skipped)
        notice << QString("跳过 %1 个无法读取的文件").arg(result.skipped);
      if (result.titleHit)
        return showTitle(result.title, notice, true);
      if (result.title.isEmpty() && !backwards && matchesTitle)
        return showTitle(currentTitle, notice, false);
      if (!result.title.isEmpty())
        notice << "已切换到：" + result.title;
      if (here || !result.title.isEmpty())
        hit = locate(boundary());
      if (hit.isNull() && result.title.isEmpty() && matchesTitle)
        return showTitle(currentTitle, notice, false);
      if (hit.isNull())
        notice << "找不到：" + needle;
    }
    if (!hit.isNull()) {
      jumpActive(hit);
    }
    searchNotice->setText(notice.join(" · "));
  }
  void replaceAll() {
    if (!readyToSearch() || page->isReadOnly())
      return;
    resetSearchHit();
    // A modal progress dialog can dispatch pending option/privacy changes.
    // Never use a previously computed plan with a different query or scope.
    auto options = [&] {
      return std::make_tuple(findText->text(), replacement->text(), matchCase->isChecked(),
                             chineseVariants->isChecked(), crossFiles->isChecked(), searchPrivateEntries(),
                             searchScope->currentIndex(), scopeRoot);
    };
    const auto originalOptions = options();
    const auto value = replacement->text();
    QPointer<QTextDocument> origin = activeDocument();
    const int revision = origin->revision();
    ReplacementPlan localPlan;
    if ((searchCurrentEntry() && !planMatches(localPlan, value)) || options() != originalOptions) {
      searchNotice->setText("已取消，未修改内容");
      return;
    }
    int local = 0, position = 0, anchor = 0;
    auto beginCommit = [&] {
      if (!origin || origin != activeDocument() || origin->revision() != revision || page->isReadOnly() ||
          options() != originalOptions)
        return false;
      QTextCursor edit(origin);
      local = applyMatches(edit, localPlan, value);
      position = activeCursor().position();
      anchor = activeCursor().anchor();
      return true;
    };
    FileResult result;
    if (crossFiles->isChecked()) {
      const auto pattern = searchPattern;
      auto replaceHere = [&](Matches hits, int characters) {
        auto *doc = activeDocument();
        if (doc->characterCount() != characters)
          return -1;
        // The imported preview and the locked page must agree at every
        // target, including normalized Markdown and non-breaking spaces.
        QTextBlock block;
        QString text;
        for (const auto &hit : std::as_const(hits)) {
          if (!block.isValid() || hit.first >= block.position()+block.length()) {
            block = doc->findBlock(hit.first);
            text = block.text().replace(QChar::Nbsp, QChar::Space);
          }
          if (!block.isValid() || hit.end >= block.position()+block.length() ||
              !pattern.matches(text.mid(hit.first-block.position(), hit.length())))
            return -1;
        }
        ReplacementPlan plan;
        plan.hits = std::move(hits);
        prepareMatches(plan, value, [](int) { return true; });
        QTextCursor edit(activeDocument());
        return applyMatches(edit, plan, value);
      };
      result = scanFiles(false, FileSearch::BodyOnly, replaceHere, beginCommit);
      if (result.canceled) {
        searchNotice->setText("已取消，未修改内容");
        return;
      }
      const int limit = lastPosition();
      QTextCursor restored(activeDocument());
      restored.setPosition(qMin(anchor, limit));
      restored.setPosition(qMin(position, limit), QTextCursor::KeepAnchor);
      setActiveCursor(restored);
    } else if (!beginCommit()) {
      searchNotice->setText("文档已更改，替换已取消");
      return;
    }
    auto message = QString("已替换 %1 处").arg(local + result.replacements);
    if (crossFiles->isChecked())
      message += QString("，涉及 %1 个文件").arg(result.files + (local > 0));
    if (result.skipped)
      message += QString("，跳过 %1 个只读或无法读取的文件").arg(result.skipped);
    if (result.wrapped)
      message += "（已回绕到开头）";
    searchNotice->setText(message);
  }
  QString searchScopeKey() const {
    return crossFiles->isChecked() ? "search/notebookScope" : "search/localScope";
  }
  QString subtreeScope() const {
    return currentIsAtlas && currentIsAtlas() ? "当前图鉴及其子项" : "当前词条及子词条";
  }
  void restoreSearchScope() {
    const bool cross = crossFiles->isChecked();
    includePrivate->setVisible(cross);
    restorePrivateSearch();
    const QSignalBlocker block(searchScope);
    searchScope->clear();
    searchScope->addItems(cross ? QStringList{"整个日记本", subtreeScope()}
                                : QStringList{"当前文件", "选区"});
    searchScope->setCurrentIndex(preferences().value(searchScopeKey()).toInt() == 1 ? 1 : 0);
  }
  void buildSearch() {
    auto *layout = new QVBoxLayout(search);
    layout->setContentsMargins(3, 2, 3, 4);
    layout->setSpacing(2);
    auto *row = new QHBoxLayout;
    auto *options = new QHBoxLayout;
    layout->addLayout(row);
    layout->addLayout(options);
    findText->setPlaceholderText("查找");
    replacement->setPlaceholderText("替换为");
    row->addWidget(findText);
    row->addWidget(replacement);
    options->addWidget(matchCase);
    chineseVariants->setToolTip("简体字和繁体字都能匹配，替换内容按输入原样写入。");
    options->addWidget(chineseVariants);
    crossFiles->setToolTip("查找图鉴名、词条名和正文，替换仅作用于正文。全部替换会跳过只读文件。");
    options->addWidget(crossFiles);
    options->addWidget(includePrivate);
    options->addWidget(new QLabel("范围："));
    options->addWidget(searchScope);
    searchScope->setObjectName("searchScope");
    searchScope->setSizeAdjustPolicy(QComboBox::AdjustToContents);
    searchNotice->setObjectName("searchNotice");
    searchNotice->setTextFormat(Qt::PlainText);
    searchNotice->setWordWrap(true);
    searchNotice->setSizePolicy(QSizePolicy::Ignored, QSizePolicy::Preferred);
    options->addWidget(searchNotice, 1);
    connect(crossFiles, &QCheckBox::toggled, this, [this](bool on) {
      preferences().setValue("search/crossFiles", on);
      restoreSearchScope();
      captureScope();
    });
    connect(searchScope, &QComboBox::currentIndexChanged, this, [this](int index) {
      preferences().setValue(searchScopeKey(), index);
      captureScope();
    });
    connect(findText, &QLineEdit::textChanged, this, &Office::resetSearchHit);
    auto remember = [this](QCheckBox *box, const QString &key) {
      connect(box, &QCheckBox::toggled, this, [this, key](bool on) {
        preferences().setValue(key, on);
        resetSearchHit();
      });
    };
    remember(matchCase, "search/matchCase");
    remember(chineseVariants, "search/chineseVariants");
    remember(includePrivate, "search/includePrivate");
    auto button = [&](QString name, auto fn) {
      auto *b = new QPushButton(name);
      row->addWidget(b);
      connect(b, &QPushButton::clicked, this, fn);
      return b;
    };
    const auto searchNow = [this] { find(false, false, true); };
    connect(findText, &QLineEdit::returnPressed, this, searchNow);
    auto *previous = new QShortcut(findText);
    previous->setKeys({QKeySequence("Shift+Return"), QKeySequence("Shift+Enter")});
    previous->setContext(Qt::WidgetShortcut);
    connect(previous, &QShortcut::activated, this, [this] { find(true); });
    auto *dismiss = new QShortcut(QKeySequence(Qt::Key_Escape), search);
    dismiss->setContext(Qt::WidgetWithChildrenShortcut);
    connect(dismiss, &QShortcut::activated, this, &Office::closeSearch);
    button("查找", searchNow)->setToolTip("跨文件时优先查找图鉴名和词条名（回车）");
    button("上一个", [this] { find(true); });
    button("下一个", [this] { find(); });
    replaceControls << replacement << button("替换", [this] { find(false, true); })
                    << button("全部替换", [this] { replaceAll(); });
    button("关闭", &Office::closeSearch);
    search->hide();
  }
  bool closeSearch() {
    if (search->isHidden())
      return false;
    search->hide();
    rangeStart = rangeEnd = {};
    scopeRoot.clear();
    if (focusActive)
      focusActive();
    else
      page->setFocus();
    return true;
  }
  bool crossFileSearchOpen() const { return !search->isHidden() && crossFiles->isChecked(); }
  void resetSearchTarget(bool newFile = true, bool opening = false) {
    if (searchingFiles || search->isHidden())
      return;
    resetSearchHit();
    const bool available = currentEntryId && !currentEntryId().isEmpty();
    const bool changed = available != crossFiles->isEnabled();
    crossFiles->setEnabled(available);
    if (opening || changed) {
      // A standalone file or temporary page cannot change the notebook preference.
      const QSignalBlocker block(crossFiles);
      crossFiles->setChecked(available && preferences().value("search/crossFiles", false).toBool());
      restoreSearchScope();
    } else if (newFile && crossFiles->isChecked()) {
      searchScope->setItemText(1, subtreeScope());
      restorePrivateSearch();
    }
    if (newFile || changed || !crossFiles->isChecked())
      captureScope();
  }
  void toggleSearch(bool replace) {
    if (replace && !replacement->isEnabled())
      return;
    if (!search->isHidden() && replaceMode == replace) {
      closeSearch();
      return;
    }
    replaceMode = replace;
    if (search->isHidden()) {
      search->show();
      const QSignalBlocker blockCase(matchCase), blockVariants(chineseVariants);
      matchCase->setChecked(preferences().value("search/matchCase", false).toBool());
      chineseVariants->setChecked(preferences().value("search/chineseVariants", true).toBool());
      resetSearchTarget(true, true);
      QTextCursor c = activeCursor ? activeCursor() : page->textCursor();
      if (c.hasSelection() && !selectionOnly())
        findText->setText(c.selectedText());
    }
    auto *field = replace && !findText->text().isEmpty() ? replacement : findText;
    field->setFocus();
    field->selectAll();
  }
  bool canCopyFormat() const {
    const auto c = page->textCursor();
    if (!c.hasSelection())
      return !Markdown::code(c.block()) && Markdown::supportsScriptFont(c.charFormat());
    return !c.hasComplexSelection() && !(blockSummary.selected(c).any & Logical::Summary::Unsupported);
  }
  void syncPainter() {
    if (!copyFormat || !painter)
      return;
    const bool allowed = !plainEditing && canCopyFormat();
    copyFormat->setEnabled(allowed);
    painter->setEnabled(!page->isReadOnly() && (allowed || (!plainEditing && paintAction == painter)));
    // Temporary loss of formatting access suspends a locked tool. Its lifetime
    // belongs to this window, not to the selection or the current view.
    const bool active = paintingSelection();
    cancelPaint->setEnabled(active && !editingReading());
    paintIndicator->setVisible(active);
    painter->setChecked(active && paintAction == painter);
    for (auto *button : painterButtons) {
      button->setEnabled(painter->isEnabled());
      button->setChecked(painter->isChecked());
    }
  }
  void setPainter(QAction *action, bool locked = false) {
    paintAction = action;
    painterLocked = locked;
    if (action) {
      paintIndicator->setText(action->text());
      paintIndicator->setIcon(action->icon());
      paintIndicator->setToolTip(action->text() + (locked ? "（连续）" : "（单次）") + "，点击或按 Esc 退出");
      page->setFocus();
    }
    syncPainter();
  }
  void applyPainterSelection() {
    if (!paintingSelection() || !page->textCursor().hasSelection())
      return;
    if (paintAction == painter)
      applyBrush();
    else
      paintAction->trigger();
    if (!painterLocked)
      setPainter(nullptr);
  }
  bool captureBrush() {
    if (plainEditing || !canCopyFormat())
      return false;
    auto cursor = page->textCursor();
    cursor.setPosition(cursor.selectionStart());
    const auto block = cursor.blockFormat();
    const auto *list = cursor.currentList();
    const auto source = Markdown::textFormat(page->currentCharFormat());
    if (!Markdown::supportsScriptFont(source))
      return false;
    markdownBrush = markdownModeAction->isChecked();
    brushList = list ? list->format().style() : QTextListFormat::ListStyleUndefined;
    brushIndent = list ? list->format().indent() : 1;
    brushQuote = block.intProperty(QTextFormat::BlockQuoteLevel);
    brushHeading = block.headingLevel();
    // Only transfer text styling. Never copy object identity, links, table
    // markers, syntax metadata or transient display measurements.
    brush = QTextCharFormat();
    brush.setFontWeight(source.fontWeight() >= QFont::Bold ? QFont::Bold : QFont::Normal);
    brush.setFontItalic(source.fontItalic());
    brush.setFontStrikeOut(source.fontStrikeOut());
    if (markdownBrush)
      return true;
    if (!FontMeta::hasQueue(source) && !FontMeta::usesFallback(source))
      brush.setFontFamilies(source.fontFamilies().toStringList());
    for (int key : QList<int>{QTextFormat::TextUnderlineStyle, QTextFormat::TextUnderlineColor,
                              QTextFormat::TextVerticalAlignment, QTextFormat::ForegroundBrush,
                              QTextFormat::BackgroundBrush,
                              FontMeta::Queue, FontMeta::English, FontMeta::MissingFamilies,
                              WebMeta::LocalColors})
      if (source.hasProperty(key))
        brush.setProperty(key, source.property(key));
    if (source.isAnchor()) {
      brush.clearForeground();
      brush.clearProperty(QTextFormat::TextUnderlineColor);
      brush.clearProperty(WebMeta::LocalColors);
    }
    brushPoints = Prose::Style(source).points(0);
    return true;
  }
  void applyMarkdownBrush(QTextCursor edit) {
    if (canCopyFormat() && !edit.currentTable() && !Formatting::protectedBlocks(edit)) {
      if (brushHeading)
        paintHeading(brushHeading);
      if (brushList != QTextListFormat::ListStyleUndefined) {
        QTextListFormat list;
        list.setStyle(brushList);
        list.setIndent(brushIndent);
        if (edit.hasSelection()) {
          const int end = edit.selectionEnd();
          edit.setPosition(edit.selectionStart());
          edit.setPosition(end - 1, QTextCursor::KeepAnchor);
        }
        edit.createList(list);
      }
      if (brushQuote) {
        QTextBlockFormat quote;
        quote.setProperty(QTextFormat::BlockQuoteLevel, brushQuote);
        quote.setProperty(LayoutMeta::BaseLeft, 30.0 * brushQuote);
        quote.setLeftMargin(30.0 * brushQuote);
        edit.mergeBlockFormat(quote);
      }
    }
    formatting->changeText([this](QTextCharFormat &target) {
      target.setFontWeight(brush.fontWeight());
      target.setFontItalic(brush.fontItalic());
      target.setFontStrikeOut(brush.fontStrikeOut());
    });
  }
  void applyBrush() {
    if (plainEditing || brush.isEmpty() || page->isReadOnly())
      return;
    auto edit = page->textCursor();
    if (markdownBrush || markdownModeAction->isChecked()) {
      edit.beginEditBlock();
      applyMarkdownBrush(edit);
      edit.endEditBlock();
      if (reflowPage)
        reflowPage();
      return;
    }
    const auto zoom = ZoomMeta::factor(page->document());
    const auto points = brushPoints * zoom;
    auto style = brush;
    if (brushPoints > 0)
      ZoomMeta::setDisplayPointSize(style, points, zoom);
    else
      Formatting::defaultTextSize(style, page->document(), edit.blockFormat().headingLevel());
    edit.beginEditBlock();
    if (edit.hasSelection() || Markdown::code(edit.block()) ||
        edit.charFormat().fontFixedPitch() || FormulaMeta::isFormula(edit.charFormat()))
      formatting->changeCodeFontSizes({}, brushPoints);
    if (edit.hasSelection() || canCopyFormat())
      formatting->changeText([&](QTextCharFormat &f) {
        auto painted = style;
        for (int key : {Ruby::Reading, Ruby::Group, Ruby::Style, Ruby::Generated})
          if (f.hasProperty(key))
            painted.setProperty(key, f.property(key));
        f = painted;
      });
    edit.endEditBlock();
    if (reflowPage)
      reflowPage();
  }
  bool canFormatBody() const { return !plainEditing && !page->isReadOnly(); }
  void updateAlignments(bool pure) {
    const bool inTable = page->textCursor().currentTable() != nullptr;
    const bool global = !plainEditing && (pure || page->isReadOnly());
    for (auto *a : alignments->actions()) {
      const auto alignment = a->data().toInt();
      const bool bodyChoice = alignment == Qt::AlignLeft || alignment == Qt::AlignJustify;
      a->setEnabled((global && bodyChoice) || (canFormatBody() && (!pure || inTable)));
      a->setToolTip(!bodyChoice ? a->text() : a->text() +
                    (global ? "（设置正文默认对齐）" : "（右键设置为默认）"));
    }
  }
  void sync() {
    syncPainter();
    if (insertTable)
      insertTable->setEnabled(canFormatBody() && !page->textCursor().currentTable());
    const bool pure = markdownModeAction && markdownModeAction->isChecked();
    const auto selection = blockSummary.selected(page->textCursor());
    const bool code = page->textCursor().hasSelection()
        ? (selection.any & (Logical::Summary::Fence | Logical::Summary::Inline)) &&
          !(selection.any & Logical::Summary::NonCode)
        : formatting->codeOnly();
    updateAlignments(pure);
    const bool global = useDefaults() && !plainEditing;
    if (showingCodeFonts != (!useDefaults() && code))
      fillFonts();
    const bool allowFont = global || (canFormatBody() && !pure);
    family->setToolTip(global ? "字体（全局默认值）" : "字体");
    size->setToolTip(global ? "字号（全局默认值）" : "字号");
    family->setEnabled(allowFont);
    size->setEnabled(allowFont);
    if (editingReading()) {
      const auto css = readingStyle();
      const auto &face = readingFace();
      const auto font = face.font;
      family->present(face.displayName, face.inherited);
      size->present(formatFontSizeValue(font.pointSizeF() / ZoomMeta::factor(page->document())),
                    !css.contains("font-size", Qt::CaseInsensitive));
      family->setToolTip("注音字体");
      size->setToolTip("注音字号");
      lineSpacing->setEnabled(false);
      return;
    }
    auto c = page->textCursor();
    const bool globalSpacing = global || pure;
    const bool spacingEnabled = !plainEditing && !c.isNull() &&
        (globalSpacing || c.hasSelection() || (!Markdown::standaloneFormula(c.block()) &&
                                              !Markdown::horizontalRule(c.block())));
    lineSpacing->setEnabled(spacingEnabled);
    lineSpacing->setToolTip(globalSpacing ? "行距（全局默认值）" : "行距（当前段落或选中段落）");
    if (spacingEnabled) {
      const auto b = page->document()->findBlock(c.selectionStart());
      const double spacing = globalSpacing || !LayoutMeta::localLineSpacing(b.blockFormat())
                                 ? defaultLineSpacing() : LayoutMeta::logicalSpacing(b.blockFormat()).lineHeight();
      const bool inherit = globalSpacing ? paragraphDefault().isEmpty() : !LayoutMeta::localLineSpacing(b.blockFormat());
      lineSpacing->present(Markdown::lineHeightText(spacing > 0 ? spacing : defaultLineSpacing()) + "%", inherit);
    }
    auto f = page->currentCharFormat();
    auto *doc = page->document();
    bool hasText = false, colored = true, highlighted = true, inlineCode = false;
    auto sampleColors = [&](const QTextCharFormat &format) {
      const auto text = Markdown::textFormat(format);
      if (Markdown::special(text) && !Markdown::inlineObject(text))
        return;
      inlineCode = text.fontFixedPitch();
      hasText = !inlineCode;
      colored &= text.foreground().style() != Qt::NoBrush && text.foreground().color().alpha() > 0;
      highlighted &= text.background().style() != Qt::NoBrush && text.background().color().alpha() > 0;
    };
    if (!c.hasSelection() && !Markdown::code(c.block()))
      sampleColors(f);
    auto familyDisplay = [&](const QTextCharFormat &format) {
      if (format.fontFixedPitch())
        return MonoMeta::family(format, codeFontFamily());
      if (format.hasProperty(FontMeta::MissingFamilies))
        return format.property(FontMeta::MissingFamilies).toStringList().join(",");
      if (FontMeta::hasQueue(format) || FontMeta::inheritedFamily(format))
        return ScriptFonts::defaults(defaultFont()).forFormat(format).displayName();
      const QStringList families = format.fontFamilies().toStringList();
      return families.isEmpty() ? defaultFont().families().join(",") : families.join(",");
    };
    auto inheritedSize = [](const QTextCharFormat &format) {
      return format.boolProperty(FontMeta::AutoSize) || (!FormulaMeta::isFormula(format) &&
             !format.hasProperty(MonoMeta::BasePointSize) && !format.hasProperty(QTextFormat::FontPixelSize) &&
             ZoomMeta::basePointSize(format) <= 0);
    };
    auto sizes = selection;
    const bool selected = !global && c.hasSelection();
    if (selected) {
      hasText = selection.any & Logical::Summary::ColorText;
      inlineCode = selection.any & Logical::Summary::Inline;
      colored = selection.every & Logical::Summary::Colored;
      highlighted = selection.every & Logical::Summary::Highlighted;
      if (sizes.any & Logical::Summary::DefaultSize)
        sizes.size(Prose::Style::defaultPoints(doc) * guidanceHeadingScale(c.blockFormat().headingLevel()));
    }
    const bool allSizesInherited = !(sizes.any & Logical::Summary::Explicit);
    const bool mixedSizes = qRound64(sizes.minSize * 10) != qRound64(sizes.maxSize * 10);
    const bool colorAllowed = !plainEditing && !pure;
    fontColorAction->setChecked(colorAllowed && hasText && colored);
    highlightAction->setChecked(colorAllowed && (hasText || inlineCode) && highlighted);
    if (!family->hasFocus()) {
      const auto input = f.isImageFormat() && !c.hasSelection() ? Formatting::textInputFormat(page) : f;
      const auto *sample = !c.hasSelection() ? &input :
          selected && selection.face && !(selection.any & Logical::Summary::MixedFamily)
              ? &*selection.face : nullptr;
      const auto display = global ? ScriptFonts::defaults(defaultFont()).displayName() :
                           sample ? familyDisplay(*sample) : QString();
      auto *field = static_cast<ElidedLineEdit *>(family->lineEdit());
      field->missingFamily = !global && sample && sample->hasProperty(FontMeta::MissingFamilies) ? display : QString();
      family->present(display, global ? !preferences().contains("fontQueue") && !preferences().contains("font") :
                                      sample && FontMeta::inheritedFamily(*sample));
    }
    if (!size->hasFocus()) {
      if (global) {
        size->present(formatFontSizeValue(defaultPointSize()), !preferences().contains("fontSize"));
      } else if (selected && mixedSizes) {
        size->present(formatFontSizeValue(sizes.minSize) + "+", false);
      } else {
        double shownSize =
            selected && sizes.minSize > 0
                ? sizes.minSize
                : formatting->logicalSize(f);
        if (shownSize <= 0.1)
          shownSize = defaultPointSize();
        size->present(formatFontSizeValue(shownSize), c.hasSelection() ? allSizesInherited : inheritedSize(f));
      }
    }
    if (!styles->selecting())
      styles->setCurrentIndex(c.blockFormat().headingLevel());
    if (zhIndent)
      zhIndent->setChecked(
          !Markdown::code(c.block()) &&
          c.blockFormat().intProperty(BlockMeta::ChineseIndent));
    // In Markdown and read-only views these buttons change the default.
    // Moving the caret to a heading or code fence must not change the indicator.
    Qt::Alignment currentAlignment = plainEditing ? Qt::AlignLeft : page->alignment();
    if (global)
      currentAlignment = preferences().value("paragraph/justify", true).toBool() ? Qt::AlignJustify : Qt::AlignLeft;
    for (auto *a : alignments->actions())
      a->setChecked(
          currentAlignment.testFlag(Qt::AlignmentFlag(a->data().toInt())));
    syncStatus();
  }
  // Count logical UTF-16 units, like the status bar. Whole paragraphs use
  // the existing rank summaries. Only the two partial edges need text.
  QString statistics(const QTextCursor &cursor) const {
    if (cursor.isNull()) return {};
    const auto *doc = cursor.document();
    const bool selected = cursor.hasSelection();
    const int a = selected ? cursor.selectionStart() : 0;
    const int z = selected ? cursor.selectionEnd() : doc->characterCount()-1;
    int chars = z-a, visible = 0, paragraphs = 0;
    DocumentProgress::Scope progress("正在统计字数…", chars, window());
    auto count = [&](const QTextBlock &block, Logical::Span span) {
      const auto range = Logical::BlockSlice::of(span, block.position(), block.length()).text;
      if (range.empty()) return;
      const auto text = block.text();
      for (auto c : QStringView(text).sliced(range.first-block.position(), range.length()))
        visible += !c.isSpace();
    };
    if (cursor.hasComplexSelection()) {
      chars = 0;
      Logical::Selection(cursor).visit([&](const QTextBlock &block, Logical::BlockSlice part) {
        count(block, part.text);
        chars += part.text.length() + int(paragraphs > 0);
        if (!(++paragraphs % 128)) progress.set(chars);
      });
    } else {
      const auto first = doc->findBlock(a), last = doc->findBlock(z);
      paragraphs = last.blockNumber()-first.blockNumber()+1;
      const int start = first.blockNumber()+int(a != first.position());
      const int end = last.blockNumber()+int(z == last.position()+last.length()-1);
      if (start > first.blockNumber()) count(first, {a,z});
      if (end == last.blockNumber() && (first != last || start == first.blockNumber()))
        count(last, {a,z});
      if (start < end) {
        std::optional<int> total;
        if (blockSummary.current(doc)) total = blockSummary.nonSpace(start, end);
        else if (sourceNonSpace) total = sourceNonSpace(doc, start, end);
        if (total) visible += *total;
        else {
          for (auto b = doc->findBlockByNumber(start); b.isValid() && b.blockNumber() < end; b = b.next()) {
            count(b, {a,z});
            if (!(b.blockNumber() % 128)) progress.set(b.position()-a);
          }
        }
      }
    }
    progress.set(z-a);
    return (selected ? QStringLiteral("选区\n") : QStringLiteral("全文\n")) +
           QString("字符：%1\n不计空白：%2\n段落：%3").arg(chars).arg(visible).arg(paragraphs);
  }
  void syncStatus() {
    const auto c = activeCursor ? activeCursor() : page->textCursor();
    if (c.isNull())
      return;
    auto text = QString("  第 %1/%2 段    第 %3 列    ")
                         .arg(c.blockNumber() + 1)
                         .arg(c.document()->blockCount())
                         .arg(c.positionInBlock() + 1);
    countStart = text.size();
    text += QString("%1 字符").arg(c.document()->characterCount() - 1);
    if (c.hasSelection())
      text += QString("    已选 %1 字符").arg(c.selectionEnd() - c.selectionStart());
    countEnd = text.size();
    if (!linkLocation.isEmpty())
      text += "    " + linkLocation;
    status->setText(text);
  }
  void goToPosition() {
    const auto cursor = activeCursor();
    if (cursor.isNull())
      return;
    QPointer<QTextDocument> doc = cursor.document();
    QDialog dialog(this);
    dialog.setWindowTitle("定位");
    QFormLayout form(&dialog);
    QSpinBox paragraph, column;
    paragraph.setObjectName("goToParagraph");
    column.setObjectName("goToColumn");
    paragraph.setRange(1, doc->blockCount());
    paragraph.setValue(cursor.blockNumber() + 1);
    auto updateColumn = [&] {
      if (doc)
        column.setRange(1, qMax(1, doc->findBlockByNumber(paragraph.value() - 1).length()));
    };
    updateColumn();
    column.setValue(cursor.positionInBlock() + 1);
    connect(&paragraph, &QSpinBox::valueChanged, &dialog, updateColumn);
    form.addRow("段落", &paragraph);
    form.addRow("列", &column);
    QDialogButtonBox buttons(QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
    buttons.button(QDialogButtonBox::Ok)->setText("跳转");
    connect(&buttons, &QDialogButtonBox::accepted, &dialog, &QDialog::accept);
    connect(&buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
    form.addRow(&buttons);
    paragraph.selectAll();
    if (dialog.exec() != QDialog::Accepted || !doc || doc != activeDocument())
      return;
    const auto target = doc->findBlockByNumber(paragraph.value() - 1);
    if (!target.isValid())
      return;
    QTextCursor destination(target);
    destination.setPosition(target.position() + qMin(column.value(), target.length()) - 1);
    jumpActive(destination);
    focusActive();
  }

public:
  void refreshCursorStatus() { syncStatus(); }
  void showLinkLocation(const QString &location) {
    if (linkLocation == location)
      return;
    linkLocation = location;
    syncStatus();
  }
  // The window supplies notebook operations; the menu owns their order.
  struct FileActions {
    QMenu *mounts;
    QAction *resolveConflict;
    QAction *newMarkdown, *newDraft, *newEntry, *openFolder, *revealCurrent, *recent, *save, *saveAll, *saveAs, *readOnly, *privateView;
    QAction *recovery, *autoSave, *interval, *rollback;
    QAction *importHtml, *importUrl, *importEpub, *importArchive;
    QAction *exportEpub, *exportArchive, *portable, *history, *batchSearch, *verify;
  } files{};
  std::function<void()> openMarkdownFile, newMarkdownFile, resetLayout, reflowPage;
  std::function<bool(const QString &)> canOpenDocument;
  std::function<void(int)> setMarginPreset;
  std::function<void()> editMarginPresets, openFontOptions,
      configureUndoLimit, configureRedoLimit;
  std::function<void(bool, bool)> setPureMarkdown;
  std::function<QString(bool)> exportText;
  std::function<void(bool)> setGrammarCheck;
  void resetGrammarCheck() {
    QSignalBlocker block(grammarAction);
    grammarAction->setChecked(grammarAvailable && !page->isReadOnly() && preferences().value("grammarCheck", false).toBool());
    setGrammarCheck(grammarAction->isChecked());
  }
  std::function<void(bool)> jumpGrammarIssue;
  std::function<void()> rebuildGrammar, manageGrammar;
  std::function<void(QMenu &)> grammarSelectionActions;
  void expandGrammar(bool expanded) {
    for (auto *button : {grammarPrevious, grammarNext, grammarCollapse})
      button->setVisible(expanded);
  }
  void showGrammarFailure(const QString &reason) {
    showGrammarCount(0, "语法检查：失败");
    grammarStatus->setToolTip(reason + QStringLiteral("。点击重试"));
    grammarOff = true;
  }
  void showGrammarCount(int count, const QString &status = {}) {
    grammarOff = count < 0;
    if (grammarOff)
      expandGrammar(false);
    grammarPrevious->setEnabled(count > 0);
    grammarNext->setEnabled(count > 0);
    grammarStatus->setText(grammarOff ? QStringLiteral("语法检查：关") :
                           status.isEmpty() ? QString("语法检查：%1 处").arg(count) : status);
    grammarStatus->setToolTip(grammarOff ? (grammarAvailable ? "点击开启语法检查" : "") :
                                         "检查当前视口及附近段落。点击跳到下一处，右键设置语法检查");
  }
  std::function<QTextDocument *()> activeDocument;
  std::function<QTextCursor()> activeCursor;
  std::function<std::optional<int>(const QTextDocument *, int, int)> sourceNonSpace;
  std::function<void(const QTextCursor &)> setActiveCursor, jumpActive;
  std::function<void()> focusActive, selectAllActive;
  std::function<void(bool)> setPlainEditing;
  std::function<void(const QString &, const QString &)> insertCodeBlock;
  std::function<void(bool)> setFitLargeImages, setFitLargeTables, setSourceNumbers;
  std::function<void()> toggleSourceWrap;
  std::function<void()> cutSelection;
  std::function<void(std::optional<bool>)> copySelection;
  std::function<void(PasteMode)> pasteSelection;
  std::function<bool(const QString &)> chooseDataLocation;
  std::function<void(bool)> blockCursor;
  QAction *readingAction = nullptr, *autoReadingAction = nullptr;
  QMenu *readingLanguage = nullptr;
  QWidget *readingInput = nullptr;
  std::function<const Ruby::ReadingFace &()> readingFace;
  std::function<QString()> readingStyle;
  std::function<void(const QString &, const QString &)> setReadingStyle;
  bool editingReading() const { return readingInput && !readingInput->isHidden(); }
  QAction *navAction = nullptr;
  QAction *dictionaryAction = nullptr;
  QAction *convertAll = nullptr;
  QAction *wrapAction = nullptr;
  QAction *overwriteAction = nullptr;
  bool paintingSelection() const {
    return paintAction && canFormatBody() && paintAction->isEnabled();
  }
  QToolButton *painterModeButton() const { return paintIndicator; }
  QMenuBar *menuWidget() const { return menus; }
  void disableHtml(bool disabled) {
    markdownModeAction->setEnabled(!disabled);
    markdownModeButton->setEnabled(!disabled);
  }
  void setPureMarkdownMode(bool on, bool userChoice = false) {
    if (markdownModeAction) {
      QSignalBlocker block(markdownModeAction);
      markdownModeAction->setChecked(on);
    }
    if (markdownModeButton)
      markdownModeButton->setText(on ? "Markdown" : "默认视图");
    updatePureMarkdownUi(on);
    if (setPureMarkdown)
      setPureMarkdown(on, userChoice);
  }
  QList<FlowToolBar *> toolbars() const {
    return {standard, extraBar, zoomBar, formatBar};
  }
  ContextToolBar *formulaToolbar() const { return formulaBar; }
  void syncToolbarChecks() {
    for (auto it = visibilityChecks.begin(); it != visibilityChecks.end(); ++it) {
      QSignalBlocker block(it.value());
      const bool shown = !it.key()->isHidden();
      it.value()->setChecked(shown);
      preferences().setValue("bar/" + it.key()->windowTitle(), shown);
    }
  }
  explicit Office(Rendering::BodyEdit *p, Formatting *f) : page(p), formatting(f) {
    family->installEventFilter(this);
    family->beforeOpen = [this] {
      if (recentFontsChanged || pendingCodeFonts)
        fillFonts(true);
    };
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (watched == family && pendingCodeFonts &&
        (event->type() == QEvent::FocusIn || event->type() == QEvent::MouseButtonPress))
      fillFonts(true);
    const auto type = event->type();
    if (watched == status && (type == QEvent::MouseMove || type == QEvent::MouseButtonDblClick)) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      const auto text = status->text();
      const auto metrics = status->fontMetrics();
      const int x = mouse->position().x() - status->contentsRect().left();
      const int start = metrics.horizontalAdvance(text, countStart);
      const bool count = x >= start && x < metrics.horizontalAdvance(text, countEnd);
      if (type == QEvent::MouseMove) {
        status->setToolTip(count ? "双击打开字数统计" : x < start ? "双击定位到段落和列（Ctrl+G）" : "");
      } else if (mouse->button() == Qt::LeftButton) {
        if (count) {
          wordCountAction->trigger();
          return true;
        }
        if (x >= 0 && x < start) {
          goToPosition();
          return true;
        }
      }
    }
    if (type == QEvent::MouseButtonPress || type == QEvent::MouseButtonDblClick) {
      auto *mouse = static_cast<QMouseEvent *>(event);
      if (mouse->button() != Qt::LeftButton)
        return false;
      if (paintButtons.contains(watched)) {
        auto *button = static_cast<QToolButton *>(watched);
        auto *action = button->defaultAction();
        if (button->menu()) {
          QStyleOptionToolButton option;
          option.initFrom(button);
          option.features = QStyleOptionToolButton::MenuButtonPopup;
          if (button->style()->subControlRect(QStyle::CC_ToolButton, &option,
                QStyle::SC_ToolButtonMenu, button).contains(mouse->position().toPoint()))
            return false;
        }
        if (type == QEvent::MouseButtonDblClick && action->isEnabled() && !plainEditing && !page->isReadOnly()) {
          // The first click already toggled the pending typing format. A
          // double-click should only arm the brush, even if Esc follows it.
          if (firstPaintClick == button && !page->textCursor().hasSelection())
            page->setCurrentCharFormat(typingBeforeClick);
          firstPaintClick.clear();
          setPainter(action, true);
          return true;
        }
        if (paintAction == action) {
          firstPaintClick.clear();
          setPainter(nullptr);
          return true;
        }
        firstPaintClick = page->textCursor().hasSelection() ? nullptr : button;
        typingBeforeClick = page->currentCharFormat();
      }
    }
    return QWidget::eventFilter(watched, event);
  }
  void updatePureMarkdownUi(bool on) {
    for (QAction *action : pureDisabledActions)
      if (action)
        action->setEnabled(!on && canFormatBody());
    if ((on || page->isReadOnly()) && !plainEditing)
      for (auto *action : viewFormatActions)
        action->setEnabled(true);
    if (paintAction && !painterLocked && !paintingSelection())
      setPainter(nullptr);
    sync();
  }
  void updateWriteAccess() {
    const bool writable = !page->isReadOnly();
    for (auto *action : writeActions)
      action->setEnabled(writable);
    for (auto *control : replaceControls)
      control->setEnabled(writable);
    setPlainEditing(plainEditing);
  }
  void build(QVBoxLayout *layout, QWidget *sourceControls, FlowToolBar *format, FlowToolBar *extra,
             QToolBar *tables, QToolBar *code, QToolBar *inlineTools,
             QToolButton *mode, FlowToolBar *zoom,
             std::function<void(int)> heading) {
    paintHeading = heading;
    formatBar = format;
    extraBar = extra;
    tableBar = tables;
    codeBar = code;
    inlineBar = inlineTools;
    zoomBar = zoom;
    auto *rows = new QVBoxLayout(this);
    rows->setContentsMargins(0, 0, 0, 0);
    rows->setSpacing(0);
    rows->addWidget(menus);
    menus->setNativeMenuBar(false);
    auto *file = menus->addMenu("文件(&F)"), *edit = menus->addMenu("编辑(&E)");
    auto *view = menus->addMenu("视图(&V)"),
         *insert = menus->addMenu("插入(&I)");
    auto *fmt = menus->addMenu("格式(&O)"), *table = menus->addMenu("表格(&A)");
    auto *tools = menus->addMenu("工具(&T)"), *help = menus->addMenu("帮助(&H)");
    for (auto *bar : QList<QToolBar *>{standard, format, extra, tables, code, inlineTools, zoom}) {
      bar->setIconSize({16, 16});
    }
    standard->setObjectName("standardToolbar");
    extra->setObjectName("insertToolbar");
    zoom->setObjectName("zoomToolbar");
    format->setObjectName("formatToolbar");
    // restoreState searches nested toolbars too. Reusing former dock names
    // would reserve an independent slot as soon as a group becomes visible.
    tables->setObjectName("tableToolGroup");
    code->setObjectName("codeToolGroup");
    inlineTools->setObjectName("inlineToolGroup");
    formulaBar->setObjectName("formulaToolGroup");
    formulaBar->setWindowTitle("公式操作");
    formulaBar->hide();
    zoom->setWindowTitle("缩放");
    tables->setWindowTitle("表格操作");
    code->setWindowTitle("代码块操作");
    inlineTools->setWindowTitle("行内代码操作");
    format->setWindowTitle("格式");
    extra->setWindowTitle("插入与文字效果");
    QHash<QString, QAction *> commands;
    for (auto *bar : {format, extra})
      for (auto *a : bar->actions())
        if (!a->text().isEmpty())
          commands[a->text()] = a;
    files.newEntry = file->addAction(InterfaceIcon::atlas(), "新建图鉴");
    files.mounts = file->addMenu("挂载");
    files.newMarkdown = file->addAction(image("document-new"), "新建 Markdown", this, [this] {
      if (newMarkdownFile)
        newMarkdownFile();
    });
    files.newDraft = file->addAction("在当前窗口新建独立草稿");
    file->addSeparator();
    auto *openMdAction =
        file->addAction(image("document-open"), "打开…", this, [this] {
          if (openMarkdownFile)
            openMarkdownFile();
        });
    openMdAction->setShortcut(QKeySequence::Open);
    files.openFolder = file->addAction("打开文件夹…", QKeySequence("Ctrl+Shift+O"));
    files.revealCurrent = file->addAction("打开文件所在位置");
    files.revealCurrent->setEnabled(false);
    file->addAction("打开日记本…", this, [this] {
      const auto dir = QFileDialog::getExistingDirectory(
          this, "打开日记本（选择空目录可新建）", QFileInfo(dataDirectory()).absolutePath());
      if (!dir.isEmpty() && chooseDataLocation)
        chooseDataLocation(dir);
    });
    files.recent = file->addAction("最近的文件");
    files.privateView = file->addAction("私密视图");
    files.privateView->setCheckable(true);
    files.privateView->setToolTip("在所有窗口显示私密图鉴、词条及其子项，允许查找和导出私密内容。");
    file->addSeparator();
    files.save = file->addAction(image("document-save"), "保存");
    files.resolveConflict = file->addAction("处理文件冲突…");
    files.resolveConflict->setVisible(false);
    files.saveAll = file->addAction("全部保存", QKeySequence("Ctrl+Alt+S"));
    files.saveAs = file->addAction("另存为…", QKeySequence::SaveAs);
    files.readOnly = file->addAction("只读模式");
    files.readOnly->setCheckable(true);
    auto *recovery = file->addMenu("保存与恢复");
    files.recovery = recovery->menuAction();
    files.autoSave = recovery->addAction("自动保存");
    files.autoSave->setCheckable(true);
    files.interval = recovery->addAction("自动保存间隔…");
    recovery->addSeparator();
    files.history = recovery->addAction("当前界面历史版本…");
    files.rollback = recovery->addAction("回滚到启动版本");
    files.verify = recovery->addAction("检查笔记本完整性…");
    file->addSeparator();
    auto *imports = file->addMenu("导入");
    writeActions << imports->addAction(image("document-open"), "插入文档…", this, [this] { openFile(); });
    auto *insertSource = imports->addAction("以源码形式插入");
    insertSource->setCheckable(true);
    insertSource->setChecked(
        preferences().value("insertAsSource", false).toBool());
    connect(insertSource, &QAction::toggled, this, [](bool on) {
      preferences().setValue("insertAsSource", on);
      preferences().sync();
    });
    imports->addSeparator();
    files.importHtml = imports->addAction("导入 HTML…");
    files.importUrl = imports->addAction("从 URL 复制…");
    imports->addSeparator();
    files.importEpub = imports->addAction("导入 EPUB…");
    files.importArchive = imports->addAction("加载压缩包…");
    auto *exportMenu = file->addMenu(image("document-save-as"), "导出为");
    for (QString type : {"md", "txt", "html", "odt", "pdf"})
      exportMenu->addAction(type.toUpper() + "…", this,
                            [this, type] { exportFile(type); });
    files.exportEpub = exportMenu->addAction("EPUB…");
    exportMenu->addSeparator();
    files.exportArchive = exportMenu->addAction("导出总词典压缩包…");
    files.portable = exportMenu->addAction("便携笔记本文件夹…");
    file->addSeparator();
    file->addAction("页面设置…", this,
                    [this] { QPageSetupDialog(&printer(), this).exec(); });
    auto *printAction = file->addAction(image("document-print"), "打印…", this, [this] {
      double scale = 1.0;
      if (QPrintDialog(&printer(), this).exec() != QDialog::Accepted)
        return;
      if (!askScaleDialog("打印比例", "printScale", scale))
        return;
      auto source = sourceForExport ? sourceForExport() : nullptr;
      printPdfScaled(source ? source.get() : page->document(), printer(), scale);
    });
    printAction->setShortcut(QKeySequence::Print);
    auto *previewAction = file->addAction(image("document-print-preview"), "打印预览", this, [this] {
      auto source = sourceForExport ? sourceForExport() : nullptr;
      QPrintPreviewDialog preview(&printer(), this);
      connect(&preview, &QPrintPreviewDialog::paintRequested, &preview,
              [this, &source](QPrinter *device) {
                printPdfScaled(source ? source.get() : page->document(), *device, 1.0);
              });
      preview.exec();
      page->viewport()->update();
    });
    file->addSeparator();
    file->addAction("关闭", this, [this] { window()->close(); });
    edit->addActions({commands["撤销"], commands["重做"]});
    edit->addSeparator();
    auto *cutAction = edit->addAction(image("edit-cut"), "剪切", this, [this] {
      cutSelection ? cutSelection() : page->cut();
    });
    auto *copyAction = edit->addAction(image("edit-copy"), "复制", this, [this] {
      copySelection(std::nullopt);
    });
    auto *pasteAction = edit->addAction(image("edit-paste"), "粘贴", this, [this] {
      pasteSelection(defaultPasteMode());
    });
    writeActions << cutAction << pasteAction;
    auto *clipboard = edit->addMenu("复制与粘贴方式");
    clipboard->addAction("复制（保留格式）", this, [this] { copySelection(true); });
    clipboard->addAction("复制为纯文本", this, [this] { copySelection(false); });
    clipboard->addSeparator();
    writeActions << clipboard->addAction("粘贴（保留格式）", this, [this] {
      pasteSelection(PasteMode::Rich);
    });
    writeActions << clipboard->addAction("粘贴为 Markdown", this, [this] {
      pasteSelection(PasteMode::Markdown);
    });
    writeActions << clipboard->addAction("粘贴为纯文本", this, [this] {
      pasteSelection(PasteMode::Plain);
    });
    clipboard->addSeparator();
    auto addDefaultMenu = [clipboard](bool copy) {
      auto *menu = clipboard->addMenu(copy ? "默认复制方式" : "默认粘贴方式");
      auto *group = new QActionGroup(menu);
      for (auto mode : {PasteMode::Rich, PasteMode::Markdown, PasteMode::Plain}) {
        if (copy && mode == PasteMode::Markdown)
          continue;
        auto *choice = menu->addAction(mode == PasteMode::Rich ? "保留格式" :
                                       mode == PasteMode::Markdown ? "Markdown 格式" : "纯文本");
        choice->setCheckable(true);
        group->addAction(choice);
        auto update = [choice, copy, mode] {
          choice->setChecked(copy ? preferences().value("copyRichByDefault", true).toBool() ==
                                        (mode == PasteMode::Rich)
                                  : defaultPasteMode() == mode);
        };
        update();
        connect(menu, &QMenu::aboutToShow, choice, update);
        connect(choice, &QAction::triggered, menu, [copy, mode] {
          if (copy)
            preferences().setValue("copyRichByDefault", mode == PasteMode::Rich);
          else
            preferences().setValue("pasteMode", mode == PasteMode::Rich ? "rich" :
                                                mode == PasteMode::Markdown ? "markdown" : "plain");
          preferences().sync();
        });
      }
      return menu;
    };
    auto *copyDefault = addDefaultMenu(true);
    auto *pasteDefault = addDefaultMenu(false);
    edit->addAction("全选", this, [this] {
      selectAllActive();
      focusActive();
    });
    edit->addSeparator();
    copyFormat = edit->addAction("复制格式", QKeySequence("Ctrl+Shift+C"), this,
                                 [this] { captureBrush(); });
    writeActions << edit->addAction("粘贴格式", QKeySequence("Ctrl+Shift+V"), this, &Office::applyBrush);
    edit->addSeparator();
    auto *options = new QMenu("编辑选项", edit);
    options->addMenu(copyDefault);
    options->addMenu(pasteDefault);
    auto *copyPasted = options->addAction("粘贴图片复制到素材目录");
    copyPasted->setCheckable(true);
    copyPasted->setChecked(preferences().value("copyPastedImages", true).toBool());
    connect(copyPasted, &QAction::toggled, this, [](bool on) {
      preferences().setValue("copyPastedImages", on);
      preferences().sync();
    });
    options->addSeparator();
    auto *defaultAlignment = options->addMenu("正文默认对齐");
    auto *alignmentGroup = new QActionGroup(defaultAlignment);
    for (bool justify : {true, false}) {
      auto *choice = defaultAlignment->addAction(justify ? "两端对齐(&J)" : "左对齐(&L)");
      choice->setObjectName(justify ? "defaultBodyJustify" : "defaultBodyLeft");
      choice->setCheckable(true);
      alignmentGroup->addAction(choice);
      auto update = [choice, justify] {
        choice->setChecked(preferences().value("paragraph/justify", true).toBool() == justify);
      };
      update();
      connect(defaultAlignment, &QMenu::aboutToShow, choice, update);
      connect(choice, &QAction::triggered, this, [this, justify] {
        setDefaultAlignment(justify);
      });
    }
    auto *ctrlLinks = options->addAction("按住 Ctrl 单击打开超链接");
    ctrlLinks->setToolTip("同时适用于正文和源码中的超链接，以及源码中的图片引用");
    ctrlLinks->setCheckable(true);
    ctrlLinks->setChecked(linksRequireCtrl());
    connect(options, &QMenu::aboutToShow, ctrlLinks, [ctrlLinks] {
      QSignalBlocker guard(ctrlLinks);
      ctrlLinks->setChecked(linksRequireCtrl());
    });
    connect(ctrlLinks, &QAction::toggled, this, [](bool on) {
      preferences().setValue("linksRequireCtrl", on);
      preferences().sync();
    });
    painter = new QAction(image("draw-brush"), "格式刷", fmt);
    painter->setCheckable(true);
    auto *standardPainter = new FormatPainterButton;
    standardPainter->setIcon(image("draw-brush"));
    standardPainter->setCheckable(true);
    standardPainter->setToolTip(painter->text());
    auto *formatPainter = new FormatPainterButton;
    formatPainter->setIcon(image("draw-brush"));
    formatPainter->setCheckable(true);
    formatPainter->setToolTip(painter->text());
    painterButtons = {standardPainter, formatPainter};
    paintIndicator = new QToolButton(this);
    paintIndicator->setObjectName("paintMode");
    paintIndicator->setToolButtonStyle(Qt::ToolButtonTextBesideIcon);
    paintIndicator->setIconSize({16, 16});
    paintIndicator->setAutoRaise(true);
    paintIndicator->setFocusPolicy(Qt::NoFocus);
    paintIndicator->hide();
    cancelPaint = new QShortcut(QKeySequence(Qt::Key_Escape), page);
    cancelPaint->setAutoRepeat(false);
    cancelPaint->setEnabled(false);
    auto stopPainter = [this] { setPainter(nullptr); };
    connect(cancelPaint, &QShortcut::activated, this, stopPainter);
    connect(paintIndicator, &QToolButton::clicked, this, stopPainter);
    auto singlePainter = [this] {
      setPainter(paintAction != painter && captureBrush() ? painter : nullptr);
    };
    auto lockedPainter = [this] {
      if (paintAction == painter || captureBrush())
        setPainter(painter, true);
    };
    connect(painter, &QAction::triggered, this, [singlePainter] { singlePainter(); });
    for (auto *button : {standardPainter, formatPainter}) {
      button->singleClick = singlePainter;
      button->doubleClick = lockedPainter;
    }
    for (QString s : {"撤销", "重做", "链接"}) {
      auto *a = commands[s];
      format->removeAction(a);
      decorate(a, s == "撤销"   ? "edit-undo"
                  : s == "重做" ? "edit-redo"
                                : "insert-link");
    }
    standard->addActions({files.newMarkdown, openMdAction, files.save});
    standard->addSeparator();
    standard->addActions({commands["撤销"], commands["重做"]});
    standard->addSeparator();
    fmt->addSeparator();
    readingAction = fmt->addAction(image("format-ruby"), "注音");
    autoReadingAction = fmt->addAction(image("format-ruby-auto"), "自动注音");
    autoReadingAction->setCheckable(true);
    readingAction->setObjectName("createReading");
    autoReadingAction->setObjectName("automaticReading");
    readingAction->setToolTip("给选中文字注音，点击读音编辑，Tab 切换，Esc 退出");
    autoReadingAction->setToolTip("自动为新输入的汉字注音，Esc 退出");
    auto *scope = new QMenu("注音", this);
    scope->setObjectName("readingOptions");
    auto *categories = scope->addMenu("包含的文字");
    readingLanguage = scope->addMenu("注音语言");
    auto *languages = new QActionGroup(readingLanguage);
    for (const auto &choice : QList<QPair<QString,QString>>{
             {"自动识别", "auto"}, {"中文", "zh"}, {"日语", "ja"}}) {
      auto *a = readingLanguage->addAction(choice.first);
      a->setData(choice.second);
      a->setCheckable(true);
      languages->addAction(a);
      connect(a, &QAction::triggered, this, [a] {
        preferences().setValue("ruby/language", a->data().toString());
        preferences().sync();
      });
    }
    auto syncLanguage = [this] {
      const auto current = preferences().value("ruby/language", "auto").toString();
      for (auto *a : readingLanguage->actions())
        a->setChecked(a->data().toString() == current);
    };
    syncLanguage();
    connect(readingLanguage, &QMenu::aboutToShow, this, syncLanguage);
    for (const auto &item : QList<QPair<QString,int>>{
             {"汉字", Readings::Han}, {"英文", Readings::Latin}, {"数字", Readings::Digit},
             {"符号", Readings::Symbol}, {"平假名", Readings::Hiragana},
             {"片假名", Readings::Katakana}, {"其他文字", Readings::Other}}) {
      auto *a = categories->addAction(item.first);
      a->setCheckable(true);
      auto refresh = [a, bit = item.second] {
        a->setChecked(preferences().value("ruby/categories", int(Readings::Han)).toInt() & bit);
      };
      refresh();
      connect(categories, &QMenu::aboutToShow, a, refresh);
      connect(a, &QAction::triggered, this, [bit = item.second](bool on) {
        const int mask = preferences().value("ruby/categories", int(Readings::Han)).toInt();
        preferences().setValue("ruby/categories", on ? mask | bit : mask & ~bit);
        preferences().sync();
      });
    }
    scope->setTitle("注音选项");
    fmt->addMenu(scope);
    pureDisabledActions << readingAction << autoReadingAction << scope->menuAction();
    buildSearch();
    layout->insertWidget(layout->count() - 1, search);
    options->addSeparator();
    options->addAction("撤销历史次数…", this, [this] {
      if (configureUndoLimit)
        configureUndoLimit();
    });
    options->addAction("重做历史次数…", this, [this] {
      if (configureRedoLimit)
        configureRedoLimit();
    });
    auto *findAction = edit->addAction(image("edit-find"), "查找", this, [this] {
      toggleSearch(false);
    });
    findAction->setShortcut(QKeySequence::Find);
    findAction->setAutoRepeat(false);
    files.batchSearch = edit->addAction("在文件中搜索…", QKeySequence("Ctrl+Shift+F"));
    for (bool backwards : {false, true}) {
      edit->addAction(backwards ? "查找上一个" : "查找下一个",
                      QKeySequence(backwards ? "Shift+F3" : "F3"), this, [this, backwards] {
        if (search->isHidden())
          toggleSearch(false);
        find(backwards);
      });
    }
    auto *replaceAction = edit->addAction(image("edit-find-replace"), "替换", this, [this] {
      toggleSearch(true);
    });
    replaceAction->setShortcut(QKeySequence("Ctrl+H"));
    replaceAction->setAutoRepeat(false);
    writeActions << replaceAction;
    standard->addActions({findAction, replaceAction});
    standard->addSeparator();
    standard->addActions({cutAction, copyAction, pasteAction});
    standard->addWidget(standardPainter);
    standard->addAction(commands["链接"]);
    standard->addSeparator();
    standard->addActions({printAction, previewAction});
    edit->addAction("定位到段落…", QKeySequence("Ctrl+G"), this, &Office::goToPosition);
    edit->addSeparator();
    overwriteAction = edit->addAction("改写模式");
    overwriteAction->setCheckable(true);
    overwriteAction->setShortcut(Qt::Key_Insert);
    overwriteAction->setShortcutContext(Qt::WidgetWithChildrenShortcut);
    overwriteAction->setAutoRepeat(false);
    edit->addMenu(options);
    auto *before = format->actions().first();
    styles->setObjectName("paragraphStyle");
    styles->addItems(
        {"正文", "标题 1", "标题 2", "标题 3", "标题 4", "标题 5", "标题 6"});
    connect(styles, &QComboBox::activated, this, heading);
    family->setObjectName("fontFamily");
    size->setObjectName("fontSize");
    fillFonts();
    connect(qApp, &QGuiApplication::fontDatabaseChanged, this, [this] { fillFonts(); },
            Qt::QueuedConnection);
    family->completer()->setFilterMode(Qt::MatchContains);
    family->completer()->setCompletionMode(QCompleter::PopupCompletion);
    size->addItems({"<默认>", "字体选项…"});
    size->insertSeparator(size->count());
    size->addItems({"8", "9", "10", "10.5", "11", "12", "14", "16", "18", "20",
                    "22", "24", "26", "28", "32", "36", "48", "56", "72"});
    size->setValidator(new FormatNumberValidator(5, 200, size));
    buildLineSpacing();
    // Keep independent toolbar actions so the four fields can still wrap.
    constexpr int fieldSpacing = 2;
    const int nativeGap = format->style()->pixelMetric(QStyle::PM_ToolBarItemSpacing, nullptr, format);
    const int padding = qMax(0, fieldSpacing - nativeGap);
    const int fieldHeight = std::max({styles->sizeHint().height(), family->sizeHint().height(),
                                      size->sizeHint().height(), lineSpacing->sizeHint().height()});
    auto addField = [&](ToolbarComboBox *combo, int width) {
      combo->setFixedSize(width, fieldHeight);
      auto *slot = new QWidget;
      auto *row = new QHBoxLayout(slot);
      row->setContentsMargins(padding / 2, 0, padding - padding / 2, 0);
      row->setSizeConstraint(QLayout::SetFixedSize);
      row->addWidget(combo);
      return format->insertWidget(before, slot);
    };
    addField(styles, qMax(80, styles->fontMetrics().horizontalAdvance("标题 6") + 31));
    viewFormatActions << addField(family, 180)
                      << addField(size, qMax(64, size->fontMetrics().horizontalAdvance("<默认>") + 31))
                      << addField(lineSpacing, qMax(100, lineSpacing->fontMetrics().horizontalAdvance("行距 1000%") + 31));
    for (auto *combo : {family, size}) {
      auto choose = [this, combo](QString chosen) {
        // Finish the editable field before applying the captured row. A
        // focus transition can otherwise restore an older insertion style.
        if (!editingReading())
          page->setFocus();
        if (chosen == "字体选项…") {
          if (openFontOptions)
            openFontOptions();
        } else {
          changeFont(combo == size, chosen);
        }
        if (editingReading())
          readingInput->setFocus();
        else
          page->setFocus();
        sync();
      };
      combo->onChoice(choose);
    }
    for (auto pair :
         QList<QPair<QString, QString>>{{"加粗", "format-text-bold"},
                                        {"斜体", "format-text-italic"},
                                        {"下划线", "format-text-underline"},
                                        {"删除线", "format-text-strikethrough"},
                                        {"无序列表", "format-list-unordered"},
                                        {"有序列表", "format-list-ordered"},
                                        {"清除选中格式", "draw-eraser"},
                                        {"字体和字号", "draw-text"}}) {
      decorate(commands[pair.first], pair.second);
    }
    commands["字体和字号"]->setShortcut(QKeySequence("Ctrl+D"));
    commands["清除选中格式"]->setShortcut(QKeySequence("Ctrl+Space"));
    extra->removeAction(commands["下划线"]);
    format->insertAction(commands["删除线"], commands["下划线"]);
    auto *afterEmphasis = format->insertSeparator(commands["无序列表"]);
    for (const QString &name : {"高亮", "文字颜色", "清除选中格式"}) {
      extra->removeAction(commands[name]);
      format->insertAction(afterEmphasis, commands[name]);
    }
    format->insertWidget(afterEmphasis, formatPainter);
    extra->removeAction(commands["字体和字号"]);
    fmt->addAction(commands["字体和字号"]);
    pureDisabledActions << commands["下划线"]
                        << commands["高亮"] << commands["文字颜色"];
    auto *effects = fmt->addMenu("文字样式");
    effects->addActions({commands["加粗"], commands["斜体"], commands["下划线"], commands["删除线"]});
    effects->addSeparator();
    auto *colors = fmt->addMenu("颜色与高亮");
    for (bool highlight : {true, false}) {
      auto *action = commands[highlight ? "高亮" : "文字颜色"];
      if (!highlight)
        colors->addSeparator();
      colors->addAction(action);
      setupColorButton(action, colors, highlight);
    }
    for (const auto *name : {"高亮", "文字颜色", "清除选中格式", "加粗", "斜体", "下划线", "删除线"}) {
      auto *button = format->widgetForAction(commands[name]);
      paintButtons.insert(button);
      button->installEventFilter(this);
    }
    fmt->addSeparator();
    auto *headings = fmt->addMenu("正文与标题");
    auto *lists = fmt->addMenu("列表与引用");
    lists->addActions({commands["无序列表"], commands["有序列表"],
                       commands["任务列表：待办 / 完成 / 普通列表"], commands["引用"]});
    auto *alignment = fmt->addMenu("对齐方式");
    format->addSeparator();
    for (auto pair : QList<QPair<QString, Qt::AlignmentFlag>>{
             {"左对齐", Qt::AlignLeft},
             {"居中", Qt::AlignHCenter},
             {"右对齐", Qt::AlignRight},
             {"两端对齐", Qt::AlignJustify}}) {
      auto id = QStringList{"left", "center", "right",
                            "fill"}[alignments->actions().size()];
      const QString iconName = "format-justify-" + id;
      auto *a =
          format->addAction(image(iconName), pair.first, this, [this, pair] {
            const auto c = page->textCursor();
            auto *table = c.currentTable();
            int row = -1, rows = -1, col = -1, cols = -1;
            c.selectedTableCells(&row, &rows, &col, &cols);
            const bool pure = markdownModeAction->isChecked();
            if ((pure || page->isReadOnly()) &&
                (pair.second == Qt::AlignLeft || pair.second == Qt::AlignJustify)) {
              setDefaultAlignment(pair.second == Qt::AlignJustify);
              return;
            }
            if (table && (pure || (cols > 0 && row == 0 && rows == table->rows())))
              return alignColumns(pair.second);
            else if (table || c.hasComplexSelection())
              page->setAlignment(pair.second);
            else {
              // An explicit choice can match the current display default.
              // Keep its intent even after the global preference changes.
              auto edit = c;
              edit.beginEditBlock();
              const int end = qMax(c.selectionStart(), c.selectionEnd() - 1);
              for (auto b = c.document()->findBlock(c.selectionStart()); b.isValid() && b.position() <= end;
                   b = b.next()) {
                if (Markdown::code(b))
                  continue;
                auto f = b.blockFormat();
                f.clearProperty(LayoutMeta::ViewAlignment);
                f.setAlignment(pair.second);
                edit.setPosition(b.position());
                edit.setBlockFormat(f);
              }
              edit.endEditBlock();
            }
            if (reflowPage)
              reflowPage();
          });
      a->setCheckable(true);
      a->setData(int(pair.second));
      if (pair.second == Qt::AlignLeft)
        a->setShortcut(QKeySequence("Ctrl+L"));
      else if (pair.second == Qt::AlignHCenter)
        a->setShortcut(QKeySequence("Ctrl+E"));
      else if (pair.second == Qt::AlignRight)
        a->setShortcut(QKeySequence("Ctrl+R"));
      else if (pair.second == Qt::AlignJustify)
        a->setShortcut(QKeySequence("Ctrl+J"));
      alignments->addAction(a);
      alignment->addAction(a);
      if (pair.second == Qt::AlignLeft || pair.second == Qt::AlignJustify) {
        auto *button = format->widgetForAction(a);
        auto *menu = new QMenu(button);
        menu->addAction("设置为默认", this, [this, justify = pair.second == Qt::AlignJustify] {
          setDefaultAlignment(justify);
        });
        button->setContextMenuPolicy(Qt::CustomContextMenu);
        connect(button, &QWidget::customContextMenuRequested, menu, [button, menu](QPoint pos) {
          menu->popup(button->mapToGlobal(pos));
        });
      }
    }
    auto *indentation = fmt->addMenu("缩进");
    for (int delta : {-1, 1}) {
      const QString iconName = delta > 0 ? "format-indent-more" : "format-indent-less";
      auto *a = format->addAction(
          image(iconName),
          delta > 0 ? "增加缩进" : "减少缩进", this, [this, delta] {
            auto c = page->textCursor();
            if (Formatting::protectedBlocks(c))
              return;
            QTextBlockFormat b;
            b.setIndent(qMax(0, c.blockFormat().indent() + delta));
            c.mergeBlockFormat(b);
          });
      a->setShortcut(delta > 0 ? QKeySequence("Ctrl+M")
                               : QKeySequence("Ctrl+Shift+M"));
      indentation->addAction(a);
      pureDisabledActions << a;
    }
    auto *para = format->addAction(image("format-line-spacing-double"),
                                   "段落和行距…", this, &Office::paragraph);
    zhIndent = indentation->addAction("中文首行缩进", this, [this] {
      auto c = page->textCursor();
      auto *doc = page->document();
      const int start = c.selectionStart();
      const int end = qMax(start, c.selectionEnd() - 1);
      QList<QTextBlock> blocks;
      for (auto b = doc->findBlock(start); b.isValid() && b.position() <= end;
           b = b.next()) {
        if (!Markdown::code(b))
          blocks.append(b);
      }
      if (blocks.isEmpty())
        return;
      bool all = true;
      for (const auto &b : blocks)
        if (!b.blockFormat().intProperty(BlockMeta::ChineseIndent)) {
          all = false;
          break;
        }
      QTextCursor edit(doc);
      edit.beginEditBlock();
      for (const auto &b : blocks) {
        QTextCursor bc(b);
        auto f = b.blockFormat();
        LayoutMeta::setParagraphFields(f, LayoutMeta::paragraphFields(f) | LayoutMeta::Indent);
        if (all) {
          f.clearProperty(BlockMeta::ChineseIndent);
          f.setTextIndent(0);
        } else {
          f.setProperty(BlockMeta::ChineseIndent, 2);
          f.setTextIndent(Formatting::chineseIndentWidth(page, b));
        }
        bc.setBlockFormat(f);
      }
      edit.endEditBlock();
      page->setFocus();
      sync();
    });
    zhIndent->setCheckable(true);
    pureDisabledActions << zhIndent;
    zhIndent->setIcon(image("format-indent-first-line"));
    zhIndent->setToolTip("中文首行缩进");
    format->insertAction(para, zhIndent);
    auto *spacing = fmt->addMenu("行距");
    fmt->addAction(para);
    auto addLineSpacing = [&](const QString &label, const QString &key,
                              int percent) {
      auto *a = spacing->addAction(label, this, [this, percent] {
        if (useDefaults() || !Formatting::protectedBlocks(page->textCursor()))
          applyLineSpacing(percent);
      });
      a->setShortcut(QKeySequence(key));
    };
    addLineSpacing("单倍行距", "Ctrl+1", 100);
    addLineSpacing("1.5 倍行距", "Ctrl+5", 150);
    addLineSpacing("两倍行距", "Ctrl+2", 200);
    viewFormatActions.append(spacing->actions());
    fmt->addSeparator();
    fmt->addActions({painter, commands["清除选中格式"]});
    fmt->addAction(convertAll);
    auto *normalStyle =
        headings->addAction("正文", this, [heading] { heading(0); });
    normalStyle->setShortcut(QKeySequence("Ctrl+Shift+N"));
    for (int level = 1; level <= 3; ++level) {
      auto *a = headings->addAction(QString("标题 %1").arg(level), this,
                               [heading, level] { heading(level); });
      a->setShortcut(QKeySequence(QString("Ctrl+Alt+%1").arg(level)));
    }
    auto bumpSize = [this](bool up) {
      auto nextFor = [](double current, bool increase) {
        static const QList<double> steps = {8,  9,  10, 10.5, 11, 12, 14, 16,
                                            18, 20, 22, 24,   26, 28, 32, 36,
                                            48, 56, 72};
        double next = current;
        if (increase) {
          for (double s : steps)
            if (s > current + 0.01) {
              next = s;
              break;
            }
          if (next == current)
            next = current + 1;
        } else {
          for (auto it = steps.crbegin(); it != steps.crend(); ++it)
            if (*it < current - 0.01) {
              next = *it;
              break;
            }
          if (next == current)
            next = qMax(1.0, current - 1);
        }
        return next;
      };
      if (editingReading() || useDefaults()) {
        const double current = editingReading() ? readingFace().font.pointSizeF() /
            ZoomMeta::factor(page->document()) : defaultPointSize();
        changeFont(true, formatFontSizeValue(qBound(5.0, nextFor(current, up), 200.0)));
        return;
      }
      const double zoom = ZoomMeta::factor(page->document());
      auto c = page->textCursor();
      const auto resize = [&](double current) { return nextFor(current, up); };
      const auto resizeText = [&](QTextCharFormat &f) {
        ZoomMeta::setDisplayPointSize(f, resize(formatting->logicalSize(f)) * zoom, zoom);
        f.clearProperty(QTextFormat::FontSizeAdjustment);
      };
      if (c.hasSelection()) {
        c.beginEditBlock();
        formatting->changeCodeFontSizes(resize);
        formatting->changeSelection(resizeText);
        c.endEditBlock();
      } else if (Markdown::code(c.block()) ||
                 formatting->cursorInInlineCode(c) ||
                 formatting->cursorInFormula(c)) {
        formatting->changeCodeFontSizes(resize);
      } else if (Markdown::supportsScriptFont(c.charFormat())) {
        QTextCharFormat f = c.charFormat();
        resizeText(f);
        page->setCurrentCharFormat(f);
      }
      if (reflowPage)
        reflowPage();
    };
    auto *grow = effects->addAction("增大字号", this, [bumpSize] { bumpSize(true); });
    grow->setShortcut(QKeySequence("Ctrl+]"));
    grow->setIcon(image("format-font-size-more"));
    auto *shrink =
        effects->addAction("减小字号", this, [bumpSize] { bumpSize(false); });
    shrink->setShortcut(QKeySequence("Ctrl+["));
    shrink->setIcon(image("format-font-size-less"));
    viewFormatActions << grow << shrink << commands["字体和字号"];
    format->insertActions(before, {grow, shrink});
    format->addAction(commands["字体和字号"]);
    effects->addSeparator();
    for (bool up : {true, false}) {
      const QString iconName = up ? "format-text-superscript" : "format-text-subscript";
      auto *a = extra->addAction(
          image(iconName),
          up ? "上标" : "下标", this, [this, up] {
            auto type = up ? QTextCharFormat::AlignSuperScript
                           : QTextCharFormat::AlignSubScript;
            QTextCharFormat f;
            f.setVerticalAlignment(
                page->currentCharFormat().verticalAlignment() == type
                    ? QTextCharFormat::AlignNormal
                    : type);
            formatting->changeText([&](auto &target) { target.merge(f); });
          });
      a->setShortcut(up ? QKeySequence("Ctrl+Alt+Shift+=")
                        : QKeySequence("Ctrl+Alt+="));
      effects->addAction(a);
      pureDisabledActions << a;
    }
    extra->addSeparator();
    extra->addActions({readingAction, autoReadingAction});
    auto *readingButton = qobject_cast<QToolButton *>(extra->widgetForAction(readingAction));
    readingButton->setMenu(scope);
    readingButton->setPopupMode(QToolButton::MenuButtonPopup);
    for (auto *action : {readingAction, autoReadingAction}) {
      auto *button = qobject_cast<QToolButton *>(extra->widgetForAction(action));
      button->setToolButtonStyle(Qt::ToolButtonIconOnly);
      button->setFocusPolicy(Qt::NoFocus);
    }
    insertTable = commands["表格"];
    insert->addActions({commands["链接"], commands["图片"], insertTable});
    insert->addSeparator();
    insert->addActions({commands["行内公式"], commands["行外公式"],
                        commands["行内代码"], commands["代码块"]});
    insert->addSeparator();
    decorate(commands["图片"], "insert-image");
    decorate(commands["表格"], "insert-table");
    decorate(commands["分隔线"], "insert-horizontal-rule");
    insert->addAction("日期", this, [this] {
      Rendering::insertText(page, QDate::currentDate().toString(Qt::ISODate));
    });
    insert->addAction("时间", this, [this] {
      Rendering::insertText(page, QTime::currentTime().toString("HH:mm:ss"));
    });
    auto *symbols = insert->addMenu("符号");
    for (auto s : QString("℃°±×÷≈≠≤≥∞∑√π∫→←·©®™§①②③"))
      symbols->addAction(QString(s), this,
                         [this, s] { Rendering::insertText(page, QString(s)); });
    insert->addSeparator();
    insert->addAction(commands["分隔线"]);
    pureDisabledActions << insert->addAction("分页符", this, [this] {
      auto cursor = page->textCursor();
      QTextBlockFormat b = cursor.blockFormat();
      if (qAbs(b.lineHeight()) < 0.01 && qAbs(b.bottomMargin()) < 0.01 &&
          qAbs(b.topMargin()) < 0.01) {
        const auto standard =
            Markdown::standardParagraphFormat(page->document());
        b.setTopMargin(standard.topMargin());
        b.setBottomMargin(standard.bottomMargin());
        b.setLineHeight(standard.lineHeight(), standard.lineHeightType());
      }
      b.setPageBreakPolicy(QTextFormat::PageBreak_AlwaysBefore);
      cursor.insertBlock(b);
      if (reflowPage)
        reflowPage();
    });
    for (auto *action : tables->actions())
      if (!action->isSeparator())
        commands.insert(action->text(), action);
    table->addActions({commands["上方插行"], commands["下方插行"], commands["删行"]});
    table->addSeparator();
    table->addActions({commands["左侧插列"], commands["右侧插列"], commands["删列"]});
    auto *columns = table->addMenu("列对齐");
    columns->addAction("列左对齐", this, [this] { alignColumns(Qt::AlignLeft); });
    columns->addAction("列居中", this, [this] { alignColumns(Qt::AlignHCenter); });
    columns->addAction("列右对齐", this, [this] { alignColumns(Qt::AlignRight); });
    connect(table, &QMenu::aboutToShow, columns, [this, columns] {
      columns->setEnabled(canFormatBody() && page->textCursor().currentTable());
    });
    table->addSeparator();
    pureDisabledActions << table->addAction(
        image("edit-table-cell-merge"), "合并选中单元格", this, [this] {
          auto c = page->textCursor();
          if (auto *t = c.currentTable(); t && c.hasComplexSelection()) {
            c.beginEditBlock();
            t->mergeCells(c);
            Markdown::normalizeTable(t);
            c.endEditBlock();
            if (reflowPage)
              reflowPage();
          }
        });

    pureDisabledActions << table->addAction(image("edit-table-cell-split"), "拆分合并的单元格", this, [this] {
      auto c = page->textCursor();
      if (auto *t = c.currentTable()) {
        auto cell = t->cellAt(c);
        c.beginEditBlock();
        t->splitCell(cell.row(), cell.column(), 1, 1);
        Markdown::normalizeTable(t);
        c.endEditBlock();
        if (reflowPage)
          reflowPage();
      }
    });

    pureDisabledActions << table->addAction("单元格底色…", this, [this] {
      auto c = page->textCursor();
      if (auto *t = c.currentTable()) {
        auto color = QColorDialog::getColor(Qt::white, this);
        if (!color.isValid())
          return;
        auto cell = t->cellAt(c);
        auto f = cell.format();
        f.setBackground(color);
        cell.setFormat(f);
      }
    });
    table->addSeparator();
    table->addActions({commands["尺寸"], commands["铺满"], commands["自适应"]});
    auto *tableAlignment = table->addMenu("表格对齐");
    tableAlignment->addActions({commands["表格左对齐"], commands["表格居中"], commands["表格右对齐"]});
    table->addSeparator();
    table->addAction(commands["删除表格"]);
    grammarAction = tools->addAction(grammarAvailable ? "语法检查" : "语法检查（未安装 LanguageTool）");
    grammarAction->setObjectName("grammarCheck");
    grammarAction->setEnabled(grammarAvailable);
    grammarAction->setCheckable(true);
    grammarAction->setChecked(
        grammarAvailable && preferences().value("grammarCheck", false).toBool());
    grammarAction->setToolTip("本地 LanguageTool 拼写和语法检查");
    auto *rebuild = tools->addAction("重新建立语法检查", this, [this] {
      if (!grammarAction->isChecked())
        grammarAction->setChecked(true);
      rebuildGrammar();
    });
    auto *language = tools->addMenu("设置语法检查语言");
    language->setEnabled(grammarAvailable);
    const auto populateLanguages = [this, language] {
      if (!grammarAvailable)
        return;
      GrammarCheck::loadLanguages(language, preferences().value("grammarLanguage", "auto").toString(),
                                  [this](const QString &tag) {
        preferences().setValue("grammarLanguage", tag);
        if (grammarAction->isChecked() && setGrammarCheck)
          setGrammarCheck(true);
      });
    };
    connect(tools, &QMenu::aboutToShow, this, populateLanguages);
    if (grammarAction->isChecked())
      populateLanguages();
    connect(grammarAction, &QAction::toggled, this, [this, populateLanguages](bool on) {
      if (on)
        populateLanguages();
      if (!page->isReadOnly()) {
        preferences().setValue("grammarCheck", on);
        preferences().sync();
      }
      if (setGrammarCheck)
        setGrammarCheck(on);
    });
    auto *manage = tools->addAction("管理语法屏蔽…", this, [this] { manageGrammar(); });
    auto *closeGrammar = tools->addAction("关闭语法检查", this, [this] { grammarAction->setChecked(false); });
    auto syncGrammar = [this, closeGrammar, rebuild] {
      grammarStatus->setEnabled(grammarAction->isEnabled());
      rebuild->setEnabled(grammarAction->isEnabled());
      closeGrammar->setEnabled(grammarAction->isEnabled() && grammarAction->isChecked());
    };
    connect(grammarAction, &QAction::changed, this, syncGrammar);
    syncGrammar();
    grammarStatus->setContextMenuPolicy(Qt::CustomContextMenu);
    connect(grammarStatus, &QWidget::customContextMenuRequested, this,
            [this, populateLanguages, rebuild, language, manage, closeGrammar](QPoint pos) {
      populateLanguages();
      QMenu menu(grammarStatus);
      if (grammarSelectionActions)
        grammarSelectionActions(menu);
      menu.addActions({rebuild, language->menuAction(), manage, closeGrammar});
      menu.exec(grammarStatus->mapToGlobal(pos));
    });
    tools->addSeparator();
    wordCountAction = tools->addAction("字数统计", this, [this] {
      const auto counts = statistics(activeCursor());
      if (!counts.isEmpty()) QMessageBox::information(this, "字数统计", counts);
    });
    tools->addSeparator();
    auto *codeMenu = tools->addMenu("代码块操作");
    codeMenu->addActions(code->actions());
    status->setObjectName("editorStatus");
    status->installEventFilter(this);
    status->setMouseTracking(true);
    status->setToolTip("双击定位到段落和列（Ctrl+G）");
    status->setTextFormat(Qt::PlainText);
    status->setFrameStyle(QFrame::Panel | QFrame::Sunken);
    auto *statusRow = new QHBoxLayout;
    statusRow->setSpacing(3);
    layout->addLayout(statusRow);
    statusRow->addWidget(status, 1);
    grammarPrevious->setText("上一处");
    grammarNext->setText("下一处");
    grammarCollapse->setText("关闭");
    grammarCollapse->setToolTip("收起语法导航");
    for (auto *button : {grammarPrevious, grammarNext, grammarCollapse}) {
      button->setAutoRaise(true);
      button->setFocusPolicy(Qt::NoFocus);
      statusRow->addWidget(button);
    }
    expandGrammar(false);
    connect(grammarPrevious, &QToolButton::clicked, this, [this] { jumpGrammarIssue(true); });
    connect(grammarNext, &QToolButton::clicked, this, [this] { jumpGrammarIssue(false); });
    connect(grammarCollapse, &QToolButton::clicked, this, [this] { expandGrammar(false); });
    grammarStatus->setObjectName("grammarStatus");
    grammarStatus->setAutoRaise(true);
    grammarStatus->setFocusPolicy(Qt::NoFocus);
    showGrammarCount(-1);
    statusRow->addWidget(sourceControls);
    statusRow->addWidget(grammarStatus);
    connect(grammarStatus, &QToolButton::clicked, this, [this] {
      if (!grammarAction->isChecked()) {
        grammarAction->trigger();
        return;
      }
      if (grammarOff) {
        rebuildGrammar();
        return;
      }
      expandGrammar(true);
      jumpGrammarIssue(false);
    });
    status->setSizePolicy(QSizePolicy::Ignored, QSizePolicy::Minimum);
    auto *raw = view->addAction("源码", QKeySequence("Ctrl+Alt+M"),
                                mode, &QToolButton::click);
    raw->setCheckable(true);
    connect(mode, &QToolButton::toggled, raw, [mode, raw] { raw->setChecked(mode->isChecked()); });
    markdownModeAction = view->addAction("Markdown");
    view->addMenu(defaultAlignment);
    view->addSeparator();
    auto *fullScreen = view->addAction("全屏", QKeySequence(Qt::Key_F11), this, [this, maximized = false]() mutable {
      auto *w = window();
      if (!w->isFullScreen()) {
        maximized = w->isMaximized();
        w->showFullScreen();
      } else if (maximized) {
        w->showMaximized();
      } else {
        w->showNormal();
      }
    });
    fullScreen->setAutoRepeat(false);
    fullScreen->setCheckable(true);
    connect(view, &QMenu::aboutToShow, this, [this, fullScreen] {
      fullScreen->setChecked(window()->isFullScreen());
    });
    navAction = view->addAction("大纲");
    navAction->setCheckable(true);
    navAction->setAutoRepeat(false);
    navAction->setShortcut(QKeySequence(Qt::Key_F12));
    dictionaryAction = view->addAction(image("dictionary"), "词典模式");
    dictionaryAction->setObjectName("dictionaryMode");
    dictionaryAction->setCheckable(true);
    dictionaryAction->setAutoRepeat(false);
    dictionaryAction->setToolTip("词典模式：在当前段落下方显示释义");
    extra->addAction(dictionaryAction);
    auto *dictionaryButton = qobject_cast<QToolButton *>(extra->widgetForAction(dictionaryAction));
    dictionaryButton->setToolButtonStyle(Qt::ToolButtonIconOnly);
    dictionaryButton->setFocusPolicy(Qt::NoFocus);
    auto *bars = view->addMenu("工具栏");
    if (systemStyleName().isEmpty())
      systemStyleName() = QApplication::style()->objectName();
    auto *styleMenu = view->addMenu("界面样式");
    auto *styleGroup = new QActionGroup(styleMenu);
    styleGroup->setExclusive(true);
    const QString currentStyle = preferences().value("style", "Fusion").toString();
    auto addStyleAction = [&](const QString &label, const QString &key) {
      auto *a = styleMenu->addAction(label);
      a->setCheckable(true);
      a->setChecked(currentStyle.compare(key, Qt::CaseInsensitive) == 0);
      styleGroup->addAction(a);
      connect(a, &QAction::triggered, this, [key] {
        applyInterfaceStyle(key);
      });
    };
    addStyleAction("跟随系统（" + systemStyleName() + "）", "");
    styleMenu->addSeparator();
    for (const QString &key : QStyleFactory::keys()) {
      QString label = key;
      if (key.compare("Fusion", Qt::CaseInsensitive) == 0)
        label = "Fusion（紧凑，默认）";
      addStyleAction(label, key);
    }
    view->addAction("恢复默认布局", this, [this] {
      if (resetLayout)
        resetLayout();
    });
    view->addSeparator();
    auto *marginMenu = view->addMenu("左右留白");
    auto *marginGroup = new QActionGroup(marginMenu);
    marginGroup->setExclusive(true);
    const int currentMargin = currentMarginPreset().id;
    for (const auto &preset : marginPresets) {
      auto *a = marginMenu->addAction(preset.label);
      a->setCheckable(true);
      a->setChecked(currentMargin == preset.id);
      marginGroup->addAction(a);
      connect(a, &QAction::triggered, this, [this, id = preset.id] {
        if (setMarginPreset)
          setMarginPreset(id);
      });
    }
    marginMenu->addSeparator();
    marginMenu->addAction("自定义档位…", this, [this] {
      if (editMarginPresets)
        editMarginPresets();
    });
    centerObjects = view->addAction("独占一行的表格和图片居中");
    centerObjects->setObjectName("centerStandaloneObjects");
    centerObjects->setCheckable(true);
    centerObjects->setChecked(preferences().value("centerStandaloneObjects", true).toBool());
    connect(centerObjects, &QAction::triggered, this, [](bool on) {
      preferences().setValue("centerStandaloneObjects", on);
      preferences().sync();
      for (auto *widget : QApplication::allWidgets()) {
        auto *office = dynamic_cast<Office *>(widget);
        if (office && office->centerObjects && office->reflowPage) {
          office->centerObjects->setChecked(on);
          office->reflowPage();
        }
      }
    });
    auto *fitImages = view->addAction("缩小超大图片");
    fitImages->setCheckable(true);
    fitImages->setChecked(preferences().value("fitLargeImages", true).toBool());
    connect(fitImages, &QAction::toggled, this, [this](bool on) {
      if (setFitLargeImages)
        setFitLargeImages(on);
    });
    auto *fitTables = view->addAction("缩小过宽表格");
    fitTables->setCheckable(true);
    fitTables->setChecked(preferences().value("fitLargeTables", true).toBool());
    connect(fitTables, &QAction::toggled, this, [this](bool on) {
      if (setFitLargeTables)
        setFitLargeTables(on);
    });
    view->addSeparator();
    auto *wrapping = view->addMenu("代码块换行");
    auto *wrapModes = new QActionGroup(wrapping);
    QHash<CodeWrap, QAction *> wrapActions;
    for (const auto &choice : QList<QPair<QString, CodeWrap>>{
             {"自动换行", CodeWrap::Wrap},
             {"不换行（块内横向滚动）", CodeWrap::Scroll},
             {"不换行（允许超出留白）", CodeWrap::Overflow}}) {
      auto *a = wrapping->addAction(choice.first);
      wrapActions.insert(choice.second, a);
      wrapModes->addAction(a);
      a->setCheckable(true);
      a->setChecked(codeWrapMode() == choice.second);
      connect(a, &QAction::triggered, this, [this, mode = choice.second] {
        if (mode == CodeWrap::Wrap && codeWrapMode() != CodeWrap::Wrap)
          preferences().setValue("codeOverflow", codeWrapMode() == CodeWrap::Overflow);
        preferences().setValue("codeWrap", mode == CodeWrap::Scroll
                                               ? QVariant("scroll") : QVariant(mode == CodeWrap::Wrap));
        reflowPage();
      });
    }
    wrapAction = view->addAction("切换自动换行", QKeySequence("Alt+Z"), this, [this, wrapActions] {
      if (plainEditing) {
        toggleSourceWrap();
        return;
      }
      const auto unwrapped = preferences().value("codeOverflow", false).toBool()
                                 ? CodeWrap::Overflow : CodeWrap::Scroll;
      wrapActions.value(codeWrapMode() == CodeWrap::Wrap ? unwrapped : CodeWrap::Wrap)->trigger();
    });
    auto *codeDisplay = view->addMenu("行号与底纹");
    auto *sourceNumbers = codeDisplay->addAction("源码行号");
    sourceNumbers->setCheckable(true);
    sourceNumbers->setChecked(preferences().value("sourceLineNumbers", true).toBool());
    connect(sourceNumbers, &QAction::toggled, this, [this](bool on) {
      preferences().setValue("sourceLineNumbers", on);
      setSourceNumbers(on);
    });
    auto *codeNumbers = codeDisplay->addAction("代码块行号");
    codeDisplay->addSeparator();
    auto shading = [this, codeDisplay](const QString &name, const QString &key, bool initial) {
      auto *action = codeDisplay->addAction(name);
      action->setCheckable(true);
      action->setChecked(preferences().value(key, initial).toBool());
      connect(action, &QAction::toggled, this, [this, key](bool on) {
        preferences().setValue(key, on);
        preferences().sync();
        reflowPage();
      });
    };
    shading("代码底纹", "codeShading", true);
    shading("代码块底纹", "codeBlockShading", false);
    codeNumbers->setCheckable(true);
    codeNumbers->setChecked(preferences().value("codeLineNumbers", false).toBool());
    connect(codeNumbers, &QAction::toggled, this, [this](bool on) {
      preferences().setValue("codeLineNumbers", on);
      reflowPage();
    });
    markdownModeAction->setCheckable(true);
    markdownModeAction->setChecked(
        preferences().value("pureMarkdown", false).toBool());
    markdownModeAction->setToolTip(
        "Markdown 模式：只显示 Markdown 正文，禁用需要额外排版的操作");
    markdownModeButton = new MarkdownModeButton;
    markdownModeButton->setObjectName("markdownModeButton");
    markdownModeButton->setFocusPolicy(Qt::TabFocus);
    markdownModeButton->setContextMenuPolicy(Qt::PreventContextMenu);
    markdownModeButton->setText(markdownModeAction->isChecked() ? "Markdown" : "默认视图");
    markdownModeButton->setAutoRaise(true);
    markdownModeButton->setToolButtonStyle(Qt::ToolButtonTextOnly);
    markdownModeButton->setToolTip("左键或右键切换 Markdown 和默认视图");
    statusRow->addWidget(markdownModeButton);
    connect(markdownModeButton, &QToolButton::clicked, markdownModeAction, &QAction::trigger);
    connect(markdownModeAction, &QAction::toggled, this, [this](bool on) {
      setPureMarkdownMode(on, true);
    });
    auto *cursorMenu = view->addMenu("光标样式");
    auto *blink = cursorMenu->addAction("光标闪烁");
    blink->setCheckable(true);
    blink->setChecked(preferences().value("cursorBlink", true).toBool());
    connect(blink, &QAction::triggered, this, [](bool on) {
      preferences().setValue("cursorBlink", on);
      preferences().sync();
      applyCursorBlink(on);
    });
    connect(QApplication::styleHints(), &QStyleHints::cursorFlashTimeChanged, blink,
            [blink](int interval) { blink->setChecked(interval > 0); });
    auto *block = cursorMenu->addAction("实心块光标");
    block->setCheckable(true);
    block->setChecked(preferences().value("blockCursor", false).toBool());
    connect(block, &QAction::toggled, this, [this](bool on) {
      if (blockCursor)
        blockCursor(on);
    });
    for (auto *bar : {standard, format, extra, zoom}) {
      auto *a = bars->addAction(bar->windowTitle());
      a->setCheckable(true);
      auto key = "bar/" + bar->windowTitle();
      a->setChecked(preferences().value(key, true).toBool());
      // The main window applies visibility after docking. Showing an
      // unparented toolbar here creates a separate native window.
      visibilityChecks[bar] = a;
      connect(a, &QAction::toggled, this, [bar, key](bool on) {
        bar->setVisible(on);
        preferences().setValue(key, on);
      });
      connect(bar, &QToolBar::visibilityChanged, this, [this, bar] {
        if (auto *check = visibilityChecks.value(bar)) {
          QSignalBlocker block(check);
          check->setChecked(!bar->isHidden());
        }
      });
    }
    writeActions << overwriteAction;
    // Capture only the editor commands. NotebookWindow adds the navigation buttons
    // to the same toolbar after build(), and they never require write access.
    QList<QAction *> bodyActions;
    for (auto *menu : {insert, fmt, table, symbols, effects, colors, headings, lists,
                       alignment, indentation, spacing, tableAlignment})
      bodyActions.append(menu->actions());
    for (auto *bar : {format, extra})
      bodyActions.append(bar->actions());
    setPlainEditing = [this, insert, fmt, table, language, codeMenu,
                       bodyActions](bool on) {
      plainEditing = on;
      const bool writable = canFormatBody();
      for (auto *action : bodyActions)
        action->setEnabled(writable);
      for (auto *menu : {insert, fmt, table})
        menu->setEnabled(writable);
      grammarAction->setEnabled(grammarAvailable && !on);
      language->setEnabled(grammarAvailable && !on);
      codeMenu->setEnabled(!on);
      codeBar->setEnabled(!on);
      for (auto *bar : {tableBar, inlineBar})
        bar->setEnabled(!on);
      updatePureMarkdownUi(markdownModeAction->isChecked());
      convertAll->setEnabled(!page->isReadOnly());
    };
    help->addAction("功能介绍与命令行…", this, [this] { Cli::showGuide(this); });
    help->addAction("快捷键", this, [this] {
      QMessageBox::information(
          this, "Guidance",
          "新建图鉴：Ctrl+N\n新建词条：Ctrl+Alt+N\n加粗/斜体/下划线："
          "Ctrl+B / Ctrl+I / Ctrl+U\n对齐：Ctrl+L / Ctrl+E / Ctrl+R / "
          "Ctrl+J\n行距：Ctrl+1 / Ctrl+5 / Ctrl+2\n缩进：Ctrl+M / "
          "Ctrl+Shift+M\n字体：Ctrl+D\n复制/粘贴格式：Ctrl+Shift+C / "
          "Ctrl+Shift+V\n标题 1-3：Ctrl+Alt+1/2/3\n正文：Ctrl+Shift+N\n"
          "代码块：Ctrl+Alt+C\n退出代码块：Ctrl+Enter\n切换自动换行：Alt+Z\n打开图片：双击图片\n编辑图片：右键 → 编辑图片\n"
          "缩放：Ctrl+滚轮\n恢复缩放：Ctrl+0\n切换源码：Ctrl+Alt+M\n改写模式：Insert\n"
          "翻页：PageUp / PageDown　到顶部或底部：Home / End\n"
          "按词删除：Ctrl+Backspace / Ctrl+Delete　删除整行：Ctrl+Shift+K\n"
          "查找下一个或上一个：F3 / Shift+F3　关闭查找：Esc\n"
          "退出格式刷或连续格式：Esc\n上一个界面：Alt+←\n下一个界面：Alt+→\n全屏：F11\n图鉴：F1　重命名：F2　词条或文件：F4　大纲：F12\n"
          "词典模式：视图 → 词典模式（Esc 在自动注音之后退出）");
    });
    help->addSeparator();
#ifdef Q_OS_WIN
    help->addAction("下载更新…", this, [this] {
      const QUrl releases("https://github.com/serial2007/Guidance/releases/latest");
      if (!QDesktopServices::openUrl(releases))
        QMessageBox::information(this, "下载更新", releases.toString());
    });
#endif
    help->addAction("关于 Guidance", this, [this] {
      QMessageBox::about(this, "关于 Guidance",
          QStringLiteral("<h2>Guidance</h2>"
                         "<p>Guidance 是一款离线词典和日记软件。你可以按层级整理词条，"
                         "用链接串起相关笔记，在图文排版和 Markdown 源码之间切换。</p>"
                          "<p>版本：%1</p>").arg(QCoreApplication::applicationVersion()));
    });
    connect(page, &QTextEdit::cursorPositionChanged, this, &Office::sync);
    connect(page, &QTextEdit::selectionChanged, this, &Office::sync);
    connect(page, &QTextEdit::currentCharFormatChanged, this, &Office::sync);
    connect(page, &QTextEdit::textChanged, this, &Office::sync);
    connect(commands["字体和字号"], &QAction::triggered, this, [this] {
      fillFonts();
      sync();
    });
    updatePureMarkdownUi(markdownModeAction->isChecked());
  }
};
