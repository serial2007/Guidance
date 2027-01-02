#pragma once
#include "editor/choicebox.h"
#include "editor/cursorhost.h"
#include "storage/imagefiles.h"
#include "storage/preferences.h"
#include "document/markdown.h"
#include "document/style.h"
#include "document/logicalselection.h"
#include <cmath>
#include <limits>
#include <optional>

inline void initializePreferences(PreferenceStore settings) {
  // Missing keys in an existing profile can be intentional (system fonts)
  // or needed for migration (the old shared zoom).
  if (QFileInfo::exists(settings.fileName()) || !settings.allKeys().isEmpty())
    return;

  const QVariantMap defaults{
      {"style", "Fusion"}, {"fontSize", 12.0}, {"cursorBlink", true},
      {"fontQueue", QStringList{QStringLiteral("宋体")}}, {"useFontQueue", false},
      {"englishFontOverride", "Times New Roman"}, {"codeFont", "Courier New"},
      {"bodyZoomFactor", 1.0}, {"sourceZoomFactor", 1.0},
      {"pasteMode", "markdown"},
      {"codeWrap", "scroll"}, {"sourceWrap", false}, {"codeLineNumbers", true},
      {"codeBlockShading", true}, {"codeShading", false},
      {"firstColumnVisible", true}, {"secondColumnVisible", true},
      {"outlineWidth", 180}, {"markdownOutlineWidth", 253}};
  for (auto it = defaults.cbegin(); it != defaults.cend(); ++it)
    settings.setValue(it.key(), it.value());
}

// A font choice can cover multiple scripts. The family used to draw a
// particular run is never the source of an inherited choice.
struct ScriptFonts {
  QStringList primary;
  QString english;

  static ScriptFonts defaults(const QFont &fallback) {
    auto primary = preferences().value("fontQueue").toStringList();
    if (primary.isEmpty() && preferences().contains("font"))
      primary << preferences().value("font").toString();
    primary.removeAll(QString());
    if (primary.isEmpty())
      primary = fallback.families();
    if (primary.isEmpty())
      primary.append(QFontInfo(fallback).family());
    return {primary, preferences().value("englishFontOverride").toString()};
  }
  ScriptFonts forFormat(const QTextCharFormat &f) const {
    if (!FontMeta::hasQueue(f))
      return *this;
    const auto local = f.property(FontMeta::Queue).toStringList();
    // An explicitly empty English override disables it. A missing property
    // inherits it independently of the primary queue.
    return {local.isEmpty() ? primary : local,
            Prose::Style(f).english(english)};
  }
  QStringList metricFamilies(const QTextCharFormat &f) const {
    if (!FontMeta::hasQueue(f) && !FontMeta::usesFallback(f))
      return f.fontFamilies().toStringList();
    auto resolved = forFormat(f);
    if (!resolved.english.isEmpty() && !resolved.primary.contains(resolved.english))
      resolved.primary.append(resolved.english);
    return resolved.primary;
  }
  // Queue and AutoFamily can be retained for returning to prose. Neither
  // participates in measurement of a resolved code or object face.
  QStringList measurement(const QTextCharFormat &f) const {
    return TypographyKernel::directMetrics(f.isImageFormat(), f.fontFixedPitch())
        ? f.fontFamilies().toStringList() : metricFamilies(f);
  }
  QString displayName() const {
    return primary.join(',') + (english.isEmpty() ? QString() : "+" + english);
  }
  static constexpr bool usesEnglish(bool western, bool hasOverride) {
    return western && hasOverride;
  }
  QStringList families(bool western) const {
    return usesEnglish(western, !english.isEmpty()) ? QStringList{english} : primary;
  }
  void apply(QTextCharFormat &f, bool western) const {
    if (!FontMeta::hasQueue(f) && !FontMeta::usesFallback(f))
      return;
#if !defined(QT_NO_DEBUG) || defined(QT_FORCE_ASSERTS)
    const auto before = f;
#endif
    const auto names = families(western);
    if (names.isEmpty())
      f.clearProperty(QTextFormat::FontFamilies);
    else
      f.setFontFamilies(names);
    if (FontMeta::hasQueue(f))
      f.clearProperty(FontMeta::AutoFamily);
    else
      f.setProperty(FontMeta::AutoFamily, true);
#if !defined(QT_NO_DEBUG) || defined(QT_FORCE_ASSERTS)
    Q_ASSERT_X(Prose::Style::scriptResolved(before, f, names), "ScriptFonts",
               "script resolution changed an unrelated authored property");
#endif
  }
};

static_assert(ScriptFonts::usesEnglish(true, true) && !ScriptFonts::usesEnglish(true, false) &&
              !ScriptFonts::usesEnglish(false, true) && !ScriptFonts::usesEnglish(false, false));

// Body text and annotations measure the same composite font. Cache the
// metrics for the duration of a layout pass, never in the authored style.
struct FontGrid {
  struct Box {
    int height = 0, ascent = 0, descent = 0;
    qreal minBias = std::numeric_limits<qreal>::max(), maxBias = std::numeric_limits<qreal>::lowest();
    void observe(qreal lo, qreal hi) {
      minBias = qMin(minBias, lo);
      maxBias = qMax(maxBias, hi);
    }
  };
  QPaintDevice *device;
  QHash<QFont, Box> cache;
  Box measure(QFont font, const QStringList &families) {
    font.setWeight(QFont::Normal);
    font.setItalic(false);
    Box result;
    const auto queue = families.isEmpty() ? font.families() : families;
    for (const auto &family : queue) {
      font.setFamilies({family});
      auto it = cache.constFind(font);
      if (it == cache.cend()) {
        const QFontMetricsF metrics(font, device);
        const auto height = qMax(metrics.height(), metrics.lineSpacing());
        if (!MonoMetrics::validMetric(height) || !MonoMetrics::validMetric(metrics.ascent()) ||
            !std::isfinite(metrics.descent()))
          continue;
        const auto bias = metrics.ascent() - metrics.descent();
        it = cache.insert(
            font, {qCeil(height), qCeil(metrics.ascent()), qMax(0, qCeil(metrics.descent())), bias, bias});
      }
      result.height = qMax(result.height, it->height);
      result.ascent = qMax(result.ascent, it->ascent);
      result.descent = qMax(result.descent, it->descent);
      result.observe(it->minBias, it->maxBias);
    }
    if (result.height <= 0) {
      const QFontMetricsF fallback(QApplication::font(), device);
      result = {MonoMetrics::validMetric(fallback.height()) ? qCeil(fallback.height()) : 1,
                MonoMetrics::validMetric(fallback.ascent()) ? qCeil(fallback.ascent()) : 1,
                MonoMetrics::validMetric(fallback.descent()) ? qCeil(fallback.descent()) : 0};
      result.observe(result.ascent - result.descent, result.ascent - result.descent);
    }
    Q_ASSERT(result.height > 0 && result.ascent >= 0);
    return result;
  }
};

enum class PasteMode { Rich, Markdown, Plain };
inline bool acceptTableFragment(QWidget *view, const QTextCursor &target, const QTextDocument &fragment) {
  if (Markdown::nestedTables(fragment, target.currentTable() != nullptr).isEmpty())
    return true;
  QToolTip::showText(QCursor::pos(), "不支持嵌套表格，可改为粘贴纯文本。", view);
  return false;
}

inline PasteMode defaultPasteMode() {
  const auto mode = preferences().value("pasteMode").toString();
  if (mode == "markdown")
    return PasteMode::Markdown;
  if (mode == "plain")
    return PasteMode::Plain;
  if (mode == "rich")
    return PasteMode::Rich;
  return preferences().value("pasteRichByDefault", true).toBool() ? PasteMode::Rich : PasteMode::Plain;
}

inline void applyCursorBlink(bool enabled) {
  // Qt shares one flash interval across all windows. Remember it before disabling it.
  static const int normal = QApplication::cursorFlashTime();
  const int interval = enabled ? (normal > 0 ? normal : 1000) : 0;
  if (QApplication::cursorFlashTime() != interval)
    QApplication::setCursorFlashTime(interval);
}

enum class CodeWrap { Wrap, Scroll, Overflow };
inline CodeWrap codeWrapMode() {
  const auto value = preferences().value("codeWrap", true);
  if (value.toString() == "scroll")
    return CodeWrap::Scroll;
  return value.toBool() ? CodeWrap::Wrap : CodeWrap::Overflow;
}

inline bool measureMonospaceFamily(const QString &family) {
  if (family.trimmed().isEmpty())
    return false;
  // Dual-width fonts such as OpenMono may not have the fixed-pitch flag.
  // Test the actual Latin glyphs without fallback or pixel hinting.
  QFont font(family);
  font.setPixelSize(48);
  font.setHintingPreference(QFont::PreferNoHinting);
  font.setStyleStrategy(QFont::NoFontMerging);
  const QFontMetricsF metrics(font);
  const qreal zero = metrics.horizontalAdvance(QLatin1Char('0'));
  if (zero <= 0.1 || !metrics.inFont(QLatin1Char('0')))
    return false;
  for (const auto ch : QStringLiteral("iWMl1 .|{}@+=_"))
    if (!metrics.inFont(ch) || qAbs(metrics.horizontalAdvance(ch) - zero) > 0.1)
      return false;
  return true;
}

inline bool isMonospaceFamily(const QString &family) {
  static QCache<QString,bool> fixed(128);
  static const auto connection = QObject::connect(qApp, &QGuiApplication::fontDatabaseChanged,
                                                  [] { fixed.clear(); });
  if (const auto *result=fixed.object(family)) return *result;
  const bool result=measureMonospaceFamily(family);
  fixed.insert(family,new bool(result));
  return result;
}

inline const QStringList &monospaceFamilies(bool cachedOnly = false) {
  static QStringList families;
  static const auto connection = QObject::connect(qApp, &QGuiApplication::fontDatabaseChanged,
                                                  [] { families.clear(); });
  if (!cachedOnly && families.isEmpty())
    for (const auto &family : QFontDatabase::families())
      if (isMonospaceFamily(family))
        families.append(family);
  return families;
}

inline QString resolveCodeFontFamily(const QString &chosen) {
  if (!chosen.isEmpty() && QFontDatabase::hasFamily(chosen))
    return chosen;
  const auto system = QFontDatabase::systemFont(QFontDatabase::FixedFont);
  if (QFontDatabase::hasFamily(system.family()))
    return system.family();
  // Some backends return a generic alias with no installed face. Bind
  // measuring and painting to the same verified fixed-pitch family.
  const auto &available = monospaceFamilies();
  const auto resolved = QFontInfo(system).family();
  if (available.isEmpty() || available.contains(resolved))
    return resolved;
  for (const auto &family : available)
    if (QFontDatabase::isFixedPitch(family))
      return family;
  return available.first();
}

// Wide mixed-script rows have many fragments. Probing the system font
// database for each fragment would repeat the same lookup on every paint.
inline QString codeFontFamily() {
  static QString requested, resolved;
  static const auto connection = QObject::connect(qApp, &QGuiApplication::fontDatabaseChanged,
                                                  [] { resolved.clear(); });
  const QString chosen = preferences().value("codeFont").toString().trimmed();
  if (resolved.isEmpty() || requested != chosen) {
    requested = chosen;
    resolved = resolveCodeFontFamily(chosen);
  }
  return resolved;
}

inline QFont codeFont() {
  QFont font = QFontDatabase::systemFont(QFontDatabase::FixedFont);
  font.setFamily(codeFontFamily());
  font.setFixedPitch(true);
  font.setStyleHint(QFont::Monospace);
  return font;
}

inline QString &systemStyleName() {
  static QString name;
  return name;
}

inline QString &dataDirectory() {
  static QString dir =
      QStandardPaths::writableLocation(QStandardPaths::AppDataLocation);
  return dir;
}

inline QString dataDirForLocationKey(const QString &key) {
  if (key == "portable")
    return QDir::current().filePath(".Guidance");
  if (key == "custom") {
    const QString custom = preferences().value("customDataLocation").toString();
    if (!custom.isEmpty())
      return custom;
  }
  return QDir(QDir::homePath()).filePath(".Guidance");
}

inline void applyInterfaceStyle(const QString &key) {
  preferences().setValue("style", key);
  const QString target = key.isEmpty() ? systemStyleName() : key;
  if (target.isEmpty())
    return;
  QString match;
  for (const QString &candidate : QStyleFactory::keys())
    if (candidate.compare(target, Qt::CaseInsensitive) == 0) {
      match = candidate;
      break;
    }
  if (auto *style = QStyleFactory::create(match.isEmpty() ? target : match))
    QApplication::setStyle(style);
}

class Formatting {
  Rendering::BodyEdit *page;
  ImageFiles &imageFiles;
  static QSpinBox *number(int low, int high, int value, QString suffix = {}) {
    auto *box = new QSpinBox;
    box->setRange(low, high);
    box->setValue(value);
    box->setSuffix(suffix);
    return box;
  }
  static QDialogButtonBox *buttons(QDialog &dialog, QFormLayout *form) {
    auto *box =
        new QDialogButtonBox(QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
    QObject::connect(box, &QDialogButtonBox::accepted, &dialog,
                     &QDialog::accept);
    QObject::connect(box, &QDialogButtonBox::rejected, &dialog,
                     &QDialog::reject);
    form->addRow(box);
    return box;
  }
  static QString storeImage(const QImage &image, const QUrl &baseUrl) {
    QByteArray bytes;
    QBuffer buffer(&bytes);
    buffer.open(QIODevice::WriteOnly);
    if (image.isNull() || !image.save(&buffer, "PNG"))
      return {};
    const QString hash = QCryptographicHash::hash(bytes, QCryptographicHash::Sha256).toHex();
    QDir dir(baseUrl.isLocalFile() ? baseUrl.toLocalFile() : dataDirectory());
    const QFileInfo assets(dir.filePath("assets"));
    if (assets.isSymLink() || assets.isJunction() || !dir.mkpath("assets"))
      return {};
    // An external editor can change an asset without changing its name.
    // Reuse only identical bytes and never overwrite an edited original.
    QString name = "assets/" + hash + ".png";
    for (int i = 1; dir.exists(name); ++i) {
      QFile existing(dir.filePath(name));
      if (existing.size() == bytes.size() && existing.open(QIODevice::ReadOnly) &&
          existing.readAll() == bytes)
        return name;
      name = "assets/" + hash + "-" + QString::number(i) + ".png";
    }
    QTemporaryFile file(dir.filePath("assets/.image-XXXXXX"));
    if (!file.open() || file.write(bytes) != bytes.size() || !file.flush() ||
        !file.rename(dir.filePath(name)))
      return {};
    file.setAutoRemove(false);
    return name;
  }

  QString storeImage(const QImage &image) const {
    return storeImage(image, page->document()->baseUrl());
  }
public:
  static QString saveAsset(const QImage &image, const QUrl &baseUrl = {}) {
    return storeImage(image, baseUrl);
  }
  Formatting(Rendering::BodyEdit *view, ImageFiles &files) : page(view), imageFiles(files) {}

  static QColor textColor(bool highlight) {
    const QColor color(preferences().value(highlight ? "highlightColor" : "fontColor").toString());
    return color.isValid() ? color : QColor(highlight ? Qt::yellow : Qt::red);
  }
  using Effect = Markdown::Effect;
  // Expand the two cut units, preserving the direction and rectangular
  // table selection. Interior units are already wholly inside the range.
  QTextCursor decorationRange(Effect effect) const {
    auto c = page->textCursor();
    if (effect == Effect::Family || c.hasComplexSelection()) return c;
    const int left = c.selectionStart(), right = c.selectionEnd();
    const bool inside = !c.hasSelection() && page->currentCharFormat().fontFixedPitch();
    int a = left, z = right;
    const auto expand = [&](QTextBlock block) {
      if (Markdown::sourceLine(block)) return;
      if (Markdown::code(block)) {
        if (!Markdown::acceptsEffect({},true,effect)) return;
        auto tail = block;
        while (Markdown::sameCodeBlock(block,block.previous())) block = block.previous();
        while (Markdown::sameCodeBlock(tail,tail.next())) tail = tail.next();
        a = qMin(a,block.position());
        z = qMax(z,tail.position()+tail.length()-1);
        return;
      }
      if (left == right && !inside) return;
      for (const auto &[start, end] : inlineCodeRanges(block)) {
        if (!EffectKernel::touchesCode(start,end,left,right,inside)) continue;
        a = qMin(a,start);
        z = qMax(z,end);
      }
    };
    const auto first = c.document()->findBlock(left);
    const auto last = c.document()->findBlock(qMax(left,right-1));
    expand(first);
    if (last != first) expand(last);
    if (a != c.selectionStart() || z != c.selectionEnd()) {
      const bool reverse = c.position() < c.anchor();
      c.setPosition(reverse ? z : a);
      c.setPosition(reverse ? a : z, QTextCursor::KeepAnchor);
    }
    return c;
  }
  void applyColor(bool highlight, const QColor &color, bool toggle = false) {
    if (page->isReadOnly())
      return;
    const auto c = decorationRange(Effect::Ink);
    const int property = highlight ? QTextFormat::BackgroundBrush : QTextFormat::ForegroundBrush;
    auto matches = [&](const QTextCharFormat &f) {
      const auto brush = f.brushProperty(property);
      return brush.style() != Qt::NoBrush && brush.color() == color;
    };
    bool remove = toggle;
    if (toggle && !c.hasSelection()) {
      const auto brush = Markdown::textFormat(page->currentCharFormat()).brushProperty(property);
      remove = brush.style() != Qt::NoBrush && brush.color().alpha() > 0;
    } else if (toggle) {
      selectedTextRuns(c, [&](int, int, const QTextCharFormat &f) {
        if ((highlight || !f.isAnchor() || f.fontFixedPitch()) && !matches(f)) remove = false;
      }, Effect::Ink);
    }
    changeRange(c, [&](QTextCharFormat &f) {
      if (remove || !color.isValid())
        f.clearProperty(property);
      else
        f.setProperty(property, QBrush(color));
    }, Effect::Ink);
  }

  // Select the table first; a second Select All extends to the document.
  static void selectAll(QTextCursor &c) {
    if (auto *table = c.currentTable()) {
      int row, rows, col, cols;
      c.selectedTableCells(&row, &rows, &col, &cols);
      if (rows != table->rows() || cols != table->columns()) {
        // A single cell has no rectangular selection. Include its frame markers.
        const bool single = table->cellAt(0, 0) == table->cellAt(table->rows() - 1, table->columns() - 1);
        c.setPosition(table->firstPosition() - int(single));
        c.setPosition(table->lastPosition() + int(single), QTextCursor::KeepAnchor);
        return;
      }
    }
    const auto all = Logical::Endpoints::all(c.document()->characterCount());
    c.setPosition(all.anchor);
    c.setPosition(all.focus, QTextCursor::KeepAnchor);
  }

  // Structural commands such as createList operate on the whole selection.
  // Do not let them turn a code block or a display formula into a paragraph.
  // Paragraph formatting in Qt can announce the preceding separator
  // as replaced. Its spelling belongs to the neighbour. Bind exactly
  // the affected paragraphs before issuing the first native command.
  static QTextCursor paragraphRange(const QTextCursor &c) {
    if (c.isNull() || c.hasComplexSelection()) return {};
    const auto first = c.document()->findBlock(c.selectionStart());
    const auto last = c.document()->findBlock(qMax(c.selectionStart(),c.selectionEnd()-1));
    QTextCursor range(first);
    range.setPosition(last.position()+last.length()-1, QTextCursor::KeepAnchor);
    return range;
  }
  static bool protectedBlocks(const QTextCursor &c) {
    const int end = qMax(c.selectionStart(), c.selectionEnd() - 1);
    for (auto b = c.document()->findBlock(c.selectionStart());
         b.isValid() && b.position() <= end; b = b.next()) {
      if (Markdown::verbatim(b))
        return true;
      for (auto it = b.begin(); !it.atEnd(); ++it)
        if (it.fragment().charFormat().boolProperty(FormulaMeta::Display))
          return true;
    }
    return false;
  }
  // Clearing styles and the format painter replace the entire character format.
  // Protect link identity and ink. The background belongs to the selected text.
  static void preserveLink(const QTextCharFormat &original, QTextCharFormat &format) {
    if (!original.isAnchor())
      return;
    for (int key : QList<int>{QTextFormat::IsAnchor, QTextFormat::AnchorHref, QTextFormat::AnchorName,
                              QTextFormat::TextToolTip, QTextFormat::ForegroundBrush,
                              QTextFormat::TextUnderlineColor,
                              WebMeta::LocalColors}) {
      if (original.hasProperty(key))
        format.setProperty(key, original.property(key));
      else
        format.clearProperty(key);
    }
  }
  // Local to the embedded object or code block. Never persist a global
  // "last font": moving to another paragraph or document must not pick it up.
  static constexpr int ProseFont = QTextFormat::UserProperty + 133;
  static QTextCharFormat proseFont(QTextCharFormat source, const QTextBlock &block) {
    FontMeta::restoreFamilies(source);
    auto result = Prose::Style(Markdown::textFormat(source)).ordinary().value_or(QTextCharFormat{});
    if (Markdown::supportsScriptFont(source)) {
      // A link label may supply a font, never its target or decoration.
      if (source.isAnchor()) {
        for (int key : {FontMeta::Queue, FontMeta::English})
          if (source.hasProperty(key))
            result.setProperty(key, source.property(key));
        if (!FontMeta::usesFallback(source) && !FontMeta::hasQueue(source))
          result.setFontFamilies(source.fontFamilies().toStringList());
      }
      const auto points = Markdown::authoredPointSize(source);
      const auto zoom = ZoomMeta::factor(block.document());
      if (points > 0)
        ZoomMeta::setDisplayPointSize(result, points * zoom, zoom);
    }
    const int level = block.blockFormat().headingLevel();
    if (level > 0) {
      if (!result.hasProperty(QTextFormat::FontPointSize))
        defaultTextSize(result, block.document(), level);
      result.setFontWeight(QFont::Bold);
    }
    return result;
  }
  static void rememberProseFont(QTextFormat &object, const QTextCharFormat &input, const QTextBlock &block) {
    object.setProperty(ProseFont, QVariant::fromValue(QTextFormat(proseFont(input, block))));
  }
  static QTextCharFormat storedProseFont(const QTextFormat &object) {
    return object.property(ProseFont).value<QTextFormat>().toCharFormat();
  }
  static QTextCharFormat resumeProse(QTextCursor cursor, const QTextCharFormat &previous) {
    // The text to the right owns the insertion point, including when it
    // inherits defaults. Never cross a paragraph or table cell boundary.
    if (cursor.hasSelection())
      cursor.setPosition(cursor.selectionEnd());
    const auto block = cursor.block();
    if (!cursor.atBlockEnd()) {
      auto next = cursor;
      next.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      if (Markdown::supportsScriptFont(next.charFormat()))
        return proseFont(next.charFormat(), block);
    }
    if (previous.hasProperty(ProseFont))
      return proseFont(storedProseFont(previous), block);
    if (Markdown::supportsScriptFont(previous))
      return proseFont(previous, block);
    // A document loaded from Markdown has no live insertion context.
    auto prior = Markdown::textFormat(cursor.blockCharFormat());
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto fragment = it.fragment();
      if (fragment.position() >= cursor.position())
        break;
      if (Markdown::supportsScriptFont(fragment.charFormat()))
        prior = fragment.charFormat();
    }
    return proseFont(prior, block);
  }
  // Capture the first replaced character before Qt collapses the selection.
  // Preserve ordinary attributes together with their inheritance flags.
  static std::optional<QTextCharFormat> replacementFormat(QTextCursor range) {
    if (!range.hasSelection() || range.hasComplexSelection())
      return {};
    const int end = range.selectionEnd();
    range.setPosition(range.selectionStart());
    while (range.position() < end && range.atBlockEnd())
      if (!range.movePosition(QTextCursor::NextBlock))
        return {};
    if (range.position() >= end || Markdown::verbatim(range.block()))
      return {};
    range.setPosition(range.position() + 1, QTextCursor::KeepAnchor);
    return Prose::Style(Markdown::textFormat(range.charFormat())).ordinary();
  }
  static QTextCharFormat textInputFormat(const Rendering::BodyEdit *page) {
    if (auto selected = replacementFormat(page->textCursor()))
      return *selected;
    return insertionFormat(page);
  }
  static QTextCharFormat insertionFormat(const Rendering::BodyEdit *page) {
    auto f = Markdown::textFormat(page->currentCharFormat());
    if (f.hasProperty(Ruby::Reading)) {
      auto cursor = page->textCursor();
      if (cursor.hasSelection() || cursor.atBlockStart() || cursor.atBlockEnd() ||
          !cursor.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor) ||
          cursor.charFormat().property(Ruby::Group) != f.property(Ruby::Group))
        Ruby::clear(f);
    }
    return f.objectType() == QTextFormat::NoObject ? f : resumeProse(page->textCursor(), f);
  }
  void changeText(std::function<void(QTextCharFormat &)> update, Effect effect = Effect::Family) {
    changeRange(decorationRange(effect), update, effect);
  }
  void changeRange(const QTextCursor &c, const std::function<void(QTextCharFormat &)> &update, Effect effect) {
    if (page->isReadOnly()) return;
    if (c.hasSelection() || Markdown::code(c.block()))
      return changeSelectionIn(c, update, effect);
    auto f = textInputFormat(page);
    if (Markdown::sourceLine(c.block()) || !Markdown::supportsScriptFont(f))
      return;
    const auto before = f;
    update(f);
    preserveLink(before, f);
    page->setCurrentCharFormat(f);
  }
  // Both button state and edits must inspect exactly the same characters.
  // The active end can be outside the selection or on a protected object.
  template<class Visit>
  static void selectedTextRuns(const QTextCursor &c, Visit visit, Effect effect = Effect::Family) {
    selectedFragments(c, [&](int from, int to, const QTextFragment &frag, bool) {
      visit(from, to, frag.charFormat());
    }, effect, [](const QTextBlock &) {});
  }
private:
  template<class Visit, class Marker>
  static void selectedFragments(const QTextCursor &c, Visit visit, Effect effect, Marker marker) {
    const bool fences = Markdown::acceptsEffect({},true,effect);
    Logical::Selection(c).visit([&](const QTextBlock &b, Logical::BlockSlice slice) {
      if (Markdown::sourceLine(b)) return;
      const bool fence = Markdown::code(b);
      if (fence && !fences) return;
      if (fence) marker(b);
      if (slice.text.empty()) return;
      const auto [start, end] = slice.text;
      for (auto i = b.begin(); !i.atEnd(); ++i) {
        auto frag = i.fragment();
        auto f = frag.charFormat();
        if (!Markdown::acceptsEffect(f,fence,effect))
          continue;
        int from = qMax(start, frag.position()),
            to = qMin(end, frag.position() + frag.length());
        if (from >= to)
          continue;
        visit(from, to, frag, fence);
      }
    });
    // A trailing empty row has a marker but no character interval.
    if (!fences || c.hasComplexSelection()) return;
    const auto tail = c.document()->findBlock(c.selectionEnd());
    if (tail.length() == 1 && Markdown::code(tail) && !Markdown::sourceLine(tail) &&
        (!c.hasSelection() || Markdown::sameCodeBlock(tail.previous(),tail)))
      marker(tail);
  }
public:
  // A physical family is valid only for the text it was resolved against.
  // Resolve the destination slice before publishing any format changes.
  static void appendTextFormats(QList<Markdown::FormatChange> &runs, const ScriptFonts &defaults,
                                const QTextFragment &frag, int from, int to, const QTextCharFormat &f) {
    if (!frag.isValid()) return;
    const int base = frag.position();
    if (base < 0 || from < base || from >= to || to-base > frag.length()) return;
    const auto before = frag.charFormat();
    if (!Markdown::supportsScriptFont(f) || (!FontMeta::hasQueue(f) && !FontMeta::usesFallback(f))) {
      if (f != before)
        runs.append({from, to, f});
      return;
    }
    const auto fonts = defaults.forFormat(f);
    scriptRuns(frag.text(), from-base, to-base, [&](int i, int j, bool western) {
      auto resolved = f;
      fonts.apply(resolved, western);
      if (resolved != before)
        runs.append({base+i, base+j, resolved});
    });
  }
  // Text without a fragment yet (links, typing, replacements) resolves
  // the same logical style before any document mutation. Adjacent hits
  // can reuse this plan without another query to the preference store.
  template<class Emit>
  static void resolveInput(const QString &text, const QTextCharFormat &style,
                           const ScriptFonts &defaults, Emit emitRun) {
    // QTextDocument uses signed positions and counts a final separator.
    if (text.size() >= (std::numeric_limits<int>::max)()) return;
    if (text.isEmpty() || !Markdown::supportsScriptFont(style) ||
        (!FontMeta::usesFallback(style) && !FontMeta::hasQueue(style))) {
      emitRun(0,int(text.size()),style);
      return;
    }
    const auto fonts = defaults.forFormat(style);
    scriptRuns(text,0,text.size(),[&](int first,int stop,bool western) {
      auto resolved = style;
      fonts.apply(resolved,western);
      emitRun(first,stop,resolved);
    });
  }
  static void insertProse(QTextCursor &cursor, const QString &text, const QTextCharFormat &style) {
    if (!cursor.document()) return;
    const auto defaults = ScriptFonts::defaults(cursor.document()->defaultFont());
    resolveInput(text,style,defaults,[&](int first,int stop,const QTextCharFormat &format) {
      cursor.insertText(text.mid(first,stop-first),format);
      // At a paragraph start charFormat() may describe the unedited
      // suffix. The separator owns the block character format.
      Q_ASSERT(stop==first || (cursor.atBlockStart() ? cursor.blockCharFormat()
                                                    : cursor.charFormat())==format);
    });
  }
  void changeSelection(const std::function<void(QTextCharFormat &)> &update) {
    changeSelectionIn(page->textCursor(), update, Effect::Family);
  }
private:
  void changeSelectionIn(const QTextCursor &c, const std::function<void(QTextCharFormat &)> &update, Effect effect) {
    if (page->isReadOnly()) return;
    QList<Markdown::FormatChange> runs;
    QList<QPair<int,QTextCharFormat>> markers;
    const auto fonts = ScriptFonts::defaults(c.document()->defaultFont());
    const auto changed = [&](const QTextCharFormat &before, bool fence) {
      auto f = before;
      update(f);
      if (fence || (before.fontFixedPitch() && !before.isImageFormat()))
        f = Markdown::codeEffects(before,f,fence);
      if (!before.fontFixedPitch()) preserveLink(before, f);
      else if (before.isAnchor() && !f.hasProperty(QTextFormat::ForegroundBrush))
        f.setForeground(Markdown::paperPalette().link());
      return f;
    };
    selectedFragments(c, [&](int from, int to, const QTextFragment &frag, bool fence) {
      const auto before = frag.charFormat();
      const auto f = changed(before,fence);
      if (f != before)
        appendTextFormats(runs, fonts, frag, from, to, f);
    }, effect, [&](const QTextBlock &b) {
      const auto before = QTextCursor(b).blockCharFormat();
      const auto f = changed(before,true);
      if (f != before) markers.append({b.position(),f});
    });
    Markdown::applyFormats(c, runs, markers);
  }
public:
  static QList<QPair<int, int>> inlineCodeRanges(const QTextBlock &block) {
    QList<QPair<int, int>> result;
    if (!block.isValid() || Markdown::verbatim(block))
      return result;
    int start = -1, end = -1;
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto f = frag.charFormat();
      const bool code = f.fontFixedPitch() && !f.isImageFormat();
      const int from = frag.position();
      const int to = from + frag.length();
      if (code) {
        if (start >= 0 && from == end)
          end = to;
        else {
          if (start >= 0)
            result.append({start, end});
          start = from;
          end = to;
        }
      } else if (start >= 0) {
        result.append({start, end});
        start = -1;
        end = -1;
      }
    }
    if (start >= 0)
      result.append({start, end});
    return result;
  }

  bool cursorInInlineCode(const QTextCursor &cursor) const {
    if (Markdown::verbatim(cursor.block()))
      return false;
    const auto ranges = inlineCodeRanges(cursor.block());
    if (cursor.hasSelection()) {
      const int start = cursor.selectionStart();
      const int end = cursor.selectionEnd();
      for (const auto &range : ranges)
        if (range.second > start && range.first < end)
          return true;
      return false;
    }
    const int pos = cursor.position();
    for (const auto &range : ranges) {
      if (pos >= range.first && pos < range.second)
        return true;
      if (pos == range.second && cursor.charFormat().fontFixedPitch())
        return true;
    }
    return ranges.isEmpty() && cursor.charFormat().fontFixedPitch();
  }

  bool codeOnly() const {
    const auto c = page->textCursor();
    if (!c.hasSelection())
      return Markdown::verbatim(c.block()) || c.charFormat().fontFixedPitch();
    bool code = false;
    for (auto b = page->document()->findBlock(c.selectionStart());
         b.isValid() && b.position() < c.selectionEnd(); b = b.next()) {
      if (Markdown::verbatim(b)) {
        code = true;
        continue;
      }
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        if (frag.position() >= c.selectionEnd() ||
            frag.position() + frag.length() <= c.selectionStart())
          continue;
        if (!frag.charFormat().fontFixedPitch())
          return false;
        code = true;
      }
    }
    return code;
  }

  bool cursorInFormula(const QTextCursor &cursor) const {
    auto check = [&](const QTextBlock &b) {
      if (!b.isValid() || Markdown::code(b))
        return false;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        if (!FormulaMeta::isFormula(frag.charFormat()))
          continue;
        const int from = frag.position();
        const int to = from + frag.length();
        if (cursor.hasSelection()) {
          if (to > cursor.selectionStart() && from < cursor.selectionEnd())
            return true;
        } else if (cursor.position() >= from && cursor.position() <= to) {
          return true;
        }
      }
      return false;
    };
    if (!cursor.hasSelection())
      return check(cursor.block());
    auto *doc = page->document();
    for (auto b = doc->findBlock(cursor.selectionStart());
         b.isValid() && b.position() < cursor.selectionEnd(); b = b.next())
      if (check(b))
        return true;
    return false;
  }
  static void defaultTextSize(QTextCharFormat &f, const QTextDocument *doc, int level) {
    f.clearProperty(QTextFormat::FontSizeAdjustment);
    f.clearProperty(InlineMeta::PointSize);
    f.clearProperty(MonoMeta::BasePointSize);
    if (f.hasProperty(InlineMeta::ExtraCss)) {
      const auto css = SourceFormat::withoutProperty(f.stringProperty(InlineMeta::ExtraCss), "font-size");
      if (css.isEmpty())
        f.clearProperty(InlineMeta::ExtraCss);
      else
        f.setProperty(InlineMeta::ExtraCss, css);
    }
    const bool computed = level > 0 || f.fontFixedPitch();
    const double points = computed ? doc->defaultFont().pointSizeF() * guidanceHeadingScale(level) : 0;
    ZoomMeta::setDisplayPointSize(f, points, ZoomMeta::factor(doc), computed);
  }

  // Font controls use document points. Only the layout uses zoomed points.
  double logicalSize(const QTextCharFormat &f) const {
    const auto level = page->textCursor().blockFormat().headingLevel();
    return Prose::Style(f).points(Prose::Style::defaultPoints(page->document()) * guidanceHeadingScale(level));
  }

  void applyTextSize(double points) {
    auto cursor = page->textCursor();
    if (page->isReadOnly())
      return;
    auto *doc = cursor.document();
    cursor.beginEditBlock();
    changeCodeFontSizes({}, points);
    if (points > 0) {
      if (cursor.hasSelection() || !cursorInInlineCode(cursor))
        changeText([&](QTextCharFormat &f) {
          const auto zoom = ZoomMeta::factor(doc);
          ZoomMeta::setDisplayPointSize(f, points * zoom, zoom);
          f.clearProperty(QTextFormat::FontSizeAdjustment);
        });
    } else if (cursor.hasSelection()) {
      QList<Markdown::FormatChange> runs;
      selectedTextRuns(cursor, [&](int from, int to, QTextCharFormat f) {
        const auto before = f;
        defaultTextSize(f, doc, doc->findBlock(from).blockFormat().headingLevel());
        if (f != before)
          runs.append({from, to, f});
      });
      Markdown::applyFormats(cursor, runs);
      // A list marker's size is inherited by the whole item on HTML import.
      for (auto b = doc->findBlock(cursor.selectionStart());
           b.isValid() && b.position() < cursor.selectionEnd(); b = b.next()) {
        if (!b.textList() || cursor.selectionStart() > b.position() ||
            cursor.selectionEnd() < b.position() + b.length() - 1)
          continue;
        auto f = b.charFormat();
        defaultTextSize(f, doc, b.blockFormat().headingLevel());
        if (f != b.charFormat())
          QTextCursor(b).setBlockCharFormat(f);
      }
    } else if (!cursorInInlineCode(cursor)) {
      changeText([&](QTextCharFormat &f) {
        defaultTextSize(f, doc, cursor.blockFormat().headingLevel());
      });
    }
    cursor.endEditBlock();
  }

  // Zero selects the enclosing style; a negative value steps the current size.
  void changeCodeFontSizes(std::function<double(double)> nextSize,
                           double absolutePoints = -1.0) {
    auto *doc = page->document();
    const QTextCursor original = page->textCursor();
    const bool hasSelection = original.hasSelection();
    const int selStart = hasSelection ? original.selectionStart()
                                      : original.position();
    const int selEnd = hasSelection ? original.selectionEnd()
                                    : original.position();
    const double factor = ZoomMeta::factor(doc);
    const auto basePoints = Prose::Style::defaultPoints(doc);
    auto targetFor = [&](double current) {
      if (absolutePoints > 0)
        return absolutePoints;
      const auto next = nextSize(current);
      return next > 0.01 ? next : current;
    };
    QList<Markdown::FormatChange> changes;
    QList<QPair<int, QTextCharFormat>> blockChanges;
    auto resized = [&](const QTextCharFormat &format, int level) {
      QTextCharFormat next = format;
      if (absolutePoints == 0) {
        defaultTextSize(next, doc, level);
        return next;
      }
      const bool cjkMono =
          format.hasProperty(MonoMeta::BasePointSize) &&
          format.property(MonoMeta::BasePointSize).toDouble() > 0.1;
      const double target = targetFor(Prose::Style(format).points(basePoints * guidanceHeadingScale(level)));
      next.clearProperty(FontMeta::AutoSize);
      if (cjkMono)
        next.setProperty(MonoMeta::BasePointSize, target);
      else
        ZoomMeta::setDisplayPointSize(next, target * factor, factor);
      next.clearProperty(QTextFormat::FontSizeAdjustment);
      return next;
    };
    auto changeFragment = [&](int from, int to, const QTextCharFormat &format, int level) {
      if (from >= to)
        return;
      const auto next = resized(format, level);
      if (next != format)
        changes.append({from, to, next});
    };
    auto processBlockCode = [&](QTextBlock block) {
      if (!Markdown::code(block))
        return;
      for (QTextBlock b = block; b.isValid(); b = b.next()) {
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          changeFragment(frag.position(), frag.position() + frag.length(),
                         frag.charFormat(), 0);
        }
        QTextCursor bc(doc);
        bc.setPosition(b.position());
        const auto bcf = bc.blockCharFormat();
        const auto next = resized(bcf, 0);
        if (next != bcf)
          blockChanges.append({b.position(), next});
        if (!Markdown::sameCodeBlock(b, b.next()))
          break;
      }
    };
    QSet<int> codeRunStarts;
    auto addCodeRun = [&](QTextBlock block) {
      if (!Markdown::code(block))
        return;
      QTextBlock first = block;
      while (Markdown::sameCodeBlock(first, first.previous()))
        first = first.previous();
      if (codeRunStarts.contains(first.position()))
        return;
      codeRunStarts.insert(first.position());
      processBlockCode(first);
    };
    QSet<int> formulaPositions;
    auto addFormulaImages = [&](QTextBlock block) {
      if (!block.isValid() || Markdown::code(block))
        return;
      for (auto it = block.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto cf = frag.charFormat();
        if (!FormulaMeta::isFormula(cf))
          continue;
        const int from = frag.position();
        const int to = from + frag.length();
        const bool touched =
            hasSelection ? (to > selStart && from < selEnd)
                         : (selStart >= from && selStart <= to);
        if (!touched || formulaPositions.contains(from))
          continue;
        formulaPositions.insert(from);
        const double inherited = basePoints * guidanceHeadingScale(block.blockFormat().headingLevel());
        const double target = absolutePoints == 0 ? inherited : targetFor(Prose::Style(cf).points(inherited));
        if (target <= 0)
          continue;
        QTextCharFormat next = cf;
        FormulaMeta::setBaseFontSize(next, target, factor, absolutePoints == 0);
        if (next != cf)
          changes.append({from, to, next});
      }
    };
    QList<QPair<QTextBlock, QPair<int, int>>> inlineSegments;
    auto addInlineSegments = [&](QTextBlock block) {
      for (const auto &range : inlineCodeRanges(block)) {
        const bool touched = EffectKernel::touchesCode(range.first,range.second,selStart,selEnd,
                                                        page->currentCharFormat().fontFixedPitch());
        if (touched)
          inlineSegments.append({block, range});
      }
    };
    auto collect = [&](const QTextBlock &b) {
      if (Markdown::code(b))
        addCodeRun(b);
      else {
        addInlineSegments(b);
        addFormulaImages(b);
      }
    };
    if (hasSelection) {
      for (auto b = doc->findBlock(selStart); b.isValid() && b.position() < selEnd; b = b.next())
        if (b.position() + b.length() > selStart)
          collect(b);
    } else {
      collect(original.block());
    }
    for (const auto &item : inlineSegments) {
      const QTextBlock &b = item.first;
      const int from = item.second.first, to = item.second.second;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const int a = qMax(from, frag.position());
        const int z = qMin(to, frag.position() + frag.length());
        if (a < z)
          changeFragment(a, z, frag.charFormat(), b.blockFormat().headingLevel());
      }
    }
    if (!hasSelection && changes.isEmpty() && blockChanges.isEmpty() &&
        original.charFormat().fontFixedPitch() &&
        !Markdown::code(original.block())) {
      page->setCurrentCharFormat(resized(original.charFormat(), original.blockFormat().headingLevel()));
      return;
    }
    if (changes.isEmpty() && blockChanges.isEmpty())
      return;
    Markdown::applyFormats(QTextCursor(doc), changes, blockChanges);
    restoreSelection(page, original);
    page->viewport()->update();
  }

  static void restoreSelection(Rendering::BodyEdit *page, const QTextCursor &original) {
    QTextCursor restored = page->textCursor();
    restored.setPosition(original.anchor());
    if (original.hasSelection())
      restored.setPosition(original.position(), QTextCursor::KeepAnchor);
    Rendering::placeCursor(page, restored);
  }

  static qreal chineseIndentWidth(const Rendering::BodyEdit *page, const QTextBlock &block) {
    auto font = block.document()->defaultFont();
    for (auto it = block.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto size = frag.charFormat().fontPointSize();
      if (size > 0 && !frag.text().trimmed().isEmpty()) {
        font.setPointSizeF(size);
        break;
      }
    }
    return qMax(0., QFontMetricsF(font, page->viewport()).horizontalAdvance(QStringLiteral("中中")));
  }

  static constexpr bool isEastAsianCodePoint(uint cp) {
    return (cp >= 0x1100 && cp <= 0x11FF) ||   // Hangul Jamo
           (cp >= 0x2E80 && cp <= 0xA4CF) ||   // CJK radicals, kana, CJK, Yi
           (cp >= 0xA960 && cp <= 0xA97F) ||   // Hangul Jamo Extended-A
           (cp >= 0xAC00 && cp <= 0xD7FF) ||   // Hangul syllables and jamo
           (cp >= 0xF900 && cp <= 0xFAFF) ||   // CJK compatibility ideographs
           (cp >= 0xFE10 && cp <= 0xFE1F) ||   // Vertical forms
           (cp >= 0xFE30 && cp <= 0xFE6F) ||   // CJK compatibility forms
           (cp >= 0xFF00 && cp <= 0xFFEF) ||   // Fullwidth and halfwidth forms
           (cp >= 0x1AFF0 && cp <= 0x1B16F) || // Kana extensions
           (cp >= 0x1F200 && cp <= 0x1F2FF) || // Enclosed ideographic supplement
           (cp >= 0x20000 && cp <= 0x3FFFF);   // CJK extension planes
  }
  // Only East Asian scripts and their fullwidth forms keep the primary
  // font. Latin, Greek, Cyrillic, other scripts, punctuation and symbols
  // use the English font.
  static constexpr bool isWesternCodePoint(uint cp) {
    return !isEastAsianCodePoint(cp);
  }
  static constexpr bool isWesternCharacter(QChar ch) {
    return isWesternCodePoint(ch.unicode());
  }
  template<class Visit>
  static void scriptRuns(const QString &text, int start, int end, Visit visit) {
    if (start < 0 || start >= end || end > text.size()) return;
    auto classify = [&](int at, int *width) {
      uint cp = text.at(at).unicode();
      int count = 1;
      if (text.at(at).isHighSurrogate() && at + 1 < end && text.at(at + 1).isLowSurrogate()) {
        cp = QChar::surrogateToUcs4(text.at(at), text.at(at + 1));
        count = 2;
      }
      if (width)
        *width = count;
      return isWesternCodePoint(cp);
    };
    while (start < end) {
      int width = 1;
      const bool western = classify(start, &width);
      int next = start + width;
      while (next < end) {
        int nextWidth = 1;
        if (classify(next, &nextWidth) != western)
          break;
        next += nextWidth;
      }
      visit(start, next, western);
      start = next;
    }
  }
  static QTextListFormat::Style listKind(const QTextBlock &block) {
    const auto *list = block.textList();
    if (!list)
      return QTextListFormat::ListStyleUndefined;
    switch (list->format().style()) {
    case QTextListFormat::ListDisc:
    case QTextListFormat::ListCircle:
    case QTextListFormat::ListSquare:
      return QTextListFormat::ListDisc;
    case QTextListFormat::ListStyleUndefined:
      return QTextListFormat::ListStyleUndefined;
    default:
      return QTextListFormat::ListDecimal;
    }
  }
  static void stripLayout(const QTextCursor &range) {
    auto *doc = range.document();
    const auto fonts = ScriptFonts::defaults(doc->defaultFont());
    QList<Markdown::FormatChange> changes;
    auto clear = [&](int start, int end) {
      for (auto b = doc->findBlock(start); b.isValid() && b.position() < end; b = b.next()) {
        const bool full = start <= b.position() && end >= b.position() + b.length() - 1;
        if (full) {
          QTextCursor line(b);
          auto block = LayoutMeta::logicalSpacing(b.blockFormat());
          block.clearProperty(QTextFormat::PageBreakPolicy);
          block.clearProperty(LayoutMeta::LineSpacing);
          block.clearProperty(QTextFormat::BackgroundBrush);
          if (Markdown::bodyLine(b)) {
            auto clean = Markdown::standardParagraphFormat(doc);
            for (int key : {BlockMeta::HardBreak, BlockMeta::Anchors})
              if (block.hasProperty(key))
                clean.setProperty(key, block.property(key));
            block = clean;
          }
          line.setBlockFormat(block);
          if (!line.currentTable())
            line.setBlockCharFormat(Markdown::withoutCss(b.charFormat()));
        }
        for (auto it = b.begin(); !it.atEnd(); ++it) {
          const auto frag = it.fragment();
          const int from = qMax(start, frag.position()), to = qMin(end, frag.position() + frag.length());
          if (from >= to)
            continue;
          auto f = Markdown::withoutCss(frag.charFormat());
          if (f.isAnchor())
            f.setForeground(Markdown::paperPalette().link());
          if (FormulaMeta::isFormula(f))
            FormulaMeta::setBaseFontSize(f, doc->defaultFont().pointSizeF() *
                                         guidanceHeadingScale(b.blockFormat().headingLevel()), 1, true);
          appendTextFormats(changes,fonts,frag,from,to,f);
        }
      }
    };
    int row, rows, col, cols;
    range.selectedTableCells(&row, &rows, &col, &cols);
    auto *table = range.currentTable();
    if (table && rows > 0) {
      for (int r = row; r < row + rows; ++r)
        for (int c = col; c < col + cols; ++c) {
          auto cell = table->cellAt(r, c);
          if (cell.row() != r || cell.column() != c)
            continue;
          auto f = cell.format();
          f.clearBackground();
          cell.setFormat(f);
          clear(cell.firstPosition(), cell.lastPosition());
        }
    } else {
      clear(range.selectionStart(), range.selectionEnd());
    }
    Markdown::applyFormats(QTextCursor(doc), changes);
  }
  void applyDefaultFont(bool markdownOnly = false) {
    auto *doc = page->document();
    if (!doc)
      return;
    const auto fonts = ScriptFonts::defaults(doc->defaultFont());
    auto makeDefault = [&](QTextCharFormat f, bool western) {
      f = Markdown::textFormat(f);
      if (markdownOnly) {
        f = Markdown::withoutCss(f);
        if (f.isAnchor())
          f.setForeground(page->palette().link());
      }
      f.clearProperty(FontMeta::Queue);
      f.clearProperty(FontMeta::English);
      f.clearProperty(FontMeta::MissingFamilies);
      f.clearProperty(QTextFormat::FontFamilies);
      fonts.apply(f, western);
      return f;
    };
    auto original = page->textCursor();
    if (!original.hasSelection()) {
      if (markdownOnly || Markdown::code(original.block()))
        return;
      auto f = textInputFormat(page);
      if (!Markdown::supportsScriptFont(f))
        return;
      f = makeDefault(f, false);
      page->setCurrentCharFormat(f);
      page->viewport()->update();
      page->setFocus();
      return;
    }
    QList<Markdown::FormatChange> changes;
    QList<QTextBlock> items;
    const int start = original.selectionStart(), end = original.selectionEnd();
    for (auto b = doc->findBlock(start);
         b.isValid() && b.position() < end; b = b.next()) {
      if (Markdown::code(b))
        continue;
      if (b.textList() && start <= b.position() && end >= b.position() + b.length() - 1)
        items.append(b);
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        auto frag = it.fragment();
        const auto f = frag.charFormat();
        if (!Markdown::supportsScriptFont(f))
          continue;
        const int from = qMax(start, frag.position());
        const int to = qMin(end, frag.position() + frag.length());
        if (from >= to)
          continue;
        const QString text = frag.text();
        const int base = frag.position();
        scriptRuns(text, from - base, to - base, [&](int i, int j, bool western) {
          auto next = makeDefault(f, western);
          if (markdownOnly && b.blockFormat().headingLevel() > 0) {
            const auto zoom = ZoomMeta::factor(doc);
            ZoomMeta::setDisplayPointSize(next, doc->defaultFont().pointSizeF() *
                guidanceHeadingScale(b.blockFormat().headingLevel()), zoom, true);
          }
          if (next != f)
            changes.append({base + i, base + j, next});
        });
      }
    }
    if (changes.isEmpty() && items.isEmpty())
      return;
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &item : items) {
      edit.setPosition(item.position());
      edit.setBlockCharFormat(makeDefault(item.charFormat(), listKind(item) == QTextListFormat::ListDecimal));
    }
    Markdown::setFormats(edit, changes);
    edit.endEditBlock();
    restoreSelection(page, original);
    page->viewport()->update();
    page->setFocus();
  }

  void applyFontConfig(const QStringList &primary, const QString &english) {
    auto original = page->textCursor();
    if (!original.hasSelection())
      return;
    if (primary.isEmpty() && english.isEmpty())
      return applyDefaultFont();
    changeSelection([&](QTextCharFormat &f) {
      f.clearProperty(FontMeta::MissingFamilies);
      f.setProperty(FontMeta::Queue, primary);
      f.setProperty(FontMeta::English, english);
    });
    restoreSelection(page, original);
    page->viewport()->update();
  }

  static void saveDefaultFamily(const QStringList &queue, const QString &english) {
    preferences().remove("font");
    if (queue.isEmpty()) {
      preferences().remove("fontQueue");
      preferences().remove("englishFontOverride");
      preferences().setValue("useFontQueue", false);
    } else {
      preferences().setValue("fontQueue", queue);
      preferences().setValue("englishFontOverride", english);
    }
  }
  void fonts(std::function<void()> applyGlobal,
             std::function<void()> applyCodeFont = {}, bool defaultsOnly = false) {
    defaultsOnly |= page->isReadOnly();
    auto sizeRow = [](QFormLayout *form, QDoubleSpinBox *points) {
      auto *row = new QHBoxLayout;
      auto *reset = new QCheckBox("<默认>");
      row->addWidget(points, 1);
      row->addWidget(reset);
      QObject::connect(reset, &QCheckBox::toggled, points, &QWidget::setDisabled);
      form->addRow("字号", row);
      return reset;
    };
    if (!defaultsOnly && codeOnly()) {
      QDialog dialog(page);
      dialog.setWindowTitle("代码字号");
      QFormLayout form(&dialog);
      const auto f = page->textCursor().charFormat();
      QDoubleSpinBox points;
      points.setRange(5, 200);
      points.setValue(logicalSize(f));
      const double initial = points.value();
      auto *reset = sizeRow(&form, &points);
      QDialogButtonBox buttons(QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
      form.addRow(&buttons);
      QObject::connect(&buttons, &QDialogButtonBox::accepted, &dialog, &QDialog::accept);
      QObject::connect(&buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
      if (dialog.exec() == QDialog::Accepted) {
        auto edit = page->textCursor();
        edit.beginEditBlock();
        if (reset->isChecked() || points.value() != initial)
          changeCodeFontSizes({}, reset->isChecked() ? 0 : points.value());
        edit.endEditBlock();
      }
      return;
    }
    auto all = QFontDatabase::families();
    if (!all.contains(QApplication::font().family()))
      all.prepend(QApplication::font().family());
    auto cursor = page->textCursor();
    const bool selected = !defaultsOnly && cursor.hasSelection();
    const auto currentFormat = selected ? cursor.charFormat() : QTextCharFormat{};
    QStringList queue;
    QString english;
    const bool explicitQueue = FontMeta::hasQueue(currentFormat);
    const bool localFamily = selected && !FontMeta::inheritedFamily(currentFormat);
    if (explicitQueue) {
      const auto resolved = ScriptFonts::defaults(page->document()->defaultFont()).forFormat(currentFormat);
      queue = resolved.primary;
      english = resolved.english;
    } else if (localFamily) {
      queue = currentFormat.fontFamilies().toStringList();
    } else {
      queue = preferences().value("fontQueue").toStringList();
      english = preferences().value("englishFontOverride").toString();
    }
    if (queue.isEmpty()) {
      const auto families = currentFormat.fontFamilies().toStringList();
      if (!families.isEmpty() && Markdown::supportsScriptFont(currentFormat))
        queue = families;
      else if (preferences().contains("font"))
        queue << preferences().value("font").toString();
      else {
        const auto defaults = page->document()->defaultFont().families();
        if (!defaults.isEmpty())
          queue = defaults;
        else
          queue << QApplication::font().family();
      }
    }
    const auto originalQueue = queue;
    queue.removeIf([&](const QString &s) { return !all.contains(s); });
    if (queue.isEmpty())
      queue << QApplication::font().family();
    double initialSize =
        preferences()
            .value("fontSize", QFontInfo(QApplication::font()).pointSizeF())
            .toDouble();
    if (selected)
      initialSize = logicalSize(currentFormat);

    QDialog dialog(page);
    dialog.setWindowTitle("字体选项");
    dialog.setMinimumWidth(500);
    auto *layout = new QVBoxLayout(&dialog);
    auto *form = new QFormLayout;
    layout->addLayout(form);

    auto *fontField = new QWidget;
    auto *fontFieldLayout = new QVBoxLayout(fontField);
    fontFieldLayout->setContentsMargins(0, 0, 0, 0);
    auto *useDefaultFont = new QCheckBox("使用默认字体");
    fontFieldLayout->addWidget(useDefaultFont);
    auto *useQueue = new QCheckBox("使用字体队列");
    fontFieldLayout->addWidget(useQueue);

    auto *singleFont = new ChoiceBox;
    singleFont->setEditable(true);
    singleFont->setInsertPolicy(QComboBox::NoInsert);
    singleFont->addItems(all);
    singleFont->completer()->setFilterMode(Qt::MatchContains);
    singleFont->setCurrentText(queue.value(0));
    fontFieldLayout->addWidget(singleFont);

    auto *queueContainer = new QWidget;
    auto *queueLayout = new QVBoxLayout(queueContainer);
    queueLayout->setContentsMargins(0, 0, 0, 0);
    auto *queueList = new QListWidget;
    queueList->setMinimumHeight(110);
    queueList->setSelectionMode(QAbstractItemView::SingleSelection);
    queueLayout->addWidget(queueList);
    for (const auto &name : queue)
      queueList->addItem(name);

    auto *row = new QHBoxLayout;
    auto *addCombo = new ChoiceBox;
    addCombo->setEditable(true);
    addCombo->addItems(all);
    addCombo->completer()->setFilterMode(Qt::MatchContains);
    addCombo->setInsertPolicy(QComboBox::NoInsert);
    auto *addButton = new QPushButton("添加");
    auto *removeButton = new QPushButton("移除");
    auto *upButton = new QPushButton("上移");
    auto *downButton = new QPushButton("下移");
    row->addWidget(addCombo, 1);
    row->addWidget(addButton);
    row->addWidget(removeButton);
    row->addWidget(upButton);
    row->addWidget(downButton);
    queueLayout->addLayout(row);
    fontFieldLayout->addWidget(queueContainer);
    form->addRow("字体", fontField);

    const bool savedQueueMode = explicitQueue || localFamily
        ? queue.size() > 1 : preferences().value("useFontQueue", queue.size() > 1).toBool();
    useQueue->setChecked(savedQueueMode);

    // Only the effective override participates in layout. Remember the
    // picker separately so disabling it does not lose the user's choice.
    auto *englishRow = new QHBoxLayout;
    auto *useEnglish = new QCheckBox("启用");
    useEnglish->setObjectName("useEnglishFont");
    useEnglish->setToolTip("关闭后，英文使用正文的字体或字体队列。");
    useEnglish->setChecked(!english.isEmpty());
    auto *englishCombo = new ChoiceBox;
    englishCombo->setObjectName("englishFontFamily");
    englishCombo->addItems(all);
    const auto choice = english.isEmpty()
        ? preferences().value("lastEnglishFont", "Times New Roman").toString() : english;
    if (!choice.isEmpty() && !all.contains(choice))
      englishCombo->addItem(choice);
    englishCombo->setCurrentText(choice);
    englishRow->addWidget(useEnglish);
    englishRow->addWidget(englishCombo, 1);
    form->addRow("英文字体覆盖", englishRow);
    auto *points = new QDoubleSpinBox;
    points->setRange(5.0, 200.0);
    points->setDecimals(1);
    points->setSingleStep(1.0);
    points->setSuffix(" pt");
    points->setValue(initialSize);
    initialSize = points->value();
    auto *resetSize = selected ? sizeRow(form, points) : nullptr;
    if (!selected)
      form->addRow("字号", points);

    auto monoFamilies = monospaceFamilies();
    QString selectedCodeFont = codeFontFamily();
    if (!monoFamilies.contains(selectedCodeFont))
      monoFamilies.prepend(selectedCodeFont);

    auto *codeRow = new QHBoxLayout;
    auto *codeCurrent = new QLabel(selectedCodeFont);
    auto *codeButton = new QPushButton("选择…");
    codeButton->setObjectName("chooseCodeFont");
    codeRow->addWidget(codeCurrent, 1);
    codeRow->addWidget(codeButton);
    QObject::connect(codeButton, &QPushButton::clicked, &dialog, [&] {
      QDialog codeDialog(&dialog);
      codeDialog.setWindowTitle("默认等宽字体");
      codeDialog.resize(440, 360);
      auto *layout = new QVBoxLayout(&codeDialog);
      layout->addWidget(new QLabel(
          "用于全局代码显示（代码块、行内代码及源码模式）："));
      auto *list = new QListWidget;
      list->addItems(monoFamilies);
      const auto matches = list->findItems(selectedCodeFont, Qt::MatchExactly);
      if (!matches.isEmpty())
        list->setCurrentItem(matches.first());
      layout->addWidget(list, 1);
      auto *preview = new QLabel("代码示例：int main() { return 0; }");
      preview->setMinimumHeight(42);
      layout->addWidget(preview);
      auto refreshPreview = [&](const QString &family) {
        QFont f;
        f.setFamilies({family});
        f.setFixedPitch(true);
        f.setStyleHint(QFont::Monospace);
        f.setPointSizeF(11.0);
        preview->setFont(f);
      };
      if (list->currentItem())
        refreshPreview(list->currentItem()->text());
      QObject::connect(list, &QListWidget::currentTextChanged, &codeDialog,
                       [&](const QString &family) { refreshPreview(family); });
      auto *buttons = new QDialogButtonBox(
          QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
      layout->addWidget(buttons);
      QObject::connect(buttons, &QDialogButtonBox::accepted, &codeDialog,
                       &QDialog::accept);
      QObject::connect(buttons, &QDialogButtonBox::rejected, &codeDialog,
                       &QDialog::reject);
      if (codeDialog.exec() == QDialog::Accepted && list->currentItem()) {
        selectedCodeFont = list->currentItem()->text();
        codeCurrent->setText(selectedCodeFont);
      }
    });
    form->addRow("默认等宽字体", codeRow);

    auto currentQueue = [&] {
      QStringList result;
      for (int i = 0; i < queueList->count(); ++i)
        result << queueList->item(i)->text();
      return result;
    };
    const bool usingDefault = selected ? !explicitQueue && !localFamily :
        !preferences().contains("fontQueue") && !preferences().contains("font") &&
        !preferences().contains("englishFontOverride");
    useDefaultFont->setChecked(usingDefault);
    auto refreshModes = [&] {
      const bool defaultMode = useDefaultFont->isChecked();
      const bool queueMode = useQueue->isChecked() && !defaultMode;
      englishCombo->setEnabled(useEnglish->isChecked() && !defaultMode);
      useQueue->setEnabled(!defaultMode);
      singleFont->setEnabled(!defaultMode);
      queueContainer->setEnabled(!defaultMode);
      queueContainer->setVisible(queueMode);
      singleFont->setVisible(!defaultMode && !queueMode);
      if (queueMode && queueList->count() == 0) {
        const QString name = singleFont->currentText().trimmed();
        if (!name.isEmpty())
          queueList->addItem(name);
      }
    };
    QObject::connect(useDefaultFont, &QCheckBox::toggled, &dialog, [&](bool checked) {
      if (checked) {
        QSignalBlocker reset(useEnglish);
        const auto inherited = selected ? preferences().value("englishFontOverride").toString() : QString();
        useEnglish->setChecked(!inherited.isEmpty());
        if (!inherited.isEmpty()) englishCombo->setCurrentText(inherited);
      }
      refreshModes();
    });
    QObject::connect(useEnglish, &QCheckBox::toggled, &dialog, [&](bool) {
      if (useDefaultFont->isChecked()) useDefaultFont->setChecked(false);
      else refreshModes();
    });
    QObject::connect(useQueue, &QCheckBox::toggled, &dialog,
                     [&](bool) { refreshModes(); });
    refreshModes();
    QObject::connect(addButton, &QPushButton::clicked, &dialog, [&] {
      const QString name = addCombo->currentText().trimmed();
      if (name.isEmpty())
        return;
      if (!all.contains(name)) {
        QMessageBox::warning(&dialog, "字体", "请选择已安装的字体。");
        return;
      }
      if (queueList->findItems(name, Qt::MatchExactly).isEmpty())
        queueList->addItem(name);
    });
    QObject::connect(addCombo->lineEdit(), &QLineEdit::returnPressed, addButton,
                     &QPushButton::click);
    QObject::connect(removeButton, &QPushButton::clicked, &dialog, [&] {
      delete queueList->takeItem(queueList->currentRow());
    });
    QObject::connect(upButton, &QPushButton::clicked, &dialog, [&] {
      const int rowIndex = queueList->currentRow();
      if (rowIndex <= 0)
        return;
      auto *item = queueList->takeItem(rowIndex);
      queueList->insertItem(rowIndex - 1, item);
      queueList->setCurrentRow(rowIndex - 1);
    });
    QObject::connect(downButton, &QPushButton::clicked, &dialog, [&] {
      const int rowIndex = queueList->currentRow();
      if (rowIndex < 0 || rowIndex >= queueList->count() - 1)
        return;
      auto *item = queueList->takeItem(rowIndex);
      queueList->insertItem(rowIndex + 1, item);
      queueList->setCurrentRow(rowIndex + 1);
    });
    auto *actions = new QDialogButtonBox(QDialogButtonBox::Cancel);
    auto *saveButton = actions->addButton("保存", QDialogButtonBox::ActionRole);
    auto *globalButton =
        actions->addButton("设置为默认", QDialogButtonBox::ActionRole);
    if (resetSize)
      QObject::connect(resetSize, &QCheckBox::toggled, globalButton, &QWidget::setDisabled);
    layout->addWidget(actions);
    QObject::connect(actions, &QDialogButtonBox::rejected, &dialog,
                     &QDialog::reject);
    QObject::connect(saveButton, &QPushButton::clicked, &dialog,
                     [&] { dialog.done(selected ? 2 : 1); });
    QObject::connect(globalButton, &QPushButton::clicked, &dialog,
                     [&] { dialog.done(1); });
    dialog.adjustSize();
    const int result = dialog.exec();
    if (!result)
      return;
    const bool defaultFontMode = useDefaultFont->isChecked();
    const bool primaryChanged = useQueue->isChecked() != savedQueueMode ||
        (useQueue->isChecked() ? currentQueue() != queue : singleFont->currentText() != queue.first());
    QStringList finalQueue;
    QString finalEnglish;
    if (!defaultFontMode) {
      if (!primaryChanged) {
        // A saved queue can contain aliases absent from this device's picker.
        finalQueue = originalQueue;
      } else if (useQueue->isChecked()) {
        finalQueue = currentQueue();
        if (finalQueue.isEmpty()) {
          QMessageBox::warning(page, "字体", "请至少保留一个字体。");
          return;
        }
      } else {
        const QString name = singleFont->currentText().trimmed();
        if (!all.contains(name)) {
          QMessageBox::warning(page, "字体", "请选择已安装的字体。");
          return;
        }
        finalQueue << name;
      }
      if (useEnglish->isChecked())
        finalEnglish = englishCombo->currentText();
      preferences().setValue("lastEnglishFont", englishCombo->currentText());
    }
    const double finalSize = points->value();
    const QString finalCodeFont = selectedCodeFont.trimmed();
    if (!finalCodeFont.isEmpty()) {
      preferences().setValue("codeFont", finalCodeFont);
    }
    if (!defaultFontMode) {
      preferences().setValue("useFontQueue", useQueue->isChecked());
      QStringList recent = preferences().value("recentFonts").toStringList();
      for (auto it = finalQueue.crbegin(); it != finalQueue.crend(); ++it) {
        recent.removeAll(*it);
        recent.prepend(*it);
      }
      QString composite = finalQueue.join(",");
      if (!finalEnglish.isEmpty())
        composite += "+" + finalEnglish;
      recent.removeAll(composite);
      recent.prepend(composite);
      preferences().setValue("recentFonts", recent.mid(0, 10));
    }
    if (result == 1) {
      saveDefaultFamily(finalQueue, finalEnglish);
      preferences().setValue("fontSize", finalSize);
      if (applyGlobal)
        applyGlobal();
    } else {
      // Saving a family change must not freeze every heading at the
      // displayed size of the selection's active end (or vice versa).
      cursor.beginEditBlock();
      if (defaultFontMode) {
        if (!usingDefault) applyDefaultFont();
      } else if (!primaryChanged && english != finalEnglish) {
        // Changing only the override must preserve each run's own primary
        // queue, including inheritance from the document's current default.
        changeSelection([&](QTextCharFormat &f) {
          if (!FontMeta::hasQueue(f) && !FontMeta::usesFallback(f))
            f.setProperty(FontMeta::Queue, f.fontFamilies().toStringList());
          f.setProperty(FontMeta::English, finalEnglish);
        });
      } else if (primaryChanged || usingDefault)
        applyFontConfig(finalQueue, finalEnglish);
      if (resetSize && resetSize->isChecked())
        applyTextSize(0);
      else if (finalSize != initialSize)
        applyTextSize(finalSize);
      cursor.endEditBlock();
    }
    if (applyCodeFont)
      applyCodeFont();
    page->setFocus();
  }

  void picture(QImage image = {}, QTextCursor target = {}) {
    bool editing = !target.isNull();
    if (!editing)
      target = page->textCursor();
    if (Markdown::code(target.block()))
      return;
    QTextImageFormat format =
        editing ? target.charFormat().toImageFormat() : QTextImageFormat();
    QString name = format.name();
    QString originalName = ImageFiles::original(format);
    const auto base = page->document()->baseUrl();
    auto originalPath = ImageFiles::localPath(base, originalName);
    double initialAngle = format.property(ImageMeta::Rotation).toDouble();
    QImage originalImage;
    auto choose = [&] {
      auto path = QFileDialog::getOpenFileName(
          page, "选择图片", {},
          "图片 (*.png *.jpg *.jpeg *.webp *.bmp *.gif *.svg);;所有文件 (*)");
      if (path.isEmpty())
        return false;
      QImageReader reader(path);
      reader.setAutoTransform(true);
      auto next = reader.read();
      if (next.isNull()) {
        QMessageBox::warning(page, "图片", reader.errorString());
        return false;
      }
      image = next;
      originalImage = next;
      originalName.clear();
      name.clear();
      return true;
    };
    if (editing) {
      originalImage = ImageFiles::read(originalPath);
      if (originalImage.isNull()) {
        const auto displayedPath = ImageFiles::localPath(base, name);
        originalImage = ImageFiles::read(displayedPath);
        if (!originalImage.isNull()) {
          // The displayed file is already rotated. Its name, watcher
          // and final read must all refer to this same new base.
          originalName = name;
          originalPath = displayedPath;
          initialAngle = 0;
        }
      }
      image = originalImage;
    } else {
      if (image.isNull() && !choose())
        return;
      originalImage = image;
    }
    QDialog dialog(page);
    dialog.setWindowTitle(editing ? "编辑图片" : "插入图片");
    auto *form = new QFormLayout(&dialog);
    auto *alt = new QLineEdit(format.stringProperty(QTextFormat::ImageAltText));
    auto *angle = new QDoubleSpinBox;
    angle->setRange(0.0, 359.9);
    angle->setDecimals(1);
    angle->setSingleStep(15.0);
    angle->setSuffix(" °");
    angle->setValue(std::fmod(std::fmod(initialAngle, 360.0) + 360.0, 360.0));
    auto rotatedAspect = [&](double degrees) {
      QImage rotated =
          originalImage.transformed(QTransform().rotate(degrees),
                                    Qt::SmoothTransformation);
      if (rotated.isNull())
        return format.width() > 0 && format.height() > 0
                   ? format.width() / format.height() : 1.0;
      return double(rotated.width()) / qMax(1, rotated.height());
    };
    double aspect = rotatedAspect(angle->value());
    // The spin boxes edit source pixels, independent of zoom and fit.
    const auto placement = ImageMeta::Placement::read(format,true);
    const int initial = placement.width ? placement.width :
        qMin(originalImage.width(),qMax(100,page->viewport()->width()-12));
    auto *w = number(1,8192,initial," px");
    auto *h = number(1,8192,placement.height ? placement.height :
                     ImageMeta::Placement::pixels(initial/aspect)," px");
    const QSize initialSize(w->value(), h->value());
    auto *ratio = new QCheckBox("保持宽高比");
    ratio->setChecked(true);
    auto *restoreAspect = new QPushButton("恢复长宽比");
    auto *restoreSize = new QPushButton("恢复默认尺寸");
    auto *replace = new QPushButton("更换图片");
    form->addRow("替代文字", alt);
    form->addRow("宽度", w);
    form->addRow("高度", h);
    form->addRow("旋转", angle);
    auto *optionsRow = new QWidget;
    auto *optionsLayout = new QHBoxLayout(optionsRow);
    optionsLayout->setContentsMargins(0, 0, 0, 0);
    optionsLayout->addWidget(ratio);
    optionsLayout->addStretch();
    optionsLayout->addWidget(restoreAspect);
    optionsLayout->addWidget(restoreSize);
    auto download = [&] {
      QImage current = originalImage;
      const double degrees = std::fmod(angle->value(), 360.0);
      if (degrees > 0.05 && degrees < 359.95)
        current = originalImage.transformed(QTransform().rotate(degrees),
                                            Qt::SmoothTransformation);
      if (current.isNull()) {
        QMessageBox::warning(&dialog, "下载图片", "没有可下载的图片。");
        return;
      }
      QString path = QFileDialog::getSaveFileName(
          &dialog, "下载图片", "图片.png",
          "PNG 图片 (*.png);;JPEG 图片 (*.jpg *.jpeg);;WebP 图片 (*.webp);;"
          "BMP 图片 (*.bmp)");
      if (path.isEmpty())
        return;
      const QString suffix = QFileInfo(path).suffix().toLower();
      if (suffix.isEmpty())
        path += ".png";
      if (!current.save(path)) {
        QMessageBox::warning(&dialog, "下载图片", "无法保存图片。");
      }
    };
    if (editing) {
      auto *saveImage = new QPushButton("下载图片");
      optionsLayout->addWidget(saveImage);
      QObject::connect(saveImage, &QPushButton::clicked, &dialog, download);
    }
    optionsLayout->addWidget(replace);
    form->addRow(optionsRow);
    QObject::connect(restoreAspect, &QPushButton::clicked, &dialog, [&] {
      ratio->setChecked(true);
      aspect = rotatedAspect(angle->value());
      QSignalBlocker block(h);
      h->setValue(qRound(w->value() / aspect));
    });
    QObject::connect(restoreSize, &QPushButton::clicked, &dialog, [&] {
      QImage rotatedImage =
          originalImage.transformed(QTransform().rotate(angle->value()),
                                    Qt::SmoothTransformation);
      if (rotatedImage.isNull())
        rotatedImage = originalImage;
      ratio->setChecked(true);
      aspect = rotatedAspect(angle->value());
      QSignalBlocker blockW(w);
      QSignalBlocker blockH(h);
      w->setValue(qMax(1, rotatedImage.width()));
      h->setValue(qMax(1, rotatedImage.height()));
    });
    QObject::connect(w, &QSpinBox::valueChanged, &dialog, [&](int x) {
      if (ratio->isChecked()) {
        QSignalBlocker block(h);
        h->setValue(qRound(x / aspect));
      }
    });
    QObject::connect(h, &QSpinBox::valueChanged, &dialog, [&](int y) {
      if (ratio->isChecked()) {
        QSignalBlocker block(w);
        w->setValue(qRound(y * aspect));
      }
    });
    QObject::connect(angle, &QDoubleSpinBox::valueChanged, &dialog,
                     [&](double degrees) {
                       aspect = rotatedAspect(degrees);
                       if (ratio->isChecked()) {
                         QSignalBlocker block(h);
                         h->setValue(qRound(w->value() / aspect));
                       }
                     });
    auto *actions = buttons(dialog, form);
    QToolButton *open = nullptr;
    if (editing) {
      open = new QToolButton(&dialog);
      open->setText("打开方式");
      open->setPopupMode(QToolButton::MenuButtonPopup);
      auto *menu = new QMenu(open);
      open->setMenu(menu);
      actions->addButton(open, QDialogButtonBox::ActionRole);
      const bool local = QFileInfo(originalPath).isFile();
      open->setEnabled(local);
      open->setToolTip(local ? "直接编辑原图，保存后自动更新：\n" + originalPath
                             : "原图不在本机或文件不存在");
      if (local)
        imageFiles.watch(originalPath);
      QObject::connect(open, &QToolButton::clicked, &dialog, [&] {
        ImageFiles::openWith(&dialog, originalPath);
      });
      menu->addAction("默认程序", &dialog, [&] {
        imageFiles.openDefault(originalPath);
      });
      menu->addAction("选择程序…", &dialog, [&] {
        ImageFiles::chooseProgram(&dialog, originalPath);
      });
      QObject::connect(&imageFiles, &ImageFiles::reloaded, &dialog,
                       [&](const QString &path, const QImage &updated) {
        if (originalName.isEmpty() || path != originalPath)
          return;
        originalImage = updated;
        aspect = rotatedAspect(angle->value());
        if (ratio->isChecked()) {
          QSignalBlocker block(h);
          h->setValue(qRound(w->value() / aspect));
        }
      });
    }
    QObject::connect(replace, &QPushButton::clicked, &dialog, [&] {
      if (choose()) {
        if (open)
          open->setEnabled(false);
        QSignalBlocker block(angle);
        angle->setValue(0.0);
        aspect = rotatedAspect(0.0);
        h->setValue(qRound(w->value() / aspect));
      }
    });
    if (!dialog.exec())
      return;
    if (!originalName.isEmpty() && !originalPath.isEmpty()) {
      const auto latest = ImageFiles::read(originalPath);
      if (!latest.isNull())
        originalImage = latest;
    }
    double finalAngle = std::fmod(angle->value(), 360.0);
    if (finalAngle < 0)
      finalAngle += 360.0;
    if (finalAngle > 359.95 || finalAngle < 0.05)
      finalAngle = 0.0;
    QImage finalImage = originalImage;
    bool rotated = finalAngle > 0.0;
    if (rotated)
      finalImage = originalImage.transformed(QTransform().rotate(finalAngle),
                                             Qt::SmoothTransformation);
    if (originalName.isEmpty() || (rotated && !ImageMeta::RotationRecord::asset(originalName)))
      originalName = storeImage(originalImage);
    if (originalName.isEmpty()) {
      QMessageBox::warning(page, "图片", "无法保存图片。");
      return;
    }
    QString finalName = rotated ? storeImage(finalImage) : originalName;
    if (finalName.isEmpty()) {
      QMessageBox::warning(page, "图片", "无法保存图片。");
      return;
    }
    format.setName(finalName);
    if (rotated) {
      format.setProperty(ImageMeta::Original, originalName);
      format.setProperty(ImageMeta::Rotation, finalAngle);
    } else {
      format.clearProperty(ImageMeta::Original);
      format.clearProperty(ImageMeta::Rotation);
    }
    format.setProperty(QTextFormat::ImageAltText, alt->text());
    const bool resized = QSize(w->value(), h->value()) != initialSize;
    if (resized || !editing || name.isEmpty()) {
      const double zoom=ZoomMeta::factor(page->document());
      if (resized || format.hasProperty(ImageMeta::ExplicitSize))
        ImageMeta::Placement::setSize(format,w->value(),h->value(),zoom);
      else {
        ZoomMeta::setDisplayImageSize(format,w->value()*zoom,h->value()*zoom,zoom);
        format.clearProperty(ImageMeta::WantedWidth);
        format.clearProperty(ImageMeta::WantedHeight);
      }
    }
    target.insertImage(format);
    Rendering::placeCursor(page, target);
  }

  void insertPastedImage(const QImage &image) {
    if (image.isNull())
      return;
    QTextCursor target = page->textCursor();
    if (Markdown::code(target.block()))
      return;
    const QString name = storeImage(image);
    if (name.isEmpty()) {
      QMessageBox::warning(page, "图片", "无法保存图片。");
      return;
    }
    const double zoom = ZoomMeta::factor(page->document());
    const auto size = image.deviceIndependentSize();
    QTextImageFormat format;
    format.setName(name);
    ZoomMeta::setDisplayImageSize(format, size.width() * zoom, size.height() * zoom, zoom);
    target.beginEditBlock();
    target.insertImage(format);
    target.endEditBlock();
    Rendering::placeCursor(page, target);
  }

  void table(bool pure, const std::function<void(QTextTable *)> &placeNew) {
    auto cursor = page->textCursor();
    if (Markdown::code(cursor.block()))
      return;
    auto *table = cursor.currentTable();
    QDialog dialog(page);
    dialog.setWindowTitle(table ? "编辑表格" : "插入表格");
    auto *form = new QFormLayout(&dialog);
    auto *rows = number(1, 500, table ? table->rows() : 3);
    auto *columns = number(1, 50, table ? table->columns() : 3);
    auto *padding =
        number(0, 60, table ? Markdown::basePadding(table) : 5, " px");
    auto widths = table ? Markdown::baseWidths(table) : QList<int>();
    const auto initialWidths = widths;
    auto *width = number(0, 4000, widths.value(0), " px");
    width->setSpecialValueText("铺满");
    width->setEnabled(!pure);
    padding->setEnabled(!pure);
    form->addRow("行数（含表头）", rows);
    form->addRow("列数", columns);
    form->addRow("每列宽度", width);
    form->addRow("单元格边距", padding);
    QSpinBox *single = nullptr;
    int current = 0;
    if (table) {
      current = table->cellAt(cursor).column();
      single = number(0, 4000, widths.value(current), " px");
      single->setSpecialValueText("同其他列");
      single->setEnabled(!pure);
      form->addRow("当前列宽", single);
    }
    buttons(dialog, form);
    if (!dialog.exec())
      return;
    if (table &&
        (rows->value() < table->rows() ||
         columns->value() < table->columns()) &&
        QMessageBox::question(page, "缩小表格",
                              "将删除末尾超出范围的单元格，继续？",
                              QMessageBox::Yes | QMessageBox::No,
                              QMessageBox::No) != QMessageBox::Yes)
      return;
    cursor.beginEditBlock();
    const bool creating=!table;
    if (creating)
      table = cursor.insertTable(rows->value(), columns->value());
    else
      table->resize(rows->value(), columns->value());
    bool uniform = width->value() != widths.value(0) || widths.isEmpty();
    if (uniform)
      widths.fill(width->value(), columns->value());
    while (widths.size() < columns->value())
      widths << width->value();
    if (single && current < columns->value() &&
        (!uniform ||
         single->value() != initialWidths.value(current))) {
      if (single->value() > 0 && single->value() != width->value()) {
        for (int &w : widths)
          if (!w)
            w = qMax(30, page->viewport()->width() / columns->value());
        widths[current] = single->value();
      } else
        widths[current] = width->value();
    }
    if (!pure && (widths != initialWidths || !table->format().boolProperty(TableMeta::ContentFit))) {
      auto f = table->format();
      f.clearProperty(TableMeta::ContentFit);
      table->setFormat(f);
    }
    Markdown::layoutTable(table, widths, padding->value());
    if (creating && !width->value()) placeNew(table);
    cursor.endEditBlock();
    Rendering::placeCursor(page, table->cellAt(0, 0).firstCursorPosition());
    page->setFocus();
  }
};

static_assert(Formatting::isWesternCharacter(u'A') && Formatting::isWesternCharacter(u'ǒ') &&
              Formatting::isWesternCharacter(u'ế') && Formatting::isWesternCharacter(u'μ') &&
              Formatting::isWesternCharacter(u'ξ') && Formatting::isWesternCharacter(u'±') &&
              Formatting::isWesternCharacter(u'→') && Formatting::isWesternCharacter(QChar(0x0416)) &&
              Formatting::isWesternCodePoint(0x1F600) &&
              !Formatting::isWesternCharacter(u'字') && !Formatting::isWesternCharacter(u'が') &&
              !Formatting::isWesternCharacter(u'Ａ') && !Formatting::isWesternCharacter(u'。') &&
              !Formatting::isWesternCharacter(QChar(0xAC00)) && !Formatting::isWesternCodePoint(0x20000),
              "Only East Asian text and fullwidth forms use the primary queue");
