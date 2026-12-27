#pragma once
#include "editor/monometrics.h"
#include "editor/layouttrace.h"
#include "document/rawcode.h"
#include "document/fenceboundary.h"
#include "document/listmarkers.h"
#include "document/sourceformat.h"
#include "document/tablecss.h"
#include "document/ruby.h"
#include <QtWidgets>
#include <limits>

namespace MonoMeta {
constexpr int Cjk = QTextFormat::UserProperty + 110;
constexpr int BasePointSize = QTextFormat::UserProperty + 111;
constexpr int Family = QTextFormat::UserProperty + 112;
inline QString family(const QTextCharFormat &format, const QString &fallback) {
  const auto name = format.stringProperty(Family);
  return name.isEmpty() ? fallback : name;
}
}

namespace InlineMeta {
constexpr int FamilySet = QTextFormat::UserProperty + 50;
constexpr int Family = QTextFormat::UserProperty + 51;
constexpr int PointSize = QTextFormat::UserProperty + 52;
constexpr int Escaped = QTextFormat::UserProperty + 53;
constexpr int ExtraCss = QTextFormat::UserProperty + 54;
}

namespace ImageMeta {
inline const auto exportCss = QStringLiteral(
    "img{max-width:100%;max-height:95vh;height:auto;object-fit:contain;break-inside:avoid}"
    "table{max-width:100%;table-layout:fixed}td,th{overflow-wrap:anywhere}"
    "pre{white-space:pre-wrap}body{line-height:1.4}code,span{line-height:inherit}");
constexpr int Original = QTextFormat::UserProperty + 60;
constexpr int Rotation = QTextFormat::UserProperty + 61;
constexpr int WantedWidth = QTextFormat::UserProperty + 62;
constexpr int WantedHeight = QTextFormat::UserProperty + 63;
// 1 = authored width, 2 = authored width and height. Auto-fit is display only.
constexpr int ExplicitSize = QTextFormat::UserProperty + 64;
}

namespace FontMeta {
constexpr int AutoFamily = QTextFormat::UserProperty + 70;
constexpr int Queue = QTextFormat::UserProperty + 71;
constexpr int English = QTextFormat::UserProperty + 72;
constexpr int MissingFamilies = QTextFormat::UserProperty + 73;
// Headings, code and formula images can need a concrete display size
// even when they inherit it from the enclosing style.
constexpr int AutoSize = QTextFormat::UserProperty + 75;

inline bool hasQueue(const QTextCharFormat &f) {
  return f.hasProperty(Queue) || f.hasProperty(English);
}
// A missing user font uses the default for rendering but remains explicit.
inline bool usesFallback(const QTextCharFormat &f) {
  return f.boolProperty(AutoFamily) || !f.hasProperty(QTextFormat::FontFamilies);
}
inline bool inheritedFamily(const QTextCharFormat &f) {
  if (f.fontFixedPitch())
    return f.stringProperty(MonoMeta::Family).isEmpty();
  return !f.hasProperty(MissingFamilies) && !hasQueue(f) && usesFallback(f);
}

// Fallback is a display choice, not a replacement for the imported font.
inline void restoreFamilies(QTextCharFormat &f) {
  if (!f.hasProperty(MissingFamilies))
    return;
  f.setFontFamilies(f.property(MissingFamilies).toStringList());
  f.clearProperty(MissingFamilies);
  f.clearProperty(AutoFamily);
}
inline void useFallbackIfMissing(QTextCharFormat &f) {
  if (hasQueue(f) || f.boolProperty(AutoFamily))
    return;
  const auto families = f.fontFamilies().toStringList();
  if (families.size() == 1 && !families.first().compare("inherit", Qt::CaseInsensitive)) {
    f.clearProperty(QTextFormat::FontFamilies);
    return;
  }
  if (!families.isEmpty() && !families.first().isEmpty() && !QFontDatabase::hasFamily(families.first())) {
    f.setProperty(MissingFamilies, families);
    f.setProperty(AutoFamily, true);
  }
}
}

namespace WebMeta {
// The brushes themselves are native, editable QTextCharFormat properties.
constexpr int LocalColors = QTextFormat::UserProperty + 74;
inline bool localColors(const QTextCharFormat &f) {
  return f.boolProperty(LocalColors) &&
         (f.hasProperty(QTextFormat::BackgroundBrush) || f.hasProperty(QTextFormat::ForegroundBrush));
}
inline void importColors(QTextDocument *doc) {
  QList<QPair<int, int>> ranges;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto cf = frag.charFormat();
      if (!cf.isImageFormat() && (cf.hasProperty(QTextFormat::BackgroundBrush) ||
                                  cf.hasProperty(QTextFormat::ForegroundBrush)))
        ranges.append({frag.position(), frag.length()});
    }
  }
  if (ranges.isEmpty())
    return;
  QTextCharFormat native;
  native.setProperty(LocalColors, true);
  QTextCursor edit(doc);
  edit.beginEditBlock();
  for (auto [pos, length] : ranges) {
    edit.setPosition(pos);
    edit.setPosition(pos + length, QTextCursor::KeepAnchor);
    edit.mergeCharFormat(native);
  }
  edit.endEditBlock();
}
}

namespace FormulaMeta {
constexpr int Source = QTextFormat::UserProperty + 100;
constexpr int Display = QTextFormat::UserProperty + 101;
constexpr int FontSize = QTextFormat::UserProperty + 102;
constexpr int WidthAt10 = QTextFormat::UserProperty + 103;
constexpr int HeightAt10 = QTextFormat::UserProperty + 104;
constexpr int DescentFraction = QTextFormat::UserProperty + 105;
constexpr int InlinePadTop = QTextFormat::UserProperty + 106;
constexpr int InlinePadBottom = QTextFormat::UserProperty + 107;

inline void appendColors(QJsonArray &run, const QTextCharFormat &format) {
  if (format.foreground().style() == Qt::NoBrush && format.background().style() == Qt::NoBrush &&
      !format.fontUnderline())
    return;
  for (const auto &brush : {format.foreground(), format.background()})
    run.append(brush.style() == Qt::NoBrush ? QString() : brush.color().name(QColor::HexArgb));
  if (format.fontUnderline()) run.append(true);
}

inline void readColors(QTextCharFormat &format, const QJsonArray &run, int offset) {
  if (run.size() < offset + 2)
    return;
  const QColor ink(run.at(offset).toString()), background(run.at(offset + 1).toString());
  if (ink.isValid())
    format.setForeground(ink);
  if (background.isValid())
    format.setBackground(background);
  if (run.size() > offset + 2 && run.at(offset + 2).toBool()) format.setFontUnderline(true);
}
}

namespace BlockMeta {
constexpr int Anchors = QTextFormat::UserProperty + 119;
constexpr int ChineseIndent = QTextFormat::UserProperty + 92;
// Serialize one LF instead of a blank line. Both use normal paragraph spacing.
constexpr int HardBreak = QTextFormat::UserProperty + 113;
// An editor-created empty body paragraph. It keeps the newline count
// representation even before HardBreak is assigned or after a split.
constexpr int EmptyParagraph = QTextFormat::UserProperty + 133;
// Legacy source spellings that must round-trip verbatim.
constexpr int LegacyEmpty = QTextFormat::UserProperty + 134;
constexpr int CollapsedEmpty = QTextFormat::UserProperty + 135;
}

namespace Markdown {
constexpr int DefaultLineHeight = 125;
constexpr double MinLineHeight = 0.05;
constexpr int MaxLineHeight = 1000;
constexpr bool validLineHeight(double percent) {
  return percent >= MinLineHeight && percent <= MaxLineHeight;
}
constexpr double lineHeightOrDefault(double percent) {
  return validLineHeight(percent) ? percent : DefaultLineHeight;
}
constexpr int lineAdvance(int height, double percent) {
  const auto pixels = (height > 0 ? height : 1) * lineHeightOrDefault(percent) / 100.;
  if (pixels >= std::numeric_limits<int>::max())
    return std::numeric_limits<int>::max();
  const auto whole = static_cast<int>(pixels);
  return whole + (pixels > whole);
}
constexpr bool autoCenter(bool enabled, bool markdown, bool hasAlignment) {
  return enabled && (markdown || !hasAlignment);
}
static_assert([] {
  for (bool markdown : {false, true})
    for (bool local : {false, true}) {
      if (autoCenter(false, markdown, local)) return false;
      if (autoCenter(true, markdown, local) == (local && !markdown)) return false;
    }
  return true;
}(), "Object centering respects explicit alignment outside Markdown view");
static_assert(lineAdvance(1, .05) == 1 && lineAdvance(17, 125) == 22 &&
              lineAdvance(18, 50) == 9 && lineAdvance(0, 100) == 1 &&
              lineAdvance(16, std::numeric_limits<double>::quiet_NaN()) == 20 &&
              lineAdvance(16, std::numeric_limits<double>::infinity()) == 20 &&
              lineAdvance(std::numeric_limits<int>::max(), 1000) == std::numeric_limits<int>::max());
static_assert(validLineHeight(0.05) && validLineHeight(1000) && !validLineHeight(0.049) &&
              !validLineHeight(1000.01) && lineHeightOrDefault(0) == 125 &&
              lineHeightOrDefault(-1) == DefaultLineHeight && validLineHeight(DefaultLineHeight));
inline QString lineHeightText(double percent) {
  return QString::number(percent, 'f', QLocale::FloatingPointShortest);
}
}

namespace LayoutMeta {
constexpr int BaseLeft = QTextFormat::UserProperty + 93;
constexpr int BaseRight = QTextFormat::UserProperty + 94;
constexpr int ScrollGap = QTextFormat::UserProperty + 97;
constexpr int CodeDecoration = QTextFormat::UserProperty + 98;
constexpr int ScrollTabs = QTextFormat::UserProperty + 99;
constexpr int BodyLeading = QTextFormat::UserProperty + 114;
// True for a view-only preset, false for an explicit margin edit.
// An unmarked block has no local overrides. Qt's layout numbers are not CSS.
constexpr int ParagraphDefault = QTextFormat::UserProperty + 118;
constexpr int TabGrid = QTextFormat::UserProperty + 120;
// Independent of the indent/margin preset: positive = local %, zero = follow default.
constexpr int LineSpacing = QTextFormat::UserProperty + 121;
// Original percentage before applying the shared line height to a block
// whose margins (list, table, code, imported text) are managed separately.
constexpr int BaseLineHeight = QTextFormat::UserProperty + 122;
// A screen-only alignment. Zero means an ordinary paragraph inherited
// justification. A nonzero value preserves a code block's original alignment.
constexpr int ViewAlignment = QTextFormat::UserProperty + 123;
// Compact list spacing is only for display. Keep both original margins,
// including the distinction between an absent margin and an explicit zero.
constexpr int ListMargins = QTextFormat::UserProperty + 127;
// Legacy paragraph edits own the entire dialog. Inline CSS can own any
// subset, including zero values that coincide with the current default.
constexpr int ParagraphFields = QTextFormat::UserProperty + 128;
enum ParagraphField { Left = 1, Right = 2, Indent = 4, Before = 8, After = 16, All = 31 };
static_assert((Left | Right | Indent | Before | After) == All &&
              Left + Right + Indent + Before + After == All && All == 0b11111,
              "Each paragraph override must own a distinct bit");
constexpr int withTailSpacing(int first, int last) {
  return (first & ~After) | (last & After);
}
static_assert([] {
  for (int first = 0; first <= All; ++first)
    for (int last = 0; last <= All; ++last) {
      const int joined = withTailSpacing(first, last);
      if ((joined & ~After) != (first & ~After) || (joined & After) != (last & After))
        return false;
    }
  return true;
}(), "Joining paragraphs must retain every independent override");
inline int paragraphFields(const QTextBlockFormat &f) {
  if (f.hasProperty(ParagraphFields))
    return f.intProperty(ParagraphFields);
  return f.hasProperty(ParagraphDefault) && !f.boolProperty(ParagraphDefault) ? All : 0;
}
inline void setParagraphFields(QTextBlockFormat &f, int fields) {
  f.setProperty(ParagraphDefault, !fields);
  if (fields && fields != All)
    f.setProperty(ParagraphFields, fields);
  else
    f.clearProperty(ParagraphFields);
}

inline QTextBlockFormat logicalAlignment(QTextBlockFormat f) {
  if (f.hasProperty(ViewAlignment)) {
    const auto saved = f.intProperty(ViewAlignment);
    // Only undo the exact temporary property installed by Render. An
    // explicit logical property written since then takes precedence.
    const int overlay = saved ? int(Qt::AlignLeft) : int(Qt::AlignJustify);
    if (f.intProperty(QTextFormat::BlockAlignment) == overlay) {
      if (saved)
        f.setAlignment(Qt::Alignment(saved));
      else
        f.clearProperty(QTextFormat::BlockAlignment);
    }
    f.clearProperty(ViewAlignment);
  }
  return f;
}

inline qreal baseLeft(const QTextBlockFormat &f) {
  return f.hasProperty(BaseLeft) ? f.property(BaseLeft).toDouble() : f.leftMargin();
}
inline qreal baseRight(const QTextBlockFormat &f) {
  return f.hasProperty(BaseRight) ? f.property(BaseRight).toDouble() : f.rightMargin();
}

inline int bodyStep(const QTextBlock &block) {
  const auto f = block.blockFormat();
  return f.hasProperty(BodyLeading) && f.lineHeightType() == QTextBlockFormat::FixedHeight
             ? qRound(f.lineHeight()) : 0;
}

// The extra pixels belong to the screen layout, never to paragraph styles.
inline QTextBlockFormat logicalSpacing(QTextBlockFormat f) {
  f = logicalAlignment(f);
  f.clearProperty(Ruby::Rows);
  if (f.hasProperty(ListMargins)) {
    const auto margins = f.property(ListMargins).toList();
    f.setProperty(QTextFormat::BlockTopMargin, margins.value(0));
    f.setProperty(QTextFormat::BlockBottomMargin, margins.value(1));
    f.clearProperty(ListMargins);
  }
  if (f.hasProperty(TabGrid)) {
    f.clearProperty(TabGrid);
    if (!f.boolProperty(ScrollTabs))
      f.clearProperty(QTextFormat::TabPositions);
  }
  if (f.hasProperty(BodyLeading)) {
    const auto percent = f.doubleProperty(BodyLeading);
    f.clearProperty(BodyLeading);
    if (f.lineHeightType() == QTextBlockFormat::LineDistanceHeight ||
        f.lineHeightType() == QTextBlockFormat::FixedHeight)
      f.setLineHeight(Markdown::lineHeightOrDefault(percent),
                      QTextBlockFormat::ProportionalHeight);
  }
  // SingleHeight without a value is Qt's implicit default. Explicit zero
  // percentages and fixed heights, however, can collapse a paragraph.
  if (f.hasProperty(QTextFormat::LineHeight) &&
      (!std::isfinite(f.lineHeight()) || f.lineHeight() <= 0))
    f.setLineHeight(f.headingLevel() ? Markdown::DefaultLineHeight : 100, QTextBlockFormat::ProportionalHeight);
  return f;
}
inline double localLineSpacing(const QTextBlockFormat &f) {
  const double percent = f.doubleProperty(LineSpacing);
  return Markdown::validLineHeight(percent) ? percent : 0;
}
inline void setLineSpacing(QTextBlockFormat &f, double percent) {
  const double local = Markdown::validLineHeight(percent) ? percent : 0;
  f.setProperty(LineSpacing, local);
  f.setLineHeight(local ? local : Markdown::DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
}
inline QTextBlockFormat storedSpacing(QTextBlockFormat f) {
  f = logicalSpacing(f);
  if (f.hasProperty(BaseLineHeight)) {
    f.setLineHeight(f.doubleProperty(BaseLineHeight), QTextBlockFormat::ProportionalHeight);
    f.clearProperty(BaseLineHeight);
  }
  return f;
}
}

namespace TableMeta {
constexpr int BaseWidths = QTextFormat::UserProperty + 90;
constexpr int PercentInfo = QTextFormat::UserProperty + 95;
constexpr int BasePadding = QTextFormat::UserProperty + 96;
constexpr int ContentFit = QTextFormat::UserProperty + 116;
constexpr int ExplicitPadding = QTextFormat::UserProperty + 132;
constexpr int BaseMargins = QTextFormat::UserProperty + 155;
constexpr int DefaultPadding = 5;
}

namespace ZoomMeta {
constexpr double usableFactor(double value) {
  return value > 0.01 && value <= std::numeric_limits<double>::max() ? value : 1.0;
}
static_assert(usableFactor(0) == 1 && usableFactor(-1) == 1 && usableFactor(.7) == .7 &&
              usableFactor(std::numeric_limits<double>::infinity()) == 1 &&
              usableFactor(std::numeric_limits<double>::quiet_NaN()) == 1);
constexpr int PointSize = QTextFormat::UserProperty + 80;
constexpr int ImageWidth = QTextFormat::UserProperty + 81;
constexpr int ImageHeight = QTextFormat::UserProperty + 82;
inline double factor(const QTextDocument *doc) {
  if (!doc)
    return 1.0;
  const double value = doc->property("guidanceZoomFactor").toDouble();
  return usableFactor(value);
}
inline double basePointSize(const QTextCharFormat &f) {
  if (f.hasProperty(PointSize)) {
    const double base = f.property(PointSize).toDouble();
    if (base > 0)
      return base;
  }
  return f.fontPointSize();
}
inline void setDisplayPointSize(QTextCharFormat &f, double points,
                                double factor, bool automatic = false) {
  factor = usableFactor(factor);
  if (automatic)
    f.setProperty(FontMeta::AutoSize, true);
  else
    f.clearProperty(FontMeta::AutoSize);
  f.clearProperty(QTextFormat::FontPixelSize);
  if (!std::isfinite(points) || points <= 0) {
    f.clearProperty(QTextFormat::FontPointSize);
    f.clearProperty(PointSize);
    return;
  }
  f.setFontPointSize(points);
  if (factor > 0 && qAbs(factor - 1.0) > 1e-6)
    f.setProperty(PointSize, points / factor);
  else
    f.clearProperty(PointSize);
}
inline double baseImageWidth(const QTextCharFormat &f) {
  if (f.hasProperty(ImageWidth))
    return f.property(ImageWidth).toDouble();
  return f.toImageFormat().width();
}
inline double baseImageHeight(const QTextCharFormat &f) {
  if (f.hasProperty(ImageHeight))
    return f.property(ImageHeight).toDouble();
  return f.toImageFormat().height();
}
inline void setDisplayImageSize(QTextCharFormat &f, double width, double height,
                                double factor) {
  factor = usableFactor(factor);
  auto img = f.toImageFormat();
  img.setWidth(width);
  img.setHeight(height);
  if (factor > 0 && qAbs(factor - 1.0) > 1e-6) {
    if (width > 0)
      img.setProperty(ImageWidth, width / factor);
    else
      img.clearProperty(ImageWidth);
    if (height > 0)
      img.setProperty(ImageHeight, height / factor);
    else
      img.clearProperty(ImageHeight);
  } else {
    img.clearProperty(ImageWidth);
    img.clearProperty(ImageHeight);
  }
  f = img;
}
}

namespace FormulaMeta {
inline bool isFormula(const QTextCharFormat &f) {
  return f.isImageFormat() && f.hasProperty(Source);
}
inline double totalHeightAt10(const QTextCharFormat &f, double h10) {
  return h10 + qMax(0.0, f.property(InlinePadTop).toDouble()) +
         qMax(0.0, f.property(InlinePadBottom).toDouble());
}
inline bool formulaOnlyLine(const QTextBlock &block, const QTextLine &line) {
  if (!line.isValid() || !line.textLength())
    return false;
  const auto *doc = block.document();
  const int first = block.position() + line.textStart();
  for (int pos = first; pos < first + line.textLength(); ++pos)
    if (doc->characterAt(pos) != QChar::ObjectReplacementCharacter)
      return false;
  return true;
}

// InlinePadTop stores the distance to the common text baseline minus
// the ascent of the SVG. A line of objects alone has no native text ascent.
inline qreal baselineFromTop(const QTextImageFormat &image, qreal fallback) {
  const auto h = image.doubleProperty(HeightAt10);
  const auto total = totalHeightAt10(image, h);
  if (!image.hasProperty(InlinePadTop) || total <= 0) return fallback;
  const auto ascent = image.doubleProperty(InlinePadTop) + h * (1 - image.doubleProperty(DescentFraction));
  return image.height() * ascent / total;
}
inline QSizeF expectedDisplaySize(double w10, double h10, double baseFont,
                                  double zoomFactor) {
  const double zoom = ZoomMeta::usableFactor(zoomFactor);
  return QSizeF(w10 * baseFont / 10.0 * zoom,
                h10 * baseFont / 10.0 * zoom);
}
inline void applyGeometry(QTextCharFormat &f, double zoomFactor) {
  if (!isFormula(f))
    return;
  const double w10 = f.property(WidthAt10).toDouble();
  const double h10 = f.property(HeightAt10).toDouble();
  double font = f.property(FontSize).toDouble();
  if (font <= 0.01)
    font = 11.0;
  if (w10 <= 0 || h10 <= 0)
    return;
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  const double totalH = totalHeightAt10(f, h10);
  const QSizeF size(w10 * font / 10.0 * zoom,
                    totalH * font / 10.0 * zoom);
  ZoomMeta::setDisplayImageSize(f, size.width(), size.height(), zoom);
}
inline void setBaseFontSize(QTextCharFormat &f, double newBaseFont,
                            double zoomFactor, bool automatic = false) {
  if (!isFormula(f) || newBaseFont <= 0.01)
    return;
  double w10 = f.property(WidthAt10).toDouble();
  double h10 = f.property(HeightAt10).toDouble();
  if (w10 <= 0 || h10 <= 0) {
    const double oldFont = f.property(FontSize).toDouble();
    if (oldFont > 0.01) {
      w10 = ZoomMeta::baseImageWidth(f) / oldFont * 10.0;
      h10 = ZoomMeta::baseImageHeight(f) / oldFont * 10.0;
      f.setProperty(WidthAt10, w10);
      f.setProperty(HeightAt10, h10);
    }
  }
  if (automatic)
    f.setProperty(FontMeta::AutoSize, true);
  else
    f.clearProperty(FontMeta::AutoSize);
  f.setProperty(FontSize, newBaseFont);
  f.clearProperty(ImageMeta::WantedWidth);
  f.clearProperty(ImageMeta::WantedHeight);
  applyGeometry(f, zoomFactor);
}
inline double displayFontSize(const QTextCharFormat &f, double zoomFactor) {
  const double base = f.property(FontSize).toDouble();
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  return base > 0 ? base * zoom : 0.0;
}
double effectiveFontSize(const QTextCharFormat &, double, double * = nullptr) = delete;
}

namespace Markdown {
// Text and math share one authored point size, independent of the current
// zoom, SVG bounds, fallback font or heading scale.
inline double authoredPointSize(const QTextCharFormat &f) {
  if (f.boolProperty(FontMeta::AutoSize))
    return 0;
  return FormulaMeta::isFormula(f) ? f.doubleProperty(FormulaMeta::FontSize) : ZoomMeta::basePointSize(f);
}
inline void appendPointSize(QStringList &css, const QTextCharFormat &f) {
  if (const double size = authoredPointSize(f); size > 0 && std::isfinite(size))
    css << "font-size:" + QString::number(size, 'f', QLocale::FloatingPointShortest) + "pt";
}
inline void appendColors(QStringList &css, const QTextCharFormat &f, bool foreground = true) {
  if (f.background().style() != Qt::NoBrush)
    css << "background-color:" + f.background().color().name();
  if (foreground && f.foreground().style() != Qt::NoBrush)
    css << "color:" + f.foreground().color().name();
}
inline QString styleSpan(const QStringList &css, const QString &content) {
  return css.isEmpty() ? content : "<span style=\"" + css.join(';') + "\">" + content + "</span>";
}
// Code and math keep their own font and geometry. Only copy authored
// decorations from the wrapper or from the object being edited.
inline QTextCharFormat inlineDecorations(const QTextCharFormat &from, bool display = false) {
  QTextCharFormat style;
  if (from.foreground().style() != Qt::NoBrush) style.setForeground(from.foreground());
  if (from.background().style() != Qt::NoBrush) style.setBackground(from.background());
  if (!display && from.fontUnderline()) style.setFontUnderline(true);
  return style;
}
inline QStringList inlineCss(const QTextCharFormat &f) {
  QStringList css;
  if (FormulaMeta::isFormula(f) || !f.fontFixedPitch()) appendPointSize(css, f);
  if (f.fontUnderline()) css << "text-decoration:underline";
  appendColors(css, f, !f.fontFixedPitch());
  return css;
}
inline QString headingTitle(const QTextBlock &block) {
  QString title;
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto fragment = it.fragment();
    const auto format = fragment.charFormat();
    if (FormulaMeta::isFormula(format))
      title += format.stringProperty(FormulaMeta::Source);
    else if (format.isImageFormat())
      title += format.stringProperty(QTextFormat::ImageAltText);
    else
      title += fragment.text();
  }
  return title;
}

struct Heading {
  QTextBlock block;
  int level;
  QString title;
  int parent = -1;
};

inline void arrangeHeadings(QList<Heading> &items) {
  for (int i = 0; i < items.size(); ++i) {
    auto &h = items[i];
    h.title = h.title.replace(QChar::LineSeparator, ' ').replace('\n', ' ').trimmed();
    if (h.title.isEmpty())
      h.title = QStringLiteral("（空标题）");
    h.parent = i - 1;
    while (h.parent >= 0 && items.at(h.parent).level >= h.level)
      h.parent = items.at(h.parent).parent;
  }
}

inline QList<Heading> headings(const QTextDocument *doc) {
  QList<Heading> result;
  for (auto b = doc->begin(); b.isValid(); b = b.next())
    if (const int level = b.blockFormat().headingLevel(); level > 0)
      result.append({b, level, headingTitle(b)});
  arrangeHeadings(result);
  return result;
}

// Keep the paper independent of the desktop, including roles that Qt's
// single-color QPalette constructor otherwise inherits on a theme change.
inline const QPalette &paperPalette() {
  static const QPalette paper = [] {
    QPalette p(QColor(239, 239, 239));
    const bool kde = qEnvironmentVariable("XDG_CURRENT_DESKTOP").split(':').contains("KDE", Qt::CaseInsensitive)
                     || qEnvironmentVariable("QT_QPA_PLATFORMTHEME") == "kde";
    p.setColor(QPalette::Link, QColor(kde ? "#2980b9" : "#0000ff"));
    p.setColor(QPalette::LinkVisited, QColor(kde ? "#9b59b6" : "#ff00ff"));
    p.setColor(QPalette::Highlight, QColor(kde ? "#3daee9" : "#308cc6"));
    p.setColor(QPalette::HighlightedText, Qt::white);
    if (kde) {
      p.setColor(QPalette::Inactive, QPalette::Highlight, QColor("#c2e0f5"));
      p.setColor(QPalette::Inactive, QPalette::HighlightedText, QColor("#232629"));
    }
    return p;
  }();
  return paper;
}

struct FormatChange {
  int from, to;
  QTextCharFormat format;
};
inline void setFormats(QTextCursor &edit, const QList<FormatChange> &changes) {
  for (const auto &change : changes) {
    edit.setPosition(change.from);
    edit.setPosition(change.to, QTextCursor::KeepAnchor);
    edit.setCharFormat(change.format);
  }
}
// Work on a copy of the cursor. Character and paragraph marker updates
// belong to the same undo step and must trigger a single layout pass.
inline void applyFormats(QTextCursor edit, const QList<FormatChange> &changes,
                         const QList<QPair<int, QTextCharFormat>> &markers = {}) {
  if (changes.isEmpty() && markers.isEmpty())
    return;
  edit.beginEditBlock();
  setFormats(edit, changes);
  for (const auto &marker : markers) {
    edit.setPosition(marker.first);
    edit.setBlockCharFormat(marker.second);
  }
  edit.endEditBlock();
}

inline int paragraphGap(const QTextDocument *doc) {
  const double height = doc ? QFontMetricsF(doc->defaultFont()).height() : 15.0;
  return qMax(3, qRound(height * 0.55));
}
inline QTextBlockFormat standardParagraphFormat(const QTextDocument *doc) {
  QTextBlockFormat format;
  format.setTopMargin(0);
  format.setLineHeight(DefaultLineHeight, QTextBlockFormat::ProportionalHeight);
  format.setBottomMargin(paragraphGap(doc));
  return format;
}
inline QTextBlockFormat paragraphFormat(int left, int right, int first, int before,
                                        int after, qreal height) {
  QTextBlockFormat f;
  f.setProperty(LayoutMeta::BaseLeft, double(left));
  f.setProperty(LayoutMeta::BaseRight, double(right));
  f.setLeftMargin(left);
  f.setRightMargin(right);
  f.setTextIndent(first);
  f.setTopMargin(before);
  f.setBottomMargin(after);
  f.setLineHeight(height, QTextBlockFormat::ProportionalHeight);
  return f;
}
inline void inheritMargins(QTextBlockFormat &f, const QTextBlockFormat &defaults, int gap) {
  const int fields = LayoutMeta::paragraphFields(f);
  if (!(fields & LayoutMeta::Left)) {
    f.setLeftMargin(defaults.leftMargin());
    f.setProperty(LayoutMeta::BaseLeft, defaults.leftMargin());
  }
  if (!(fields & LayoutMeta::Right)) {
    f.setRightMargin(defaults.rightMargin());
    f.setProperty(LayoutMeta::BaseRight, defaults.rightMargin());
  }
  if (!(fields & LayoutMeta::Indent))
    f.setTextIndent(defaults.textIndent());
  if (!(fields & LayoutMeta::Before))
    f.setTopMargin(defaults.topMargin());
  if (!(fields & LayoutMeta::After))
    f.setBottomMargin(defaults.hasProperty(QTextFormat::BlockBottomMargin) ? defaults.bottomMargin() : gap);
}
inline QTextBlockFormat withoutParagraphDefault(QTextBlockFormat f, const QTextDocument *doc) {
  f = LayoutMeta::storedSpacing(f);
  if (f.hasProperty(LayoutMeta::ParagraphFields))
    inheritMargins(f, {}, paragraphGap(doc));
  if (f.boolProperty(LayoutMeta::ParagraphDefault)) {
    const int gap = paragraphGap(doc);
    const auto spacing = f.doubleProperty(LayoutMeta::LineSpacing);
    f.merge(paragraphFormat(0, 0, 0, 0, gap, spacing > 0 ? spacing : DefaultLineHeight));
    f.clearProperty(LayoutMeta::ParagraphDefault);
  }
  return f;
}
inline bool code(const QTextBlock &b) {
  return b.isValid() &&
         (b.blockFormat().hasProperty(QTextFormat::BlockCodeLanguage) ||
          b.blockFormat().hasProperty(QTextFormat::BlockCodeFence));
}
inline bool sameCodeBlock(const QTextBlock &a, const QTextBlock &b) {
  if (!code(a) || !code(b))
    return false;
  if (a.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) !=
      b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage))
    return false;
  const auto *table = QTextCursor(a).currentTable();
  return table == QTextCursor(b).currentTable() &&
         (!table || table->cellAt(a.position()) == table->cellAt(b.position()));
}
// Display math may also appear after prose. Keep the TeX style, but use
// paragraph geometry only when the formula occupies the block by itself.
inline bool standaloneFormula(const QTextBlock &b) {
  bool found = false;
  for (auto it = b.begin(); !it.atEnd(); ++it) {
    auto frag = it.fragment();
    if (frag.charFormat().boolProperty(FormulaMeta::Display)) {
      if (found || frag.length() != 1)
        return false;
      found = true;
    } else if (!frag.text().trimmed().isEmpty())
      return false;
  }
  return found;
}
// Justification belongs to surrounding prose. A display equation has
// no inter-word spacing to distribute and is centered by default.
inline Qt::Alignment displayAlignment(const QTextBlockFormat &f) {
  const auto logical = LayoutMeta::logicalAlignment(f);
  if (!logical.hasProperty(QTextFormat::BlockAlignment) || logical.alignment().testFlag(Qt::AlignJustify))
    return Qt::AlignHCenter;
  return logical.alignment();
}
inline QString formulaText(const QTextCharFormat &format, const QTextBlock &block, bool inCell = false) {
  const auto source = format.stringProperty(FormulaMeta::Source);
  if (!format.boolProperty(FormulaMeta::Display))
    return "$" + source + "$";
  return inCell || QTextCursor(block).currentTable() || !standaloneFormula(block)
             ? "$$" + source + "$$" : "$$\n" + source + "\n$$";
}
inline bool horizontalRule(const QTextBlock &b) {
  return b.isValid() && b.blockFormat().hasProperty(QTextFormat::BlockTrailingHorizontalRulerWidth);
}
// Qt draws a marker with the block's character format, but exports that
// format as inherited <li> CSS. Only the on-screen marker mirrors the text.
inline void listMarkerStyle(QTextCharFormat &marker, const QTextCharFormat &first = {}) {
  static constexpr int keys[] = {
      QTextFormat::FontWeight, QTextFormat::FontItalic, QTextFormat::FontStrikeOut,
      QTextFormat::TextUnderlineStyle, QTextFormat::FontUnderline, QTextFormat::TextUnderlineColor,
      QTextFormat::ForegroundBrush, QTextFormat::FontPointSize, QTextFormat::FontPixelSize,
      ZoomMeta::PointSize, FontMeta::AutoSize};
  for (int key : keys) {
    if (first.hasProperty(key))
      marker.setProperty(key, first.property(key));
    else
      marker.clearProperty(key);
  }
}
// Qt drops an empty first list item when cloning or copying a fragment.
// Rejoin its next sibling when present so numbering continues.
struct LeadingList {
  QTextListFormat format;
  int sibling = -1;
  QTextBlockFormat::MarkerType marker = QTextBlockFormat::MarkerType::NoMarker;
  static LeadingList capture(const QTextBlock &first) {
    auto *list = first.textList();
    if (!list || first.length() != 1)
      return {};
    return {list->format(), list->count() > 1 ? list->item(1).blockNumber() : -1,
            first.blockFormat().marker()};
  }
  void restore(QTextDocument *doc) const {
    if (format.style() == QTextListFormat::ListStyleUndefined || doc->begin().textList())
      return;
    QTextCursor c(doc);
    auto bf = c.blockFormat();
    bf.setObjectIndex(-1);
    if (marker != QTextBlockFormat::MarkerType::NoMarker)
      bf.setMarker(marker);
    c.setBlockFormat(bf);
    if (auto *list = sibling >= 0 ? doc->findBlockByNumber(sibling).textList() : nullptr)
      list->add(doc->begin());
    else
      c.createList(format);
  }
};
inline std::unique_ptr<QTextDocument> cloneDocument(const QTextDocument *doc, bool layout = false) {
  if (LayoutTrace::current)
    ++LayoutTrace::current->clones;
  std::unique_ptr<QTextDocument> copy(doc->clone());
  copy->setLayoutEnabled(layout);
  copy->setUndoRedoEnabled(false);
  // QTextDocument::clone drops the format of an empty first paragraph.
  if (horizontalRule(doc->begin()))
    QTextCursor(copy.get()).setBlockFormat(doc->begin().blockFormat());
  LeadingList::capture(doc->begin()).restore(copy.get());
  return copy;
}
// List items and quotes use the body alignment but keep their own
// indentation, spacing and Markdown separators.
inline bool proseBlock(const QTextBlock &b) {
  return b.isValid() && !code(b) && !b.blockFormat().headingLevel() &&
         !horizontalRule(b) && !QTextCursor(b).currentTable() && !standaloneFormula(b);
}
inline bool bodyLine(const QTextBlock &b) {
  return proseBlock(b) && !b.textList() && !b.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
}
// At the beginning of an empty cell Qt returns the cell marker's format.
inline QTextCharFormat textFormat(QTextCharFormat f) {
  if (f.objectType() == QTextFormat::TableCellObject ||
      f.objectType() == QTextFormat::TableObject) {
    f.clearProperty(QTextFormat::ObjectType);
    f.clearProperty(QTextFormat::ObjectIndex);
    f.clearProperty(QTextFormat::BackgroundBrush);
    for (int key = QTextFormat::TableCellRowSpan;
         key <= QTextFormat::TableCellRightBorderBrush; ++key)
      f.clearProperty(key);
  }
  return f;
}
// Link labels are editable text, but their identity must not carry over
// to newly inserted paragraphs and other objects.
inline bool supportsScriptFont(const QTextCharFormat &f) {
  return !f.isImageFormat() && !f.fontFixedPitch() &&
         textFormat(f).objectType() == QTextFormat::NoObject;
}
inline bool inlineObject(const QTextCharFormat &f) {
  return (f.fontFixedPitch() && !f.isImageFormat()) || FormulaMeta::isFormula(f);
}
inline bool special(const QTextCharFormat &f) {
  return f.isAnchor() || !supportsScriptFont(f);
}
inline QList<QTextTable *> tables(QTextDocument *doc) {
  QList<QTextTable *> result;
  for (auto *frame : doc->rootFrame()->childFrames())
    if (auto *table = qobject_cast<QTextTable *>(frame))
      result << table;
  return result;
}
// A fragment inserted into a cell inherits that cell's table ancestor.
// Visit frames only, innermost first, even if HTML supplied a wrapper frame.
inline QList<QTextTable *> nestedTables(const QTextDocument &doc, bool inTable = false) {
  QList<QTextTable *> result;
  auto visit = [&](auto &&self, QTextFrame *frame, bool inside) -> void {
    for (auto *child : frame->childFrames()) {
      auto *table = qobject_cast<QTextTable *>(child);
      self(self, child, inside || table);
      if (inside && table)
        result.append(table);
    }
  };
  visit(visit, doc.rootFrame(), inTable);
  return result;
}
// Existing HTML may contain tables inside cells. Project their contents as
// paragraphs in the outer cell before publishing the editable document.
inline void flattenNestedTables(QTextDocument *doc) {
  for (auto *table : nestedTables(*doc)) {
    QTextDocument content;
    content.setUndoRedoEnabled(false);
    content.setLayoutEnabled(false);
    QTextCursor out(&content);
    for (auto b = table->firstCursorPosition().block();
         b.isValid() && b.position() <= table->lastPosition(); b = b.next()) {
      out.insertBlock();
      QTextCursor line(b);
      line.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
      out.insertFragment(line.selection());
    }
    out.insertBlock();
    QTextCursor replace(doc);
    replace.setPosition(table->firstPosition() - 1);
    replace.setPosition(table->lastPosition() + 1, QTextCursor::KeepAnchor);
    replace.insertFragment(QTextDocumentFragment(&content));
  }
}
inline void normalizeTable(QTextTable *table) {
  if (!table)
    return;
  auto f = table->format();
  f.setHeaderRowCount(0);
  // Shared cell edges form a single grid, including the outer perimeter.
  f.setBorderCollapse(true);
  f.setBorder(1);
  f.setBorderStyle(QTextFrameFormat::BorderStyle_Solid);
  f.setBorderBrush(Qt::black);
  f.setCellSpacing(0);
  if (table->format() != f)
    table->setFormat(f);
  for (int r = 0; r < table->rows(); ++r)
    for (int col = 0; col < table->columns(); ++col) {
      auto cell = table->cellAt(r, col);
      if (cell.row() != r || cell.column() != col)
        continue;
      QTextTableCellFormat fmt = cell.format().toTableCellFormat();
      if (!fmt.isValid())
        fmt = QTextTableCellFormat();
      fmt.setBorderStyle(QTextFrameFormat::BorderStyle_Solid);
      fmt.setBorderBrush(Qt::black);
      fmt.setBorder(1);
      if (cell.format() != fmt)
        cell.setFormat(fmt);
    }
}
inline void alignCells(QTextTable *table, int first, int count, Qt::Alignment alignment) {
  QTextCursor cursor = table->firstCursorPosition();
  cursor.beginEditBlock();
  for (int r = 0; r < table->rows(); ++r) {
    for (int col = first; col < first + count; ++col) {
      const auto cell = table->cellAt(r, col);
      if (cell.row() != r || cell.column() != col || col + cell.columnSpan() > first + count)
        continue;
      // Explicit column edits replace the alignment hidden by code layout.
      const auto stop = cell.lastCursorPosition().block().next();
      for (auto b = cell.firstCursorPosition().block(); b != stop; b = b.next()) {
        auto f = b.blockFormat();
        f.clearProperty(LayoutMeta::ViewAlignment);
        f.setAlignment(alignment);
        QTextCursor(b).setBlockFormat(f);
      }
    }
  }
  cursor.endEditBlock();
}
inline QString columnAlignment(QTextTable *table) {
  QString result;
  for (int col = 0; col < table->columns(); ++col) {
    QChar marker;
    for (int r = 0; r < table->rows(); ++r) {
      const auto cell = table->cellAt(r, col);
      if (cell.columnSpan() != 1)
        continue;
      const auto bf = LayoutMeta::logicalAlignment(cell.firstCursorPosition().blockFormat());
      const auto a = bf.alignment();
      const QChar next = a.testFlag(Qt::AlignRight) ? 'R' :
                         a.testFlag(Qt::AlignHCenter) ? 'C' :
                         bf.hasProperty(QTextFormat::BlockAlignment) ? 'L' : '-';
      if (!marker.isNull() && marker != next) {
        marker = '-';
        break;
      }
      marker = next;
    }
    result += marker.isNull() ? QChar('-') : marker;
  }
  return result;
}
inline void setColumnSizes(QTextTableFormat &f, const QList<int> &widths) {
  QList<QTextLength> sizes;
  int total = 0;
  for (int w : widths) {
    if (w > 0)
      total += w;
    sizes << (w > 0 ? QTextLength(QTextLength::FixedLength, w)
                    : QTextLength(QTextLength::PercentageLength,
                                  100.0 / widths.size()));
  }
  f.setWidth(total ? QTextLength(QTextLength::FixedLength, total)
                   : QTextLength(QTextLength::PercentageLength, 100));
  f.setColumnWidthConstraints(sizes);
}
inline void layoutTable(QTextTable *table, QList<int> widths, int padding, bool explicitPadding = true) {
  QTextCursor edit(table->firstCursorPosition());
  edit.beginEditBlock();
  auto f = table->format();
  f.clearProperty(TableMeta::BaseWidths);
  f.clearProperty(TableMeta::BasePadding);
  f.clearProperty(TableMeta::PercentInfo);
  f.setCellPadding(padding);
  f.setProperty(TableMeta::ExplicitPadding, explicitPadding);
  widths.resize(table->columns());
  setColumnSizes(f, widths);
  if (table->format() != f)
    table->setFormat(f);
  normalizeTable(table);
  edit.endEditBlock();
}
inline QList<int> widths(QTextTable *table) {
  QList<int> result;
  // Qt accepts negative HTML cell widths. Treat them like missing widths:
  // signed weights could otherwise cancel the remaining columns during fit.
  for (auto w : table->format().columnWidthConstraints())
    result << (w.type() == QTextLength::FixedLength && w.rawValue() > 0
                   ? qRound(qMin(w.rawValue(), qreal(QWIDGETSIZE_MAX))) : 0);
  return result;
}
inline QList<int> baseWidths(QTextTable *table) {
  const auto f = table->format();
  if (f.hasProperty(TableMeta::PercentInfo) || f.boolProperty(TableMeta::ContentFit))
    return QList<int>(table->columns(), 0);
  QList<int> result;
  for (const auto &w : f.property(TableMeta::BaseWidths).toStringList())
    result << qMax(0, w.toInt());
  return result.size() == table->columns() ? result : widths(table);
}
inline int basePadding(QTextTable *table) {
  const auto f = table->format();
  return f.hasProperty(TableMeta::BasePadding)
             ? f.intProperty(TableMeta::BasePadding) : qRound(f.cellPadding());
}
// A native screen layout can fit a percentage or fixed table to the
// viewport. Recover its pre-fit dimensions without touching the live frame.
inline QTextTableFormat authoredTableFormat(QTextTable *table) {
  auto f = table->format();
  const int cols = table->columns();
  if (f.hasProperty(TableMeta::PercentInfo)) {
    const auto pct = f.property(TableMeta::PercentInfo).toStringList();
    if (pct.size() == cols + 1) {
      f.setWidth(QTextLength(QTextLength::PercentageLength,
                             pct.at(0).toDouble()));
      QList<QTextLength> constraints;
      for (int i = 1; i <= cols; ++i)
        constraints << QTextLength(QTextLength::PercentageLength,
                                   pct.at(i).toDouble());
      f.setColumnWidthConstraints(constraints);
    }
    f.clearProperty(TableMeta::PercentInfo);
  } else if (f.hasProperty(TableMeta::BaseWidths)) {
    const auto strings = f.property(TableMeta::BaseWidths).toStringList();
    if (strings.size() == cols) {
      QList<QTextLength> constraints;
      int total = 0;
      for (const QString &value : strings) {
        const int w = value.toInt();
        total += w;
        constraints << QTextLength(QTextLength::FixedLength, w);
      }
      f.setWidth(QTextLength(QTextLength::FixedLength, total));
      f.setColumnWidthConstraints(constraints);
    }
    f.clearProperty(TableMeta::BaseWidths);
  }
  if (f.hasProperty(TableMeta::BasePadding))
    f.setCellPadding(basePadding(table));
  f.clearProperty(TableMeta::BasePadding);
  if (f.hasProperty(TableMeta::BaseMargins)) {
    const auto margins = f.property(TableMeta::BaseMargins).value<QMarginsF>();
    f.setLeftMargin(margins.left());
    f.setTopMargin(margins.top());
    f.setRightMargin(margins.right());
    f.setBottomMargin(margins.bottom());
    f.clearProperty(TableMeta::BaseMargins);
  }
  return f;
}
inline double rowExtra(QTextTable *table, int row) {
  const double pad = table->format().cellPadding();
  for (int col = 0; col < table->columns(); ++col) {
    const auto cell = table->cellAt(row, col);
    if (cell.rowSpan() != 1)
      continue;
    const auto f = cell.format().toTableCellFormat();
    if (f.hasProperty(QTextFormat::TableCellTopPadding) && f.hasProperty(QTextFormat::TableCellBottomPadding))
      return qMax(0.0, f.topPadding() + f.bottomPadding() - 2 * pad);
    return 0;
  }
  return 0;
}
inline void setRowExtra(QTextTable *table, int row, double extra) {
  const double pad = table->format().cellPadding() + extra / 2;
  for (int col = 0; col < table->columns(); ++col) {
    auto cell = table->cellAt(row, col);
    if (cell.column() != col || cell.rowSpan() != 1)
      continue;
    auto f = cell.format().toTableCellFormat();
    if (extra > 0) {
      f.setTopPadding(pad);
      f.setBottomPadding(pad);
    } else {
      f.clearProperty(QTextFormat::TableCellTopPadding);
      f.clearProperty(QTextFormat::TableCellBottomPadding);
    }
    if (f != cell.format())
      cell.setFormat(f);
  }
}
// Layout metadata used by internal rich-text fragments.
inline QJsonObject tableOptions(QTextTable *table) {
  const auto f = table->format();
  QJsonObject options;
  if (f.boolProperty(TableMeta::ContentFit))
    options["fit"] = true;
  if (f.alignment().testFlag(Qt::AlignRight))
    options["align"] = "right";
  else if (f.alignment().testFlag(Qt::AlignHCenter))
    options["align"] = "center";
  else if (f.alignment().testFlag(Qt::AlignLeft))
    options["align"] = "left";
  QJsonObject spacing;
  for (int r = 0; r < table->rows(); ++r)
    if (const double extra = rowExtra(table, r); extra > 0)
      spacing[QString::number(r)] = extra;
  if (!spacing.isEmpty())
    options["rows"] = spacing;
  if (f.boolProperty(TableMeta::ExplicitPadding))
    options["explicitPadding"] = true;
  return options;
}
inline void restoreTableOptions(QTextTable *table, const QJsonObject &options) {
  if (options.isEmpty())
    return;
  auto f = table->format();
  if (options["explicitPadding"].toBool())
    f.setProperty(TableMeta::ExplicitPadding, true);
  if (options["fit"].toBool())
    f.setProperty(TableMeta::ContentFit, true);
  const auto align = options["align"].toString();
  if (align == "right" || align == "center" || align == "left")
    f.setAlignment(align == "right" ? Qt::AlignRight : align == "center" ? Qt::AlignHCenter : Qt::AlignLeft);
  table->setFormat(f);
  for (const auto &value : options["cells"].toArray()) {
    const auto data = value.toArray();
    const int r = data.at(0).toInt(-1), col = data.at(1).toInt(-1);
    const int rows = data.at(2).toInt(), cols = data.at(3).toInt();
    if (r < 0 || col < 0 || rows < 1 || cols < 1 ||
        rows > table->rows() - r || cols > table->columns() - col)
      continue;
    if (rows > 1 || cols > 1)
      table->mergeCells(r, col, rows, cols);
    const QColor color(data.at(4).toString());
    if (color.isValid()) {
      auto cell = table->cellAt(r, col);
      auto format = cell.format();
      format.setBackground(color);
      cell.setFormat(format);
    }
  }
  const auto spacing = options["rows"].toObject();
  for (auto i = spacing.begin(); i != spacing.end(); ++i) {
    bool ok;
    const int row = i.key().toInt(&ok);
    if (ok && row >= 0 && row < table->rows())
      setRowExtra(table, row, qBound(0.0, i.value().toDouble(), 8192.0));
  }
}
// An empty inline element doesn't interrupt Markdown parsing like a <p>
// wrapper would. Only explicit paragraph edits belong in the source.
inline QString paragraphStyle(const QTextBlock &block) {
  if (block.length() == 1)
    return {};
  const auto f = withoutParagraphDefault(block.blockFormat(), block.document());
  QStringList css;
  if (f.hasProperty(QTextFormat::BlockAlignment) && !QTextCursor(block).currentTable() &&
      (standaloneFormula(block)
           ? (f.alignment().testFlag(Qt::AlignLeft) || f.alignment().testFlag(Qt::AlignRight))
           : (proseBlock(block) || f.alignment() != Qt::AlignLeft))) {
    const auto a = f.alignment();
    css << QStringLiteral("text-align:") + (a.testFlag(Qt::AlignHCenter) ? "center" :
        a.testFlag(Qt::AlignRight) ? "right" : a.testFlag(Qt::AlignJustify) ? "justify" : "left");
  }
  if (f.hasProperty(LayoutMeta::ParagraphDefault) && bodyLine(block)) {
    const int fields = LayoutMeta::paragraphFields(f);
    auto px = [&](int field, const QString &name, double value) {
      if (fields & field)
        css << name + ":" + QString::number(value) + "px";
    };
    px(LayoutMeta::Left, "margin-left", LayoutMeta::baseLeft(f));
    px(LayoutMeta::Right, "margin-right", LayoutMeta::baseRight(f));
    px(LayoutMeta::Indent, "text-indent", f.textIndent());
    px(LayoutMeta::Before, "margin-top", f.topMargin());
    px(LayoutMeta::After, "margin-bottom", f.bottomMargin());
  }
  if (const double spacing = LayoutMeta::localLineSpacing(f); spacing > 0)
    css << "line-height:" + lineHeightText(spacing) + "%";
  if (const int indent = f.intProperty(BlockMeta::ChineseIndent))
    css << "--guidance-indent:" + QString::number(indent);
  return css.isEmpty() ? QString() : "<span data-guidance-block style=\"" + css.join(';') + "\"></span>";
}

inline void applyParagraphStyle(QTextCursor &run, const QString &css) {
  auto f = run.blockFormat();
  int fields = LayoutMeta::paragraphFields(f);
  for (const auto &rule : css.split(';')) {
    const auto key = rule.section(':', 0, 0).trimmed();
    auto value = rule.section(':', 1).trimmed();
    if (key == "text-align") {
      if (value == "center") f.setAlignment(Qt::AlignHCenter);
      else if (value == "right") f.setAlignment(Qt::AlignRight);
      else if (value == "justify") f.setAlignment(Qt::AlignJustify);
      else if (value == "left") f.setAlignment(Qt::AlignLeft);
    } else if (key == "line-height" && value.endsWith('%')) {
      const double percent = value.chopped(1).toDouble();
      if (validLineHeight(percent))
        LayoutMeta::setLineSpacing(f, percent);
    } else if (key == "--guidance-indent") {
      f.setProperty(BlockMeta::ChineseIndent, qBound(0, value.toInt(), 100));
      fields |= LayoutMeta::Indent;
    } else if (value.endsWith("px")) {
      bool ok;
      const double n = value.chopped(2).toDouble(&ok);
      if (!ok || !std::isfinite(n) || qAbs(n) > 8192)
        continue;
      if (key == "margin-left") {
        fields |= LayoutMeta::Left;
        f.setProperty(LayoutMeta::BaseLeft, n);
        f.setLeftMargin(n);
      } else if (key == "margin-right") {
        fields |= LayoutMeta::Right;
        f.setProperty(LayoutMeta::BaseRight, n);
        f.setRightMargin(n);
      } else if (key == "text-indent") {
        fields |= LayoutMeta::Indent;
        f.setTextIndent(n);
      } else if (key == "margin-top") {
        fields |= LayoutMeta::Before;
        f.setTopMargin(n);
      } else if (key == "margin-bottom") {
        fields |= LayoutMeta::After;
        f.setBottomMargin(n);
      }
    }
  }
  if (fields)
    LayoutMeta::setParagraphFields(f, fields);
  run.setBlockFormat(f);
}

// Qt applies CommonMark's punctuation rule to CJK prose too. An empty
// inline comment gives the importer a punctuation boundary without adding
// a character, format or offset to the document. Only the parser sees it.
constexpr bool numericRange(QStringView mark, bool leftDigit, bool rightDigit) {
  return mark.size() == 1 && mark.front() == u'~' && leftDigit && rightDigit;
}
static_assert(numericRange(u"~", true, true) && !numericRange(u"~~", true, true) &&
              !numericRange(u"~", false, true) && !numericRange(u"~", true, false) &&
              !numericRange(u"_", true, true), "Numeric ranges must not become strikethrough");

constexpr bool syntheticCodeSize(bool fence, bool fixed, bool hasSize, bool image, bool hasCss) {
  return (fence || fixed) && hasSize && !image && !hasCss;
}
static_assert([] {
  for (unsigned flags = 0; flags < 32; ++flags) {
    const bool drop = syntheticCodeSize(flags & 1, flags & 2, flags & 4, flags & 8, flags & 16);
    // Only bare inline code, fenced code, and their intersection can lose a size.
    if (drop != (flags == 5 || flags == 6 || flags == 7)) return false;
  }
  return true;
}(), "Never discard a user font size or an image dimension during import");

inline QString cjkInlineBoundaries(const QString &source) {
  if (!source.contains('*') && !source.contains('_') && !source.contains('~'))
    return source;
  static const QRegularExpression token(
      R"rx(\\.|(`++).*?\1|<[^>\n]*>|!\[[^\]\n]*(?=\])|\]\((?:[^()\n]++|\([^()\n]*\))*\)|(?:https?://|www\.)\S+|(\*++|_++|~++))rx");
  QString parsed, fence;
  qsizetype copied = 0;
  for (auto line : QStringView(source).tokenize(u'\n')) {
    auto body = line.trimmed();
    while (body.startsWith('>'))
      body = body.mid(1).trimmed();
    if (RawCode::fencedLine(body, fence) || line.startsWith(u"    ") || line.startsWith('\t') ||
        (!line.contains('*') && !line.contains('_') && !line.contains('~')))
      continue;
    qsizetype opening[3][4]{};
    QList<QPair<qsizetype, QLatin1StringView>> boundaries;
    auto at = [&](qsizetype i) { return i < 0 || i >= line.size() ? QChar(' ') : line.at(i); };
    auto han = [](QChar c) { return c.script() == QChar::Script_Han; };
    for (const auto &m : token.globalMatchView(line)) {
      const auto mark = m.capturedView(2);
      if (mark.isEmpty() || mark.size() > 3)
        continue;
      // Qt requires a word boundary for intraword underline and strike,
      // even when the enclosed text has no punctuation.
      if (mark.front() == '~' && mark.size() > 2)
        continue;
      const bool wordBoundary = mark.front() != '*';
      // A partial strike can begin or end inside a word or page number,
      // including in a link label. Leave single tildes in numeric ranges
      // (1~2, 3~4) and underscores in identifiers alone.
      const bool strike = mark == u"~~";
      auto &open = opening[QStringView(u"*_~").indexOf(mark.front())][mark.size()];
      const auto start = m.capturedStart(), end = m.capturedEnd();
      const auto prev = at(start - 1), next = at(end);
      // Qt 6.8 pairs the tildes of separate numeric ranges as a
      // strikethrough. Escape just the parser input, not the stored text.
      if (numericRange(mark, prev.isDigit(), next.isDigit())) {
        boundaries.append({start, QLatin1StringView("\\")});
        continue;
      }
      if (open && !prev.isSpace() && start > open - 1 + mark.size()) {
        const auto left = at(open - 2), first = at(open - 1 + mark.size());
        // A bilingual label can start with a Latin acronym, end in a
        // Chinese parenthesis and be followed immediately by a digit.
        const auto content = line.sliced(open - 1 + mark.size(), start - (open - 1 + mark.size()));
        const bool mixed = strike || (!wordBoundary && (han(left) || han(next) ||
                           std::any_of(content.begin(), content.end(), han)));
        auto adjacent = [&](QChar ch) { return han(ch) || (mixed && ch.isLetterOrNumber()); };
        if (adjacent(left) && (first.isPunct() || first.isSymbol() || wordBoundary))
          boundaries.append({open - 1, QLatin1StringView("<!---->")});
        if (adjacent(next) && (prev.isPunct() || prev.isSymbol() || wordBoundary))
          boundaries.append({end, QLatin1StringView("<!---->")});
        open = 0;
      } else if (!next.isSpace() && (!wordBoundary || strike || !prev.isLetterOrNumber() || han(prev))) {
        open = start + 1;
      }
    }
    if (boundaries.isEmpty())
      continue;
    std::sort(boundaries.begin(), boundaries.end());
    for (const auto &[pos, insertion] : std::as_const(boundaries)) {
      const auto cut = line.data() - source.constData() + pos;
      parsed += QStringView(source).mid(copied, cut - copied);
      parsed += insertion;
      copied = cut;
    }
  }
  return copied ? parsed + source.mid(copied) : source;
}

// Qt omits empty code blocks. Protect the insertion point only inside
// a real empty pair. The gap between two consecutive fences belongs to
// neither block, even when the second opener has no language.
inline QString preserveEmptyFences(const QString &source) {
  if (!source.contains(u"```") && !source.contains(u"~~~")) return source;
  QString out;
  int active = 0;
  qsizetype copied = 0, content = -1;
  for (const auto line : QStringView(source).tokenize(u'\n')) {
    const auto token = RawCode::FenceBoundary::read(line);
    if (!token.marker) continue;
    const auto at = line.data()-source.constData();
    if (!active) {
      active = token.marker;
      content = at + line.size()+1;
    } else if (token.closes(active)) {
      if (at == content || (at == content+1 && source[content] == u'\n')) {
        out += QStringView(source).sliced(copied, content-copied);
        out += u"\u200b\n";
        copied = at;
      }
      // Qt's reader accepts spaces after a closer but can consume a
      // trailing tab as code. Normalize only that verified parser token,
      // leaving the document spelling and all payload tabs untouched.
      if (line.contains(u'\t')) {
        const auto end = at+line.lastIndexOf(line.trimmed().back())+1;
        out += QStringView(source).sliced(copied, end-copied);
        copied = at+line.size();
      }
      active = 0;
    }
  }
  if (!copied) return source;
  out += QStringView(source).mid(copied);
  return out;
}
inline void read(QTextDocument *doc, QString source,
                 const std::function<void(int)> &progress = {}) {
  // Read historical footers without emitting new ones.
  static const QRegularExpression layout(
      R"(\n*<!--guidance-tables:(\[[^\n]*\])-->\s*$)");
  auto match = layout.match(source);
  QJsonArray sizes;
  if (match.hasMatch()) {
    sizes = QJsonDocument::fromJson(match.captured(1).toUtf8()).array();
    source.truncate(match.capturedStart());
  }
  const auto styles = TableCss::extract(source);
  source = preserveEmptyFences(source);
  // Qt creates an image for each text run in its alt label. An empty
  // label creates no image; an HTML entity can create several.
  QString marker = QChar(0xe003);
  while (source.contains(marker))
    marker += QChar(0xe004);
  const auto rubyMarker = marker + "ruby";
  QStringList indentedRuby;
  const auto rubyNotes = Ruby::prepare(source, rubyMarker, indentedRuby);
  QStringList labels;
  static const QRegularExpression imageLabel(R"(!\[([^\]\n]*)\]\()");
  auto matches = imageLabel.globalMatch(source);
  QString prepared;
  qsizetype copied = 0;
  while (matches.hasNext()) {
    const auto m = matches.next();
    auto label = m.captured(1);
    // In a GFM cell the pipe introducing image dimensions may be escaped.
    // Qt splits that escape and the dimensions into separate image runs.
    const bool escapedPipe = label.contains("\\|");
    if (escapedPipe) label.replace("\\|", "|");
    if (!label.isEmpty() && !escapedPipe && !label.contains("&#124;") && !label.contains("&#93;"))
      continue;
    prepared += QStringView(source).mid(copied, m.capturedStart(1) - copied);
    prepared += marker + QString::number(labels.size()) + marker;
    labels << label;
    copied = m.capturedEnd(1);
  }
  if (!labels.isEmpty())
    source = prepared + source.mid(copied);
  // A GFM row must occupy one source line. Protect code cells from the
  // Markdown parser, then restore real code paragraphs inside their cells.
  static const QRegularExpression codeCell(
      R"rx((?<=\|)[ \t]*<pre><code class="language-([a-zA-Z0-9_+#.-]*)">([^<\n]*)</code></pre>[ \t]*(?=\|))rx");
  QList<QRegularExpressionMatch> cells;
  if (source.contains("<pre><code class=\"language-")) {
    auto it = codeCell.globalMatch(source);
    while (it.hasNext())
      cells << it.next();
    for (qsizetype i = cells.size(); i-- > 0;) {
      const auto &m = cells.at(i);
      source.replace(m.capturedStart(), m.capturedLength(),
                     marker + "c" + QString::number(i) + marker);
    }
  }
  const QString header = marker + "header" + marker;
  // Keep closing emphasis after punctuation (e.g. **【性格】**) right-flanking.
  // A private-use character immediately after the stars defeats that rule.
  const QString lineBreak = ":" + marker + "br" + marker;
  const QString cssToken = marker + "css";
  QStringList extra, anchors, paragraphs;
  const auto tabToken = SourceFormat::tabToken(header);
  if (progress) progress(10);
  source = SourceFormat::splitStyles(source, cssToken, &extra, &anchors, tabToken, &paragraphs);
  const auto listToken = marker + "list" + marker;
  const auto listStyles = ListMarkers::prepare(source, listToken);
  // Qt consumes explicit backslash escapes. Remember only those literal
  // characters so exporting again cannot turn them into formatting.
  const auto literalToken = marker + "literal";
  const QString delimiters = "*~_";
  if (source.contains("\\*") || source.contains("\\~") || source.contains("\\_")) {
    // Skip code, HTML tags, link targets and escaped backslashes.
    static const QRegularExpression escaped(
        R"rx((`+).*?\1|<[^>]*>|\]\([^)]*\)|\\([*~_])|\\.)rx");
    QString masked, fence;
    qsizetype start = 0;
    for (const auto line : QStringView(source).tokenize(u'\n')) {
      auto body = line.trimmed();
      while (body.startsWith('>'))
        body = body.mid(1).trimmed();
      if (RawCode::fencedLine(body, fence) || line.startsWith(u"    ") || !line.contains('\\'))
        continue;
      for (const auto &m : escaped.globalMatchView(line)) {
        if (!m.hasCaptured(2))
          continue;
        const auto pos = line.data() - source.constData() + m.capturedStart();
        masked += QStringView(source).mid(start, pos - start);
        masked += literalToken + QString::number(delimiters.indexOf(m.capturedView(2)));
        start = pos + m.capturedLength();
      }
    }
    if (start)
      source = masked + source.mid(start);
  }
  SourceFormat::Columns columns;
  if (progress) progress(15);
  const auto preparedSource = SourceFormat::prepareTables(source, header, lineBreak, &columns);
  if (progress) progress(20);
  const auto preparedMarkdown = cjkInlineBoundaries(preparedSource);
  if (progress) progress(25);
  doc->setMarkdown(preparedMarkdown);
  if (progress) progress(32);
  if (preparedSource.contains(literalToken)) {
    QTextCursor literal(doc);
    literal.beginEditBlock();
    for (int i = 0; i < delimiters.size(); ++i) {
      QTextCursor run(doc);
      const auto token = literalToken + QString::number(i);
      while (!(run = doc->find(token, run)).isNull()) {
        auto f = run.charFormat();
        f.setProperty(InlineMeta::Escaped, true);
        run.insertText(QString(delimiters.at(i)), f);
      }
    }
    literal.endEditBlock();
  }
  ListMarkers::restore(doc, listToken, listStyles);
  // Qt embeds the application link brush during Markdown import. Replace
  // only its default, before restoring any authored colors.
  const auto systemLink = QApplication::palette().link();
  if (systemLink != paperPalette().link()) {
    QList<FormatChange> links;
    for (auto b = doc->begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        auto f = frag.charFormat();
        if (f.isAnchor() && f.foreground() == systemLink) {
          f.setForeground(paperPalette().link());
          links.append({frag.position(), frag.position() + frag.length(), f});
        }
      }
    applyFormats(QTextCursor(doc), links);
  }
  if (!paragraphs.isEmpty()) {
    const QRegularExpression token(cssToken + "p(\\d+)" + cssToken);
    QTextCursor run(doc);
    while (!(run = doc->find(token, run)).isNull()) {
      const int index = run.selectedText().mid(cssToken.size() + 1).chopped(cssToken.size()).toInt();
      run.removeSelectedText();
      const auto css = paragraphs.value(index);
      applyParagraphStyle(run, css);
      if (css.isEmpty()) {
        auto format = run.blockFormat();
        format.setProperty(BlockMeta::LegacyEmpty, true);
        run.setBlockFormat(format);
      }
    }
  }
  if (!anchors.isEmpty()) {
    const QRegularExpression token(cssToken + "a(\\d+)" + cssToken);
    QTextCursor run(doc);
    while (!(run = doc->find(token, run)).isNull()) {
      const int index = run.selectedText().mid(cssToken.size() + 1).chopped(cssToken.size()).toInt();
      run.removeSelectedText();
      auto format = run.blockFormat();
      auto ids = format.property(BlockMeta::Anchors).toStringList();
      ids.append(anchors.at(index));
      format.setProperty(BlockMeta::Anchors, ids);
      run.setBlockFormat(format);
    }
  }
  if (!extra.isEmpty()) {
    const QRegularExpression token(cssToken + "(\\d+)" + cssToken);
    QTextCursor run(doc);
    while (!(run = doc->find(token, run)).isNull()) {
      const auto tag = run.selectedText();
      const int index = tag.mid(cssToken.size()).chopped(cssToken.size()).toInt();
      const auto wrapper = run.charFormat();
      run.removeSelectedText();
      auto close = doc->find(tag, run);
      if (close.isNull() || close.block() != run.block())
        continue;
      close.removeSelectedText();
      run.setPosition(close.position(), QTextCursor::KeepAnchor);
      if (run.hasSelection() && !code(run.block()) && extra.value(index).isNull() &&
          run.charFormat().fontFixedPitch()) {
        auto decoration = inlineDecorations(wrapper);
        decoration.clearForeground();
        run.mergeCharFormat(decoration);
      } else if (run.hasSelection() && !code(run.block()) && !run.charFormat().fontFixedPitch()) {
        QTextCharFormat style;
        auto css = extra.value(index);
        // The displayed family may differ between adjacent CJK and Latin
        // runs. Retain the user's ordered fallbacks independently.
        for (const auto &key : {QStringLiteral("--guidance-font-queue"), QStringLiteral("--guidance-english")}) {
          if (!css.contains(key))
            continue;
          const auto rule = QRegularExpression("(?:^|;)" + key + ":([^;]*)").match(css);
          if (!rule.hasMatch())
            continue;
          if (key == "--guidance-font-queue") {
            QStringList families;
            for (const auto &name : rule.captured(1).split(',', Qt::SkipEmptyParts))
              families << QUrl::fromPercentEncoding(name.toUtf8());
            style.setProperty(FontMeta::Queue, families);
          } else {
            style.setProperty(FontMeta::English, QUrl::fromPercentEncoding(rule.captured(1).toUtf8()));
          }
          css = SourceFormat::withoutProperty(css, key);
        }
        if (!css.isEmpty())
          style.setProperty(InlineMeta::ExtraCss, css);
        run.mergeCharFormat(style);
      }
    }
  }
  if (progress) progress(33);
  Ruby::restore(doc, rubyMarker, rubyNotes, indentedRuby);
  if (preparedSource.contains(tabToken)) {
    QTextCursor tab(doc);
    while (!(tab = doc->find(tabToken, tab)).isNull())
      tab.insertText("\t");
  }
  if (preparedSource.contains(header + "parent")) {
    QTextCursor parent(doc);
    while (!(parent = doc->find(header + "parent", parent)).isNull()) {
      parent.removeSelectedText();
      parent.deleteChar();
    }
  }
  if (preparedSource.contains(header + "ws")) {
    const QRegularExpression token(header + "ws(?:[0-9a-f]{4}){1,4}" + header);
    QTextCursor space(doc);
    while (!(space = doc->find(token, space)).isNull()) {
      // Restore the entire scalar (or named character sequence) atomically.
      const auto match = space.selectedText();
      QString decoded;
      for (int p = header.size()+2; p < match.size()-header.size(); p += 4)
        decoded += QChar(QStringView(match).sliced(p, 4).toUShort(nullptr, 16));
      space.insertText(decoded, space.charFormat());
    }
  }
  if (preparedSource.contains(header + "empty")) {
    QTextCursor empty(doc);
    while (!(empty = doc->find(header + "empty", empty)).isNull())
      empty.removeSelectedText();
  }
  // Qt inserts an empty paragraph before a leading rule, but leaves no
  // paragraph for typing after a trailing one.
  if (doc->begin().length() == 1 && bodyLine(doc->begin()) && horizontalRule(doc->begin().next()))
    QTextCursor(doc).deleteChar();
  if (horizontalRule(doc->lastBlock())) {
    QTextCursor end(doc);
    end.movePosition(QTextCursor::End);
    end.insertBlock(standardParagraphFormat(doc), QTextCharFormat());
  }
  if (progress) progress(33);
  if (preparedSource.contains(lineBreak)) {
    QTextCursor hit(doc);
    int foundBreaks = 0;
    while (!(hit = doc->find(lineBreak, hit)).isNull()) {
      if (progress && !(++foundBreaks % 4096)) progress(33);
      hit.removeSelectedText();
      if (bodyLine(hit.block()) && bodyLine(hit.block().next())) {
        QTextBlockFormat format;
        format.setProperty(BlockMeta::HardBreak, true);
        if (!hit.blockFormat().hasProperty(LayoutMeta::ParagraphDefault))
          format.setBottomMargin(paragraphGap(doc));
        hit.mergeBlockFormat(format);
      }
    }
  }
  for (auto *table : tables(doc))
    // After a fence Qt can prepend an empty paragraph inside the first cell.
    if (table->rows() > 1 && table->cellAt(0, 0).lastCursorPosition().block().text() == header)
      table->removeRows(0, 1);
  if (!cells.isEmpty()) {
    const QRegularExpression token(marker + "c(\\d+)" + marker);
    QTextCursor c(doc);
    while (!(c = doc->find(token, c)).isNull()) {
      const int i = c.selectedText().mid(marker.size() + 1).chopped(marker.size()).toInt();
      const auto &m = cells.at(i);
      if (!c.currentTable()) {
        c.insertText(m.captured(), c.charFormat());
        continue;
      }
      QString text = m.captured(2);
      text.replace("&#10;", "\n").replace("&#124;", "|").replace("&#36;", "$")
          .replace("&#96;", "`").replace("&#92;", "\\").replace("&lt;", "<")
          .replace("&gt;", ">").replace("&quot;", "\"").replace("&amp;", "&");
      c.removeSelectedText();
      QTextBlockFormat bf = c.blockFormat();
      bf.setProperty(QTextFormat::BlockCodeLanguage, m.captured(1));
      bf.setProperty(QTextFormat::BlockCodeFence, "`");
      c.setBlockFormat(bf);
      QTextCharFormat cf;
      cf.setFontFixedPitch(true);
      c.insertText(text, cf);
    }
  }
  if (!labels.isEmpty()) {
    // A literal example inside a code fence or inline code is still text.
    const QRegularExpression token(marker + "(\\d+)" + marker);
    QTextCursor c(doc);
    while (!(c = doc->find(token, c)).isNull()) {
      const int i = c.selectedText().mid(marker.size()).chopped(marker.size()).toInt();
      c.insertText(labels.value(i), c.charFormat());
    }
  }
  int n = 0;
  for (auto *table : tables(doc)) {
    const auto legacy = sizes.at(n).toArray();
    if (legacy.isEmpty() || styles.contains(n)) {
      TableCss::apply(table, styles.value(n));
    } else {
      QList<int> widths;
      for (int i = 1; i < legacy.size() && i <= table->columns(); ++i)
        widths << qBound(0, legacy.at(i).toInt(), 4000);
      layoutTable(table, widths, qBound(0, legacy.at(0).toInt(TableMeta::DefaultPadding), 60));
      restoreTableOptions(table, legacy.at(table->columns() + 1).toObject());
    }
    const auto layout = columns.value(n++);
    const auto &alignment = layout.alignment;
    if (layout.joinsNext) {
      const auto seam = doc->findBlock(table->lastPosition()+1);
      const auto tail = seam.next();
      if (seam.isValid() && seam.length() == 1 && tail.isValid() && !QTextCursor(tail).currentTable()) {
        const auto after = tail.blockFormat();
        const auto face = QTextCursor(tail).blockCharFormat();
        QTextCursor join(seam);
        join.deleteChar();
        join.setBlockFormat(after);
        join.setBlockCharFormat(face);
      }
    }
    // Qt treats a task marker inside a pipe table as ordinary text.
    // Restore the actual list block so it can be clicked and toggled.
    static const QRegularExpression task(R"(^(?:- )?\[([ xX])\](?: |$))");
    for (int row = 0; row < table->rows(); ++row)
      for (int col = 0; col < table->columns(); ++col) {
        const auto cell = table->cellAt(row, col);
        if (cell.row() != row || cell.column() != col)
          continue;
        auto cursor = cell.firstCursorPosition();
        // Qt synthesizes AlignLeft even for a separator without a colon.
        // The separator owns the distinction between default and explicit
        // left, including empty cells and the first line of a split cell.
        if (alignment.size() == table->columns() && alignment.at(col) == u'-') {
          auto f = cursor.blockFormat();
          if (f.hasProperty(QTextFormat::BlockAlignment) && f.alignment().testFlag(Qt::AlignLeft)) {
            f.clearProperty(QTextFormat::BlockAlignment);
            cursor.setBlockFormat(f);
          }
        }
        const auto block = cursor.block();
        const auto match = task.match(block.text());
        if (!match.hasMatch() || code(block) || block.begin().fragment().charFormat().fontFixedPitch() ||
            (block.text().startsWith('[') && match.capturedLength() != block.text().size()))
          continue;
        cursor.setPosition(cursor.position() + match.capturedLength(), QTextCursor::KeepAnchor);
        cursor.removeSelectedText();
        cursor.createList(QTextListFormat::ListDisc);
        auto format = cursor.blockFormat();
        format.setMarker(match.captured(1) == " " ? QTextBlockFormat::MarkerType::Unchecked
                                                 : QTextBlockFormat::MarkerType::Checked);
        cursor.setBlockFormat(format);
      }
  }
  static const QRegularExpression dimensions(R"((?:\||;size=)(\d{1,5})(?:x(\d{1,5}))?$)");
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (progress && !(b.blockNumber() % 4096)) progress(34);
    // Qt 6.8 stamps the import font's point size on Markdown code.
    // Backticks and fences specify no size. Drop that synthetic property
    // before layout so a later default or heading change reaches the code.
    const bool fenced = code(b);
    QList<FormatChange> inherited;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      auto f = frag.charFormat();
      if (syntheticCodeSize(fenced, f.fontFixedPitch(), f.hasProperty(QTextFormat::FontPointSize),
                            f.isImageFormat(), f.hasProperty(InlineMeta::ExtraCss))) {
        f.clearProperty(QTextFormat::FontPointSize);
        inherited.append({frag.position(), frag.position() + frag.length(), f});
      }
    }
    applyFormats(QTextCursor(b), inherited);
    if (code(b) && b.text() == "\u200b") {
      QTextCursor empty(b);
      empty.deleteChar();
    }
    auto text = b.text();
    for (int i = 0; i < text.size(); ++i) {
      if (text.at(i) != QChar::ObjectReplacementCharacter)
        continue;
      QTextCursor c(b);
      c.setPosition(b.position() + i);
      c.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      auto f = c.charFormat().toImageFormat();
      if (!f.isValid())
        continue;
      QString alt = f.stringProperty(QTextFormat::ImageAltText);
      if (!labels.isEmpty() && alt.startsWith(marker) && alt.endsWith(marker)) {
        const int index = alt.mid(marker.size()).chopped(marker.size()).toInt();
        alt = labels.value(index);
        alt.replace("&#124;", "|").replace("&#93;", "]");
        f.setProperty(QTextFormat::ImageAltText, alt);
        c.setCharFormat(f);
      }
      static const QRegularExpression rotation(
          R"(^guidance:rotate=(-?[\d.]+);original=(assets/[^/\\:"\s]+)$)");
      const auto rotated = rotation.match(f.stringProperty(QTextFormat::ImageTitle));
      if (rotated.hasMatch()) {
        const auto angle = rotated.captured(1).toDouble();
        const auto ref = QUrl::fromPercentEncoding(rotated.captured(2).toUtf8());
        if (angle && qAbs(angle) <= 360 && ref.lastIndexOf('/') == 6 &&
            !ref.contains('\\') && !ref.contains(':') && !ref.contains(QChar::Null)) {
          f.setProperty(ImageMeta::Rotation, angle);
          f.setProperty(ImageMeta::Original, ref);
          f.clearProperty(QTextFormat::ImageTitle);
          c.setCharFormat(f);
        }
      }
      auto m = dimensions.match(alt);
      if (!m.hasMatch())
        continue;
      f.setWidth(qBound(1, m.captured(1).toInt(), 8192));
      f.setProperty(ImageMeta::ExplicitSize, m.captured(2).isEmpty() ? 1 : 2);
      if (!m.captured(2).isEmpty())
        f.setHeight(qBound(1, m.captured(2).toInt(), 8192));
      f.setProperty(QTextFormat::ImageAltText, alt.left(m.capturedStart()));
      c.setCharFormat(f);
    }
  }
}

inline QTextCharFormat withoutCss(QTextCharFormat f) {
  for (int key : QList<int>{
           QTextFormat::FontFamilies, QTextFormat::FontPointSize, QTextFormat::FontPixelSize,
           QTextFormat::FontUnderline, QTextFormat::TextUnderlineStyle, QTextFormat::FontOverline,
           QTextFormat::FontCapitalization, QTextFormat::FontLetterSpacing,
           QTextFormat::FontLetterSpacingType, QTextFormat::FontStretch, QTextFormat::FontWordSpacing,
           QTextFormat::TextOutline, QTextFormat::ForegroundBrush, QTextFormat::BackgroundBrush,
           QTextFormat::TextUnderlineColor, QTextFormat::TextVerticalAlignment, InlineMeta::FamilySet,
           InlineMeta::Family, InlineMeta::PointSize, FontMeta::AutoFamily, FontMeta::AutoSize, FontMeta::Queue,
           FontMeta::English, FontMeta::MissingFamilies, WebMeta::LocalColors, ZoomMeta::PointSize,
           MonoMeta::Cjk, MonoMeta::BasePointSize, MonoMeta::Family, InlineMeta::ExtraCss})
    f.clearProperty(key);
  return f;
}

// Keep CSS separate from the content until adjacent document runs have
// been grouped. Text is escaped here, while math keeps its TeX delimiters.
inline QString spanContent(const QTextFragment &frag, bool inHeading,
                           const QString &combined, bool explicitStyle, QStringList &css) {
  auto f = frag.charFormat();
  if (!supportsScriptFont(f))
    return {};
  FontMeta::restoreFamilies(f);
  if (f.hasProperty(InlineMeta::ExtraCss))
    css << f.stringProperty(InlineMeta::ExtraCss).toHtmlEscaped();
  if (f.hasProperty(FontMeta::Queue)) {
    QStringList names;
    for (const auto &name : f.property(FontMeta::Queue).toStringList())
      names << QString::fromLatin1(QUrl::toPercentEncoding(name));
    css << "--guidance-font-queue:" + names.join(',');
  }
  if (f.hasProperty(FontMeta::English))
    css << "--guidance-english:" + QString::fromLatin1(QUrl::toPercentEncoding(f.stringProperty(FontMeta::English)));
  if (!FontMeta::usesFallback(f) && !FontMeta::hasQueue(f)) {
    const QString family = f.fontFamilies().toStringList().value(0);
    if (!family.isEmpty())
      css << "font-family:" + family.toHtmlEscaped();
  }
  appendPointSize(css, f);
  if (f.fontUnderline())
    css << "text-decoration:underline";
  if (f.fontOverline() && !css.join(';').contains("overline"))
    css << "text-decoration:overline";
  if (f.fontLetterSpacingType() == QFont::AbsoluteSpacing && f.fontLetterSpacing() &&
      !css.join(';').contains("letter-spacing", Qt::CaseInsensitive))
    css << "letter-spacing:" + QString::number(f.fontLetterSpacing()) + "px";
  if (f.fontWordSpacing() && !css.join(';').contains("word-spacing", Qt::CaseInsensitive))
    css << "word-spacing:" + QString::number(f.fontWordSpacing()) + "px";
  appendColors(css, f, !f.isAnchor());
  if (f.verticalAlignment() == QTextCharFormat::AlignSuperScript)
    css << "vertical-align:super";
  if (f.verticalAlignment() == QTextCharFormat::AlignSubScript)
    css << "vertical-align:sub";
  if (css.isEmpty() && !explicitStyle)
    return {};
  if (!inHeading && f.fontWeight() >= QFont::Bold)
    css << "font-weight:700";
  if (f.fontItalic())
    css << "font-style:italic";
  if (f.fontStrikeOut())
    css << (f.fontUnderline() ? "text-decoration:underline line-through" : "text-decoration:line-through");
  auto text = (combined.isNull() ? frag.text() : combined).toHtmlEscaped();
  text.replace('|', "&#124;")
      .replace('*', "&#42;")
      .replace('_', "&#95;")
      .replace('`', "&#96;");
  if (f.isAnchor()) {
    // Qt drops the destination when a Markdown link contains a styled span.
    if (!f.fontUnderline() && !f.fontStrikeOut())
      css << "text-decoration:none";
    auto tag = "<a href=\"" + f.anchorHref().toHtmlEscaped() + "\"";
    if (!f.toolTip().isEmpty())
      tag += " title=\"" + f.toolTip().toHtmlEscaped() + "\"";
    tag += " style=\"" + css.join(';') + "\">" + text + "</a>";
    css.clear();
    return tag;
  }
  return text;
}

inline QString span(const QTextFragment &frag, bool inHeading = false,
                    const QString &combined = {}, bool explicitStyle = false) {
  QStringList css;
  const auto content = spanContent(frag, inHeading, combined, explicitStyle, css);
  return styleSpan(css, content);
}

// A typed space can inherit the preceding character's style. CommonMark
// requires non-whitespace next to the inner edges of emphasis delimiters.
inline QString wrapEmphasis(const QString &text, bool bold, bool italic, bool strike) {
  const auto inner = QStringView(text).trimmed();
  if (inner.isEmpty() || (!bold && !italic && !strike))
    return text;
  const auto start = inner.data() - text.constData();
  const QString stars((bold ? 2 : 0) + int(italic), '*');
  const QString deletion = strike ? "~~" : "";
  QString result;
  result.reserve(text.size() + 2 * (deletion.size() + stars.size()));
  result.append(QStringView(text).left(start)).append(deletion).append(stars).append(inner);
  result.append(stars).append(deletion).append(QStringView(text).mid(start + inner.size()));
  return result;
}

// Pure Markdown has no CSS fallback. Keep the strike open across all
// adjacent runs it covers and nest their star markers inside it.
struct EmphasisRun {
  enum { Bold = 1, Italic = 2, Strike = 4 };
  int style;
  QString text;
};
inline QString nestedEmphasis(const QList<EmphasisRun> &runs, int first, int stop, int outer = 0) {
  QString result;
  while (first < stop) {
    const int style = runs[first].style & ~outer;
    int last = first + 1;
    QString part;
    if (style & EmphasisRun::Strike) {
      while (last < stop && (runs[last].style & EmphasisRun::Strike))
        ++last;
      part = wrapEmphasis(nestedEmphasis(runs, first, last, EmphasisRun::Strike), false, false, true);
    } else {
      part = runs[first].text;
      part.replace('\\', "\\\\").replace('*', "\\*").replace('~', "\\~")
          .replace('_', "\\_").replace('`', "\\`").replace('|', "\\|");
      part = wrapEmphasis(part, style & EmphasisRun::Bold, style & EmphasisRun::Italic, false);
    }
    // Crossing ranges need separate closing and opening markers. A
    // zero-width Markdown comment prevents merging without adding a space.
    if ((result.endsWith('*') && part.startsWith('*')) ||
        (result.endsWith('~') && part.startsWith('~')))
      result += "<!---->";
    result += part;
    first = last;
  }
  return result;
}

// Let Qt write the Markdown structure. Replace only runs its writer cannot
// express.
// The whole-cell writer and a newly authored table must use the same
// grammar. A code block is one object even when it has many paragraphs.
inline QString codeCellSource(const QTextTableCell &cell) {
  const auto b = cell.firstCursorPosition().block();
  const auto last = cell.lastCursorPosition().block();
  QStringList lines;
  for (auto line = b; line.isValid(); line = line.next()) {
    if (!code(line)) return {};
    lines << line.text();
    if (line == last) break;
  }
  QString lang = b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
  lang.remove(QRegularExpression("[^a-zA-Z0-9_+#.-]"));
  QString body = lines.join('\n').toHtmlEscaped();
  body.replace("\n", "&#10;").replace("|", "&#124;").replace("$", "&#36;")
      .replace("`", "&#96;").replace("\\", "&#92;");
  return "<pre><code class=\"language-" + lang + "\">" + body + "</code></pre>";
}

inline QString write(QTextDocument *doc, bool pure = false, bool inCell = false) {
  if (doc->isEmpty() && bodyLine(doc->begin()))
    return {};
  std::unique_ptr<QTextDocument> pureDoc;
  if (pure) {
    pureDoc = cloneDocument(doc);
    QList<FormatChange> changes;
    for (auto b = pureDoc->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        auto f = frag.charFormat();
        if (f.isImageFormat())
          continue;
        const auto nf = withoutCss(f);
        if (nf != f)
          changes.append({frag.position(), frag.position() + frag.length(), nf});
      }
    }
    applyFormats(QTextCursor(pureDoc.get()), changes);
  }
  QTextDocument *sourceDoc = pure ? pureDoc.get() : doc;
  struct Replacement {
    int pos, length;
    QString text;
    bool resetBlockFormat = false;
    bool lineEnd = false;
    bool hardBreak = false;
    bool prose = false;
    bool linkLabel = false;
    int listTabs = 0;
    QString listMarker;
    bool unwrapped = false;
    QStringList css;
  };
  QList<Replacement> replacements;
  QList<QTextFragment> linkFonts;
  for (auto b = sourceDoc->begin(); b.isValid(); b = b.next()) {
    // Qt emits a rule only when the next paragraph is written. Give it
    // its own Markdown block even at EOF or immediately before a fence.
    if (b.length() == 1 && horizontalRule(b) && !QTextCursor(b).currentTable()) {
      replacements << Replacement{b.position(), 0, "---", true};
      continue;
    }
    if (code(b)) {
      const QTextCursor cursor(b);
      if (auto *table = cursor.currentTable()) {
        const auto cell = table->cellAt(cursor);
        const auto last = cell.lastCursorPosition().block();
        if (cell.firstCursorPosition().block() == b) {
          const auto markup = codeCellSource(cell);
          if (!markup.isEmpty()) {
            replacements << Replacement{b.position(), last.position() + last.length() - 1 - b.position(),
                                         markup, true};
            b = last;
            continue;
          }
        }
      }
      if (b.text().isEmpty())
        replacements << Replacement{b.position(), 0, QString()};
      continue;
    }
    const bool body = bodyLine(b);
    // Empty body paragraphs are carried by the newline count between prose
    // blocks: "\n\n\n" is one empty paragraph, "\n\n\n\n" is two, and so on.
    bool emptyInRun = false;
    bool beforeEmptyRun = false;
    if (body) {
      if (b.length() == 1) {
        auto before = b.previous();
        while (before.isValid() && before.length() == 1 && bodyLine(before))
          before = before.previous();
        auto after = b.next();
        while (after.isValid() && after.length() == 1 && bodyLine(after))
          after = after.next();
        bool allEmpty = before.isValid() && after.isValid();
        for (auto x = before.next(); allEmpty && x.isValid() && x != after; x = x.next())
          allEmpty &= x.length() == 1 && bodyLine(x) &&
                      !x.blockFormat().boolProperty(BlockMeta::LegacyEmpty) &&
                      !x.blockFormat().boolProperty(BlockMeta::CollapsedEmpty);
        emptyInRun = allEmpty && before.length() > 1 && after.length() > 1;
      } else {
        auto after = b.next();
        if (after.isValid() && after.length() == 1 && bodyLine(after)) {
          bool allEmpty = true;
          while (after.isValid() && after.length() == 1 && bodyLine(after)) {
            allEmpty &= !after.blockFormat().boolProperty(BlockMeta::LegacyEmpty) &&
                        !after.blockFormat().boolProperty(BlockMeta::CollapsedEmpty);
            after = after.next();
          }
          beforeEmptyRun = allEmpty && after.isValid() && after.length() > 1 && bodyLine(after);
        }
      }
    }
    // Qt's 80-column writer can wrap *between* script/font runs (without
    // consuming a space), or skip a character in a long unbroken word.
    // Use its unwrapped heading path on the export copy. A separate token
    // identifies exactly the synthetic prefix, even after a list marker.
    const int quote = b.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
    const bool listItem = b.textList() && !QTextCursor(b).currentTable();
    const bool quoted = quote > 0 && !b.blockFormat().headingLevel() && !QTextCursor(b).currentTable();
    Replacement prefix{b.position(), 0, {}};
    if (body || listItem || quoted) {
      // Allow for escaped characters, formatting tokens and list prefixes.
      int columns = b.length() + 2 * quote + (listItem ? 4 * b.textList()->format().indent() : 0);
      for (auto it = b.begin(); columns <= 60 && !it.atEnd(); ++it) {
        const auto f = it.fragment().charFormat();
        // Each ruby becomes a numbered token on the export copy. Even a
        // short sentence can exceed Qt's wrap column after substitution.
        if (f.isAnchor() || f.isImageFormat() || f.hasProperty(Ruby::Reading)) {
          prefix.unwrapped = true;
          break;
        }
        if (f.fontWeight() >= QFont::Bold || f.fontItalic() || f.fontStrikeOut() || f.fontFixedPitch())
          columns += 8;
      }
      prefix.unwrapped |= columns > 60;
    }
    if (listItem) {
      auto *list = b.textList();
      prefix.listTabs = qMax(0, list->format().indent() - 1);
      if (ListMarkers::extended(list->format()))
        prefix.listMarker = list->itemText(b);
    }
    if (prefix.unwrapped && quoted)
      prefix.text = QStringLiteral("> ").repeated(quote);
    if (prefix.unwrapped || prefix.listTabs || !prefix.listMarker.isEmpty())
      replacements << prefix;
    // Qt emits a single LF after the closing fence. Keep the fence out of
    // the prose run whose soft wraps are removed during token expansion.
    if (body && (b.length() > 1 || emptyInRun) && code(b.previous()) && !QTextCursor(b.previous()).currentTable())
      replacements << Replacement{b.position(), 0, "\n"};
    if (body && b.length() == 1 &&
        b.blockFormat().boolProperty(BlockMeta::LegacyEmpty))
      replacements << Replacement{b.position(), 0,
          "<span data-guidance-block style=\"\"></span>"};
    if (!pure) {
      const auto style = paragraphStyle(b);
      if (!style.isEmpty())
        replacements << Replacement{b.position(), 0, style};
    }
    bool hasLink = false;
    for (const auto &id : b.blockFormat().property(BlockMeta::Anchors).toStringList())
      replacements << Replacement{b.position(), 0, "<a id=\"" + id.toHtmlEscaped() + "\"></a>"};
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto frag = it.fragment();
      auto f = frag.charFormat();
      if (f.isAnchor() && !f.isImageFormat()) {
        hasLink = true;
        linkFonts.append(frag);
      }
      QString value;
      QString combined;
      QStringList css;
      bool linkLabel = false;
      int length = frag.length();
      if (f.hasProperty(Ruby::Reading)) {
        value = Ruby::markup(it, b.blockFormat().headingLevel() > 0, pure, &css);
        length = it.fragment().position() + it.fragment().length() - frag.position();
        linkLabel = f.isAnchor();
      } else if (f.boolProperty(InlineMeta::Escaped) && !special(f)) {
        for (const auto ch : frag.text()) {
          // A literal closing bracket must not complete a display formula.
          if (ch == ']')
            value += "&#93;";
          else if (ch == '|' && QTextCursor(b).currentTable())
            value += "\\|";
          else if (QStringLiteral("\\`$*~_[]-+#.>)").contains(ch))
            value += '\\' + QString(ch);
          else
            value += ch;
        }
      } else if (f.isImageFormat() && f.hasProperty(FormulaMeta::Source)) {
        value = formulaText(f, b, inCell);
        if (!pure)
          css = inlineCss(f);
        value = value.repeated(frag.length());
      } else if (f.isImageFormat()) {
        auto img = f.toImageFormat();
        QString alt = img.stringProperty(QTextFormat::ImageAltText);
        alt.replace(']', "&#93;").replace('|', "&#124;");
        const int dimensions = f.intProperty(ImageMeta::ExplicitSize);
        if (!pure || dimensions) {
          const double width = f.hasProperty(ImageMeta::WantedWidth)
                                   ? f.doubleProperty(ImageMeta::WantedWidth)
                                   : ZoomMeta::baseImageWidth(f);
          const double height = f.hasProperty(ImageMeta::WantedHeight)
                                    ? f.doubleProperty(ImageMeta::WantedHeight)
                                    : ZoomMeta::baseImageHeight(f);
          if (width > 0) {
            alt += QTextCursor(b).currentTable() ? ";size=" : "|";
            alt += QString::number(qRound(width));
            if (height > 0 && dimensions != 1)
              alt += "x" + QString::number(qRound(height));
          }
        }
        QString name = img.name();
        name.replace(' ', "%20").replace('(', "%28").replace(')', "%29");
        auto title = img.stringProperty(QTextFormat::ImageTitle);
        const auto original = img.stringProperty(ImageMeta::Original);
        if (!pure && !original.isEmpty() && img.doubleProperty(ImageMeta::Rotation))
          title = "guidance:rotate=" + QString::number(img.doubleProperty(ImageMeta::Rotation)) +
                  ";original=" + QString::fromLatin1(QUrl::toPercentEncoding(original, "/"));
        if (!title.isEmpty())
          name += " \"" + title.replace('\\', "\\\\").replace('"', "\\\"") + "\"";
        value = ("![" + alt + "](" + name + ")").repeated(frag.length());
      } else {
        const bool heading = b.blockFormat().headingLevel() > 0;
        const bool bold = !heading && f.fontWeight() >= QFont::Bold;
        const bool emphasized = bold || f.fontItalic() || f.fontStrikeOut();
        if (pure && emphasized && supportsScriptFont(f)) {
          QList<EmphasisRun> runs;
          auto last = it;
          for (auto next = it; !next.atEnd(); ++next) {
            const auto part = next.fragment();
            const auto cf = part.charFormat();
            const int style = (!heading && cf.fontWeight() >= QFont::Bold ? EmphasisRun::Bold : 0) |
                              (cf.fontItalic() ? EmphasisRun::Italic : 0) |
                              (cf.fontStrikeOut() ? EmphasisRun::Strike : 0);
            if (!style || cf.hasProperty(Ruby::Reading) || !supportsScriptFont(cf) || cf.isAnchor() != f.isAnchor() ||
                (cf.isAnchor() && (cf.anchorHref() != f.anchorHref() || cf.toolTip() != f.toolTip())))
              break;
            if (runs.isEmpty() || runs.last().style != style)
              runs.append(EmphasisRun{style, {}});
            runs.last().text += part.text();
            last = next;
          }
          if (runs.size() > 1) {
            const auto end = last.fragment();
            length = end.position() + end.length() - frag.position();
            if (f.isAnchor())
              while (it != last)
                linkFonts.append((++it).fragment());
            it = last;
            replacements << Replacement{frag.position(), length, nestedEmphasis(runs, 0, runs.size()),
                                        false, false, false, body, f.isAnchor()};
            continue;
          }
        }
        // Join script-specific display fonts before deciding whether a space
        // is at the edge of the style or inside a phrase like "中断驱动 I/O".
        if (f.isAnchor() || (!special(f) && (emphasized || f.hasProperty(FontMeta::MissingFamilies)))) {
          auto logical = [](QTextCharFormat cf) {
            FontMeta::restoreFamilies(cf);
            if (cf.boolProperty(FontMeta::AutoFamily)) {
              cf.clearProperty(QTextFormat::FontFamilies);
              cf.clearProperty(FontMeta::AutoFamily);
            }
            return cf;
          };
          const auto original = logical(f);
          // Adjacent runs can differ in display-only metadata or explicit
          // defaults. Closing and reopening the same style would emit ****
          // inside the phrase. Join only runs with identical Markdown and
          // no separate CSS, link, object or literal escape to preserve.
          auto sameRun = [&](const QTextFragment &other) {
            const auto cf = other.charFormat();
            if (cf.hasProperty(Ruby::Reading))
              return false;
            if (logical(cf) == original)
              return true;
            return emphasized && !special(f) && !special(cf) && !cf.boolProperty(InlineMeta::Escaped) &&
                   bold == (!heading && cf.fontWeight() >= QFont::Bold) &&
                   f.fontItalic() == cf.fontItalic() && f.fontStrikeOut() == cf.fontStrikeOut() &&
                   (pure || (span(frag, heading).isEmpty() &&
                             span(other, heading).isEmpty()));
          };
          auto next = it;
          while (!(++next).atEnd() && sameRun(next.fragment())) {
            if (combined.isNull())
              combined = frag.text();
            combined += next.fragment().text();
            length += next.fragment().length();
            it = next;
            if (f.isAnchor())
              linkFonts.append(next.fragment());
          }
        }
        if (!pure) {
          // Closing and reopening different emphasis runs can produce an
          // ambiguous delimiter sequence (e.g. ~~~~ or *****). Use inline
          // CSS at that boundary, leaving ordinary Markdown emphasis alone.
          auto adjacent = [&](int pos) {
            if (!emphasized || pos < b.position() || pos >= b.position() + b.length() - 1)
              return false;
            QTextCursor at(b);
            at.setPosition(pos + 1);
            const auto other = at.charFormat();
            return !special(other) && ((!heading && other.fontWeight() >= QFont::Bold) ||
                                       other.fontItalic() || other.fontStrikeOut());
          };
          value = spanContent(frag, heading, combined,
                              adjacent(frag.position() - 1) || adjacent(frag.position() + length), css);
        }
        // The Qt writer can absorb an adjacent link or a styled space into
        // a code span. Export the complete run, including its script changes.
        if (f.fontFixedPitch() && !f.isAnchor() &&
            (!QTextCursor(b).currentTable() || (!pure && !inlineCss(f).isEmpty()))) {
          auto literal = frag.text();
          auto next = it;
          while (!(++next).atEnd()) {
            const auto run = next.fragment();
            const auto format = run.charFormat();
            if (!format.fontFixedPitch() || format.isAnchor() || format.isImageFormat())
              break;
            literal += run.text();
            length += run.length();
            it = next;
          }
          QString fence = "`";
          while (literal.contains(fence))
            fence += '`';
          if (literal.startsWith('`') || literal.endsWith('`') ||
              (literal.startsWith(' ') && literal.endsWith(' ') && literal.count(' ') != literal.size()))
            literal = ' ' + literal + ' ';
          if (QTextCursor(b).currentTable()) literal.replace('|', "\\|");
          value = fence + literal + fence;
          // Keep each code fence intact, even beside matching prose CSS.
          if (!pure) value = styleSpan(inlineCss(f), value);
        }
        // Qt's Markdown writer consults the installed font face. A font with
        // no bold or italic face must not erase the requested emphasis.
        if (value.isEmpty() && f.isAnchor()) {
          const auto label = combined.isNull() ? frag.text() : combined;
          const bool bracketed = frag.position() > b.position() &&
                                 sourceDoc->characterAt(frag.position() - 1) == '[' &&
                                 sourceDoc->characterAt(frag.position() + length) == ']';
          if (!bold && !f.fontItalic() && !f.fontStrikeOut() && !f.fontFixedPitch() &&
              !bracketed && !label.contains('[') && !label.contains(']') &&
              !(label.contains('|') && QTextCursor(b).currentTable()))
            continue;
          value = label;
          if (f.fontFixedPitch()) {
            QString fence = "`";
            while (value.contains(fence))
              fence += '`';
            value = fence + value + fence;
          } else {
            value.replace('\\', "\\\\").replace('*', "\\*").replace('_', "\\_").replace('|', "\\|");
            // Balanced brackets are legal inside a Markdown label. Escaping
            // both would turn a citation into a display math delimiter.
            int depth = 0;
            for (auto ch : std::as_const(value)) {
              if (ch == '[')
                ++depth;
              else if (ch == ']' && --depth < 0)
                break;
            }
            if (depth)
              value.replace('[', "\\[").replace(']', "\\]");
            value = wrapEmphasis(value, bold, f.fontItalic(), f.fontStrikeOut());
          }
          if (bracketed) {
            // Qt adds spaces around a link between literal brackets. Keep
            // those brackets outside the clickable text on every round trip.
            auto target = f.anchorHref();
            target.replace(' ', "%20").replace('(', "%28").replace(')', "%29");
            auto title = f.toolTip();
            if (!title.isEmpty())
              target += " \"" + title.replace('\\', "\\\\").replace('"', "\\\"") + "\"";
            value = "[" + value + "](" + target + ")";
          } else {
            linkLabel = true;
          }
        }
        // Unescaped pipes written by the Qt table exporter split a literal
        // cell in two and can silently discard everything after the pipe.
        // Protect this run with the same token expansion as nested emphasis.
        if (value.isEmpty() && !special(f) && QTextCursor(b).currentTable()) {
          auto literal = combined.isNull() ? frag.text() : combined;
          if (literal.contains('|')) {
            literal.replace('\\', "\\\\").replace('*', "\\*").replace('_', "\\_")
                   .replace('|', "\\|").replace('`', "\\`");
            value = wrapEmphasis(literal, bold, f.fontItalic(), f.fontStrikeOut());
          }
        }
        // Qt suppresses inline emphasis in headings along with the heading's
        // own bold weight. Only the latter is implied by the leading hashes.
        const bool headingEmphasis = heading && (f.fontItalic() || f.fontStrikeOut());
        if (value.isEmpty() && !special(f) && emphasized) {
          const QFontInfo face(f.font());
          auto text = combined.isNull() ? frag.text() : combined;
          // Qt can close nested styles in their opening order (**~~x**~~).
          const bool nestedStrike = f.fontStrikeOut() && (bold || f.fontItalic());
          if (prefix.unwrapped || !combined.isNull() || text.front().isSpace() || text.back().isSpace() ||
              nestedStrike || headingEmphasis || (bold && (!face.bold() || QTextCursor(b).currentTable())) ||
              (f.fontItalic() && !face.italic())) {
            text.replace('\\', "\\\\").replace('*', "\\*").replace('`', "\\`")
                .replace('_', "\\_").replace('|', "\\|");
            value = wrapEmphasis(text, bold, f.fontItalic(), f.fontStrikeOut());
          }
        }
      }
      if (!value.isEmpty()) {
        if (!css.isEmpty() && !replacements.isEmpty()) {
          auto &previous = replacements.last();
          if (previous.pos + previous.length == frag.position() && previous.css == css) {
            previous.text += value;
            previous.length += length;
            continue;
          }
        }
        replacements << Replacement{frag.position(), length, value, false, false, false, body, linkLabel};
        replacements.last().css = std::move(css);
      } else if (length >= 128 && !special(f) && !f.fontItalic() &&
               f.fontWeight() < QFont::Bold && !f.fontStrikeOut() && !QTextCursor(b).currentTable()) {
        // Qt's 80-column wrapper repeatedly scans long runs of spaces
        // in imported pages. Preserve interior whitespace verbatim; leave
        // indentation and trailing hard breaks to the Markdown writer.
        static const QRegularExpression spaces(" {128,}");
        const auto text = combined.isNull() ? frag.text() : combined;
        for (const auto &match : spaces.globalMatch(text)) {
          const int start = frag.position() + match.capturedStart();
          const int count = match.capturedLength();
          if (start > b.position() && start + count < b.position() + b.length() - 1)
            replacements << Replacement{start, count, match.captured(), false, false, false, body};
        }
      }
    }
    if (body) {
      bool hard = b.blockFormat().boolProperty(BlockMeta::HardBreak) && bodyLine(b.next());
      if (emptyInRun)
        hard = true;
      else if (beforeEmptyRun)
        hard = false;
      if (b.blockFormat().boolProperty(BlockMeta::LegacyEmpty))
        hard = true;
      if (emptyInRun || beforeEmptyRun || hard || hasLink || b.length() > 60 ||
          b.blockFormat().boolProperty(BlockMeta::LegacyEmpty))
        replacements << Replacement{b.position() + b.length() - 1, 0, {}, false, true, hard};
    }
  }
  SourceFormat::Columns alignments;
  for (auto *table : tables(sourceDoc)) {
    int blanks = 0;
    for (auto b = sourceDoc->findBlock(table->firstPosition() - 1);
         b.isValid() && b.length() == 1 && b.previous().isValid() &&
         !QTextCursor(b.previous()).currentTable() && !code(b); b = b.previous())
      ++blanks;
    const auto after = sourceDoc->findBlock(table->lastPosition()+1);
    alignments.append({columnAlignment(table), blanks, after.isValid() && after.length() > 1});
  }
  QString result;
  const auto separateFences = [](QTextDocument *copy) {
    // Qt otherwise writes the closing fence inside the first table cell.
    for (auto *table : tables(copy)) {
      QTextCursor before(copy);
      before.setPosition(table->firstPosition() - 1);
      if (code(before.block()))
        before.insertBlock(QTextBlockFormat(), QTextCharFormat());
    }
  };
  if (replacements.isEmpty() && alignments.isEmpty() && linkFonts.isEmpty())
    result = sourceDoc->toMarkdown();
  else {
    auto copy = cloneDocument(sourceDoc);
    QTextCursor c(copy.get());
    c.beginEditBlock();
    // Qt writes one link per format run. Merge script-specific display
    // fonts on the export copy so a bilingual label stays a single link.
    for (const auto &frag : linkFonts) {
      const auto original = frag.charFormat();
      QTextCharFormat format;
      format.setAnchor(true);
      format.setAnchorHref(original.anchorHref());
      if (!original.toolTip().isEmpty())
        format.setToolTip(original.toolTip());
      c.setPosition(frag.position());
      c.setPosition(frag.position() + frag.length(), QTextCursor::KeepAnchor);
      c.setCharFormat(format);
    }
    QString prefix = QChar(0xe000);
    const auto raw = sourceDoc->toRawText();
    while (raw.contains(prefix))
      prefix += QChar(0xe001);
    auto token = [&](int i) {
      return prefix + QString::number(i) + QChar(0xe002);
    };
    for (int i = replacements.size() - 1; i >= 0; --i) {
      auto &r = replacements[i];
      c.setPosition(r.pos);
      c.setPosition(r.pos + r.length, QTextCursor::KeepAnchor);
      auto format = r.linkLabel ? c.charFormat() : QTextCharFormat();
      if (r.unwrapped) {
        auto block = c.blockFormat();
        block.setHeadingLevel(1);
        c.setBlockFormat(block);
        // Keep the token separate so Qt escapes a leading list number or '#'.
        format.setProperty(QTextFormat::UserProperty, true);
      }
      c.insertText(token(i), format);
      if (r.resetBlockFormat)
        c.setBlockFormat(QTextBlockFormat());
    }
    // A GFM cell owns one physical field. Qt emits an extra column for
    // every paragraph in that field. Encode *only* internal paragraph
    // separators on the private export copy, after applying all fragment
    // replacements. U+2029 round-trips as a paragraph, unlike <br/>.
    // Frame markers, real cell boundaries and the live text never change.
    for (auto *table : tables(copy.get())) {
      for (int row = table->rows()-1; row >= 0; --row)
        for (int col = table->columns()-1; col >= 0; --col) {
          const auto cell = table->cellAt(row, col);
          if (cell.row() != row || cell.column() != col) continue;
          const int start = cell.firstPosition();
          auto last = cell.lastCursorPosition().block();
          while (last.position() > start) {
            const int separator = last.position()-1;
            Q_ASSERT(copy->characterAt(separator) == QChar::ParagraphSeparator);
            c.setPosition(separator);
            c.setPosition(separator+1, QTextCursor::KeepAnchor);
            c.insertText(QStringLiteral("&#x2029;"), QTextCharFormat());
            last = c.block();
          }
        }
    }
    // GFM has no cell spans. Only expand the export copy, after capturing
    // geometry and applying all position-based replacements.
    for (auto *table : tables(copy.get()))
      for (int row = 0; row < table->rows(); ++row)
        for (int col = 0; col < table->columns(); ++col) {
          const auto cell = table->cellAt(row, col);
          if (cell.rowSpan() > 1 || cell.columnSpan() > 1)
            table->splitCell(row, col, 1, 1);
        }
    separateFences(copy.get());
    // Qt only emits the Markdown separator when it reaches the second row.
    // Supply that row on the export copy so a one-row table also round-trips.
    const auto extraRow = prefix + "row" + QChar(0xe002);
    bool padded = false;
    for (auto *table : tables(copy.get())) {
      if (table->rows() != 1)
        continue;
      table->appendRows(1);
      table->cellAt(1, 0).firstCursorPosition().insertText(extraRow);
      padded = true;
    }
    c.endEditBlock();
    result = copy->toMarkdown();
    if (padded) {
      auto lines = result.split('\n');
      lines.removeIf([&](const QString &line) { return line.contains(extraRow); });
      result = lines.join('\n');
    }
    // Qt wraps prose at 80 columns. Undo that wrapping before expanding
    // tokens, while code, tables and multiline formulas are still isolated.
    const QRegularExpression pattern(prefix + "(\\d+)" + QChar(0xe002));
    auto matches = pattern.globalMatch(result);
    QString expanded;
    qsizetype copied = 0;
    while (matches.hasNext()) {
      const auto match = matches.next();
      const auto &r = replacements.at(match.captured(1).toInt());
      auto part = result.mid(copied, match.capturedStart() - copied);
      if (r.unwrapped && part.endsWith("# "))
        part.chop(2);
      if (r.listTabs) {
        const auto start = part.lastIndexOf('\n') + 1;
        auto end = start;
        while (end < part.size() && part.at(end) == ' ')
          ++end;
        part.replace(start, end - start, QString(r.listTabs, '\t'));
      }
      if (!r.listMarker.isEmpty()) {
        const auto start = part.lastIndexOf('\n') + 1;
        auto from = start;
        while (from < part.size() && part.at(from).isSpace())
          ++from;
        auto end = from;
        while (end < part.size() && !part.at(end).isSpace())
          ++end;
        part.replace(from, end - from, r.listMarker);
      }
      if (r.lineEnd || r.prose) {
        const auto split = part.lastIndexOf("\n\n");
        const auto from = split < 0 ? 0 : split + 2;
        auto prose = part.mid(from);
        if (prose.startsWith('\n') && (split >= 0 || !copied || expanded.endsWith('\n')))
          prose.remove(0, 1);
        if (r.lineEnd && prose.endsWith('\n'))
          prose.chop(1);
        part = part.left(from) + prose.replace('\n', ' ');
      }
      expanded += part;
      expanded += styleSpan(r.css, r.text);
      copied = match.capturedEnd();
      if (r.lineEnd && QStringView(result).mid(copied, 2) == u"\n\n") {
        copied += 2;
        expanded += r.hardBreak ? "\n" : "\n\n";
      }
    }
    result = expanded + result.mid(copied);
  }
  const auto last = sourceDoc->lastBlock();
  if ((bodyLine(last) || standaloneFormula(last)) && last.length() > 1 && result.endsWith("\n\n"))
    result.chop(2);
  if (!alignments.isEmpty()) {
    result = SourceFormat::format(result, false, alignments);
    if (!pure)
      TableCss::insert(result, tables(sourceDoc));
  }
  // Trailing empty body paragraphs stay one LF each at EOF; Qt's Markdown
  // writer would otherwise collapse them to a fixed paragraph separator.
  int trailingEmpty = 0;
  auto trailing = sourceDoc->lastBlock();
  while (trailing.isValid() && trailing.length() == 1 && bodyLine(trailing)) {
    ++trailingEmpty;
    trailing = trailing.previous();
  }
  if (trailingEmpty && trailing.isValid() && trailing.length() > 1 && bodyLine(trailing)) {
    while (result.endsWith('\n'))
      result.chop(1);
    result += QString(trailingEmpty, '\n');
  }
  return result;
}
} // namespace Markdown
