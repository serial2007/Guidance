#pragma once
#include "document/renderkernel.h"
#include "document/effectkernel.h"
#include "document/scopekernel.h"
#include "document/repairfield.h"
#include "document/linktext.h"
#include "document/inlinecode.h"
#include "document/imagelabelkernel.h"
#include "editor/monometrics.h"
#include "editor/layouttrace.h"
#include "document/rawcode.h"
#include "document/fenceboundary.h"
#include "document/listmarkers.h"
#include "document/sourceformat.h"
#include "document/tablecss.h"
#include "document/ruby.h"
#include <QtWidgets>
#include "document/qtboundary.h"
#include <limits>
#include <atomic>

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
// A display-only expansion is scoped to this document. Editing, copying
// and Markdown serialization always read the original Source property.
constexpr int Expanded = QTextFormat::UserProperty + 108;
inline QString typeset(const QTextCharFormat &f) {
  return f.stringProperty(f.hasProperty(Expanded) ? Expanded : Source).trimmed();
}

inline QString typesetDraft(const QTextCharFormat &prior, const QString &source) {
  if (prior.hasProperty(Expanded) && prior.stringProperty(Source).trimmed() == source)
    return typeset(prior);
  return source;
}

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
// A literal source row has no fence and grants no rich editing rights.
constexpr int LiteralTableRow = QTextFormat::UserProperty + 810;
constexpr int SourceLine = QTextFormat::UserProperty + 784;
// Local to the document model. Inserting another row copies its owner's
// property. A separate opener always starts a different range, even when
// the marker and language are identical. Never serialize the token.
constexpr int FenceOwner = QTextFormat::UserProperty + 156;
// Only locally created, not-yet-serialized groups have a proposed
// opener. Imported code takes its width from the validated source pair.
constexpr int NewFence = QTextFormat::UserProperty + 157;
constexpr int Anchors = QTextFormat::UserProperty + 119;
constexpr int ChineseIndent = QTextFormat::UserProperty + 92;
// Serialize one LF instead of a blank line. Both use normal paragraph spacing.
constexpr int HardBreak = QTextFormat::UserProperty + 113;
// An editor-created empty body paragraph. It keeps the newline count
// representation even before HardBreak is assigned or after a split.
constexpr int EmptyParagraph = QTextFormat::UserProperty + 133;
// Legacy source spellings that must round-trip verbatim.
constexpr int LegacyStyle = QTextFormat::UserProperty + 783;
constexpr int LegacyEmpty = QTextFormat::UserProperty + 134;
constexpr int CollapsedEmpty = QTextFormat::UserProperty + 135;
}

namespace Markdown {
// Keep the native HTML importer from collapsing table coordinates.
// Change only attribute names on a detached input copy. Quoted values,
// comments and the document's original Markdown are never rewritten.
inline QString independentCells(const QString &html) {
  if (!html.contains("span",Qt::CaseInsensitive)) return html;
  static const QRegularExpression tags(
      R"rx(<!--[\s\S]*?-->|<([a-z][\w:-]*)\b(?:[^>"']|"[^"]*"|'[^']*')*>)rx",
      QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression attributes(
      R"rx("[^"]*"|'[^']*'|\s((?:col|row)span)\s*=)rx",QRegularExpression::CaseInsensitiveOption);
  auto result=html;
  for (const auto &tag:tags.globalMatch(html)) {
    const auto name=tag.capturedView(1);
    if (name.compare(u"td",Qt::CaseInsensitive) && name.compare(u"th",Qt::CaseInsensitive)) continue;
    for (const auto &attribute:attributes.globalMatchView(tag.capturedView())) {
      if (attribute.hasCaptured(1)) result[tag.capturedStart()+attribute.capturedStart(1)]=u'x';
    }
  }
  return result;
}
inline void readHtml(QTextDocument &doc,const QString &html) {
  doc.setHtml(independentCells(html));
}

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
  return RenderKernel::center(enabled,markdown,hasAlignment);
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
constexpr int CodeAscent = QTextFormat::UserProperty + 785;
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
  f.clearProperty(CodeAscent);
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
// Alignment authored by the column separator, before a local paragraph
// override. Stored on its blocks so inserting a column cannot shift it.
constexpr int ColumnAlignment = QTextFormat::UserProperty + 786;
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
  // A resolved point size and Qt's relative HTML size must never coexist.
  // Qt applies the latter even after the paragraph level has changed.
  f.clearProperty(QTextFormat::FontSizeAdjustment);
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

namespace ImageMeta {
// Equality is in source units. Native fitting and zoom may change the
// physical dimensions even when the authored placement is identical.
struct Placement {
  int width=0, height=0;
  QString original;
  double angle=0;
  // Bound before rounding so an oversized native observation cannot
  // overflow the integer conversion or become part of the alt text.
  static int pixels(double value) {
    if (!std::isfinite(value) || value<=0) return 0;
    return qRound(qBound(1.0,value,8192.0));
  }
  static Placement read(const QTextCharFormat &f, bool keepImplicit=false) {
    Placement result;
    const int axes=f.intProperty(ExplicitSize);
    const auto w=f.hasProperty(WantedWidth) ? f.doubleProperty(WantedWidth) : ZoomMeta::baseImageWidth(f);
    const auto h=f.hasProperty(WantedHeight) ? f.doubleProperty(WantedHeight) : ZoomMeta::baseImageHeight(f);
    result.width=int(ImageLabelKernel::widthFor(keepImplicit,axes,pixels(w)));
    result.height=int(ImageLabelKernel::heightFor(axes,result.width,pixels(h)));
    result.original=f.stringProperty(Original);
    result.angle=f.doubleProperty(Rotation);
    return result;
  }
  static void setSize(QTextImageFormat &image, double width, double height, double zoom) {
    const int w=qMax(1,pixels(width)), h=qMax(1,pixels(height));
    zoom=ZoomMeta::usableFactor(zoom);
    ZoomMeta::setDisplayImageSize(image,w*zoom,h*zoom,zoom);
    image.setProperty(ExplicitSize,2);
    image.clearProperty(WantedWidth);
    image.clearProperty(WantedHeight);
  }
  bool operator==(const Placement &other) const {
    return width==other.width && height==other.height && original==other.original && angle==other.angle;
  }
};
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
  if (f.fontFixedPitch() && f.hasProperty(MonoMeta::BasePointSize))
    return f.doubleProperty(MonoMeta::BasePointSize);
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
// Declarations remain CSS until the complete attribute is emitted.
// Encoding a partial declaration would expose entity semicolons to CSS.
inline QString styleAttribute(const QStringList &css) {
  return LinkText::attribute(css.join(';'),true,false);
}
inline QString styleSpan(const QStringList &css, const QString &content) {
  return css.isEmpty() ? content : "<span style=\"" + styleAttribute(css) + "\">" + content + "</span>";
}
// Code and math keep their own font and geometry. Only copy authored
// decorations from the wrapper or from the object being edited.
// A link owns the destination even if its entire label is an inline
// object. Replacing a parser placeholder must retain that outer owner.
// An empty href is a real destination. A named anchor without a
// destination only contributes a position, not a wrapper.
inline bool linked(const QTextCharFormat &f) {
  return !f.anchorHref().isEmpty() || (f.isAnchor() && f.hasProperty(QTextFormat::AnchorHref));
}
inline void inheritLink(QTextCharFormat &object,const QTextCharFormat &from) {
  if (!linked(from)) return;
  object.setAnchor(true);
  object.setAnchorHref(from.anchorHref());
  object.setToolTip(from.toolTip());
}
inline QTextCharFormat inlineDecorations(const QTextCharFormat &from, bool display = false) {
  QTextCharFormat style;
  inheritLink(style,from);
  if (from.foreground().style() != Qt::NoBrush) style.setForeground(from.foreground());
  if (from.background().style() != Qt::NoBrush) style.setBackground(from.background());
  if (!display && from.fontUnderline()) style.setFontUnderline(true);
  return style;
}
// The unit owns its face, language, links and grid metrics. Formatting
// commands and fence attributes may replace only authored effects.
inline QTextCharFormat codeEffects(QTextCharFormat base, const QTextCharFormat &edited, bool fence) {
  const auto copy = [&](int key) {
    if (edited.hasProperty(key)) base.setProperty(key, edited.property(key));
    else base.clearProperty(key);
  };
  for (const auto key : {QTextFormat::FontWeight,QTextFormat::FontItalic,QTextFormat::FontStrikeOut,
                         QTextFormat::FontUnderline,QTextFormat::TextUnderlineStyle,QTextFormat::FontOverline,
                         QTextFormat::TextVerticalAlignment})
    copy(key);
  if (EffectKernel::acceptsCode(false,fence,false,true)) {
    copy(QTextFormat::BackgroundBrush);
    copy(QTextFormat::ForegroundBrush);
  }
  return base;
}
inline const QPalette &paperPalette();
inline QStringList inlineCss(const QTextCharFormat &f, bool fence = false) {
  QStringList css;
  appendPointSize(css, f);
  if (fence && f.fontWeight() >= QFont::Bold) css << "font-weight:700";
  if (fence && f.fontItalic()) css << "font-style:italic";
  QStringList lines;
  if (f.fontUnderline()) lines << "underline";
  if (f.fontOverline()) lines << "overline";
  if (fence && f.fontStrikeOut()) lines << "line-through";
  if (!lines.isEmpty()) css << "text-decoration:" + lines.join(' ');
  if (f.verticalAlignment() == QTextCharFormat::AlignSuperScript) css << "vertical-align:super";
  if (f.verticalAlignment() == QTextCharFormat::AlignSubScript) css << "vertical-align:sub";
  if (!fence) appendColors(css, f, !f.isAnchor() || FormulaMeta::isFormula(f) ||
                                  (f.fontFixedPitch() && f.foreground() != paperPalette().link()));
  return css;
}
// An optional final attribute belongs to the opening fence only. The
// language and pre-existing info fields do not participate in the edit.
struct FenceStyle {
  static QRegularExpressionMatch find(const QString &info) {
    static const QRegularExpression style(R"css(([ \t])\{style="([^"]*)"\}(?=[ \t]*$))css");
    return style.match(info);
  }
  static QString field(const QString &css) {
    return css.isEmpty() ? QString() : " {style=\"" + css + "\"}";
  }
  static QString write(QString info, const QString &css) {
    const auto match = find(info);
    if (match.hasMatch()) {
      if (!css.isEmpty()) return info.replace(match.capturedStart(2),match.capturedLength(2),css);
      info.remove(match.capturedStart(),match.capturedLength());
      const auto blank = RawCode::languageToken(u" ");
      if (info.trimmed() == blank) info.remove(info.indexOf(blank),blank.size());
    } else if (!css.isEmpty()) {
      if (info.trimmed().isEmpty()) info += RawCode::languageToken(u" ");
      info += field(css);
    }
    return info;
  }
};
inline QString fenceCss(const QTextBlock &block) {
  return inlineCss(QTextCursor(block).blockCharFormat(), true).join(';');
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
// The parser and the explicit code-block command own the fence marker.
// Neither a language name nor any visual formatting grants block semantics.
constexpr bool fenceMarker(QStringView value) {
  return value.size() == 1 && (value.front() == u'`' || value.front() == u'~');
}
static_assert(fenceMarker(u"`") && fenceMarker(u"~") &&
              !fenceMarker(u"") && !fenceMarker(u"cpp") && !fenceMarker(u"    "));
inline QTextBlockFormat openFence(const QString &marker, const QString &language) {
  QTextBlockFormat format;
  if (!fenceMarker(marker)) return format;
  static std::atomic<quint64> serial{0};
  format.setProperty(QTextFormat::BlockCodeFence, marker);
  // An empty label can occupy the first token before other info fields.
  format.setProperty(QTextFormat::BlockCodeLanguage,
                     language.trimmed().isEmpty() ? QString() : language);
  format.setProperty(BlockMeta::FenceOwner, serial.fetch_add(1, std::memory_order_relaxed) + 1);
  return format;
}
inline bool code(const QTextBlock &b) {
  if (!b.isValid()) return false;
  const auto f = b.blockFormat();
  return f.hasProperty(QTextFormat::BlockCodeFence) &&
         fenceMarker(f.stringProperty(QTextFormat::BlockCodeFence));
}
inline bool literalTableRow(const QTextBlock &b) {
  return b.isValid() && b.blockFormat().boolProperty(BlockMeta::LiteralTableRow);
}
inline bool sourceLine(const QTextBlock &b) {
  return b.isValid() && b.blockFormat().boolProperty(BlockMeta::SourceLine);
}
inline bool verbatim(const QTextBlock &b) {
  return sourceLine(b) || code(b);
}
inline bool sameCodeBlock(const QTextBlock &a, const QTextBlock &b) {
  if (!code(a) || !code(b))
    return false;
  const auto left = a.blockFormat(), right = b.blockFormat();
  if (left.property(BlockMeta::FenceOwner) != right.property(BlockMeta::FenceOwner) ||
      left.stringProperty(QTextFormat::BlockCodeFence) != right.stringProperty(QTextFormat::BlockCodeFence) ||
      left.stringProperty(QTextFormat::BlockCodeLanguage) != right.stringProperty(QTextFormat::BlockCodeLanguage))
    return false;
  const auto *table = QTextCursor(a).currentTable();
  return table == QTextCursor(b).currentTable() &&
         (!table || table->cellAt(a.position()) == table->cellAt(b.position()));
}
inline bool sameVerbatim(const QTextBlock &a, const QTextBlock &b) {
  return sourceLine(a) ? sourceLine(b) && (a.position() < b.position() ? a : b).blockFormat().boolProperty(BlockMeta::HardBreak)
                       : sameCodeBlock(a, b);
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
QString formulaText(const QTextCharFormat &format, const QTextBlock &block, bool inCell = false);
inline void setHorizontalRule(QTextBlockFormat &format) {
  format.setProperty(QTextFormat::BlockTrailingHorizontalRulerWidth,
                     QTextLength(QTextLength::PercentageLength, 100));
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
// Qt drops an empty first list item when copying a native undo fragment.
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
// History and serialization require names and logical sizes only. Resolve
// image pixels exclusively when preparing a detached document for output.
std::unique_ptr<QTextDocument> snapshotDocument(const QTextDocument *source);
std::unique_ptr<QTextDocument> cloneDocument(const QTextDocument *source, bool layout = false);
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
enum class Effect { Family, Emphasis, Underline, Ink, Clear };
inline bool acceptsEffect(const QTextCharFormat &f, bool fence, Effect effect) {
  if (fence || (f.fontFixedPitch() && !f.isImageFormat()))
    return EffectKernel::acceptsCode(false,fence,effect == Effect::Family,effect == Effect::Ink);
  if (FormulaMeta::isFormula(f))
    return effect == Effect::Ink || effect == Effect::Clear ||
           (effect == Effect::Underline && !f.boolProperty(FormulaMeta::Display));
  return supportsScriptFont(f);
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
        f.setProperty(TableMeta::ColumnAlignment, int(alignment));
        QTextCursor(b).setBlockFormat(f);
      }
    }
  }
  cursor.endEditBlock();
}
inline QChar alignmentMarker(const QTextBlockFormat &format) {
  const auto f = LayoutMeta::logicalAlignment(format);
  if (!f.hasProperty(QTextFormat::BlockAlignment)) return '-';
  if (f.alignment().testFlag(Qt::AlignRight)) return 'R';
  if (f.alignment().testFlag(Qt::AlignHCenter)) return 'C';
  if (f.alignment().testFlag(Qt::AlignJustify)) return 'J';
  return 'L';
}
inline QString columnAlignment(QTextTable *table) {
  QString result;
  for (int col = 0; col < table->columns(); ++col) {
    QChar marker;
    bool mixed = false;
    for (int r = 0; r < table->rows(); ++r) {
      const auto cell = table->cellAt(r, col);
      if (cell.columnSpan() != 1)
        continue;
      const auto last = cell.lastCursorPosition().block();
      for (auto b = cell.firstCursorPosition().block(); b.isValid(); b = b.next()) {
        const auto next = alignmentMarker(b.blockFormat());
        if (next == 'J' || (!marker.isNull() && marker != next)) {
          mixed = true;
          break;
        }
        marker = next;
        if (b == last) break;
      }
      if (mixed) break;
    }
    if (mixed) {
      const auto header = table->cellAt(0,col).firstCursorPosition().blockFormat();
      const auto original = Qt::Alignment(header.intProperty(TableMeta::ColumnAlignment));
      marker = original.testFlag(Qt::AlignHCenter) ? 'C' : original.testFlag(Qt::AlignRight) ? 'R' :
               original.testFlag(Qt::AlignLeft) ? 'L' : '-';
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
    if (data.size()<5) continue;
    const int r = data.at(0).toInt(-1), col = data.at(1).toInt(-1);
    if (r<0 || col<0 || r>=table->rows() || col>=table->columns()) continue;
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
// Only explicit paragraph edits belong in the source. The reader
// extracts the wrapper before MD4C can consume the body as raw HTML.
inline QString paragraphStyle(const QTextBlock &block, QChar column = {}) {
  if (block.length() == 1 && column.isNull())
    return {};
  const auto f = withoutParagraphDefault(block.blockFormat(), block.document());
  QStringList css;
  // A GFM separator covers a complete column. Only a differing paragraph
  // needs its own CSS, including an empty cell formatted before typing.
  if (f.hasProperty(QTextFormat::BlockAlignment) && (!column.isNull() ?
      alignmentMarker(f) != column : !QTextCursor(block).currentTable() && (standaloneFormula(block)
           ? (f.alignment().testFlag(Qt::AlignLeft) || f.alignment().testFlag(Qt::AlignRight))
           : (proseBlock(block) || f.alignment() != Qt::AlignLeft)))) {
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
    if (!f.intProperty(BlockMeta::ChineseIndent)) px(LayoutMeta::Indent, "text-indent", f.textIndent());
    px(LayoutMeta::Before, "margin-top", f.topMargin());
    px(LayoutMeta::After, "margin-bottom", f.bottomMargin());
  }
  if (const double spacing = LayoutMeta::localLineSpacing(f); spacing > 0)
    css << "line-height:" + lineHeightText(spacing) + "%";
  if (const int indent = f.intProperty(BlockMeta::ChineseIndent))
    css << "text-indent:" + QString::number(indent) + "em";
  // Retain the spelling of an existing paragraph when its explicitly
  // authored declarations have not changed. New styles use standard HTML.
  if (!css.isEmpty() && f.stringProperty(BlockMeta::LegacyStyle)==css.join(';'))
    return "<span data-guidance-block style=\""+css.join(';')+"\"></span>";
  return css.isEmpty() ? QString() : "<p style=\"" + css.join(';') + "\">";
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
    } else if (key == "--guidance-indent" || (key == "text-indent" && value.endsWith("em"))) {
      if (value.endsWith("em")) value.chop(2);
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

// MD4C applies CommonMark's punctuation rule to CJK prose too. An empty
// inline comment gives the importer a punctuation boundary without adding
// a character, format or offset to the document. Only the parser sees it.
constexpr bool numericRange(QStringView mark, bool leftDigit, bool rightDigit) {
  return mark.size() == 1 && mark.front() == u'~' && leftDigit && rightDigit;
}
static_assert(numericRange(u"~", true, true) && !numericRange(u"~~", true, true) &&
              !numericRange(u"~", false, true) && !numericRange(u"~", true, false) &&
              !numericRange(u"_", true, true), "Numeric ranges must not become strikethrough");

inline QString cjkInlineBoundaries(const QString &source) {
  if (!source.contains('*') && !source.contains('_') && !source.contains('~'))
    return source;
  static const QRegularExpression token(
      R"rx(\\.|(`++).*?\1|<[^>\n]*>|!\[[^\]\n]*(?=\])|\]\((?:[^()\n]++|\([^()\n]*\))*\)|(?:https?://|www\.)\S+|(\*++|_++|~++))rx");
  QString parsed;
  SourceFormat::InlineContext context;
  qsizetype copied = 0;
  for (auto line : QStringView(source).tokenize(u'\n')) {
    if (!context.allowsMarkup(line) ||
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
      // MD4C requires a word boundary for intraword underline and strike,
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
      // Escape a numeric range in the parser input so the strikethrough
      // extension cannot pair tildes from separate ranges.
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
        // An authored character can need a reference in the source (for
        // example the literal delimiter in bold text). Its '&' and ';'
        // must not prevent emphasis beside another word or an inline object.
        auto entityEdge = [&](bool leading) {
          const auto count = qMin<qsizetype>(SourceFormat::entityLimit, content.size());
          const auto edge = leading ? content.first(count) : content.last(count);
          const auto amp = leading ? 0 : edge.lastIndexOf(u'&');
          const auto semi = leading ? edge.indexOf(u';') : count - 1;
          return amp >= 0 && semi > amp + 1 &&
                 !SourceFormat::cursorEntity(edge.sliced(amp + 1, semi - amp - 1)).isEmpty();
        };
        if ((adjacent(left) && (first.isPunct() || first.isSymbol() || wordBoundary)) ||
            (first == u'&' && !left.isSpace() && !left.isPunct() && entityEdge(true)))
          boundaries.append({open - 1, QLatin1StringView("<!---->")});
        if ((adjacent(next) && (prev.isPunct() || prev.isSymbol() || wordBoundary)) ||
            (prev == u';' && !next.isSpace() && !next.isPunct() && entityEdge(false)))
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

// Protect complete physical lines before any object, style or link is
// extracted. Ranges are in the unmodified source, never the masked input.
struct InlineSpan;
class SourceLines {
  QString marker;
  struct Row { QString text; bool before, after; int rowColumns; };
  QList<Row> rows;
public:
  struct Range { int first, end; bool cell = false; int rowColumns = 0; };

private:
  // One physical row or one paragraph within a field. All recognizers
  // contribute evidence, none can consume a neighbour or publish a row.
  struct Unit {
    int first, end;
    bool opaque = false, broken = false, table = false, stylesheet = false, unmatched = false;
    qsizetype through = 0;
    int columns = 0;
  };
  static QList<Range> damaged(const QString &source,QString *syntax,QList<int> *tagBreaks, QList<Range> *formulas);
  static QString shieldBlocks(QString &input, QVector<Unit> &lines);
  static QList<Range> resolve(QVector<Unit> &lines, const QList<InlineSpan> &spans);

public:
  static QTextBlockFormat format(bool hardBreak) {
    QTextBlockFormat result;
    result.setProperty(BlockMeta::SourceLine, true);
    result.setProperty(QTextFormat::BlockCodeLanguage, QStringLiteral("markdown"));
    if (hardBreak) result.setProperty(BlockMeta::HardBreak, true);
    return result;
  }
  static QList<Range> damaged(const QString &source, QString *syntax=nullptr) {
    return damaged(source,syntax,nullptr,nullptr);
  }
  static QList<Range> mapped(const QString &source, QList<Range> &formulas) {
    formulas.clear();
    return damaged(source,nullptr,nullptr,&formulas);
  }
  void protect(QString &source, QString *syntax=nullptr);
  void restore(QTextDocument *doc) const;
};
void read(QTextDocument *doc, QString source, const std::function<void(int)> &progress = {},
          const SourceLines *protectedLines = nullptr);
QSet<QString> localImageReferences(const QString &source);
QHash<int, int> companionHeadingChanges(const QTextDocument *doc, const QString &source);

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
inline QString wrapEmphasis(const QString &, bool, bool, bool);
inline QString fontFamilyCss(QString family) {
  static const QRegularExpression special("[,;'\"\\\\()\\[\\]{}/\\r\\n]");
  if (family.trimmed()==family && !family.contains(special))
    return family;
  family.replace(u'\\',"\\\\").replace(u'"',"\\\"").replace(u'\n',"\\a ").replace(u'\r',"\\d ");
  return u'"'+family+u'"';
}
inline QString spanContent(const QTextFragment &frag, bool inHeading,
                           const QString &combined, bool explicitStyle, QStringList &css, bool pure = false) {
  auto f = pure ? withoutCss(frag.charFormat()) : frag.charFormat();
  if (!supportsScriptFont(f))
    return {};
  FontMeta::restoreFamilies(f);
  if (f.hasProperty(InlineMeta::ExtraCss))
    css << f.stringProperty(InlineMeta::ExtraCss);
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
      css << "font-family:" + fontFamilyCss(family);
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
  // HTML-only consumers (ruby and styled links) own their own text.
  // Ordinary spans keep Markdown emphasis inside the CSS wrapper.
  const bool htmlOnly=linked(f);
  const bool bold=!inHeading && f.fontWeight()>=QFont::Bold;
  if (htmlOnly) {
    if (bold) css << "font-weight:700";
    if (f.fontItalic()) css << "font-style:italic";
    if (f.fontStrikeOut())
      css << (f.fontUnderline() ? "text-decoration:underline line-through" : "text-decoration:line-through");
  }
  const auto payload = combined.isNull() ? frag.text() : combined;
  if (htmlOnly) {
    const auto text = LinkText::encode(payload);
    // Keep a styled link, its title and its text in a single wrapper.
    if (!f.fontUnderline() && !f.fontStrikeOut())
      css << "text-decoration:none";
    auto tag = "<a href=\"" + LinkText::attribute(f.anchorHref(),false,false) + "\"";
    if (!f.toolTip().isEmpty())
      tag += " title=\"" + LinkText::attribute(f.toolTip(),true,false) + "\"";
    tag += " style=\"" + styleAttribute(css) + "\">" + text + "</a>";
    css.clear();
    return tag;
  }
  auto text = payload.toHtmlEscaped();
  // A Markdown escape before an HTML reference would consume its '&'.
  text.replace('\\', "&#92;")
      .replace('|', "&#124;")
      .replace('$', "&#36;")
      .replace('*', "&#42;")
      .replace('_', "&#95;")
      .replace('`', "&#96;");
  return wrapEmphasis(text,bold,f.fontItalic(),f.fontStrikeOut());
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
  bool quoted = false;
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
      // Backticks already quote their payload. Surrounding text still
      // needs escaping, but the outer emphasis owns both as one run.
      while (last < stop && (runs[last].style & ~outer)==style) ++last;
      for (int i=first;i<last;++i) {
        auto payload=runs[i].text;
        if (!runs[i].quoted)
          payload.replace('\\', "\\\\").replace('*', "\\*").replace('~', "\\~")
              .replace('_', "\\_").replace('`', "\\`").replace('|', "\\|").replace('$', "\\$");
        if (InlineCode::joins(part,payload)) part += "<!---->";
        part += payload;
      }
      part = wrapEmphasis(part, style & EmphasisRun::Bold, style & EmphasisRun::Italic, false);
    }
    // Crossing ranges need separate closing and opening markers. A
    // zero-width Markdown comment prevents merging without adding a space.
    if ((result.endsWith('*') && part.startsWith('*')) ||
        (result.endsWith('~') && part.startsWith('~')) || InlineCode::joins(result,part))
      result += "<!---->";
    result += part;
    first = last;
  }
  return result;
}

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
  auto lang = RawCode::languageToken(b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage));
  const auto css = fenceCss(b);
  if (!css.isEmpty()) lang += "\" style=\"" + css;
  QString body = lines.join('\n').toHtmlEscaped();
  body.replace("\n", "&#10;").replace("|", "&#124;").replace("$", "&#36;")
      .replace("`", "&#96;").replace("\\", "&#92;");
  return "<pre><code class=\"language-" + lang + "\">" + body + "</code></pre>";
}

QString quoteCode(const QString &literal);
// Serialize logical structure directly. Physical font runs never own
// indentation, separators or wrapping in the source.
// A source-bound owner excludes the surrounding physical line feeds.
QString writeInlineSlice(const QTextBlock &block, int start, int stop, bool pure);
QString writeOwner(QTextBlock first, QTextBlock last, bool pure);
// New frames own their style data but not adjacent paragraph separators.
QString writeInsertedFrames(QTextBlock first, QTextBlock last, bool pure);
QString writeBlocks(QTextBlock first, QTextBlock last, bool pure, bool inCell = false);
QString write(QTextDocument *doc, bool pure = false, bool inCell = false);
} // namespace Markdown
