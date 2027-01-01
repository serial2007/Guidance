#pragma once

#include <QBrush>
#include <QPalette>
#include <QFont>
#include <QFontDatabase>
#include <QGuiApplication>
#include <QFontMetricsF>
#include <QRawFont>
#include <QPointer>
#include <QCache>
#include <QInputMethodEvent>
#include <QList>
#include <QString>
#include <QTextCharFormat>
#include <QTextBlock>
#include <QTextCursor>
#include <QTextDocument>
#include <QTextLayout>
#include <QTextBoundaryFinder>
#include <limits>
#include <algorithm>
#include <atomic>
#include <cmath>

namespace MonoMetrics {

inline constexpr int PreeditGrid=QTextFormat::UserProperty+781;
inline constexpr int ProjectedSize=QTextFormat::UserProperty+782;

// Only temporary display formats may transfer glyph ink to the grid
// overlay. Qt keeps ownership of the background, cursor and decorations.
inline constexpr int CellInk=QTextFormat::UserProperty+787;
inline constexpr int CellPadding=QTextFormat::UserProperty+788;
inline void centerInk(QTextCharFormat &display, const QTextCharFormat &face) {
  if (face.fontLetterSpacingType()!=QFont::AbsoluteSpacing ||
      !(face.fontLetterSpacing()>=1) || face.isImageFormat() ||
      (face.hasProperty(QTextFormat::TextOutline) && face.textOutline().style()!=Qt::NoPen))
    return;
  const auto ink=face.foreground();
  if (!face.underlineColor().isValid() &&
      (face.underlineStyle()!=QTextCharFormat::NoUnderline || face.fontOverline() || face.fontStrikeOut()))
    display.setUnderlineColor(ink.style()==Qt::NoBrush ? QGuiApplication::palette().text().color() : ink.color());
  display.setProperty(CellInk,ink);
  display.setProperty(CellPadding,face.fontLetterSpacing());
  display.setForeground(Qt::transparent);
}

// QTextLayout indexes its temporary composition as well as the
// document. Positions inside it have no document unit to sample.
struct Preedit {
  int at, count;
  static Preedit of(const QTextLayout *layout) {
    return {layout->preeditAreaPosition(),int(layout->preeditAreaText().size())};
  }
  int logical(int position) const {
    if (at<0 || position<at) return position;
    return position-at<count ? -1 : position-count;
  }
  int visible(int position,bool after) const {
    return at>=0 && (position>at || (after && position==at)) ? position+count : position;
  }
};

// Native layout offsets include the preedit, document offsets do not.
// A document format may cover either side but never the transient units.
template<class Append>
constexpr void outsidePreedit(int first,int length,int at,int count,Append append) {
  if (length<=0) return;
  if (at<0 || count<=0 || first+length<=at) {
    append(first,length);
    return;
  }
  if (first<at) {
    append(first,at-first);
    length-=at-first;
    first=at;
  }
  append(first+count,length);
}
static_assert([] {
  for (int a=0;a<=6;++a) for (int b=a;b<=6;++b)
    for (int stop=0;stop<=6;++stop) for (int count=0;count<5;++count) {
      int unit=a;
      bool exact=true;
      outsidePreedit(a,b-a,stop,count,[&](int start,int size) {
        for (int i=0;i<size;++i,++unit)
          exact &= start+i==unit+(unit>=stop?count:0);
      });
      if (!exact || unit!=b) return false;
    }
  return true;
}(),"Preedit never borrows the adjacent glyph's grid or scaled size");

constexpr bool validMetric(double value) {
  return value > 0.01 && value <= std::numeric_limits<int>::max() / 4.;
}
inline constexpr int TabColumns=4;
constexpr qreal tabAdvance(qreal cell) {
  return validMetric(cell) && cell > .25 ? TabColumns * cell : 1.;
}
inline const QString &indentation() {
  static const QString spaces(TabColumns,u' ');
  return spaces;
}
static_assert(!validMetric(-1) && !validMetric(0) && validMetric(7.125) &&
              !validMetric(std::numeric_limits<double>::quiet_NaN()) &&
              !validMetric(std::numeric_limits<double>::infinity()));
// Use the advance of the actual indentation string. This includes
// fractional advances. The basic grid and tab stops cannot pick different
// glyphs as the unit of distance.
inline qreal spaceCell(const QFontMetricsF &face) {
  const auto four=face.horizontalAdvance(indentation());
  if (validMetric(four/TabColumns)) return four/TabColumns;
  const auto zero=face.horizontalAdvance(u'0');
  return validMetric(zero) ? zero : face.horizontalAdvance(u'M');
}

constexpr bool isWideCodePoint(uint cp) {
  if (cp < 0x1100)
    return false;
  if (cp >= 0x1100 && cp <= 0x115F)
    return true;
  if (cp == 0x2329 || cp == 0x232A)
    return true;
  // Circled, parenthesized and full-stop numbers 1..20 are printed
  // as one CJK cell. A Latin fallback can otherwise switch both the
  // advance and the baseline in the middle of a numbered sequence.
  if (cp >= 0x2460 && cp <= 0x249B)
    return true;
  if (cp >= 0x2E80 && cp <= 0x303E)
    return true;
  if (cp >= 0x3040 && cp <= 0xA4CF) {
    if (cp == 0x3099 || cp == 0x309A)
      return false;
    return true;
  }
  if (cp >= 0xAC00 && cp <= 0xD7A3)
    return true;
  if (cp >= 0xF900 && cp <= 0xFAFF)
    return true;
  if (cp >= 0xFE10 && cp <= 0xFE19)
    return true;
  if (cp >= 0xFE30 && cp <= 0xFE6F)
    return true;
  if (cp >= 0xFF01 && cp <= 0xFF60)
    return true;
  if (cp >= 0xFFE0 && cp <= 0xFFE6)
    return true;
  if (cp >= 0x1F300 && cp <= 0x1FAFF)
    return true;
  if (cp >= 0x20000 && cp <= 0x3FFFD)
    return true;
  return false;
}

static_assert(tabAdvance(7.25) == 29 && tabAdvance(0) == 1);
static_assert(isWideCodePoint(U'⑴') && isWideCodePoint(U'⒇') &&
              !isWideCodePoint(U'(') && !isWideCodePoint(U'1'));
static_assert(isWideCodePoint(U'中') && isWideCodePoint(U'あ') && isWideCodePoint(U'Ａ') &&
              isWideCodePoint(0x20000) && !isWideCodePoint(0x3099) && !isWideCodePoint(0x309a) &&
              !isWideCodePoint(U'A') && !isWideCodePoint(0xff76),
              "CJK, combining kana marks and half-width characters occupy different columns");

struct TextRun {
  int start = 0;
  int length = 0;
  int cells = 0;
  bool ascii = false;
};

// A grid cell belongs to a grapheme, never to a UTF-16 unit. Keep
// ordinary ASCII together for the fixed-pitch fast path.
inline bool plainAscii(QStringView text) {
  return std::all_of(text.begin(),text.end(),[](QChar c){return c.unicode()<128;});
}
inline int columns(QStringView cluster) {
  if (cluster.isEmpty()) return 0;
  const auto first=cluster.front();
  const auto cp=first.isHighSurrogate() && cluster.size()>1 && cluster[1].isLowSurrogate()
      ? QChar::surrogateToUcs4(first,cluster[1]) : char32_t(first.unicode());
  if (QChar::combiningClass(cp) || QChar::category(cp)==QChar::Other_Format) return 0;
  return isWideCodePoint(cp) || cluster.contains(QChar(0xfe0f)) ||
         (cp>=0x1f1e6 && cp<=0x1f1ff) ? 2 : 1;
}
inline QList<TextRun> runs(const QString &text) {
  if (text.isEmpty()) return {};
  if (plainAscii(text)) return {{0,int(text.size()),int(text.size()),true}};
  QList<TextRun> result;
  QTextBoundaryFinder finder(QTextBoundaryFinder::Grapheme,text);
  bool ascii=false;
  for (int start=0,end; (end=finder.toNextBoundary())>=0; start=end) {
    const auto part=QStringView(text).sliced(start,end-start);
    const bool simple=part.size()==1 && part.front().unicode()<128;
    if (simple && ascii) { ++result.last().length; ++result.last().cells; }
    else result.append({start,end-start,columns(part),simple});
    ascii=simple;
  }
  return result;
}

struct Metrics {
  bool valid = false;
  QString monoFamily;
  double pointSize = 0.0;
  double cell = 0.0;
  QString cjkFamily;
  double scale = 1.0;
  double cjkPointSize = 0.0;
  double cjkAdvance = 0.0;
  double letterSpacing = 0.0;
};

inline QFont makeFont(const QString &family, double pointSize) {
  QFont font;
  font.setFamily(family);
  font.setPointSizeF(pointSize);
  font.setFixedPitch(true);
  font.setStyleHint(QFont::Monospace);
  return font;
}

// Syntax emphasis and a narrower CJK fallback do not change the
// origin or pitch of the regular face. QTextEngine scales tab distances
// by the device DPI, so express the measured width in nominal units.
inline qreal tabWidth(const QFont &font,const QPaintDevice *device) {
  const auto names=font.families();
  const auto family=names.isEmpty() ? font.family() : names.front();
  auto regular=makeFont(family,font.pointSizeF()>0 ? font.pointSizeF() : 1.);
  if (font.pixelSize()>0) regular.setPixelSize(font.pixelSize());
  const QFontMetricsF face(regular,device);
  const qreal pitch=tabAdvance(spaceCell(face));
  const auto scale=face.fontDpi()/QFontMetricsF(regular).fontDpi();
  return validMetric(scale) ? pitch/scale : pitch;
}

template<class MetricsFace>
inline bool fitsMonoMetrics(const MetricsFace &cjk,
                            const QFontMetricsF &mono) {
  const double eps = 0.02;
  return cjk.ascent() <= mono.ascent() + eps &&
         cjk.descent() <= mono.descent() + eps &&
         cjk.ascent() + qMax(0., cjk.leading()) <= mono.ascent() + qMax(0., mono.leading()) + eps;
}

inline quint64 fontRevision() {
  static std::atomic<quint64> version{1};
  // The GUI initializes this generation before a cache worker can run.
  static QPointer<QGuiApplication> owner;
  if (!owner) {
    owner = qGuiApp;
    ++version;
    QObject::connect(qGuiApp, &QGuiApplication::fontDatabaseChanged, [] { ++version; });
  }
  return version.load();
}

inline double fittedScale(const QFontMetricsF &mono, QFont font, bool wide, double minimum = 0) {
  const double pointSize = font.pointSizeF();
  auto fits = [&](double scale) {
    font.setPointSizeF(pointSize * scale);
    const QFontMetricsF metrics(font);
    return fitsMonoMetrics(metrics, mono) &&
           (!wide || metrics.horizontalAdvance(u'中') <= 2 * spaceCell(mono) + 0.01);
  };
  constexpr double lo = .35, hi = 1.;
  if (minimum >= hi || (minimum >= lo && !fits(minimum))) return 0.;
  // Each family is measured at a succession of sizes. Resolve its
  // scalable face once to avoid constructing font engines for
  // the intermediate probes of viable candidates.
  auto search = [&](auto measure) {
    double lower = lo, upper = hi;
    if (!measure(lo)) return qMakePair(0.,0.);
    if (measure(hi)) return qMakePair(hi,hi);
    for (int i=0; i<18; ++i) {
      const double mid = (lower+upper)/2.;
      if (measure(mid)) lower=mid;
      else {
        upper=mid;
        if (upper<=minimum) return qMakePair(0.,0.);
      }
    }
    return qMakePair(lower,upper);
  };
  if (wide) {
    struct Probe { QRawFont face; QList<quint32> glyph; };
    static thread_local QCache<QFont, Probe> faces(24);
    static thread_local quint64 version = 0;
    const auto revision = fontRevision();
    if (version != revision) {
      faces.clear();
      version = revision;
    }
    QFont key = font;
    key.setPointSizeF(12.);
    key.setStyleStrategy(QFont::NoFontMerging);
    auto *probe = faces.object(key);
    if (!probe) {
      probe = new Probe;
      if (QFontDatabase::isSmoothlyScalable(key.family())) {
        probe->face = QRawFont::fromFont(key);
        if (probe->face.isValid())
          probe->glyph = probe->face.glyphIndexesForString(QStringLiteral("中"));
      }
      faces.insert(key,probe);
    }
    if (probe->face.isValid() && probe->glyph.size()==1 && probe->glyph.front()) {
      const double capacity = 2 * spaceCell(mono) + .01;
      const double pixels = pointSize * mono.fontDpi() / 72.;
      auto estimate = [&](double em) {
        probe->face.setPixelSize(em);
        if (!probe->face.isValid() || !fitsMonoMetrics(probe->face,mono)) return false;
        const auto advances = probe->face.advancesForGlyphIndexes(probe->glyph);
        return !advances.isEmpty() && advances.first().x()<=capacity;
      };
      // Probe only; both an unmet family threshold and the final
      // search bounds are decided at the actual fractional point sizes.
      const auto [lower,upper]=search([&](double scale) {
        // Some font engines quantize to hundredths of a pixel before
        // choosing the raster size. Predict that grid to avoid searching
        // twice at half-pixel boundaries. Only fits() can authorize it.
        const double em = std::round(pixels * scale * 100.) / 100.;
        return estimate(qMax(1,qRound(em)));
      });
      // Verify both endpoints at their exact logical point sizes. Backends
      // with fractional metrics or different hinting use the same full
      // search as bitmap fonts.
      if (lower>0 && fits(lower) && (lower==upper || !fits(upper))) return lower;
    }
  }
  return search(fits).first;
}

inline const QStringList &candidateFamilies() {
  static const QStringList families = {
      QStringLiteral("文泉驿等宽微米黑"),
      QStringLiteral("WenQuanYi Zen Hei Mono"),
      QStringLiteral("文泉驿微米黑"),
      QStringLiteral("WenQuanYi Micro Hei"),
      QStringLiteral("Noto Sans Mono CJK SC"),
      QStringLiteral("Noto Sans CJK SC"),
      QStringLiteral("Noto Sans SC"),
      QStringLiteral("Microsoft YaHei UI"),
      QStringLiteral("Microsoft YaHei"),
      QStringLiteral("微软雅黑"),
      QStringLiteral("PingFang SC"),
      QStringLiteral("Hiragino Sans GB"),
      QStringLiteral("Source Han Sans SC"),
      QStringLiteral("思源黑体"),
      QStringLiteral("Droid Sans Fallback"),
      QStringLiteral("Microsoft JhengHei UI")};
  return families;
}

inline const QStringList &serifCandidateFamilies() {
  static const QStringList families = {QStringLiteral("SimSun"),
                                       QStringLiteral("宋体"),
                                       QStringLiteral("NSimSun"),
                                       QStringLiteral("新宋体")};
  return families;
}

struct CellFit { qreal size, spacing; };
struct StoredMetrics {
  quint64 version = 0;
  QCache<QPair<QString,double>, Metrics> cache{256};
  QCache<QPair<QPair<QFont,qreal>,QString>, CellFit> advances{2048};
  QStringList installed;
  QHash<QString, bool> coverage;
};
inline StoredMetrics &store() {
  static thread_local StoredMetrics memo;
  const auto revision = fontRevision();
  if (memo.version != revision) {
    memo.installed.clear();
    memo.coverage.clear();
    memo.cache.clear();
    memo.advances.clear();
    memo.version = revision;
  }
  return memo;
}
inline Metrics get(const QString &monoFamily, double pointSize) {
  auto &memo = store();
  auto &installed = memo.installed;
  auto &coverage = memo.coverage;
  auto &cache = memo.cache;
  const auto key = qMakePair(monoFamily, pointSize);
  if (const auto *cached = cache.object(key))
    return *cached;
  Metrics result;
  result.monoFamily = monoFamily;
  result.pointSize = pointSize;
  if (monoFamily.isEmpty() || !validMetric(pointSize)) {
    cache.insert(key, new Metrics(result));
    return result;
  }
  const QFont mono = makeFont(monoFamily, pointSize);
  const QFontMetricsF monoMetrics(mono);
  result.cell = spaceCell(monoMetrics);
  if (!validMetric(result.cell)) {
    cache.insert(key, new Metrics(result));
    return result;
  }
  if (installed.isEmpty()) installed = QFontDatabase::families();
  auto tryFamily = [&](const QString &family, double &bestScale,
                       QString &bestFamily) -> bool {
    if (!installed.contains(family))
      return false;
    // For scalable faces, character coverage is independent of size.
    // Keep checking size-specific faces and actual grid metrics at each size.
    auto found = coverage.constFind(family);
    if (found == coverage.cend()) {
      QFont probe = makeFont(family, pointSize);
      probe.setStyleStrategy(QFont::NoFontMerging);
      const QFontMetricsF probeMetrics(probe);
      const bool supported = probeMetrics.inFont(u'中') && probeMetrics.inFont(u'文');
      if (QFontDatabase::isSmoothlyScalable(family)) coverage.insert(family, supported);
      if (!supported) return false;
    } else if (!found.value()) return false;
    const double minimum = bestScale + 0.002;
    const double scale = fittedScale(monoMetrics, makeFont(family, pointSize), true, minimum);
    if (scale <= 0.0)
      return false;
    if (scale > minimum) {
      bestScale = scale;
      bestFamily = family;
      if (bestScale >= 0.999)
        return true;
    }
    return false;
  };
  double bestScale = -1.0;
  QString bestFamily;
  if (!tryFamily(monoFamily, bestScale, bestFamily))
    for (const QString &family : candidateFamilies()) {
      if (tryFamily(family, bestScale, bestFamily))
        break;
    }
  if (bestFamily.isEmpty()) {
    for (const QString &family : serifCandidateFamilies()) {
      if (tryFamily(family, bestScale, bestFamily))
        break;
    }
  }
  if (bestFamily.isEmpty()) {
    for (const QString &family :
         QFontDatabase::families(QFontDatabase::SimplifiedChinese)) {
      if (tryFamily(family, bestScale, bestFamily))
        break;
    }
  }
  if (bestFamily.isEmpty()) {
    cache.insert(key, new Metrics(result));
    return result;
  }
  const QFont cjk = makeFont(bestFamily, pointSize * bestScale);
  result.cjkFamily = bestFamily;
  result.scale = bestScale;
  result.cjkPointSize = pointSize * bestScale;
  result.cjkAdvance = QFontMetricsF(cjk).horizontalAdvance(QStringLiteral("中"));
  result.valid = validMetric(result.cjkAdvance) && validMetric(result.cjkPointSize);
  if (result.valid)
    result.letterSpacing = 2.0 * result.cell - result.cjkAdvance;
  cache.insert(key, new Metrics(result));
  return result;
}

inline Metrics grid(const QFont &base) {
  const auto names=base.families();
  return get(names.isEmpty()?base.family():names.front(),base.pointSizeF());
}

inline bool styled(const QTextCharFormat &format) {
  return format.fontItalic() || format.fontWeight() != QFont::Normal;
}

// Some fixed-pitch faces change ascent, leading or advance when emphasized.
// Fit the actual face to the regular grid, keeping the ink and syntax colors.
inline bool fitRun(QTextCharFormat &format, const Metrics &metrics, bool wide) {
  if (!validMetric(metrics.cell) || (wide && !metrics.valid))
    return false;
  double size = wide ? metrics.cjkPointSize : metrics.pointSize;
  double spacing = wide ? metrics.letterSpacing : 0;
  if (styled(format)) {
    struct Fit { double size, spacing; };
    static QCache<QPair<QFont, bool>, Fit> cache(256);
    auto font = makeFont(metrics.monoFamily, metrics.pointSize);
    font.setWeight(QFont::Weight(format.fontWeight()));
    font.setItalic(format.fontItalic());
    const auto key = qMakePair(font, wide);
    auto *fit = cache.object(key);
    if (!fit) {
      const QFontMetricsF regular(makeFont(metrics.monoFamily, metrics.pointSize));
      if (wide) {
        font.setFamily(metrics.cjkFamily);
        font.setPointSizeF(size);
      }
      const auto scale = fittedScale(regular, font, wide);
      if (scale > 0)
        font.setPointSizeF(size * scale);
      const QFontMetricsF measured(font);
      const auto advance = wide ? measured.horizontalAdvance(u'中') : spaceCell(measured);
      if (!validMetric(advance))
        return false;
      fit = new Fit{font.pointSizeF(), (wide ? 2 : 1) * metrics.cell - advance};
      cache.insert(key, fit);
    }
    size = fit->size;
    spacing = fit->spacing;
  }
  if (!wide && size == metrics.pointSize && spacing == 0)
    return false;
  if (wide)
    format.setFontFamilies({metrics.cjkFamily});
  format.setFontPointSize(size);
  if (format.boolProperty(PreeditGrid)) format.setFontStretch(QFont::Unstretched);
  else format.clearProperty(QTextFormat::FontStretch);
  format.setFontLetterSpacingType(QFont::AbsoluteSpacing);
  format.setFontLetterSpacing(spacing);
  return true;
}

// The fallback selected by Qt can have a different advance even when
// the requested family is fixed pitch. Shape the complete cluster with
// the same font as the layout, including any emphasis and emoji fallback.
inline bool fitCells(QTextCharFormat &format,const Metrics &metrics,const TextRun &run,const QString &text) {
  const bool wide=!run.ascii && run.cells==2;
  const bool fitted=fitRun(format,metrics,wide);
  if (!validMetric(metrics.cell) || run.ascii || !run.cells) return fitted;
  auto font=makeFont(metrics.monoFamily,metrics.pointSize);
  font.setWeight(QFont::Weight(format.fontWeight()));
  font.setItalic(format.fontItalic());
  if (wide && metrics.valid) font.setFamily(metrics.cjkFamily);
  if (fitted) font.setPointSizeF(format.fontPointSize());
  const auto target=metrics.cell*run.cells;
  // Two different grids may choose the same fallback face and size.
  const auto key=qMakePair(qMakePair(font,target),text.mid(run.start,run.length));
  auto &cache=store().advances;
  const auto measure=[&] { return QFontMetricsF(font).horizontalAdvance(key.second); };
  CellFit fit;
  if (const auto *cached=cache.object(key)) {
    fit=*cached;
  } else {
    auto width=measure();
    if (!validMetric(width)) return fitted;
    if (width>target+0.02) {
      font.setPointSizeF(qMax(1.,font.pointSizeF()*target/width));
      width=measure();
      if (!validMetric(width)) return fitted;
    }
    auto spacing=target-width;
    // Qt may distribute spacing over several glyphs of one cluster.
    if (run.length>1 && spacing!=0) {
      font.setLetterSpacing(QFont::AbsoluteSpacing,spacing);
      const auto delta=measure()-width;
      if (qAbs(delta)>0.001) spacing*=spacing/delta;
    }
    fit={font.pointSizeF(),spacing};
    if (run.length<=64) cache.insert(key,new CellFit(fit));
  }
  format.setFontPointSize(fit.size);
  format.setFontLetterSpacing(fit.spacing);
  format.setFontLetterSpacingType(QFont::AbsoluteSpacing);
  return true;
}

// Qt measures source paragraphs before their syntax formats are ready.
// Provisional rows use a single face. Only rendered runs should ask the
// platform for missing glyphs, after the wide-cell font has been chosen.
enum class Fallback { Inherit, Resolve };

// Script boundaries need not coincide with syntax or emphasis boundaries.
template <typename GetFormat, typename SetFormat>
void formatRuns(const QString &text, const Metrics &metrics, GetFormat get, SetFormat set,
                Fallback fallback = Fallback::Inherit) {
  for (const auto &run : runs(text)) {
    for (int start = run.start; start < run.start + run.length;) {
      auto format = get(start);
      int end = run.ascii ? start+1 : run.start+run.length;
      while (end < run.start + run.length && get(end) == format)
        ++end;
      if (fallback == Fallback::Resolve && !format.hasProperty(QTextFormat::FontStyleStrategy))
        format.setFontStyleStrategy(QFont::PreferDefault);
      if (fitCells(format, metrics, run, text) || fallback == Fallback::Resolve) {
        // Only live grid views resolve fallback here. Syntax-only buffers
        // feed their original foreground back into the body highlighter.
        if (fallback == Fallback::Resolve) centerInk(format,format);
        set(start, end - start, format);
      }
      start = end;
    }
  }
}

// A live grid run always resolves a fallback strategy. The IME can
// clear runs outside the input block without a document edit. Check
// the actual formatted extent, excluding temporary composition units.
inline bool gridReady(const QTextBlock &block) {
  if (!block.isValid() || block.length()<=1) return true;
  const auto *layout=block.layout();
  const auto pre=Preedit::of(layout);
  int end=0;
  for (const auto &span:layout->formats()) {
    if (span.format.boolProperty(PreeditGrid) ||
        !span.format.hasProperty(QTextFormat::FontStyleStrategy)) continue;
    if (pre.at>=0 && end>=pre.at) end=qMax(end,pre.at+pre.count);
    if (span.start>end) return false;
    end=qMax(end,span.start+span.length);
  }
  return end>=pre.visible(block.length()-1,false);
}

// QSyntaxHighlighter expands a touching range over the entire IME
// span. In particular a transparent delayed CJK run must not hide
// the temporary Latin ink. The incoming offsets already include the gap.
inline void isolateGridPreedit(const QTextCursor &cursor) {
  const auto block=cursor.block();
  if (!block.isValid()) return;
  auto *layout=block.layout();
  const auto gap=Preedit::of(layout);
  if (gap.at<0 || gap.count<=0) return;
  const int end=gap.at+gap.count;
  const auto prior=layout->formats();
  QList<QTextLayout::FormatRange> next;
  next.reserve(prior.size()+1);
  bool changed=false;
  for (const auto &range:prior) {
    const int past=range.start+range.length;
    if (range.format.boolProperty(PreeditGrid) || past<=gap.at || end<=range.start ||
        (gap.at<=range.start && past<=end)) {
      next.append(range);
      continue;
    }
    if (range.start<gap.at) next.append({range.start,gap.at-range.start,range.format});
    if (end<past) next.append({end,past-end,range.format});
    changed=true;
  }
  if (!changed) return;
  layout->setFormats(next);
  cursor.document()->markContentsDirty(block.position(),block.length());
}

// Revisit only missing display data inside the actual viewport. Rows
// whose committed spans still cover the block are never reformatted.
template<class Visitor>
void missingGrid(QTextDocument *doc,int first,int past,Visitor repair) {
  if (!doc || first<0 || first>=past) return;
  for (auto b=doc->findBlockByNumber(first);b.isValid() && b.blockNumber()<past;b=b.next())
    if (!gridReady(b)) repair(b);
}

// Native IME delivery can discard the layout's script formats without
// changing a single document character. Track both ends of a composition
// across updates, cancellation, and commit followed by a new preedit.
// Each surface reinstalls display formats through its own layout owner.
class CompositionRows final {
  QPointer<const QTextDocument> document;
  QTextBlock prior;
public:
  CompositionRows(const QTextCursor &cursor, const QInputMethodEvent &event)
      : document(cursor.document()), prior(cursor.block()) {
    if (!prior.isValid() || (event.preeditString().isEmpty() &&
        prior.layout()->preeditAreaText().isEmpty()))
      document.clear();
  }
  bool active() const { return !document.isNull(); }
  template<class Visit>
  void visit(const QTextBlock &current, Visit apply) const {
    if (!document || !current.isValid() || current.document()!=document) return;
    if (prior.isValid() && prior.document()==document && prior!=current)
      apply(prior);
    if (document && current.isValid() && current.document()==document)
      apply(current);
  }
};

// Qt overlays preedit on the character to the left. An absent property
// would therefore borrow that character's style even after a delimiter
// restored the outside typing format. Resolve the whole insertion face,
// including explicit off values, before applying the IME's own markings.
inline QTextCharFormat insertionFace(const QTextCharFormat &base, const QFont &defaults) {
  QTextCharFormat result;
  result.setFont(base.font().resolve(defaults), QTextCharFormat::FontPropertiesAll);
  result.setVerticalAlignment(base.verticalAlignment());
  result.setTextOutline(base.textOutline());
  result.setUnderlineStyle(base.underlineStyle());
  result.setUnderlineColor(base.underlineColor());
  result.setForeground(base.foreground());
  result.setBackground(base.background());
  result.setBaselineOffset(base.baselineOffset());
  return result;
}
inline QTextCharFormat marked(QTextCharFormat result, const QTextCharFormat &marks) {
  for (int key : {QTextFormat::ForegroundBrush,QTextFormat::BackgroundBrush,
                  QTextFormat::TextUnderlineStyle,QTextFormat::TextUnderlineColor,
                  QTextFormat::FontUnderline,QTextFormat::FontStrikeOut})
    if (marks.hasProperty(key)) result.setProperty(key,marks.property(key));
  return result;
}

inline QTextCharFormat candidate(const QTextCharFormat &marks,const Metrics &metrics,
                                 const QTextCharFormat &base={}) {
  // Input methods supply highlights, not font metrics. An insertion point
  // between wide cells must not lend its spacing to a narrow candidate.
  auto result = marked(insertionFace(base, makeFont(metrics.monoFamily, metrics.pointSize)), marks);
  result.setFontFamilies({metrics.monoFamily});
  result.setFontPointSize(metrics.pointSize);
  result.setFontFixedPitch(true);
  result.setFontItalic(base.fontItalic());
  result.setFontWeight(base.fontWeight());
  result.setFontHintingPreference(QFont::PreferDefaultHinting);
  result.setFontStyleHint(QFont::Monospace,QFont::PreferDefault);
  result.setFontStretch(QFont::Unstretched);
  result.setFontWordSpacing(0);
  result.setFontLetterSpacingType(QFont::AbsoluteSpacing);
  result.setFontLetterSpacing(0);
  result.setFontStyleStrategy(QFont::PreferDefault);
  result.setProperty(PreeditGrid,true);
  return result;
}

// A platform can send overlapping underline, selection and foreground
// ranges. Resolve those marks first. Emit exactly one face for each unit
// so a later IME attribute cannot reinstate the insertion point's spacing.
using Attributes=QList<QInputMethodEvent::Attribute>;
inline QList<QTextCharFormat> preeditSpans(const QInputMethodEvent &event,Attributes &attributes) {
  const auto length=event.preeditString().size();
  QList<QTextCharFormat> spans(length);
  for (const auto &a:event.attributes()) {
    if (a.type!=QInputMethodEvent::TextFormat) {
      attributes.append(a);
      continue;
    }
    const auto f=a.value.value<QTextFormat>().toCharFormat();
    const auto end=qMin<qint64>(length,qint64(a.start)+a.length);
    for (int i=qMax(0,a.start);i<end;++i) spans[i].merge(f);
  }
  return spans;
}
inline Attributes preedit(const QInputMethodEvent &event,const Metrics &metrics,
                          const QTextCharFormat &base={}) {
  if (event.preeditString().isEmpty()) return event.attributes();
  Attributes attributes;
  auto spans=preeditSpans(event,attributes);
  for (auto &span:spans) span=candidate(span,metrics,base);
  formatRuns(event.preeditString(),metrics,[&](int i){return spans.at(i);},
    [&](int start,int count,const QTextCharFormat &format) {
      attributes.append({QInputMethodEvent::TextFormat,start,count,format});
    },Fallback::Resolve);
  return attributes;
}
inline QFont inputFont(const QFont &base) {
  return candidate({},grid(base)).font().resolve(base);
}
} // namespace MonoMetrics
