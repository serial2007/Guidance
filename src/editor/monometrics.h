#pragma once

#include <QFont>
#include <QFontDatabase>
#include <QFontMetricsF>
#include <QCache>
#include <QList>
#include <QString>
#include <QTextCharFormat>
#include <limits>

namespace MonoMetrics {

constexpr bool validMetric(double value) {
  return value > 0.01 && value <= std::numeric_limits<int>::max() / 4.;
}
constexpr qreal tabAdvance(qreal cell) {
  return validMetric(cell) && cell > .25 ? 4 * cell : 1.;
}
static_assert(!validMetric(-1) && !validMetric(0) && validMetric(7.125) &&
              !validMetric(std::numeric_limits<double>::quiet_NaN()) &&
              !validMetric(std::numeric_limits<double>::infinity()));
inline qreal tabWidth(const QFont &font, const QPaintDevice *device) {
  return tabAdvance(QFontMetricsF(font, device).horizontalAdvance(u'0'));
}

constexpr bool isWideCodePoint(uint cp) {
  if (cp < 0x1100)
    return false;
  if (cp >= 0x1100 && cp <= 0x115F)
    return true;
  if (cp == 0x2329 || cp == 0x232A)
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
static_assert(isWideCodePoint(U'中') && isWideCodePoint(U'あ') && isWideCodePoint(U'Ａ') &&
              isWideCodePoint(0x20000) && !isWideCodePoint(0x3099) && !isWideCodePoint(0x309a) &&
              !isWideCodePoint(U'A') && !isWideCodePoint(0xff76),
              "CJK, combining kana marks and half-width characters occupy different columns");

struct TextRun {
  int start = 0;
  int length = 0;
  bool wide = false;
};

inline QList<TextRun> runs(const QString &text) {
  QList<TextRun> result;
  int i = 0;
  while (i < text.size()) {
    const int start = i;
    bool wide = false;
    const QChar ch = text.at(i);
    if (ch.isHighSurrogate() && i + 1 < text.size() &&
        text.at(i + 1).isLowSurrogate()) {
      const uint cp =
          ((uint(ch.unicode() - 0xD800) << 10) |
           uint(text.at(i + 1).unicode() - 0xDC00)) +
          0x10000;
      wide = isWideCodePoint(cp);
      i += 2;
    } else {
      wide = isWideCodePoint(ch.unicode());
      ++i;
    }
    if (!result.isEmpty() && result.last().wide == wide &&
        result.last().start + result.last().length == start) {
      result.last().length += i - start;
    } else {
      TextRun run;
      run.start = start;
      run.length = i - start;
      run.wide = wide;
      result.append(run);
    }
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

inline bool fitsMonoMetrics(const QFontMetricsF &cjk,
                            const QFontMetricsF &mono) {
  const double eps = 0.02;
  return cjk.ascent() <= mono.ascent() + eps &&
         cjk.descent() <= mono.descent() + eps &&
         cjk.ascent() + qMax(0., cjk.leading()) <= mono.ascent() + qMax(0., mono.leading()) + eps;
}

inline double fittedScale(const QFontMetricsF &mono, QFont font, bool wide) {
  const double pointSize = font.pointSizeF();
  auto fits = [&](double scale) {
    font.setPointSizeF(pointSize * scale);
    const QFontMetricsF metrics(font);
    return fitsMonoMetrics(metrics, mono) &&
           (!wide || metrics.horizontalAdvance(u'中') <= 2 * mono.horizontalAdvance(u'0') + 0.01);
  };
  double lo = 0.35, hi = 1.0;
  if (!fits(lo))
    return 0.0;
  if (fits(hi))
    return 1.0;
  for (int i = 0; i < 18; ++i) {
    const double mid = (lo + hi) / 2.0;
    if (fits(mid))
      lo = mid;
    else
      hi = mid;
  }
  return lo;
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

inline Metrics get(const QString &monoFamily, double pointSize) {
  static QCache<QString, Metrics> cache(256);
  const QString key = monoFamily + QLatin1Char('|') +
                      QString::number(pointSize, 'f', 3);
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
  result.cell = monoMetrics.horizontalAdvance(QLatin1Char('0'));
  if (!validMetric(result.cell))
    result.cell = monoMetrics.horizontalAdvance(QLatin1Char('M'));
  if (!validMetric(result.cell)) {
    cache.insert(key, new Metrics(result));
    return result;
  }
  static const QStringList installed = QFontDatabase::families();
  auto tryFamily = [&](const QString &family, double &bestScale,
                       QString &bestFamily) -> bool {
    if (!installed.contains(family))
      return false;
    QFont probe = makeFont(family, pointSize);
    probe.setStyleStrategy(QFont::NoFontMerging);
    const QFontMetricsF probeMetrics(probe);
    if (!probeMetrics.inFont(u'中') || !probeMetrics.inFont(u'文'))
      return false;
    const double scale = fittedScale(monoMetrics, makeFont(family, pointSize), true);
    if (scale <= 0.0)
      return false;
    if (scale > bestScale + 0.002) {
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
      const auto advance = QFontMetricsF(font).horizontalAdvance(wide ? u'中' : u'0');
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
  format.clearProperty(QTextFormat::FontStretch);
  format.setFontLetterSpacingType(QFont::AbsoluteSpacing);
  format.setFontLetterSpacing(spacing);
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
      int end = start + 1;
      while (end < run.start + run.length && get(end) == format)
        ++end;
      if (fallback == Fallback::Resolve && !format.hasProperty(QTextFormat::FontStyleStrategy))
        format.setFontStyleStrategy(QFont::PreferDefault);
      if (fitRun(format, metrics, run.wide) || fallback == Fallback::Resolve)
        set(start, end - start, format);
      start = end;
    }
  }
}

} // namespace MonoMetrics
