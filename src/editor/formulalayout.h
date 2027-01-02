#pragma once
#include "document/formula.h"
#include <cmath>

namespace FormulaLayout {
// Choose the nearest feasible text baseline without scaling the ink.
// A display equation can have less height than a glyph (or be much
// taller). Only padding, never the intrinsic size, supplies the minimum.
struct LinePadding { double top, bottom; };
constexpr LinePadding naturalPadding(double lineHeight, double baseline,
                                    double inkHeight, double inkAscent) {
  const double room = inkHeight < lineHeight ? lineHeight - inkHeight : 0;
  const double above = inkAscent < baseline ? baseline - inkAscent : 0;
  const double top = above < room ? above : room;
  return {top, room - top};
}
static_assert(naturalPadding(24,19,10,9).top == 10 &&
              naturalPadding(24,19,10,9).bottom == 4 &&
              naturalPadding(24,19,30,15).top == 0 &&
              naturalPadding(24,19,30,15).bottom == 0);

inline QTextCharFormat intrinsicFormat(QTextDocument *doc, const QTextCharFormat &format, double zoom) {
  const double points = doc->defaultFont().pointSizeF();
  return Formula::normalizedFormat(doc, format, zoom, points > 0.1 ? points / zoom : 11.0);
}

// The caller owns the layout scope: a projected leaf, an ordinary document,
// or an independent full export. Never reach into the active editor here.
inline void align(QTextDocument *doc, const QPaintDevice *device = nullptr) {
  const double zoom = ZoomMeta::factor(doc);
  struct FormulaFix {
    int from, to;
    QTextCharFormat format;
  };
  QList<FormulaFix> fixes;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    bool metricsReady = false;
    double blockAscent = 0.0, blockDescent = 0.0;
    auto ensureBlockMetrics = [&] {
      if (metricsReady)
        return;
      metricsReady = true;
      QFont baseFont = doc->defaultFont();
      QTextCursor blockCursor(b);
      const QTextCharFormat blockFormat = blockCursor.blockCharFormat();
      if (blockFormat.hasProperty(QTextFormat::FontFamilies)) {
        const QStringList families =
            blockFormat.fontFamilies().toStringList();
        if (!families.isEmpty())
          baseFont.setFamilies(families);
      }
      if (blockFormat.fontPointSize() > 0.01)
        baseFont.setPointSizeF(blockFormat.fontPointSize());
      blockAscent = 0.0;
      blockDescent = 0.0;
      const auto defaults = ScriptFonts::defaults(baseFont);
      auto include = [&](const QTextCharFormat &style, QFont font) {
        // An inline object's padding is paragraph-wide input to wrapping.
        // Use the same queue before and after a different script appears.
        auto families = defaults.measurement(style);
        if (families.isEmpty()) families = font.families();
        if (families.isEmpty()) families.append(QFontInfo(font).family());
        for (const auto &family : families) {
          font.setFamilies({family});
          const QFontMetricsF metrics(font, device);
          blockAscent = qMax(blockAscent, metrics.ascent());
          blockDescent = qMax(blockDescent, metrics.descent());
        }
      };
      bool hasText = false;
      for (auto textIt = b.begin(); !textIt.atEnd(); ++textIt) {
        const auto cf = textIt.fragment().charFormat();
        if (cf.isImageFormat() || textIt.fragment().text().isEmpty())
          continue;
        hasText = true;
        QFont font = baseFont;
        if (cf.hasProperty(QTextFormat::FontFamilies)) {
          const QStringList families = cf.fontFamilies().toStringList();
          if (!families.isEmpty())
            font.setFamilies(families);
        }
        if (cf.fontPointSize() > 0.01)
          font.setPointSizeF(cf.fontPointSize());
        include(cf, font);
      }
      if (!hasText) include(blockFormat, baseFont);
    };
    struct InlineFormula {
      int from = 0;
      int to = 0;
      QTextCharFormat original;
      QTextCharFormat format;
      double baseFont = 11.0;
      double unit = 1.0;
      double descent = 0.0;
      double contentH = 0.0;
      double ascentPx = 0.0;
      double descentPx = 0.0;
      int visualLine = 0;
    };
    QList<InlineFormula> inlineItems;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto cf = frag.charFormat();
      if (!FormulaMeta::isFormula(cf))
        continue;
      // Always ignore any stored/initial rendered size and recompute
      // formula geometry from its font size and intrinsic SVG metrics.
      auto nf = intrinsicFormat(doc, cf, zoom);
      bool changed = nf != cf;
      const bool display = cf.boolProperty(FormulaMeta::Display) && Markdown::standaloneFormula(b);
      if (!display) {
        const double w10 = nf.property(FormulaMeta::WidthAt10).toDouble();
        const double h10 = nf.property(FormulaMeta::HeightAt10).toDouble();
        double baseFont = nf.property(FormulaMeta::FontSize).toDouble();
        if (baseFont <= 0.1)
          baseFont = 11.0;
        const double unit = baseFont * zoom / 10.0;
        if (w10 > 0 && h10 > 0 && unit > 0.001) {
          InlineFormula item;
          item.from = frag.position();
          item.to = frag.position() + frag.length();
          item.original = cf;
          item.format = nf;
          item.baseFont = baseFont;
          item.unit = unit;
          item.descent = qBound(
              0.0,
              nf.hasProperty(FormulaMeta::DescentFraction)
                  ? nf.property(FormulaMeta::DescentFraction).toDouble()
                  : Formula::formulaDescentFraction(doc, nf),
              1.0);
          item.contentH = h10 * unit;
          item.descentPx = item.contentH * item.descent;
          item.ascentPx = item.contentH - item.descentPx;
          inlineItems.append(item);
          continue;
        }
      } else {
        ensureBlockMetrics();
        const double unit = nf.doubleProperty(FormulaMeta::FontSize) * zoom / 10.0;
        const double ink = nf.doubleProperty(FormulaMeta::HeightAt10) * unit;
        const double depth = qBound(0., nf.doubleProperty(FormulaMeta::DescentFraction), 1.);
        if (ink > 0 && unit > 0) {
          const auto pad = naturalPadding(qCeil(blockAscent + blockDescent),
                                          blockAscent, ink, ink * (1. - depth));
          if (pad.top > 0 || pad.bottom > 0) {
            nf.setProperty(FormulaMeta::InlinePadTop, pad.top / unit);
            nf.setProperty(FormulaMeta::InlinePadBottom, pad.bottom / unit);
          }
        }
        FormulaMeta::applyGeometry(nf, zoom);
        changed = true;
      }
      if (changed && nf != cf)
        fixes.append({frag.position(), frag.position() + frag.length(), nf});
    }
    if (!inlineItems.isEmpty()) {
      ensureBlockMetrics();
      if (doc->documentLayout()) {
        // Ensure the block layout reflects any formula width changes
        // before grouping formulas by visual line.
        doc->documentLayout()->blockBoundingRect(b);
      }
      QMap<int, QList<int>> visualLines;
      auto *blockLayout = b.layout();
      for (int i = 0; i < inlineItems.size(); ++i) {
        int lineNumber = 0;
        if (blockLayout && blockLayout->lineCount() > 0) {
          const int localPos = qBound(
              0, inlineItems.at(i).from - b.position(),
              qMax(0, b.length() - 1));
          const QTextLine line =
              blockLayout->lineForTextPosition(localPos);
          if (line.lineNumber() >= 0)
            lineNumber = line.lineNumber();
        }
        inlineItems[i].visualLine = lineNumber;
        visualLines[lineNumber].append(i);
      }
      const double eps = 0.05;
      for (auto lineIt = visualLines.begin();
           lineIt != visualLines.end(); ++lineIt) {
        const QList<int> &group = lineIt.value();
        double maxAscent = 0.0;
        double maxDescent = 0.0;
        for (int index : group) {
          maxAscent =
              qMax(maxAscent, inlineItems.at(index).ascentPx);
          maxDescent =
              qMax(maxDescent, inlineItems.at(index).descentPx);
        }
        // All inline formulas share the top anchor. When every formula
        // fits the normal line box, align against the font ascent.
        // Otherwise Qt expands the line to the tallest image and moves
        // the text baseline to (Hmax + Af - Df) / 2; choose the shared
        // baseline B and any extra bottom padding needed so every
        // formula baseline lands on that line baseline.
        double baseline = 0.0;
        double extraBottom = 0.0;
        if (maxAscent <= blockAscent + eps &&
            maxDescent <= blockDescent + eps) {
          baseline = blockAscent;
          if (blockLayout && lineIt.key() < blockLayout->lineCount() &&
              FormulaMeta::formulaOnlyLine(b, blockLayout->lineAt(lineIt.key()))) {
            const auto pad = naturalPadding(qCeil(blockAscent + blockDescent),
                                            blockAscent, maxAscent + maxDescent, maxAscent);
            baseline = maxAscent + pad.top;
            extraBottom = pad.bottom;
          }
        } else {
          // Qt rounds inline image heights to whole pixels when it
          // computes line ascent/descent. Choose an integer line height K
          // so the shared formula baseline B=(K+Af-Df)/2 is both at or
          // below every formula's ascent (padTop >= 0) and consistent
          // with the rounded height Qt will use for the layout.
          const double minKForAscent =
              2.0 * maxAscent - blockAscent + blockDescent;
          const double maxKForDescent =
              2.0 * maxDescent + blockAscent - blockDescent;
          const int lineHeightK =
              qMax(1, qMax(int(std::ceil(minKForAscent - 1e-6)),
                           int(std::floor(maxKForDescent - 1.0 + 1e-6)) +
                               1));
          baseline =
              (lineHeightK + blockAscent - blockDescent) / 2.0;
          const double baseMaxH = baseline + maxDescent;
          extraBottom =
              baseMaxH < lineHeightK - 0.5 ? lineHeightK - baseMaxH : 0.0;
        }
        int extraIndex = group.first();
        for (int index : group) {
          if (inlineItems.at(index).descentPx >
              inlineItems.at(extraIndex).descentPx + 0.001)
            extraIndex = index;
        }
        for (int index : group) {
          auto &item = inlineItems[index];
          const double padTop = qMax(0.0, baseline - item.ascentPx);
          const double padBottom =
              index == extraIndex ? extraBottom : 0.0;
          const double padTop10 = padTop / item.unit;
          const double padBottom10 = padBottom / item.unit;
          QTextImageFormat img = item.format.toImageFormat();
          img.setVerticalAlignment(QTextCharFormat::AlignTop);
          img.setProperty(FormulaMeta::DescentFraction, item.descent);
          img.setProperty(FormulaMeta::InlinePadTop, padTop10);
          img.setProperty(FormulaMeta::InlinePadBottom, padBottom10);
          item.format = img;
          FormulaMeta::applyGeometry(item.format, zoom);
          if (item.format != item.original)
            fixes.append(
                {item.from, item.to, item.format});
        }
      }
    }
  }
  if (!fixes.isEmpty()) {
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &fix : fixes) {
      edit.setPosition(fix.from);
      edit.setPosition(fix.to, QTextCursor::KeepAnchor);
      edit.setCharFormat(fix.format);
    }
    edit.endEditBlock();
  }
}
} // namespace FormulaLayout
