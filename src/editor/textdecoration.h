#pragma once
#include "document/markdown.h"
#include "editor/monometrics.h"
#include <QTextBlock>
#include <QTextLayout>
#include <algorithm>

namespace TextDecoration {
// This key is only attached to transient layout ranges. Leaving the source
// format alone preserves Markdown, clipboard, printing and link hit testing.
constexpr int Ink = QTextFormat::UserProperty + 154;
constexpr int Em = QTextFormat::UserProperty + 158;
// Native decoration metrics vary between fallback faces. All three
// solid rules share one em-based weight across scripts and soft wraps.
constexpr qreal thickness(qreal em, qreal dpr) {
  return qMax(1 / dpr, em / 18);
}
static_assert(thickness(9, 1) == 1 && thickness(9, 2) == .5 &&
              thickness(36, 1) == 2 && thickness(36, 2) == 2);

struct Stroke { qreal y, weight; };
inline Stroke stroke(qreal baseline, qreal em, qreal dpr) {
  const auto weight = thickness(em, dpr);
  return {baseline + qMax(weight, em / 12), weight};
}

// Match the text next to an object, even if the formula itself was
// resized. With no text use the paragraph font and the padded baseline.
inline Stroke formulaStroke(const QTextBlock &block, const QTextLine &line, int pos,
                            const QTextImageFormat &image, const QFont &body, qreal top,
                            qreal ascent, qreal dpr, MonoMetrics::Preedit preedit={-1,0}) {
  const int start = line.textStart(), end = start + line.textLength();
  auto object = [&](int at) {
    // Temporary input has no corresponding document character.
    const auto logical=preedit.logical(at);
    return logical<0 || block.document()->characterAt(block.position()+logical)==QChar::ObjectReplacementCharacter;
  };
  int neighbor = pos-1;
  while (neighbor >= start && object(neighbor)) --neighbor;
  if (neighbor < start) {
    neighbor = pos+1;
    while (neighbor < end && object(neighbor)) ++neighbor;
  }
  auto place=[&](qreal em) {
    auto rule=stroke(top+ascent,em,dpr);
    const auto h=image.doubleProperty(FormulaMeta::HeightAt10);
    const auto total=FormulaMeta::totalHeightAt10(image,h);
    if (h>0 && total>0 && image.height()>0) {
      const auto fraction=qBound(0.,image.doubleProperty(FormulaMeta::DescentFraction),1.);
      const auto descent=image.height()*(h/total)*fraction;
      rule.y=qMax(rule.y,top+ascent+descent+rule.weight+1/dpr);
    }
    return rule;
  };
  if (neighbor < end) {
    const auto runs = line.glyphRuns(neighbor, 1);
    if (!runs.isEmpty() && runs.first().rawFont().isValid())
      return place(runs.first().rawFont().pixelSize());
  } else {
    ascent = FormulaMeta::baselineFromTop(image, ascent);
  }
  const auto paragraph = block.charFormat().font().resolve(body);
  return place(QFontInfo(paragraph).pixelSize());
}

// A connected stroke has a single ordinate and weight even when Qt
// splits the text by font, colour, direction, or a temporary composition.
enum class Kind { Under, Strike, Over };
struct Segment {
  int row;
  Kind kind;
  qreal left,right;
  Stroke stroke;
  QColor ink;
};
inline bool sameBand(const Segment &a,const Segment &b) {
  return a.row==b.row && a.kind==b.kind;
}
inline Stroke combine(Kind kind,Stroke a,Stroke b) {
  return {kind==Kind::Under ? qMax(a.y,b.y) : qMin(a.y,b.y), qMax(a.weight,b.weight)};
}
template<class Output>
void publish(QVector<Segment> &runs,const QTextLayout *layout,Output &out) {
  if (runs.isEmpty()) return;
  std::stable_sort(runs.begin(),runs.end(),[](const Segment &a,const Segment &b) {
    if (a.row!=b.row) return a.row<b.row;
    if (a.kind!=b.kind) return a.kind<b.kind;
    return a.left<b.left;
  });
  const int ime=layout->preeditAreaPosition();
  const int count=int(layout->preeditAreaText().size());
  const auto temporary=ime>=0 && count ? layout->lineForTextPosition(ime) : QTextLine{};
  const auto bridge=[&](int row,qreal a,qreal b) {
    if (!temporary.isValid() || temporary.lineNumber()!=row) return false;
    const auto x=temporary.cursorToX(ime), z=temporary.cursorToX(ime+count);
    return qAbs(a-qMin(x,z))<=1./64 && qAbs(b-qMax(x,z))<=1./64;
  };
  for (qsizetype i=0;i<runs.size();) {
    const auto &head=runs.at(i);
    auto rule=head.stroke;
    auto edge=head.right;
    auto j=i+1;
    for (;j<runs.size();++j) {
      const auto &next=runs.at(j);
      if (!sameBand(head,next) || (next.left>edge && !bridge(head.row,edge,next.left))) break;
      edge=qMax(edge,next.right);
      rule=combine(head.kind,rule,next.stroke);
    }
    // The preedit gap can transmit metrics but must not receive ink.
    while (i<j) {
      const auto &a=runs.at(i++);
      auto right=a.right;
      while (i<j && runs.at(i).ink==a.ink && runs.at(i).left<=right) {
        right=qMax(right,runs.at(i).right);
        ++i;
      }
      out.append({QLineF(a.left,rule.y,right,rule.y),rule.weight,a.ink});
    }
  }
}

inline bool prepare(const QTextBlock &block) {
  auto *layout = block.layout();
  auto ranges = layout->formats();
  const bool previous = ranges.removeIf([](const auto &r) {
    return r.format.hasProperty(Ink) || (r.format.hasProperty(MonoMetrics::CellInk) &&
                                        !r.format.boolProperty(MonoMetrics::PreeditGrid));
  });
  bool added = false;
  const int composing = layout->preeditAreaText().size();
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto part = it.fragment();
    const auto f = part.charFormat();
    if (f.isImageFormat() && (!FormulaMeta::isFormula(f) || f.boolProperty(FormulaMeta::Display)))
      continue;
    QTextCharFormat display;
    // outsidePreedit below excludes the composition itself. Ancillary
    // IME formats must never switch off the rest of the block's rules.
    {
      // Each explicit false suppresses exactly one native rule and also
      // tells the frame collector which strokes it owns.
      if (f.underlineStyle() == QTextCharFormat::SingleUnderline) {
        display.setFontUnderline(false);
        if (f.underlineColor().isValid()) display.setUnderlineColor(f.underlineColor());
      }
      if (!f.isImageFormat() && f.fontStrikeOut()) display.setFontStrikeOut(false);
      if (!f.isImageFormat() && f.fontOverline()) display.setFontOverline(false);
      if (!display.isEmpty()) {
        display.setProperty(Ink, f.foreground().style() == Qt::NoBrush ? QColor() : f.foreground().color());
        const auto font=f.font().resolve(block.document()->defaultFont());
        const auto em=QFontInfo(font).pixelSize();
        if (em>0) display.setProperty(Em,qreal(em));
      }
    }
    if (f.hasProperty(MonoMeta::BasePointSize) && !f.hasProperty(Ruby::Reading))
      MonoMetrics::centerInk(display, f);
    if (display.isEmpty()) continue;
    MonoMetrics::outsidePreedit(part.position()-block.position(), part.length(),
        layout->preeditAreaPosition(), composing, [&](int start, int length) {
          ranges.append({start, length, display});
          added = true;
        });
  }
  if ((!previous && !added) || ranges == layout->formats()) return false;
  layout->setFormats(ranges);
  return true;
}
} // namespace TextDecoration
