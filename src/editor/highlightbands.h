#pragma once
#include "document/highlightkernel.h"
#include "editor/monometrics.h"
#include <QRegion>
#include <QSet>
#include <QTransform>

namespace Rendering {
// Qt owns each full character background. These are only the two
// possible missing strips in the leading of a shorter wrapped line.
struct HighlightBands {
  struct Strip {
    QRectF bounds;
    QBrush brush;
    bool upper;
    // At fractional scale two antialiased shapes sharing an edge leave
    // a pale seam. Fully cover only the shared pixel, towards the native
    // opaque background. The edge facing the adjacent row never moves.
    QRectF raster(const QTransform &device) const {
      if (device.type()>QTransform::TxScale || device.m22()<=0) return bounds;
      auto rect=bounds;
      const auto y=upper ? rect.bottom() : rect.top();
      const auto py=device.map(QPointF(0,y)).y();
      const auto dy=((upper ? std::ceil(py) : std::floor(py))-py)/device.m22();
      if (upper) rect.setBottom(y+dy);
      else rect.setTop(y+dy);
      return rect;
    }
  };
  struct Height {
    int pixels=0;
    qreal above=0;
    void include(const QTextLine &line,qreal origin) {
      const auto native=line.naturalTextRect().translated(0,origin);
      const int size=qCeil(native.bottom())-qFloor(native.top());
      if (size>pixels) {
        pixels=size;
        above=line.ascent();
      }
    }
  };
  // Reserve room from the end first. Then keep the midpoint between
  // neighbours wherever it leaves both rows enough space. A narrow last
  // row can use spare leading above it without covering the row before.
  static QVector<int> boundaries(const QTextLayout *layout,const QRectF &box,
                                 const QVector<int> &wanted) {
    const int n=int(wanted.size());
    QVector<int> edges(n+1);
    edges[0]=qRound(box.top());
    edges[n]=qRound(box.bottom());
    auto first=[&](int i) {return qFloor(box.top()+layout->lineAt(i).naturalTextRect().top());};
    auto past=[&](int i) {return qCeil(box.top()+layout->lineAt(i).naturalTextRect().bottom());};
    for (int i=n-1;i>0;--i)
      edges[i]=qMax(past(i-1),qMin(first(i),edges.at(i+1)-wanted.at(i)));
    for (int i=1;i<n;++i) {
      const int low=past(i-1), high=first(i);
      const int start=qMax(low,edges.at(i-1)+wanted.at(i-1));
      edges[i]=qMin(edges.at(i),qMax(start,low+(high-low)/2));
    }
    return edges;
  }
  static void extend(QVector<Strip> &out,const QRectF &clip,const QRectF &box,
                     const QVector<int> &edges,const QTextLine &line,int a,int z,
                     const QBrush &brush,Height height,QStringView text,int shift) {
    const auto row=line.lineNumber();
    const auto native=line.naturalTextRect().translated(box.topLeft());
    const auto base=native.top()+line.ascent();
    const auto upper=edges.at(row), lower=edges.at(row+1);
    const int first=qFloor(native.top()), past=qCeil(native.bottom());
    const int need=int(HighlightKernel::difference(height.pixels,past-first));
    if (!need) return;
    const int headroom=qMax(0,first-upper);
    const int footroom=qMax(0,lower-past);
    const int prefer=qMax(0,first-qFloor(base-height.above));
    const int up=int(HighlightKernel::above(headroom,footroom,need,prefer));
    const int down=int(HighlightKernel::below(footroom,need,up));
    const int top=first-up, bottom=past+down;
    if ((!up && !down) || bottom<=clip.top() || top>=clip.bottom()) return;
    // Qt's selection bounds include the effective shaped advances,
    // not the trailing whitespace a caret can reach past a wrap. Use
    // only horizontal coverage, never a fallback face's vertical box.
    QRegion columns;
    auto add=[&](qreal x,qreal y) {
      const int l=qFloor(box.left()+x),r=qCeil(box.left()+y);
      if (x<y && l<r && r>clip.left() && l<clip.right()) columns+=QRect(l,0,r-l,1);
    };
    const auto runs=line.glyphRuns(a,z-a,QTextLayout::RetrieveGlyphIndexes);
    for (const auto &run:runs) {
      const auto rect=run.boundingRect();
      add(rect.left(),rect.right());
    }
    // A tab has a native advance and no glyph. This interval contains
    // no preedit units, so the translation is constant on the whole cut.
    const int start=a-shift, n=z-a;
    if (start>=0 && n<=text.size()-start) {
      const auto part=text.sliced(start,n);
      for (int k=0;k<n;++k) if (part.at(k)==u'\t') {
        const auto x=line.cursorToX(a+k),y=line.cursorToX(a+k+1);
        add(qMin(x,y),qMax(x,y));
      }
    }
    for (const auto &span:columns) {
      if (top<first) out.append({QRectF(span.x(),top,span.width(),first-top),brush,true});
      if (past<bottom) out.append({QRectF(span.x(),past,span.width(),bottom-past),brush,false});
    }
  }
  static void collect(QVector<Strip> &out,const QTextBlock &block,const QTextLayout *layout,
                      const QRectF &box,const QRectF &clip) {
    if (!layout || layout->lineCount()<2) return;
    const int ime=layout->preeditAreaPosition();
    const int extra=int(layout->preeditAreaText().size());
    struct Span { int from,to; QBrush brush; };
    QVector<Span> spans;
    QSet<int> intrinsic;
    auto exclude=[&](int a,int n) {
      const auto first=layout->lineForTextPosition(a);
      const auto last=layout->lineForTextPosition(a+n-1);
      if (first.isValid() && last.isValid())
        for (int i=first.lineNumber();i<=last.lineNumber();++i) intrinsic.insert(i);
    };
    // Group by document positions. Preedit is not a format boundary:
    // make the hole for it only after measuring all the touched lines.
    for (auto it=block.begin();!it.atEnd();++it) {
      const auto fragment=it.fragment();
      const auto format=fragment.charFormat();
      const auto brush=format.background();
      const bool object=format.objectType()!=QTextFormat::NoObject;
      if (!object && (brush.style()!=Qt::SolidPattern || !brush.isOpaque())) continue;
      const int a=fragment.position()-block.position(), n=fragment.length();
      if (object) {
        MonoMetrics::outsidePreedit(a,n,ime,extra,exclude);
      } else if (!spans.isEmpty() && HighlightKernel::adjacent(spans.last().to,a,spans.last().brush==brush)) {
        spans.last().to=a+n;
      } else {
        spans.append({a,a+n,brush});
      }
    }
    struct Wrapped { int from,to,first,last; QBrush brush; Height height; };
    QVector<Wrapped> wrapped;
    QVector<int> wanted;
    for (const auto &s:spans) {
      const int from=s.from+(ime>=0 && s.from>=ime ? extra : 0);
      const int to=s.to+(ime>=0 && s.to>ime ? extra : 0);
      const auto first=layout->lineForTextPosition(from);
      const auto last=layout->lineForTextPosition(to-1);
      if (!first.isValid() || !last.isValid() || first.lineNumber()==last.lineNumber()) continue;
      Height height;
      for (int i=first.lineNumber();i<=last.lineNumber();++i)
        if (!intrinsic.contains(i)) height.include(layout->lineAt(i),box.top());
      if (!height.pixels) continue;
      if (wanted.isEmpty()) wanted.resize(layout->lineCount());
      for (int i=first.lineNumber();i<=last.lineNumber();++i)
        if (!intrinsic.contains(i)) wanted[i]=qMax(wanted.at(i),height.pixels);
      wrapped.append({from,to,first.lineNumber(),last.lineNumber(),s.brush,height});
    }
    if (wrapped.isEmpty()) return;
    const auto edges=boundaries(layout,box,wanted);
    const auto source=block.text();
    for (const auto &s:wrapped) {
      for (int i=s.first;i<=s.last;++i) {
        const auto line=layout->lineAt(i);
        const int a=qMax(s.from,line.textStart());
        const int z=qMin(s.to,line.textStart()+line.textLength());
        if (!HighlightKernel::ordinary(intrinsic.contains(i),a<z)) continue;
        if (ime<0 || !extra || z<=ime || a>=ime+extra) {
          extend(out,clip,box,edges,line,a,z,s.brush,s.height,source,ime>=0 && a>=ime+extra ? extra : 0);
        } else {
          if (a<ime) extend(out,clip,box,edges,line,a,ime,s.brush,s.height,source,0);
          if (ime+extra<z) extend(out,clip,box,edges,line,ime+extra,z,s.brush,s.height,source,extra);
        }
      }
    }
  }
};
} // namespace Rendering
