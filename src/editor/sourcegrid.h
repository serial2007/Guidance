#pragma once
#include "monometrics.h"
#include <QPlainTextDocumentLayout>
namespace MonoMetrics {
// The source font owns every visual row. Fallback faces may have a
// smaller ascent/descent, even when the paragraph contains no Latin text.
// Keep the same grid for empty rows, wrapped lines and IME composition.
class SourceLayout final : public QPlainTextDocumentLayout {
public:
  using QPlainTextDocumentLayout::QPlainTextDocumentLayout;
  static qreal linePitch(const QFontMetricsF &regular) {
    return qMax(regular.lineSpacing(),regular.height());
  }
  qreal rowPitch() const {
    return linePitch(QFontMetricsF(document()->defaultFont(),paintDevice()));
  }
  // Called only inside Viewpoint's measurement pass, before publication.
  // Querying block geometry during painting must never reposition glyphs.
  void prepare(const QTextBlock &block) {
    if (!block.isValid() || block.document()!=document() || !block.isVisible()) return;
    ensureBlockLayout(block);
    auto *layout=block.layout();
    const int n=layout?layout->lineCount():0;
    if (!n) return;
    const QFontMetricsF regular(document()->defaultFont(),paintDevice());
    const auto pitch=linePitch(regular);
    if (!validMetric(pitch)) return;
    for (int i=0;i<n;++i) {
      auto line=layout->lineAt(i);
      const auto y=i*pitch+regular.ascent()-line.ascent();
      if (qAbs(line.y()-y)>1./128.) line.setPosition({line.x(),y});
    }
  }
  QRectF blockBoundingRect(const QTextBlock &block) const override {
    auto bounds=QPlainTextDocumentLayout::blockBoundingRect(block);
    if (!block.isValid() || !block.isVisible() || bounds.height()<=0) return bounds;
    auto *layout=block.layout();
    const int n=layout ? layout->lineCount() : 0;
    if (!n) return bounds;
    const auto pitch=rowPitch();
    if (!validMetric(pitch)) return bounds;
    bounds.setTop(0);
    bounds.setHeight(n*pitch+(block.next().isValid()?0:document()->documentMargin()));
    return bounds;
  }
};

} // namespace MonoMetrics
