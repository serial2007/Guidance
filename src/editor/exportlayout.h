#pragma once
#include "document/formula.h"
#include "document/render.h"
#include "editor/formatting.h"
#include "editor/justify.h"
#include "editor/textdecoration.h"
#include <numeric>

namespace ExportLayout {
// Use Qt's actual inline object rectangle, including inside cells and on
// wrapped lines. The invisible text occupies the same area as the SVG ink.
class PdfImages final : public DocumentImages {
public:
  using DocumentImages::DocumentImages;
  QSizeF intrinsicSize(QTextDocument *doc, int pos, const QTextFormat &format) override {
    return native->intrinsicSize(doc, pos, format);
  }
  void drawObject(QPainter *p, const QRectF &rect, QTextDocument *doc,
                  int pos, const QTextFormat &format) override {
    const auto f = format.toImageFormat();
    if (!FormulaMeta::isFormula(f) || !Rendering::Render::ready(rect.width(), rect.height())) {
      native->drawObject(p, rect, doc, pos, format);
      return;
    }
    const auto color = Formula::inkColor(f, Markdown::paperPalette());
    if (f.fontUnderline() && !f.boolProperty(FormulaMeta::Display)) {
      const auto block = doc->findBlock(pos);
      const int at = pos-block.position();
      const auto line = block.layout()->lineForTextPosition(at);
      if (line.isValid()) {
        const auto stroke = TextDecoration::formulaStroke(block, line, at, f, doc->defaultFont(),
            rect.top(), line.ascent(), p->device()->devicePixelRatioF());
        p->fillRect(QRectF(rect.left(), stroke.y-stroke.weight/2, rect.width(), stroke.weight), color);
      }
    }
    const bool drawn = Formula::paintFormulaVector(doc, f, p, rect, color);
    const auto box = Formula::inkRect(f, rect);
    auto source = f.stringProperty(FormulaMeta::Source);
    source.replace('\n', ' ').replace('\r', ' ').replace('\t', ' ');
    if (source.isEmpty() || (p->hasClipping() && !p->clipBoundingRect().contains(box.center())))
      return;
    auto font = QFontDatabase::systemFont(QFontDatabase::FixedFont);
    font.setPixelSize(64);
    const QFontMetricsF metrics(font, p->device());
    p->save();
    p->translate(box.topLeft());
    p->scale(box.width() / qMax(1., metrics.horizontalAdvance(source)), box.height() / metrics.height());
    p->setFont(font);
    p->setPen(color);
    if (drawn)
      p->setOpacity(0);
    p->drawText(QPointF(0, metrics.ascent()), source);
    p->restore();
  }
};

// A window's side margins, scroll padding and overflow canvas are not paper
// margins. Work only on the export clone.
inline void resetCanvas(QTextDocument *doc) {
  auto root = doc->rootFrame()->frameFormat();
  root.setMargin(0);
  doc->rootFrame()->setFrameFormat(root);
  for (auto *table : Markdown::tables(doc)) {
    const auto authored = Markdown::authoredTableFormat(table);
    if (authored != table->format())
      table->setFormat(authored);
  }
  // Inline code may have taller font metrics than the surrounding body.
  // Share one grid across paragraphs of the same size and line percentage.
  QMap<QPair<qreal, qreal>, qreal> steps;
  QList<QPair<QTextBlock, QPair<qreal, qreal>>> body;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    auto f = b.blockFormat();
    // An offscreen block (or a newly parsed source draft) may have never
    // had a screen row. Seed the reading grid from the authored runs, then
    // let Ruby::arrange measure the actual wrapped lines at paper width.
    if (!Markdown::code(b) && !f.hasProperty(Ruby::Rows)) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto cf = it.fragment().charFormat();
        if (!cf.hasProperty(Ruby::Reading))
          continue;
        f.setProperty(Ruby::Rows, QVariant::fromValue(QList<Ruby::Row>()));
        if (!LayoutMeta::bodyStep(b)) {
          const auto font = cf.font().resolve(doc->defaultFont());
          const double spacing = f.lineHeightType() == QTextBlockFormat::ProportionalHeight
              ? Markdown::lineHeightOrDefault(f.lineHeight()) : Markdown::DefaultLineHeight;
          f = Rendering::Render::lineGrid(f, QFontMetrics(font).height(), spacing);
        }
        break;
      }
    }
    if (LayoutMeta::bodyStep(b) && !f.hasProperty(Ruby::Rows) && !f.headingLevel() && !Markdown::code(b)) {
      qreal points = 0;
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto cf = it.fragment().charFormat();
        if (!cf.fontFixedPitch())
          points = qMax(points, cf.font().resolve(doc->defaultFont()).pointSizeF());
      }
      if (points > 0) {
        const auto key = qMakePair(points, f.doubleProperty(LayoutMeta::BodyLeading));
        steps[key] = qMax(steps.value(key), f.lineHeight());
        body.append(qMakePair(b, key));
      }
    }
    if (f.hasProperty(Ruby::Rows))
      Ruby::space(b);
    f.setLeftMargin(LayoutMeta::baseLeft(f));
    f.setRightMargin(LayoutMeta::baseRight(f));
    if (f.hasProperty(LayoutMeta::ScrollGap))
      f.setBottomMargin(qMax(0., f.bottomMargin() - f.doubleProperty(LayoutMeta::ScrollGap)));
    f.setNonBreakableLines(false);
    if (f != b.blockFormat())
      QTextCursor(b).setBlockFormat(f);
  }
  for (const auto &[block, key] : std::as_const(body)) {
    auto f = block.blockFormat();
    const auto height = steps.value(key);
    if (f.lineHeight() != height) {
      f.setLineHeight(height, QTextBlockFormat::FixedHeight);
      QTextCursor(block).setBlockFormat(f);
    }
  }
}

inline QSizeF imageSize(QTextDocument *doc, const QTextImageFormat &image) {
  QSizeF size(image.width(), image.height());
  if (!size.isEmpty())
    return size;
  const auto url = doc->baseUrl().resolved(QUrl(image.name()));
  const auto resource = doc->resource(QTextDocument::ImageResource, url);
  auto pixels = resource.value<QImage>();
  if (pixels.isNull() && resource.metaType() == QMetaType::fromType<QByteArray>())
    pixels.loadFromData(resource.toByteArray());
  if (pixels.isNull())
    return {};
  if (size.width() > 0)
    size.setHeight(size.width() * pixels.height() / pixels.width());
  else if (size.height() > 0)
    size.setWidth(size.height() * pixels.width() / pixels.height());
  else
    size = pixels.deviceIndependentSize();
  return size;
}

inline void fitImages(QTextDocument *doc, QSizeF page) {
  for (auto *table : Markdown::tables(doc)) {
    auto f = table->format();
    const auto widths = Markdown::widths(table);
    const auto total = std::accumulate(widths.begin(), widths.end(), 0.);
    if (total > page.width() || f.width().value(page.width()) > page.width()) {
      QList<QTextLength> columns;
      if (total > 0)
        for (int w : widths)
          columns.append(QTextLength(QTextLength::PercentageLength, 100. * w / total));
      f.setColumnWidthConstraints(columns);
      f.setWidth(QTextLength(QTextLength::PercentageLength, 100));
      table->setFormat(f);
    }
  }
  QList<Markdown::FormatChange> changes;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      if (!frag.charFormat().isImageFormat())
        continue;
      auto image = frag.charFormat().toImageFormat();
      const auto size = imageSize(doc, image);
      if (size.isEmpty() || !qIsFinite(size.width()) || !qIsFinite(size.height()))
        continue;
      auto room = page;
      if (auto *table = QTextCursor(b).currentTable()) {
        const auto f = table->format();
        const auto cell = table->cellAt(frag.position());
        const auto columns = f.columnWidthConstraints();
        const auto width = qMin(page.width(), f.width().value(page.width()));
        qreal span = 0;
        for (int i = cell.column(); i < cell.column() + cell.columnSpan(); ++i)
          span += columns.value(i).type() == QTextLength::VariableLength
                      ? width / table->columns() : columns.at(i).value(width);
        const auto border = 2 * (f.cellPadding() + f.border() + f.cellSpacing() + 1);
        room.setWidth(qMin(page.width(), span) - border);
        room.rheight() -= border;
      }
      const auto f = b.blockFormat();
      const int depth = f.indent() + (b.textList() ? b.textList()->format().indent() : 0);
      room.rwidth() -= f.leftMargin() + f.rightMargin() + qMax(0., f.textIndent()) + depth * doc->indentWidth();
      room.rheight() -= f.topMargin() + f.bottomMargin() + QFontMetricsF(doc->defaultFont()).height();
      if (f.lineHeightType() == QTextBlockFormat::ProportionalHeight && f.lineHeight() > 100)
        room.rheight() *= 100 / f.lineHeight();
      const auto scale = std::min({1., qMax(1., std::floor(room.width())) / size.width(),
                                   qMax(1., std::floor(room.height())) / size.height()});
      if (scale == 1 && image.width() > 0 && image.height() > 0)
        continue;
      image.setWidth(qMax(1., size.width() * scale));
      image.setHeight(qMax(1., size.height() * scale));
      changes.append({frag.position(), frag.position() + frag.length(), image});
    }
  }
  if (!changes.isEmpty())
    Markdown::applyFormats(QTextCursor(doc), changes);
}

inline void paginate(QTextDocument *doc, const QSizeF &page) {
  fitImages(doc, page);
  doc->setPageSize(page);
  doc->size();
  bool changed = false;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (Markdown::code(b))
      continue;
    Justify::keepPunctuation(doc, b);
    changed |= Justify::distribute(b);
  }
  if (changed)
    doc->markContentsDirty(0, doc->characterCount());
  doc->size();
  Ruby::arrange(doc, doc->begin(), {});
  doc->size();
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    Justify::finish(b);
    if (LayoutMeta::bodyStep(b) <= 0)
      continue;
    // Qt subtracts each line's leading from the fixed baseline. Compensate
    // in place so a page break inside a paragraph keeps its original offset.
    auto *layout = b.layout();
    const auto grid = Ruby::rows(b.blockFormat());
    for (int i = 0; i < layout->lineCount(); ++i) {
      auto line = layout->lineAt(i);
      if (grid.size() == layout->lineCount())
        line.setPosition({line.x(), grid.at(i).baseline - line.ascent()});
      else
        line.setPosition(line.position() + QPointF(0, qMax(0., line.leading())));
    }
  }
}
} // namespace ExportLayout
