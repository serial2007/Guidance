#pragma once
#include "document/render.h"
#include "editor/viewportindex.h"
#include <cmath>

namespace Rendering {
// Estimators see logical measurements only. They cannot request glyphs,
// load images, invoke a formula engine, or consult viewport geometry.
// These coefficients add across subtrees at every width and zoom.
class ViewpointEstimator {
public:
  struct Input {
    double em, step;
    int length;
    double width = 0, height = 0;
    int rows = 1, columns = 1;
    double padding = 0;
    bool wraps = true;
    double inset = 0;
  };
  struct Estimate {
    double minimum, flow;
    ImageBands images;
    double height(double column, double zoom) const {
      return zoom * (minimum + flow * zoom / qMax(1., column)) + images.scaled(column, zoom);
    }
  };
  virtual ~ViewpointEstimator() = default;
  virtual Estimate estimate(const Input &metadata) const = 0;
};

namespace Estimates {
struct Paragraph final : ViewpointEstimator {
  Estimate estimate(const Input &m) const override {
    return {m.step, m.step * m.em * m.length * .75};
  }
};
struct Fence final : ViewpointEstimator {
  Estimate estimate(const Input &m) const override {
    // One logical row per line in scroll mode, wrapping only when enabled.
    return {m.step, m.wraps ? m.step * m.em * m.length * .65 : 0.};
  }
};
struct RubyText final : ViewpointEstimator {
  Estimate estimate(const Input &m) const override {
    const double row = m.step + .5 * m.em;
    return {row, row * m.em * m.length * .75};
  }
};
struct Image final : ViewpointEstimator {
  Estimate estimate(const Input &m) const override {
    const double h = m.height > 0 ? m.height : 4*m.em;
    if (m.width <= 0 || h <= m.step) return {qMax(m.step,h), 0};
    Estimate result{m.step, 0};
    result.images.add(m.width, h, m.step, m.inset);
    return result;
  }
};
struct Formula final : ViewpointEstimator {
  Estimate estimate(const Input &m) const override {
    const double h = m.height > 0 ? m.height : 1.5*m.em;
    return {qMax(m.step, h), 0};
  }
};
struct Table final : ViewpointEstimator {
  Estimate estimate(const Input &m) const override {
    const auto rows = qMax(1, m.rows);
    const double row = m.step + 2*m.padding;
    // The cells of a row share one baseline band. Their widths share
    // the column; the aggregate character volume predicts extra wraps.
    return {rows*row, m.step*m.em*.75*qMax(0, m.length-rows*qMax(1,m.columns))};
  }
};

inline const Paragraph paragraph;
inline const Fence fence;
inline const RubyText ruby;
inline const Image image;
inline const Formula formula;
inline const Table table;

inline double dimension(double value) {
  return std::isfinite(value) && value > 0 ? qMin(value, 1.e7) : 0.;
}
inline ViewpointEstimator::Estimate forBlock(const QTextBlock &block, double em, double zoom) {
  const auto format = block.blockFormat();
  ViewpointEstimator::Input m{em, qMax(em, LayoutMeta::bodyStep(block)/zoom), block.length()-1};
  if (Markdown::code(block)) {
    m.wraps = !format.nonBreakableLines();
    return fence.estimate(m);
  }
  bool reading = format.hasProperty(Ruby::Rows);
  double tallest = 0, objectsWidth = 0;
  ViewpointEstimator::Estimate largest{0,0};
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto part = it.fragment();
    const auto f = part.charFormat();
    reading |= f.hasProperty(Ruby::Reading);
    if (!f.isImageFormat()) continue;
    auto object = m;
    object.width = dimension(ZoomMeta::baseImageWidth(f));
    object.height = dimension(ZoomMeta::baseImageHeight(f));
    if (const double wanted = dimension(f.doubleProperty(ImageMeta::WantedWidth))) {
      object.width = wanted;
      if (const double h = dimension(f.doubleProperty(ImageMeta::WantedHeight)))
        object.height = h;
    }
    const bool math = FormulaMeta::isFormula(f);
    if (!math) {
      object.inset = LayoutMeta::baseLeft(format) + LayoutMeta::baseRight(format) +
                     qMax(0.,format.textIndent());
      if (!object.width || !object.height) {
        const auto file = Render::Images::localFile(block.document()->baseUrl(), QUrl(f.toImageFormat().name()));
        if (!file.isEmpty()) {
          const auto size = Render::Images::resolve({object.width,object.height}, Render::Images::dimensions(file));
          object.width = dimension(size.width());
          object.height = dimension(size.height());
        }
      }
    }
    const auto extent = math ? formula.estimate(object) : image.estimate(object);
    if (const double h = qMax(extent.minimum, object.height); h > tallest) {
      tallest = h;
      largest = extent;
    }
    objectsWidth += object.width*part.length();
    m.length -= part.length();
  }
  auto estimate = reading ? ruby.estimate(m) : paragraph.estimate(m);
  if (tallest > estimate.minimum) {
    estimate.images = largest.images;
    estimate.minimum = qMax(estimate.minimum, largest.minimum);
  }
  if (m.length)
    estimate.flow += m.step*objectsWidth;
  return estimate;
}
} // namespace Estimates
} // namespace Rendering
