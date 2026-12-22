#pragma once
#include "document/style.h"
#include "document/readonlysource.h"

namespace Rendering {
// An owning, implicitly shared value. Renderers receive no editor handle,
// transaction, writable source reference or callback to publish changes.
/* 禁止扩大底层class: class Render的权利，如果你遇到一个bug，应当和用户讨论并在高层的函数中修复 */
class Render final : private SourceAccess::ReadOnly<QString> {
public:
  explicit Render(const QString &text) : SourceAccess::ReadOnly<QString>(text) {}
  using SourceAccess::ReadOnly<QString>::read;

  // Operate on copies. Authored properties remain separate from view overrides.
  static QTextBlockFormat aligned(QTextBlockFormat view, Prose::Style::Alignment rule) {
    if (rule == Prose::Style::Alignment::Justify) {
      view.setProperty(LayoutMeta::ViewAlignment, 0);
      view.setAlignment(Qt::AlignJustify);
    } else if (rule == Prose::Style::Alignment::Left && view.alignment() != Qt::AlignLeft) {
      view.setProperty(LayoutMeta::ViewAlignment, int(view.alignment()));
      view.setAlignment(Qt::AlignLeft);
    }
    return view;
  }
  static QTextBlockFormat lineGrid(QTextBlockFormat view, int height, double percent) {
    if (height > 0 && Markdown::validLineHeight(percent)) {
      view.setProperty(LayoutMeta::BodyLeading, percent);
      view.setLineHeight(Markdown::lineAdvance(height, percent), QTextBlockFormat::FixedHeight);
    }
    return view;
  }
  static constexpr bool downsample(int width, int height, int nativeWidth, int nativeHeight) {
    return width > 0 && height > 0 && width < nativeWidth && height < nativeHeight;
  }
  static constexpr bool ready(double width, double height) {
    constexpr auto limit = std::numeric_limits<double>::max();
    return width > 0 && height > 0 && width <= limit && height <= limit;
  }
};
static_assert(Render::downsample(10, 10, 20, 20) && !Render::downsample(10, 0, 20, 20) &&
              !Render::downsample(10, 20, 20, 20) && !Render::ready(0, 10) &&
              !Render::ready(1, std::numeric_limits<double>::infinity()));
static_assert(SourceAccess::isolatedReader<Render, QString> &&
              !SourceAccess::canCommit<Render, QString> &&
              !std::is_assignable_v<Render &, QString> &&
              !std::is_convertible_v<QString, Render>,
              "Rendering requires an explicit immutable source snapshot");
} // namespace Rendering
