#pragma once
#include "document/readonlysource.h"
#include "document/markdown.h"
#include "document/typographykernel.h"
#include <optional>

namespace Prose {
// A style owns a logical format, never a cursor, document or edit capability.
/* 禁止扩大底层class: class Style的权利，如果你遇到一个bug，应当和用户讨论并在高层的函数中修复 */
class Style final : private SourceAccess::ReadOnly<QTextCharFormat> {
  // Ordinary properties pass through by default, including new ones.
  static inline constexpr int transient[] = {
      static_cast<int>(QTextFormat::TextVerticalAlignment), static_cast<int>(QTextFormat::AnchorName),
      InlineMeta::Escaped, Ruby::Reading, Ruby::Style, Ruby::Group, Ruby::Generated};
public:
  explicit Style(const QTextCharFormat &source) : ReadOnly(source) {}
  using SourceAccess::ReadOnly<QTextCharFormat>::read;

  template<class Format> static constexpr Format inherit(Format format) {
    for (int key : transient)
      format.clearProperty(key);
    return format;
  }

  // Compare the entire property map, including absent vs explicitly default
  // properties and future extensions. Only the source may contain field markers.
  static bool complete(const QTextCharFormat &source, const QTextCharFormat &result) {
    auto expected = source.properties();
    for (int key : transient)
      expected.remove(key);
    return expected == result.properties();
  }

  static bool scriptResolved(const QTextCharFormat &source, const QTextCharFormat &result,
                             const QStringList &families) {
    if (!FontMeta::hasQueue(source) && !FontMeta::usesFallback(source))
      return result == source;
    auto logical = [](QTextCharFormat f) {
      f.clearProperty(QTextFormat::FontFamilies);
      f.clearProperty(FontMeta::AutoFamily);
      return f;
    };
    return result.fontFamilies().toStringList() == families &&
           result.boolProperty(FontMeta::AutoFamily) == !FontMeta::hasQueue(source) &&
           logical(source) == logical(result);
  }

  [[nodiscard]] std::optional<QTextCharFormat> ordinary() const {
    if (Markdown::special(read()))
      return {};
    auto result = inherit(read());
    Q_ASSERT_X(complete(read(), result), "Style::ordinary", "incomplete prose inheritance");
    return result;
  }

  template<class T>
  static constexpr T resolve(bool specified, const T &local, const T &fallback) {
    return specified ? local : fallback;
  }
  static constexpr double spacing(double local, double preset) {
    return resolve(Markdown::validLineHeight(local), local, Markdown::lineHeightOrDefault(preset));
  }
  static constexpr double readingPoints(double explicitPoints, double base) {
    return explicitPoints > 0 && explicitPoints <= 4096 ? explicitPoints : base * .5;
  }
  enum class Alignment { Preserve, Justify, Left };
  static constexpr Alignment alignment(bool code, bool prose, bool object, bool authored, bool justify) {
    if (code)
      return Alignment::Left;
    return RenderKernel::justify(prose,object,authored,justify) ? Alignment::Justify : Alignment::Preserve;
  }
  static double defaultPoints(const QTextDocument *doc) {
    const double stored = doc->property(DocumentViewProperties::Base).toDouble();
    if (stored > 0 && std::isfinite(stored))
      return stored;
    const double logical = ZoomMeta::factor(doc) == 1 ? doc->defaultFont().pointSizeF() : 0;
    return logical > 0 && std::isfinite(logical) ? logical : 12.;
  }
  static TypographyKernel::Face face(const QTextCharFormat &f, bool verbatim) {
    return TypographyKernel::face(f.isImageFormat(), FormulaMeta::isFormula(f),
                                  verbatim, f.fontFixedPitch());
  }
  double points(double fallback) const {
    const auto &f = read();
    const double size = Markdown::authoredPointSize(f);
    return TypographyKernel::inherited(f.boolProperty(FontMeta::AutoSize),
                                        size > 0 && std::isfinite(size)) ? fallback : size;
  }
  QString english(const QString &fallback) const {
    return resolve(read().hasProperty(FontMeta::English),
                   read().stringProperty(FontMeta::English), fallback);
  }
};
static_assert(SourceAccess::isolatedReader<Style, QTextCharFormat> &&
              !SourceAccess::canCommit<Style, QTextCharFormat> &&
              !std::is_constructible_v<Style, QTextDocument *>,
              "Inheritance can only read formatting");
static_assert(Style::resolve(true, 0, 12) == 0 && Style::resolve(false, 12, 18) == 18 &&
              Style::resolve(true, 12, 18) == 12, "Only absence selects a fallback");

static_assert(Style::spacing(0, 70) == 70 && Style::spacing(70, 125) == 70 &&
              Style::spacing(0, 0) == Markdown::DefaultLineHeight &&
              Style::readingPoints(0, 18) == 9 && Style::readingPoints(11, 18) == 11);
static_assert([] {
  for (int bits = 0; bits < 16; ++bits) {
    const bool prose = bits & 1, object = bits & 2, local = bits & 4, justify = bits & 8;
    if (Style::alignment(true, prose, object, local, justify) != Style::Alignment::Left)
      return false;
    if (Style::alignment(false, prose, object, local, justify) !=
        (bits == 9 ? Style::Alignment::Justify : Style::Alignment::Preserve))
      return false;
  }
  return true;
}(), "Code stays left, only ordinary unstyled prose may inherit justification");

// Run the production transformation on a symbolic format. Its only write
// operation records removals, including keys not known to this version.
static_assert([] {
  struct Audit {
    unsigned removed = 0;
    bool intact = false;
    constexpr void clearProperty(int key) {
      switch (key) {
      case QTextFormat::TextVerticalAlignment: removed |= 1; break;
      case QTextFormat::AnchorName: removed |= 2; break;
      case InlineMeta::Escaped: removed |= 4; break;
      case Ruby::Reading: removed |= 8; break;
      case Ruby::Style: removed |= 16; break;
      case Ruby::Group: removed |= 32; break;
      case Ruby::Generated: removed |= 64; break;
      default: intact = false;
      }
    }
  };
  const auto result = Style::inherit(Audit{0, true});
  return result.intact && result.removed == 127;
}(), "Prose inheritance must preserve every ordinary property and remove every field marker");

} // namespace Prose
