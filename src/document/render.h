#pragma once
#include "document/style.h"
#include "document/renderpolicy.h"
#include "document/readonlysource.h"
#include <initializer_list>
#include <QCache>
#include <QFileInfo>
#include <QImage>
#include <QRegion>
#include <QHash>
#include <QSet>
#include <memory>
#include <functional>

constexpr double guidanceHeadingScale(int level) {
  constexpr double scale[] = {2.0, 1.6, 1.35, 1.2, 1.1, 1.0};
  return level > 0 ? scale[qMin(level, 6) - 1] : 1.0;
}
static_assert(guidanceHeadingScale(0) == 1 && guidanceHeadingScale(1) == 2 &&
              guidanceHeadingScale(2) == 1.6 && guidanceHeadingScale(6) == 1 &&
              guidanceHeadingScale(7) == guidanceHeadingScale(6));

namespace Rendering {
// An owning, implicitly shared value. Renderers receive no editor handle,
// transaction, writable source reference or callback to publish changes.
/* 禁止扩大底层class: class Render的权利，如果你遇到一个bug，应当和用户讨论并在高层的函数中修复 */
class Render : private SourceAccess::ReadOnly<QString> {
  friend class Viewpoint;
public:
  // Visible rows share one decode per local file. Only the resampled
  // copy is specific to an occurrence. Embedded originals already belong
  // to the document and need no second owner here.
  class Images final {
    using Slot = QPair<int, int>;
    struct FileStamp {
      qint64 bytes, modified, changed;
      explicit FileStamp(const QFileInfo &info);
      bool operator==(const FileStamp &other) const {
        return bytes == other.bytes && modified == other.modified && changed == other.changed;
      }
    };
    struct Source {
      QString path;
      FileStamp stamp;
      qsizetype references = 0;
      bool busy = false, failed = false;
      bool matches(const QFileInfo &info) const { return stamp == FileStamp(info); }
    };
    // One binding per displayed position, including native-size images.
    // A file can remain in use elsewhere after this binding has expired.
    struct Binding {
      std::shared_ptr<Source> source;
      qint64 embeddedKey;
      QSize target;
    };
    using Placement = std::shared_ptr<const Binding>;
    struct Result {
      QByteArray encoded;
      QImage original, display;
    };
    // Large contact sheets must not pin every full-resolution bitmap.
    // A compressed original survives eviction of its decoded pixels, so
    // re-sampling never uses the previous reduction as its input.
    QHash<QString, std::shared_ptr<Source>> sources;
    QHash<Slot, Placement> placements;
    QCache<QString, QByteArray> encoded{8 * 1024};
    QCache<QString, QImage> decoded{32 * 1024};
    QCache<Slot, QImage> scaled{16 * 1024};
    struct Inspection {};
    std::shared_ptr<Inspection> inspection;
    std::unique_ptr<QObject> receiver;
    QRegion damage;
    std::function<void(const QRegion &)> repaint;
    int running = 0;
    qsizetype reserved = 0;
    // A frame can afford one modest resample from decoded pixels. Count
    // all source pixels read, including repeated occurrences of one file.
    static constexpr qsizetype frameBudget = 8 * 1024 * 1024;
    qsizetype remaining = frameBudget;
    static constexpr int jobs = 2;
    static constexpr qsizetype kib(qsizetype bytes) { return bytes / 1024 + (bytes % 1024 != 0); }
    static Result render(const QString &file, QSize target, QImage original, QByteArray bytes);
    Placement bind(Slot key, const std::shared_ptr<Source> &source, qint64 embeddedKey, QSize target);
    void forget(Slot key);
    void storeOriginal(const QString &file, const Result &result);
    void storeDisplay(Slot key, const Placement &placement, const QImage &image);
    void request(Slot key, const Placement &placement, const QImage &original,
                 const QByteArray &bytes, qsizetype cost);
    void discard(const QString &file);
  public:
    void requestRepaint(std::function<void(const QRegion &)> update) { repaint = std::move(update); }
    void awaiting(const QRect &area) { damage |= area; }
    static QString localFile(const QUrl &base, const QUrl &name);
    static QSizeF dimensions(const QString &file);
    static QSizeF resolve(QSizeF authored, QSizeF natural) {
      if (!authored.isEmpty() || natural.isEmpty()) return authored;
      if (authored.width() > 0)
        return {authored.width(), authored.width() * natural.height() / natural.width()};
      if (authored.height() > 0)
        return {authored.height() * natural.width() / natural.height(), authored.height()};
      return natural;
    }
    QImage forDisplay(int block, int offset, const QString &file, const QImage &embedded, QSize target,
                      bool *pending = nullptr);
    void revalidate(const QTextDocument &doc);
    // A geometry query can re-enter layout, discard this cache or install
    // a different frame. Do not hold iterators or evict anything until the
    // immutable key list has been measured and BOTH owners are current.
    template<class Visible, class Current> bool retain(Visible visible, Current current) {
      if (placements.isEmpty()) return current();
      inspection = std::make_shared<Inspection>();
      const std::weak_ptr<Inspection> ticket = inspection;
      QList<Slot> hidden;
      for (const auto key : placements.keys()) {
        if (!visible(key.first,key.second)) hidden.append(key);
        if (ticket.expired()) return false;
      }
      if (!current() || ticket.expired()) return false;
      inspection.reset();
      remaining = frameBudget;
      for (const auto key : std::as_const(hidden)) forget(key);
      return true;
    }
    template<class Visible> bool retain(Visible visible) {
      return retain(visible, [] { return true; });
    }
    void clear() {
      inspection.reset();
      remaining = frameBudget;
      damage = {};
      placements.clear();
      scaled.clear();
      decoded.clear();
      encoded.clear();
      sources.clear();
    }
    qsizetype bytes() const { return (decoded.totalCost() + scaled.totalCost()) * 1024; }
  };
  struct Object {
    int position, length;
    QTextImageFormat format;
  };
private:
  const QList<Object> objects_;
  explicit Render(const QString &row, QList<Object> objects)
      : SourceAccess::ReadOnly<QString>(row), objects_(std::move(objects)) {}
protected:
  // An overlay without a frame has no right to any document content.
  Render() : SourceAccess::ReadOnly<QString>(QString()) {}
public:
  const QList<Object> &objects() const & { return objects_; }
  const QList<Object> &objects() const && = delete;
  using SourceAccess::ReadOnly<QString>::read;

  // Operate on copies. Authored properties remain separate from view overrides.
  // Sizes are resolved from authored values, independently of the
  // previous view. Both a copied run and an existing document use this
  // transformation. Block character defaults carry no inline object.
  static QTextCharFormat codeFormat(QTextCharFormat f, const QString &family) {
    const auto chosen = MonoMeta::family(f, family);
    if (f.fontFamilies().toStringList() != QStringList{chosen})
      f.setFontFamilies({chosen});
    if (!f.fontFixedPitch())
      f.setFontFixedPitch(true);
    return f;
  }
  enum class Run { Text, ParagraphMarker };
  static QTextCharFormat scaledFormat(QTextCharFormat f, double inherited, double factor, Run kind) {
    const bool block = kind == Run::ParagraphMarker;
    const bool zoomed = qAbs(factor - 1.) > 1e-6;
    if (RenderPolicy::objectRun(block,f.isImageFormat())) {
      auto image = f.toImageFormat();
      if (FormulaMeta::isFormula(f)) {
        if (f.boolProperty(FontMeta::AutoSize))
          FormulaMeta::setBaseFontSize(image, inherited, factor, true);
        else
          FormulaMeta::applyGeometry(image, factor);
      } else {
        const auto width = ZoomMeta::baseImageWidth(f), height = ZoomMeta::baseImageHeight(f);
        if (zoomed) {
          if (width > 0) {
            image.setProperty(ZoomMeta::ImageWidth, width);
            image.setWidth(width * factor);
          }
          if (height > 0) {
            image.setProperty(ZoomMeta::ImageHeight, height);
            image.setHeight(height * factor);
          }
        } else {
          if (width > 0 && f.hasProperty(ZoomMeta::ImageWidth)) image.setWidth(width);
          if (height > 0 && f.hasProperty(ZoomMeta::ImageHeight)) image.setHeight(height);
          image.clearProperty(ZoomMeta::ImageWidth);
          image.clearProperty(ZoomMeta::ImageHeight);
        }
      }
      f = image;
    }
    if (RenderPolicy::inheritedSize(f.boolProperty(FontMeta::AutoSize), block,
                                    f.isImageFormat(), f.boolProperty(MonoMeta::Cjk))) {
      ZoomMeta::setDisplayPointSize(f, inherited * factor, factor, true);
    } else if (f.hasProperty(ZoomMeta::PointSize)) {
      const auto points = f.doubleProperty(ZoomMeta::PointSize);
      if (zoomed) {
        f.setFontPointSize(points * factor);
      } else {
        if (points > 0) f.setFontPointSize(points);
        else f.clearProperty(QTextFormat::FontPointSize);
        f.clearProperty(ZoomMeta::PointSize);
      }
    } else if (zoomed && f.fontPointSize() > 0) {
      const auto points = f.fontPointSize();
      f.setProperty(ZoomMeta::PointSize, points);
      f.setFontPointSize(points * factor);
    }
    return f;
  }

  struct ScaledFormats {
    QList<Markdown::FormatChange> runs;
    QList<QPair<int, QTextCharFormat>> markers;
  };

  // Existing native layouts and copied table fragments already have
  // their text. Describe the differences, leaving application to the host.
  static ScaledFormats scaleFormats(const QTextDocument &doc, double base, double factor) {
    ScaledFormats changes;
    for (auto b = doc.begin(); b.isValid(); b = b.next()) {
      const auto inherited = base * guidanceHeadingScale(b.blockFormat().headingLevel());
      const auto before = b.charFormat();
      const auto after = scaledFormat(before, inherited, factor, Run::ParagraphMarker);
      if (after != before) changes.markers.append({b.position(), after});
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        const auto original = frag.charFormat();
        const auto format = scaledFormat(original, inherited, factor, Run::Text);
        if (format != original)
          changes.runs.append({frag.position(), frag.position() + frag.length(), format});
      }
    }
    return changes;
  }

  static QTextBlockFormat aligned(QTextBlockFormat view, Prose::Style::Alignment rule) {
    const auto align = RenderPolicy::alignment(rule == Prose::Style::Alignment::Justify,
        rule == Prose::Style::Alignment::Left,view.alignment() == Qt::AlignLeft);
    if (align == RenderPolicy::Alignment::Justify) {
      view.setProperty(LayoutMeta::ViewAlignment, 0);
      view.setAlignment(Qt::AlignJustify);
    } else if (align == RenderPolicy::Alignment::Left) {
      view.setProperty(LayoutMeta::ViewAlignment, int(view.alignment()));
      view.setAlignment(Qt::AlignLeft);
    }
    return view;
  }
  static QTextBlockFormat lineGrid(QTextBlockFormat view, int height, double percent) {
    if (RenderKernel::grid(height > 0, Markdown::validLineHeight(percent))) {
      view.setProperty(LayoutMeta::BodyLeading, percent);
      view.setLineHeight(Markdown::lineAdvance(height, percent), QTextBlockFormat::FixedHeight);
    }
    return view;
  }
  static constexpr bool downsample(int width, int height, int nativeWidth, int nativeHeight) {
    return RenderPolicy::canReduce(width>0,height>0,width<nativeWidth,height<nativeHeight);
  }
  static constexpr bool ready(double width, double height) {
    constexpr auto limit = std::numeric_limits<double>::max();
    return RenderPolicy::dimensions(width>0,height>0,width<=limit,height<=limit);
  }
};
// Qt composites children after their parent's paint event. Keep the two
// ranges disjoint so painting, stacking and pointer dispatch agree.
class Overlay : public Render {
public:
  enum class Layer {
    Typography = 10,
    CodeNumbers = 20,
    Ruby = 30,
    FormulaVector = 40,
    DictionaryUnderline = 55,
    Selection = 60,
    ColumnSelection = 70,
    LineEndings = 80,
    Caret = 90,
    ImageHandles = 100,
    Scroll = 200,
    Dictionary = 300,
    Formula = 400,
    Reading = 500
  };
  Layer layer() const { return layer_; }
  int priority() const { return static_cast<int>(layer_); }
  static constexpr bool ordered(std::initializer_list<Layer> layers) {
    auto previous = layers.begin();
    for (auto it = layers.begin(); it != layers.end(); ++it) {
      if (it != previous && *it <= *previous)
        return false;
      previous = it;
    }
    return true;
  }

protected:
  explicit Overlay(Layer layer) : layer_(layer) {}

private:
  const Layer layer_;
};
static_assert(Overlay::ordered({Overlay::Layer::ImageHandles, Overlay::Layer::Scroll,
                                Overlay::Layer::Dictionary, Overlay::Layer::Formula,
                                Overlay::Layer::Reading}) &&
              !Overlay::ordered({Overlay::Layer::Reading, Overlay::Layer::Dictionary}) &&
              !Overlay::ordered({Overlay::Layer::Caret, Overlay::Layer::Caret}),
              "Overlay layers need a strict priority order");
static_assert(Render::downsample(10, 10, 20, 20) && !Render::downsample(10, 0, 20, 20) &&
              !Render::downsample(10, 20, 20, 20) && !Render::ready(0, 10) &&
              !Render::ready(1, std::numeric_limits<double>::infinity()));
static_assert(std::is_base_of_v<Render, Overlay> &&
              SourceAccess::readOnlyAccess<Render, QString> &&
              SourceAccess::readOnlyAccess<Overlay, QString> &&
              !SourceAccess::canCommit<Render, QString> &&
              !SourceAccess::canCommit<Overlay, QString> &&
              !std::is_assignable_v<Render &, QString> &&
              std::is_same_v<decltype(std::declval<Render &>().objects()), const QList<Render::Object> &> &&
              !std::is_constructible_v<Render, QString> &&
              !std::is_constructible_v<Render, QString, QList<Render::Object>> &&
              !std::is_constructible_v<Render, const QTextDocument *> &&
              !std::is_constructible_v<Render, QTextBlock>,
              "Rendering and overlays require explicit immutable snapshots");
} // namespace Rendering
