#pragma once
#include "editor/scrollguard.h"
#include "document/selectiontrackkernel.h"
#include "editor/sourcegrid.h"
#include "document/logicalselection.h"
#include "document/fenceboundary.h"
#include "document/render.h"
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include "editor/viewportlayout.h"
#include "editor/highlightbands.h"
#include "editor/cursorhost.h"
#include "editor/textpointer.h"
#include "editor/inputmethod.h"
#include <QSignalBlocker>
#include <QMouseEvent>
#include <QCache>
#include <QJsonArray>
#include <QAbstractItemView>
#include "storage/imagefiles.h"
#include <QPlainTextEdit>
#include <QScrollBar>
#include <QTextEdit>
#include <QTimer>

namespace Rendering {
enum class Landing { Preserve, Reveal, Center, BlockTop };
// Screen padding is a projection of the authored margins. A new block
// (paste, split or object insertion) may never have been projected before.
// In particular, its Qt margin does not necessarily include the last side.
struct PageColumn {
  int side, inset;
  struct Margins { qreal left, right; };
  Margins margins(const QTextBlockFormat &f, bool table, int gutter = 0) const {
    Q_ASSERT(side >= 0 && inset >= 0 && gutter >= 0);
    return {LayoutMeta::baseLeft(f) + (table ? 0 : side + inset) + gutter,
            LayoutMeta::baseRight(f) + (table ? 0 : side)};
  }
  void apply(QTextBlockFormat &f, bool table, int gutter = 0) const {
    const auto target = margins(f, table, gutter);
    if (!f.hasProperty(LayoutMeta::BaseLeft)) f.setProperty(LayoutMeta::BaseLeft, f.leftMargin());
    if (!f.hasProperty(LayoutMeta::BaseRight)) f.setProperty(LayoutMeta::BaseRight, f.rightMargin());
    if (f.leftMargin() != target.left) f.setLeftMargin(target.left);
    if (f.rightMargin() != target.right) f.setRightMargin(target.right);
    Q_ASSERT(f.leftMargin() == margins(f, table, gutter).left &&
             f.rightMargin() == margins(f, table, gutter).right);
  }
};
// One per Qt surface. The editable document and its block tree stay in Qt.
// Only visible geometry is resident here. Offscreen we retain scalar heights,
// never cursors, fragments, glyph runs, pictures or a second edit buffer.
/*
 * 【唯一定位入口，禁止绕过】正文、源码、Overlay、撤销与全部对象操作
 * 只能给 Viewpoint 逻辑目标。先确认当前文档、修订和获准的行，再让
 * Qt 放置光标。编辑期间没有可用行框不代表文首。禁止以空矩形、重绘
 * 范围或估算高度定位；也禁止在调用方直接改滚动条来掩盖跳动。
 */
class Viewpoint final {
public:
  using Estimator = ViewpointEstimator;
  enum class Precision { Estimate, Geometry, Visible };
  class Frame final {
  public:
    struct Row {
      int number;
      QRectF bounds;
      // QTextLayout's origin in frame coordinates. A plain row's bounds
      // describe the native caret, whose edges have already been rounded.
      QPointF origin = bounds.topLeft();
      QRectF firstLine = bounds;
    };
    struct CodeShade { QRectF bounds; QBrush brush; };
    struct Decoration {
      QLineF line;
      qreal weight;
      QColor ink;
    };
  private:
    friend class Viewpoint;
    struct Data {
      quint64 geometry = 0;
      QPoint offset;
      QRect viewport;
      BlockRange blocks{};
      Logical::Endpoints selection{};
      QVector<Row> rows;
      QVector<Decoration> decorations;
      QVector<CodeShade> codeShades;
      QVector<HighlightBands::Strip> highlights;
    };
    // Only prepare() can issue a snapshot. Copies keep both the immutable
    // boxes and their identity alive, even after another frame is published.
    const std::shared_ptr<const Data> data;
    explicit Frame(std::shared_ptr<const Data> snapshot) : data(std::move(snapshot)) {}
  public:
    const QPoint &offset = data->offset;
    const QRect &viewport = data->viewport;
    const BlockRange &blocks = data->blocks;
    const Logical::Endpoints &selection = data->selection;
    const QVector<Row> &rows = data->rows;
    const QVector<Decoration> &decorations = data->decorations;
    const QVector<CodeShade> &codeShades = data->codeShades;
    const QVector<HighlightBands::Strip> &highlights = data->highlights;
    QRectF clip() const { return viewport.translated(offset); }
    const Row *row(int n) const {
      const auto it = std::lower_bound(rows.cbegin(), rows.cend(), n,
          [](const Row &r, int number) { return r.number < number; });
      return it != rows.cend() && it->number == n ? &*it : nullptr;
    }
  };

private:
  QPointer<const QTextEdit> body;
  QPointer<const QPlainTextEdit> source;
  QPointer<const QTextDocument> bound;
  QPointer<const QAbstractTextDocumentLayout> boundLayout;
  QPointer<const QWidget> boundViewport;
  LayoutMetrics metrics;
  QMetaObject::Connection layoutUpdate;
  QSizeF pageSize;
  // Qt already owns positions on the native path. Remember only rows
  // actually measured here. The windowed layout owns its own prefix tree.
  QHash<int, qreal> measured;
  std::optional<Frame> resident;
  std::weak_ptr<const Frame::Data> preparing;
  mutable Render::Images pixels;
  QSet<int> decorated;
  QPointer<const QTextDocument> decoratedDoc;
  int decoratedCount = -1;
  int revision = -1, count = -1;
  QSize size;
  qreal dpr = 0, zoom = 0;
  bool topology = true, moving = false;
  mutable int trackHolds = 0;
  std::function<QPointF(const QTextBlock &)> sourceOrigin;
  std::function<void(int)> syncSourceTop;
  std::function<QTextCursor(QPoint)> sourceHit;
  std::function<QRect(const QTextCursor &)> sourceCaret;
  bool wheelActive = false;
  QObject observer;
  int inset = 0;
  // Scalar evidence only. A table may span many independently evictable
  // leaves. Retain no cell, QTextLayout or table pointer across projections.
  struct Columns {
    QList<int> natural, objects;
  };
  QCache<int, Columns> tableAdvances{128};
  // When an inline object is wider than the provisional cell, Qt can
  // count its advance twice in maximumWidth(). A slice's maximum lives
  // across resizes, so measure those paragraphs without the cell constraint.
  static qreal naturalCellWidth(const QTextBlock &block) {
    const auto *layout = block.layout();
    if (!block.text().contains(QChar::ObjectReplacementCharacter))
      return layout->maximumWidth();
    // A separate layout keeps document fonts and object handlers without
    // changing the displayed lines. Explicit line breaks still end a row.
    QTextLayout measure(block);
    auto option = layout->textOption();
    option.setWrapMode(QTextOption::NoWrap);
    measure.setTextOption(option);
    qreal width = 0;
    measure.beginLayout();
    for (auto line = measure.createLine(); line.isValid(); line = measure.createLine()) {
      line.setNumColumns(std::numeric_limits<int>::max());
      width = qMax(width, qMax(line.horizontalAdvance(), line.naturalTextWidth()));
    }
    measure.endLayout();
    return width;
  }
  quint64 columnEpoch = 0;
  double columnZoom = 0;
  qreal columnRatio = 0;
  int columnDpi = 0;
  bool columnFitImages = false, columnFitTables = false, columnFullHeight = false;
  QFont columnFont;
  // Zoom preserves two independent coordinates. A logical glyph owns
  // the vertical position. Its x is meaningful ONLY without wrapping.
  // A wrapped view pans relative to the text canvas, which can grow to
  // the left when a wide object enters the visible projection.
  struct ZoomAnchor {
    QTextCursor cursor;
    QRectF original;
    bool atTop;
    std::optional<int> pan;
    qreal top(qreal height) const {
      return ViewportFlow::lineTarget(original.top(), original.height(), height);
    }
  };
  mutable std::optional<ZoomAnchor> zoomAnchor;
  mutable quint64 zoomStep = 0;
  mutable quint64 canvasStep = 0;
  bool followsGlyphX() const { return source && source->lineWrapMode() == QPlainTextEdit::NoWrap; }
  void setHorizontalOffset(int x) const {
    auto *bar = area().horizontalScrollBar();
    bar->setValue(area().isRightToLeft() ? bar->maximum() - x : x);
  }
  bool validZoomAnchor() const {
    return zoomAnchor && !zoomAnchor->cursor.isNull() && zoomAnchor->cursor.document() == document() &&
           zoomAnchor->pan.has_value() == !followsGlyphX();
  }
  bool sameZoomAnchor() const {
    if (!validZoomAnchor()) return false;
    const auto a = *zoomAnchor;
    const auto box = lineBox(a.cursor).bounds;
    if (box.height() <= 0) return false;
    if (a.pan) {
      const auto *bar = area().horizontalScrollBar();
      if (offset().x() != qBound(0, inset + *a.pan, bar->maximum())) return false;
    } else if (qAbs(box.left() - a.original.left()) > 2) {
      return false;
    }
    return a.atTop ? offset().y() == 0 : qAbs(box.top() - a.top(box.height())) <= 2;
  }

  void revoke() {
    preparing.reset();
    resident.reset();
  }
  template<class View> void observe(const View &view) {
    // A scroll or a selection may return to the very same coordinates.
    // Once invalidated, an issued frame cannot become current again.
    auto changed = [this] { revoke(); };
    QObject::connect(&view, &View::cursorPositionChanged, &observer, changed);
    QObject::connect(&view, &View::selectionChanged, &observer, changed);
    for (auto *bar : {view.verticalScrollBar(), view.horizontalScrollBar()}) {
      QObject::connect(bar, &QScrollBar::valueChanged, &observer, changed);
      QObject::connect(bar, &QScrollBar::actionTriggered, &observer, [this] { cancelZoom(); });
    }
  }

  const QTextDocument *document() const {
    return body ? body->document() : source->document();
  }
  const QAbstractScrollArea &area() const {
    return body ? static_cast<const QAbstractScrollArea &>(*body) : *source;
  }
  ViewportLayout *readLayout() const {
    return body ? dynamic_cast<ViewportLayout *>(document()->documentLayout()) : nullptr;
  }
  template<class Place> bool moveWindow(Place place) {
    auto *layout = readLayout();
    revoke();
    if (!layout || moving) return false;
    QScopedValueRollback<bool> guard(moving, true);
    if (!place(*layout, area().viewport()->size()) || layout != readLayout() || !layout->current())
      return false;
    auto *bar = area().verticalScrollBar();
    bar->setRange(0, layout->trackLimit());
    bar->setValue(layout->scroll());
    return true;
  }
  static QTextTable *outerTable(const QTextBlock &block) {
    auto *table = QTextCursor(block).currentTable();
    if (table)
      while (auto *outer = qobject_cast<QTextTable *>(table->parentFrame()))
        table = outer;
    return table;
  }
  bool matches() const {
    return (body || source) && bound && bound == document() && revision == bound->revision() &&
           boundLayout && boundLayout == bound->documentLayout() && bound->isLayoutEnabled() &&
           boundViewport == area().viewport() &&
           RenderKernel::sameGeometry(metrics == LayoutMetrics::of(bound), pageSize == bound->pageSize(),
                                      size == boundViewport->size(), dpr == boundViewport->devicePixelRatioF(),
                                      zoom == ZoomMeta::factor(bound));
  }
  void synchronize() {
    const auto *doc = document();
    if (matches() && !topology)
      return;
    // Geometry changes invalidate the frame, not the source pixels.
    // Images validates the resource and display size independently.
    if (bound != doc)
      pixels.clear();
    else if (revision != doc->revision())
      pixels.revalidate(*doc);
    bound = doc;
    if (boundLayout != doc->documentLayout()) {
      QObject::disconnect(layoutUpdate);
      boundLayout = doc->documentLayout();
      // Native relayout (e.g. a changed wrap mode) need not edit the
      // document or move its scrollbar. Projected layouts have generations.
      if (!readLayout())
        layoutUpdate = QObject::connect(boundLayout.data(), &QAbstractTextDocumentLayout::update,
                                        &observer, [this] { revoke(); measured.clear(); });
    }
    boundViewport = area().viewport();
    metrics = LayoutMetrics::of(doc);
    pageSize = doc->pageSize();
    revision = doc->revision();
    count = doc->blockCount();
    size = area().viewport()->size();
    dpr = area().viewport()->devicePixelRatioF();
    zoom = ZoomMeta::factor(doc);
    topology = false;
    measured.clear();
  }

public:
  explicit Viewpoint(const QTextEdit &view) : body(&view) {
    observe(view);
    pixels.requestRepaint([this](const QRegion &damage) {
      if (body && body->viewport()->isVisible() && !damage.isEmpty())
        body->viewport()->update(damage);
    });
  }
  explicit Viewpoint(const QPlainTextEdit &view, std::function<QPointF(const QTextBlock &)> origin,
                     std::function<void(int)> syncTop = {},
                     std::function<QTextCursor(QPoint)> hit = {},
                     std::function<QRect(const QTextCursor &)> caret = {})
      : source(&view), sourceOrigin(std::move(origin)), syncSourceTop(std::move(syncTop)), sourceHit(std::move(hit)),
        sourceCaret(std::move(caret)) { observe(view); }
  Q_DISABLE_COPY_MOVE(Viewpoint)

  void invalidate(bool structural = false) {
    if (structural) {
      decoratedDoc.clear();
      decorated.clear();
      pixels.clear();
    }
    topology |= structural;
    revision = -1;
    revoke();
  }
  // Qt resets the tracks on setDocument(), even when both documents
  // contain equally wide objects. Revoke the old coordinate system before
  // Qt can synchronously resize the viewport or deliver a cursor event.
  void detachDocument() {
    cancelZoom();
    setCanvasInset(0);
    tableAdvances.clear();
    invalidate(true);
  }
  bool windowed() const { return readLayout() != nullptr; }
  void noteChange(int pos, int added, bool geometry = false) {
    revoke();
    if (!tableAdvances.isEmpty()) {
      // contentsChange describes [pos, pos + added). An undo often
      // includes the separator. The next paragraph is not part of it.
      const auto first = document()->findBlock(pos);
      const int end = qMin(pos + added, document()->characterCount());
      const auto last = document()->findBlock(qMax(pos, end - 1));
      if (first.isValid() && first == last) {
        // An edit to neighbouring prose cannot invalidate a width learned
        // from a distant cell. Retire only the grid owning the changed row.
        if (const auto *table = QTextCursor(first).currentTable();
            table && tableAdvances.remove(table->objectIndex()))
          ++columnEpoch;
      } else {
        // A multi-block replacement may also remove its identifying cells.
        tableAdvances.clear();
        ++columnEpoch;
      }
    }
    if (auto *layout = readLayout())
      layout->noteChange(pos, added, geometry);
  }
  bool reproject() {
    return moveWindow([](ViewportLayout &layout, QSize size) { return layout.reproject(size); });
  }
  // A projected row's display ranges and measured lines are a single
  // publication. setFormats() on the live Qt layout would discard the
  // lines, breaking hit tests, overlays and IME until another reflow.
  bool spaceReadings(const QTextBlock &block) const {
    return block.isValid() && (block.document() != document() || !windowed()) && Ruby::space(block);
  }
  template<class Align> bool finishComposition(bool composing, Align alignNative) {
    if (!body) return false;
    const auto block = cursor().block();
    if (!block.isValid()) return false;
    if (windowed())
      return !composing || refreshComposition(block.blockNumber());
    // Native Qt replaces the display ranges even on cancellation and
    // damages the following paragraph's baseline at the separator.
    if (block.blockFormat().hasProperty(Ruby::Rows) && spaceReadings(block))
      body->document()->markContentsDirty(block.position(), block.length());
    alignNative(block.position(), block.next().isValid() ? block.next().position() : block.position());
    return true;
  }
  bool refreshComposition(int block) {
    return moveWindow([&](ViewportLayout &layout, QSize) { return layout.refreshComposition(block); });
  }
  QFont readingFont(const QTextCursor &c) const {
    if (c.isNull() || c.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->readingFont(c);
    return Ruby::readingFont(c.charFormat(), document());
  }
  QList<Ruby::Row> readingRows(const QTextBlock &b) const {
    if (!b.isValid() || b.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->readingRows(b.blockNumber());
    return Ruby::rows(b.blockFormat());
  }
  QRectF readingBounds(const QTextCursor &c, QPointF nearPoint = {}) const {
    if (c.isNull() || c.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->readingBounds(c, nearPoint);
    return Ruby::bounds(c, nearPoint);
  }
  QTextCursor readingAt(QPointF point) const {
    if (auto *layout = readLayout()) return layout->readingAt(point);
    return body ? Ruby::hitTest(body->document(), point) : QTextCursor();
  }
  QTextBlockFormat displayBlockFormat(const QTextBlock &b) const {
    if (!b.isValid() || b.document() != document()) return {};
    if (auto *layout = readLayout()) return layout->blockFormat(b.blockNumber());
    return b.blockFormat();
  }
  ListGutter listGutter(const QTextBlock &b) const {
    if (!b.isValid() || b.document() != document() || !b.textList()) return {};
    if (auto *layout = readLayout()) return layout->listGutter(b.blockNumber());
    return ListGutter::measure(b, document()->documentLayout()->blockBoundingRect(b).topLeft());
  }
  int rowStep(const QTextBlock &b) const {
    if (!b.isValid() || b.document() != document()) return 0;
    if (auto *layout = readLayout())
      return layout->step(b.blockNumber());
    return LayoutMeta::bodyStep(b);
  }
  bool publishing() const { return moving || (readLayout() && readLayout()->updating()); }
  std::optional<int> pendingTrack() const {
    if (const auto *layout = readLayout(); layout && layout->pendingEdit())
      return layout->scroll();
    return {};
  }
  // A selection is only a pair of logical endpoints. Only a collapsed
  // caret or an explicit reveal can request an additional measured band.
  bool prepareCaret(const QTextCursor &target, bool allowMotion, bool reveal = false) {
    if (trackHolds || target.isNull() || target.document() != document()) return false;
    // Qt also reveals a selection in native layouts and in a resident
    // band. Admission must precede both layout-dependent shortcuts.
    if (SelectionTrackKernel::preserve(target.hasSelection(), reveal)) return false;
    const auto *layout = readLayout();
    if (!layout) return true;
    if (publishing() || layout->pendingEdit()) return false;
    if (!layout->blocks().contains(target.blockNumber())) {
      if (!allowMotion) return false;
      // Try the original anchor first after an interrupted installation.
      if (!layout->current()) reproject();
      if (!layout->blocks().contains(target.blockNumber()) &&
          !prepareMotion(target.position(), 0, false))
        return false;
      area().viewport()->update();
    }
    return !caret(target).isEmpty();
  }
  template<class Place> void placeCursor(const QTextCursor &target, bool allowMotion, Place native) {
    if (target.isNull() || target.document() != document()) return;
    if (prepareCaret(target, allowMotion)) {
      native();
      return;
    }
    // Qt attempts to reveal the cursor before cursorPositionChanged.
    // Install the logical endpoints even without geometry, but do not
    // publish Qt's guessed scroll to the track, backing store or observers.
    const auto hold = keepTrack();
    native();
  }
  template<class Reveal> void revealCursor(Reveal native) {
    const auto c=cursor();
    if (!prepareCaret(c, true, true)) return;
    if (body && !c.isNull() && c.block().length()==1) {
      const auto stop=tableStop(c,body->cursorRect(c));
      if (!stop.isEmpty()) {
        const auto bounds=area().viewport()->rect();
        const int dy=stop.top()<0 ? stop.top() : qMax(0,stop.bottom()-bounds.bottom());
        if (dy) scrollTo(area().verticalScrollBar()->value()+dy);
        if (stop.left()<0) scrollAcross(offset().x()+stop.left());
        return;
      }
    }
    native();
  }
  // Native input can also originate in QTextControl without going through
  // a virtual editor method. It still needs a published coordinate system.
  bool acceptScroll(int dy) const {
    if (!dy) return true;
    auto *bar = area().verticalScrollBar();
    const auto track = pendingTrack();
    if (!track || bar->isSliderDown() || *track == bar->value() || *track > bar->maximum())
      return true;
    bar->setValue(*track);
    area().viewport()->update();
    return false;
  }
  // Preserve both tracks without delivering the intermediate cursor reveal
  // generated by a native mouse press, selection change or history restore.
  class FixedTrack final {
    QScrollBar *v, *h;
    int y, x;
    QSignalBlocker holdY, holdX;
    friend class Viewpoint;
    const Viewpoint &owner;
    explicit FixedTrack(const Viewpoint &view)
        : v(view.area().verticalScrollBar()), h(view.area().horizontalScrollBar()), y(v->value()), x(h->value()),
          holdY(v), holdX(h), owner(view) { ++owner.trackHolds; }
  public:
    FixedTrack(const FixedTrack &) = delete;
    FixedTrack &operator=(const FixedTrack &) = delete;
    ~FixedTrack() {
      const int previous = v->value();
      v->setValue(y);
      h->setValue(x);
      // QPlainTextEdit also caches a top block and a wrapped line number.
      // The blocked valueChanged signal cannot synchronise them after Qt
      // has revealed a distant selection. Update them before the next hit.
      if (owner.syncSourceTop && previous != v->value())
        owner.syncSourceTop(previous-v->value());
      --owner.trackHolds;
    }
  };
  [[nodiscard]] FixedTrack keepTrack() const { return FixedTrack(*this); }

  // A hit on a partially clipped line may turn into a native request to
  // reveal its entire caret. Decide using the physical pointer, before
  // any wrapped-line adjustment. Outside the viewport Qt owns edge drag.
  template<class Native> void pointerSelection(const QMouseEvent &event, Native native) const {
    const bool left = event.type() == QEvent::MouseMove ? event.buttons().testFlag(Qt::LeftButton)
                                                        : event.button() == Qt::LeftButton;
    const auto point = event.position();
    const auto size = area().viewport()->size();
    const bool inside = point.x() >= 0 && point.x() < size.width() &&
                        point.y() >= 0 && point.y() < size.height();
    if (SelectionTrackKernel::holdPointer(left, inside)) {
      const auto hold = keepTrack();
      native();
    } else {
      native();
    }
  }

  // A rule is an empty structural paragraph. It has a hit box and can be
  // part of a selection, but it has no insertion stop. The reader supplies
  // an editable trailing block even when the source ends with a rule.
  QTextCursor insertionStop(QTextCursor c, bool backward = false) const {
    if (!body || c.isNull() || c.hasSelection() || !Markdown::horizontalRule(c.block())) return c;
    for (bool before : {backward, !backward}) {
      auto block = c.block();
      do {
        block = before ? block.previous() : block.next();
      } while (Markdown::horizontalRule(block));
      if (!block.isValid()) continue;
      c.setPosition(block.position() + (before ? block.length()-1 : 0));
      break;
    }
    return c;
  }

  // The focus is independent of the selection anchor and the first
  // visible row. A passive check must not materialize a distant body row.
  template<class Edit> static bool focusVisible(const Edit &view) {
    static_assert(std::is_base_of_v<CursorHost,Edit>);
    auto edge=view.cursorRect();
    if (edge.height()<=0) return false;
    // Block-cursor selections report zero width even on a visible line.
    edge.setWidth(qMax(1,edge.width()));
    return view.viewport()->rect().intersects(edge);
  }
  // The destination has now been shown and its reading anchor installed.
  // Only a previously visible focus may displace that anchor. Prepare the
  // source line before checking its horizontal extent, as in alignSource.
  template<class Edit> static void followFocus(Edit &view) {
    const auto &surface=view.viewpoint();
    const auto target=view.textCursor();
    if (target.isNull() || target.document()!=surface.document()) return;
    if constexpr (std::is_base_of_v<QPlainTextEdit,Edit>) {
      const int row=target.blockNumber();
      if (surface.prepareSourceRows) surface.prepareSourceRows({row,row+1});
    }
    if (!focusVisible(view))
      locate(view,target,Landing::Center);
  }

  // 【唯一主动跳转入口】查找、段落定位、链接和大纲共享本流程。
  // 先提交逻辑选区，再执行一次目标对齐。恢复历史时滚动由保存的锚点决定。
  // 不允许先调用 Qt 的 ensureCursorVisible 再居中，否则会泄露中途的位置。
  template<class Edit> static bool locate(Edit &view, const QTextCursor &requested, Landing landing) {
    static_assert(std::is_base_of_v<CursorHost, Edit>,
                  "A jump requires a Viewpoint host, never a Qt base pointer");
    const auto &surface = view.viewpoint();
    const auto target = surface.insertionStop(requested);
    if (target.isNull() || target.document() != surface.document() || surface.document() != view.document())
      return false;
    surface.cancelZoom();
    {
      const auto hold = surface.keepTrack();
      view.setTextCursor(target);
    }
    if (target.isNull() || target.document() != view.document() || view.textCursor() != target ||
        view.textCursor().anchor() != target.anchor())
      return false;
    if (landing == Landing::Preserve) return true;
    if (landing == Landing::Reveal) {
      view.ensureCursorVisible();
    } else if constexpr (std::is_base_of_v<QPlainTextEdit, Edit>) {
      surface.alignSource(landing == Landing::BlockTop ? QTextCursor(target.block()) : target,
                          landing == Landing::Center);
    } else if (landing == Landing::BlockTop) {
      view.alignToViewportTop(QTextCursor(target.block()), 0);
    } else {
      view.alignToViewportCenter(target);
    }
    return true;
  }
  void restorePanelTrack(QAbstractItemView &panel, int value) const {
    if (panel.window() == area().window()) panel.verticalScrollBar()->setValue(value);
  }
  void scrollTo(int value) const { area().verticalScrollBar()->setValue(value); }
  // Only a horizontal child owned by this document viewport may receive a
  // code scroll. Never accept the page's tracks or another window's child.
  bool ownsCodeTrack(const QScrollBar *bar) const {
    return body && bar && bar->orientation() == Qt::Horizontal &&
           bar->parentWidget() == area().viewport();
  }
  void scrollCode(QScrollBar *bar, int value) const {
    if (ownsCodeTrack(bar)) bar->setValue(value);
  }
  void sizeCodeTrack(QScrollBar *bar, int page, int maximum) const {
    if (!ownsCodeTrack(bar)) return;
    const QSignalBlocker guard(bar);
    bar->setPageStep(page);
    bar->setRange(0, qMax(0, maximum));
  }
  int makeRoomBelow(int requested, int room) const {
    const auto before = offset().y();
    // A deferred dictionary update may run after the selection signal
    // or while a new drag is still collapsed at its anchor.
    if (requested > 0 && room > 0 &&
        SelectionTrackKernel::panelScroll(cursor().hasSelection(),
            QGuiApplication::mouseButtons().testFlag(Qt::LeftButton), trackHolds != 0,
            publishing(), pendingTrack().has_value()))
      scrollTo(before + qMin(room, requested));
    return offset().y() - before;
  }
  std::optional<int> lineBottom(const QTextCursor &cursor) const {
    if (!body || cursor.isNull() || cursor.document() != document() || publishing()) return {};
    if (auto *layout = readLayout(); layout &&
        (!layout->current() || !layout->blocks().contains(cursor.blockNumber()))) return {};
    const auto line = lineBox(cursor);
    if (line.number < 0 || line.bounds.height() <= 0) return {};
    return qCeil(line.bounds.bottom());
  }
  void setTrackLimit(int maximum) const { area().verticalScrollBar()->setMaximum(qMax(0, maximum)); }
  template<class Host>
  void revealOverlay(Host &view, const QTextCursor &anchor, int origin, int extent,
                     int available, bool &revealed, bool &extended) const {
    static_assert(std::is_base_of_v<CursorHost, Host>);
    if (&view.viewpoint() != this || anchor.isNull() || anchor.document() != document()) return;
    auto *bar = area().verticalScrollBar();
    const int delta = origin < 0 ? origin : qMax(0, origin+extent-available);
    if (!delta) return;
    if (windowed()) {
      // Reaching the last track value means "show the end". That can
      // overshoot a small reveal by a whole line when the panel grows.
      // Pin the same logical glyph at the requested pixel instead.
      const auto top = lineTop(anchor);
      if (!top) return;
      revealed = true;
      view.alignToViewportTop(anchor, *top-delta);
      return;
    }
    const int scroll = bar->value()+delta;
    if (scroll > bar->maximum()) {
      extended = true;
      setTrackLimit(scroll);
    }
    revealed = true;
    scrollTo(scroll);
  }
  // Qt asks for these rectangles in control coordinates, including any
  // viewport margins. Preserve native preedit offsets and fractional pixels
  // on screen. A nonresident row has no Qt rectangle (Qt may return 0,0).
  QVariant inputRectangle(Qt::InputMethodQuery query, const QVariant &native) const {
    if (query != Qt::ImCursorRectangle && query != Qt::ImAnchorRectangle) return native;
    const QRectF bounds(area().viewport()->geometry());
    auto rect = native.toRectF();
    if (bounds.isEmpty() || rect.height() <= 0) return native;
    if (const auto *layout = readLayout()) {
      auto target = cursor();
      if (query == Qt::ImAnchorRectangle && target.hasSelection()) target.setPosition(target.anchor());
      if (!layout->blocks().contains(target.blockNumber()))
        rect.moveTop(popupEdge(target.blockNumber(), bounds.toAlignedRect()));
    }
    if (bounds.contains(rect) && rect == native.toRectF()) return native;
    rect.setSize(rect.size().boundedTo(bounds.size()));
    rect.moveLeft(qBound(bounds.left(), rect.left(), bounds.right() - rect.width()));
    rect.moveTop(qBound(bounds.top(), rect.top(), bounds.bottom() - rect.height()));
    return rect;
  }
  // A viewport scroll also moves child widgets. Choose a fresh viewport
  // rectangle, even when the anchor no longer has a resident text layout.
  int popupEdge(int block, QRect bounds) const {
    return block < visibleBlocks().first ? bounds.top() : bounds.bottom() + 1;
  }

  QRect popupGeometry(QRect bounds, QRect desired, QRect avoid = {},
                      QRect occupied = {}, int minHeight = 1) const {
    bounds = bounds.intersected(area().viewport()->rect());
    if (bounds.isEmpty() || desired.isEmpty()) return {};
    const int width = qMin(bounds.width(), desired.width());
    const int x = qBound(bounds.left(), desired.left(), bounds.right() + 1 - width);
    QRect best;
    auto fit = [&](int top, int end) {
      const int height = qMin(desired.height(), end - top);
      if (height < minHeight) return;
      const int y = qBound(top, desired.top(), end - height);
      if (height > best.height() ||
          (height == best.height() && qAbs(y - desired.top()) < qAbs(best.y() - desired.top())))
        best = QRect(x, y, width, height);
    };
    auto freeSpace = [&](int top, int end) {
      if (!occupied.isEmpty() && occupied.left() < x + width && occupied.right() >= x) {
        fit(top, qMin(end, occupied.top()));
        fit(qMax(top, occupied.bottom() + 1), end);
      } else {
        fit(top, end);
      }
    };
    // The native caret can have zero width while text is selected.
    if (avoid.height() > 0) {
      freeSpace(bounds.top(), qMin(avoid.top(), bounds.bottom() + 1));
      freeSpace(qMax(bounds.top(), avoid.bottom() + 1), bounds.bottom() + 1);
    } else {
      freeSpace(bounds.top(), bounds.bottom() + 1);
    }
    return best;
  }

  void restoreTrackLimit() const {
    if (auto *layout = readLayout())
      setTrackLimit(layout->trackLimit());
    else
      setTrackLimit(document()->size().toSize().height()-area().viewport()->height());
  }
  QTextCursor wholeSelection() const {
    auto result = cursor();
    result.select(QTextCursor::Document);
    return result;
  }
  void cancelZoom() const {
    ++zoomStep;
    ++canvasStep;
    zoomAnchor.reset();
  }
  void scrollAcross(int value) const {
    cancelZoom();
    area().horizontalScrollBar()->setValue(value);
  }
  int canvasInset() const { return inset; }
  void setCanvasInset(int left) {
    if (inset == left) return;
    ++canvasStep;
    inset = qMax(0, left);
  }
  void settleCanvas(int previous) {
    if (previous == inset) return;
    // Qt may publish a larger horizontal range after native reflow.
    // Never let that correction race a later zoom, pan or document change.
    const auto ticket = ++canvasStep;
    const int x = inset + (validZoomAnchor() ? zoomAnchor->pan.value_or(0) : 0);
    setHorizontalOffset(x);
    QTimer::singleShot(0, &observer, [this, ticket, x] {
      if (ticket == canvasStep && body) setHorizontalOffset(x);
    });
  }
  quint64 beginZoom(QPoint origin) const {
    ++canvasStep;
    const auto ticket = ++zoomStep;
    if (!sameZoomAnchor()) {
      const auto edge = hit(origin);
      const auto box = lineBox(edge).bounds;
      zoomAnchor.reset();
      if (box.height() > 0) {
        ZoomAnchor anchor{edge, box, offset().y() == 0, {}};
        if (!followsGlyphX()) anchor.pan = offset().x() - inset;
        zoomAnchor = std::move(anchor);
      }
    }
    return ticket;
  }
  template<class Apply> bool zoomWindow(QPoint origin, Apply apply) const {
    if (validZoomAnchor()) {
      const auto a = *zoomAnchor;
      return apply(a.cursor, a.original.top(), a.atTop, a.original.height());
    }
    const auto edge = hit(origin);
    const auto top = lineTop(edge);
    return top && apply(edge, *top, offset().y() == 0, 0.);
  }
  template<class Host> bool restoreZoom(Host &host, quint64 ticket) const {
    static_assert(std::is_base_of_v<CursorHost, Host>);
    if (&host.viewpoint() != this || ticket != zoomStep || !validZoomAnchor())
      return false;
    const auto a = *zoomAnchor;
    if (a.atTop) {
      scrollTo(0);
    } else if constexpr (std::is_base_of_v<QPlainTextEdit, Host>) {
      alignSource(a.cursor, false);
    } else {
      const auto box = lineBox(a.cursor).bounds;
      if (box.height() <= 0) return false;
      host.alignToViewportTop(a.cursor, a.top(box.height()));
    }
    // Pinning the row can change both the canvas and the scrollbar range.
    // Use the *new* geometry and apply an absolute target, never an
    // accumulated delta from a glyph which may have changed visual lines.
    if (ticket != zoomStep || a.cursor.document() != document()) return false;
    if (a.pan) {
      setHorizontalOffset(inset + *a.pan);
    } else {
      const auto box = lineBox(a.cursor).bounds;
      if (box.height() <= 0) return false;
      setHorizontalOffset(qRound(offset().x() + box.left() - a.original.left()));
    }
    return true;
  }
  void scrollBy(QAbstractSlider::SliderAction action) const {
    auto *bar = area().verticalScrollBar();
    if (action == QAbstractSlider::SliderPageStepAdd || action == QAbstractSlider::SliderPageStepSub)
      scrollTo(bar->value() + (action == QAbstractSlider::SliderPageStepAdd ? 1 : -1)*bar->pageStep());
    else
      bar->triggerAction(action);
  }
  // Only the logical row index may resolve a block fence. The highlighter
  // can still be asleep on an unseen row. Never visit preceding blocks to
  // warm it up or infer a boundary from an inline backtick span.
  using FenceLookup = std::function<std::optional<RawCode::FenceRange>(const QTextBlock &)>;
  FenceLookup lookupSourceFence;
  std::optional<RawCode::FenceRange> sourceFence(const QTextBlock &block) const {
    if (!source || !lookupSourceFence || !block.isValid() || block.document() != document()) return {};
    return lookupSourceFence(block);
  }
  std::function<void(BlockRange)> prepareSourceRows;
  std::function<void(BlockRange, const std::function<void()> &)> measureSourceRows;
  template<class Measure> void withSourceRows(BlockRange range, Measure measure) const {
    if (measureSourceRows && range.first < range.end) measureSourceRows(range, measure);
    else measure();
  }
  // A wrapped body row may begin in the middle of a long source
  // line. Once the source row is installed, align its column as well.
  void alignReadingColumn(const QTextCursor &target, int x) const {
    if (!followsGlyphX() || target.isNull() || target.document()!=document()) return;
    const auto edge=caret(target);
    if (edge.height()<=0 || edge.bottom()<0 || edge.top()>=area().viewport()->height()) return;
    const qint64 column=qint64(offset().x())+edge.left();
    // Keep structural prefixes visible when the character already fits.
    const qint64 wanted=column<area().viewport()->width() ? 0 : column-x;
    setHorizontalOffset(int(qBound(qint64(0),wanted,qint64(area().horizontalScrollBar()->maximum()))));
  }
  void alignSource(const QTextCursor &target, bool center) const {
    if (!source || target.isNull() || target.document() != document()) return;
    const auto block = target.block();
    const auto *grid=dynamic_cast<const MonoMetrics::SourceLayout *>(document()->documentLayout());
    const qreal pitch=grid ? grid->rowPitch() : source->fontMetrics().height();
    const int rows = qMax(1, qCeil(source->viewport()->height()/qMax(1.,pitch)));
    const BlockRange range{qMax(0, block.blockNumber() - (center ? rows : 0)), block.blockNumber()+1};
    auto top = block;
    int row = 0;
    {
      const auto hold = keepTrack();
      // Even a top anchor can be inside a wrapped line. Resolve its
      // script fonts before Qt maps the saved character to a visual row.
      if (prepareSourceRows) prepareSourceRows(range);
      // The Markdown host paints wrapped lists with a narrower continuation
      // line. Measure exactly those lines, including neighbours above a
      // distant target. Qt's scroll value still counts the *native* lines.
      withSourceRows(range, [&] {
        auto *layout = document()->documentLayout();
        layout->blockBoundingRect(block);
        if (!block.layout()->lineCount()) return;
        row = qMax(0, block.layout()->lineForTextPosition(target.positionInBlock()).lineNumber());
        // Resize restores a wrapped visual line, not always the block start.
        if (!center) return;
        qreal remaining = (source->viewport()->height() - (grid ? pitch : block.layout()->lineAt(row).height())) / 2.;
        while (remaining > 0) {
          auto previous = top;
          int index = row - 1;
          if (index < 0) {
            if (top.blockNumber() <= range.first) break;
            previous = top.previous();
            if (!previous.isValid() || !previous.isVisible()) break;
            layout->blockBoundingRect(previous);
            index = previous.layout()->lineCount() - 1;
            if (index < 0) break;
          }
          const qreal height = qMax(1., grid ? pitch : previous.layout()->lineAt(index).height());
          if (remaining < height / 2.) break;
          remaining -= height;
          top = previous;
          row = index;
        }
      });
      row = qMin(row, qMax(0, top.lineCount()-1));
    }
    scrollTo(top.firstLineNumber() + row);
    auto *bar = area().horizontalScrollBar();
    if (center && bar->maximum() > bar->minimum())
      scrollAcross(bar->value()+caret(target).center().x()-area().viewport()->width()/2);
  }
  // Only a private, already bounded leaf may be laid out on demand.
  // maximumWidth() on its disabled layout would silently return zero.
  QList<int> naturalColumns(QTextTable *table, int sourceFirst, const QSet<int> &pendingBlocks) {
    auto *doc = table->document();
    const bool projected = doc != document();
    if (projected && sourceFirst < 0) return {};
    if (!projected && windowed()) {
      const auto leased = visibleBlocks();
      if (!leased.contains(table->firstCursorPosition().blockNumber()) ||
          !leased.contains(table->lastCursorPosition().blockNumber()))
        return {};
    }
    if (LayoutTrace::current) LayoutTrace::current->measuredTableRows += table->rows();
    const bool temporarilyEnabled = projected && !doc->isLayoutEnabled();
    if (temporarilyEnabled) doc->setLayoutEnabled(true);
    const int padding = qCeil(2 * table->format().cellPadding()) + 3;
    QList<int> widths(table->columns(), qMax(20, padding + 8));
    auto *layout = table->document()->documentLayout();
    layout->frameBoundingRect(table);
    for (int r = 0; r < table->rows(); ++r) {
      for (int c = 0; c < table->columns(); ++c) {
        const auto cell = table->cellAt(r, c);
        if (cell.column() != c || cell.row() != r)
          continue;
        const int last = cell.lastCursorPosition().position();
        for (auto b = cell.firstCursorPosition().block(); b.isValid() && b.position() <= last; b = b.next()) {
          if (pendingBlocks.contains(b.blockNumber())) continue;
          layout->blockBoundingRect(b);
          const int needed = qCeil(naturalCellWidth(b)) + padding;
          for (int i = c; i < c + cell.columnSpan(); ++i)
            widths[i] = qMax(widths[i], qCeil(double(needed) / cell.columnSpan()));
        }
      }
    }
    if (temporarilyEnabled) doc->setLayoutEnabled(false);
    return mergeColumns(table, sourceFirst, std::move(widths), &Columns::natural);
  }
  QList<int> objectColumns(QTextTable *table, int sourceFirst, QList<int> minima) {
    return mergeColumns(table, sourceFirst, std::move(minima), &Columns::objects);
  }
private:
  QList<int> mergeColumns(QTextTable *table, int sourceFirst, QList<int> widths, QList<int> Columns::*field) {
    if (table->document() == document() || sourceFirst < 0 || widths.isEmpty()) return widths;
    const int row = sourceFirst + table->firstCursorPosition().blockNumber();
    const auto first = document()->findBlockByNumber(row);
    if (!first.isValid()) return widths;
    const auto *original = QTextCursor(first).currentTable();
    if (!original || original->columns() != table->columns()) return widths;
    return mergeColumns(original->objectIndex(), std::move(widths), field);
  }
  QList<int> mergeColumns(int key, QList<int> widths, QList<int> Columns::*field) {
    auto *record = tableAdvances.object(key);
    if (!record) {
      record = new Columns;
      tableAdvances.insert(key, record);
    }
    auto &prior = record->*field;
    if (prior.size() != widths.size()) {
      prior = widths;
      return widths;
    }
    bool grew = false;
    for (int i = 0; i < widths.size(); ++i) {
      grew |= widths[i] > prior.at(i);
      widths[i] = qMax(widths[i], prior.at(i));
    }
    if (grew) {
      prior = widths;
      ++columnEpoch;
    }
    return widths;
  }
public:
  // Only multi-slice tables have off-screen evidence. Persist numeric
  // measurements, never document-local object indices or cell contents.
  QJsonArray learnedColumns() const {
    QJsonArray grids;
    if (!windowed()) return grids;
    auto encode = [](const QList<int> &widths) {
      QJsonArray result;
      for (int width : widths) result.append(width);
      return result;
    };
    for (int key : tableAdvances.keys()) {
      const auto *table = qobject_cast<QTextTable *>(document()->object(key));
      if (!table || table->rows() <= maxRunRows) continue;
      const auto *record = tableAdvances.object(key);
      grids.append(QJsonArray{table->firstCursorPosition().blockNumber(), table->rows(), table->columns(),
                              encode(record->natural), encode(record->objects)});
    }
    return grids;
  }
  void restoreColumns(const QJsonArray &grids) {
    if (!windowed() || grids.size() > tableAdvances.maxCost()) return;
    const auto epoch = columnEpoch;
    for (const auto &item : grids) {
      const auto grid = item.toArray();
      if (grid.size() != 5) continue;
      const int first = grid.at(0).toInt(-1);
      if (first < 0 || first >= document()->blockCount()) continue;
      const auto *table = QTextCursor(document()->findBlockByNumber(first)).currentTable();
      if (!table || table->firstCursorPosition().blockNumber() != first ||
          table->rows() != grid.at(1).toInt() || table->columns() != grid.at(2).toInt()) continue;
      auto restore = [&](const QJsonArray &values, QList<int> Columns::*field) {
        if (values.size() != table->columns()) return;
        QList<int> widths;
        for (const auto &value : values) {
          const int width = value.toInt(-1);
          if (width < 0 || width > QWIDGETSIZE_MAX / table->columns()) return;
          widths.append(width);
        }
        mergeColumns(table->objectIndex(), std::move(widths), field);
      };
      restore(grid.at(3).toArray(), &Columns::natural);
      restore(grid.at(4).toArray(), &Columns::objects);
    }
    if (columnEpoch != epoch) reproject();
  }
  void styleWindow(FlowStyle style) {
    if (columnZoom != style.factor || columnDpi != style.logicalDpi || columnRatio != style.deviceRatio ||
        columnFullHeight != style.fullHeightInline ||
        columnFitImages != style.fitImages || columnFitTables != style.fitTables || columnFont != document()->defaultFont()) {
      tableAdvances.clear();
      columnFont = document()->defaultFont();
      columnFullHeight = style.fullHeightInline;
      columnFitImages = style.fitImages;
      columnFitTables = style.fitTables;
      columnZoom = style.factor;
      columnDpi = style.logicalDpi;
      columnRatio = style.deviceRatio;
    }
    style.columnEpoch = [this] { return columnEpoch; };
    if (auto *layout = readLayout())
      layout->setStyle(std::move(style));
  }
  bool prepareMotion(int position, int direction, bool page) {
    return moveWindow([&](ViewportLayout &layout, QSize size) {
      return layout.prepareMotion(size, position, direction, page);
    });
  }
  // Display metrics are distinct from the authored font. A passive query
  // never materializes a missing row to answer a formatting question.
  QFont displayFont() const {
    if (auto *layout = readLayout()) return layout->displayFont();
    return document()->defaultFont();
  }
  double displayZoom() const {
    if (auto *layout = readLayout()) return layout->displayZoom();
    return ZoomMeta::factor(document());
  }
  QTextCharFormat displayFormat(const QTextCursor &c) const {
    if (c.isNull() || c.document() != document()) return {};
    if (auto *layout = readLayout())
      return layout->displayFormat(c.hasSelection() ? c.selectionEnd()-1 : c.position());
    return c.charFormat();
  }
  bool pin(int position, qreal screenY, int track = -1, qreal previousHeight = 0) {
    return moveWindow([&](ViewportLayout &layout, QSize size) {
      return layout.pin(size, position, screenY, track, previousHeight);
    });
  }
  bool alreadyPlaced(const QTextCursor &cursor, qreal y) const {
    const auto *layout = readLayout();
    return layout && layout->scroll() == offset().y() &&
           layout->alreadyPlaced(area().viewport()->size(), cursor, y);
  }
  bool scrollLineTo(int position, qreal y) {
    return moveWindow([&](ViewportLayout &layout, QSize size) {
      return layout.scrollLineTo(size, position, y);
    });
  }
  bool seek(int y) {
    const bool atEnd = y > 0 && y == area().verticalScrollBar()->maximum();
    return moveWindow([&](ViewportLayout &layout, QSize size) { return layout.seek(size, y, atEnd); });
  }
  // The native event handler computes speed, acceleration, orientation
  // and any fractional remainder. Only its actual track movement may
  // translate the displayed frame. All navigation keeps its usual seek.
  [[nodiscard]] auto wheelScope() { return QScopedValueRollback<bool>(wheelActive,true); }
  bool followTrack(int dy) {
    const auto *bar=area().verticalScrollBar();
    if (ScrollGuard::relative(wheelActive,bar->isSliderDown(),dy,area().viewport()->height()))
      return moveWindow([&](ViewportLayout &layout,QSize size){ return layout.shift(size,-dy); });
    return seek(bar->value());
  }
  qsizetype pixelBytes() const { return pixels.bytes(); }
  void releasePixels() { pixels.clear(); }

  void drawReadings(QPainter &painter, const Frame &frame) const {
    if (!current(frame)) return;
    if (auto *layout = readLayout())
      layout->drawReadings(painter, frame.clip());
    else if (body)
      Ruby::draw(painter, body->document(), frame.clip(), frame.blocks.first, frame.blocks.end);
  }
  // Remember the only blocks that can carry our additional layout formats.
  // On structural changes indices can shift, so rebuild once by walking Qt.
  void trackSpacing(int block) { decorated.insert(block); }
  template<class Clear> bool clearSpacing(Clear clear) {
    const auto *doc = document();
    bool changed = false;
    if (doc != decoratedDoc || decoratedCount != doc->blockCount()) {
      for (auto b = doc->begin(); b.isValid(); b = b.next())
        changed |= clear(b);
    } else {
      for (int n : std::as_const(decorated))
        changed |= clear(doc->findBlockByNumber(n));
    }
    decoratedDoc = doc;
    decoratedCount = doc->blockCount();
    decorated.clear();
    return changed;
  }
  void blocksChanged() { decoratedCount = -1; }
  // A native caret is an integer damage box. Never reconstruct a glyph
  // origin by subtracting a fractional line advance from that box.
  QPointF blockOrigin(const QTextBlock &b) const {
    if (source) return sourceOrigin(b);
    return document()->documentLayout()->blockBoundingRect(b).topLeft() - offset();
  }
  LineBox lineBox(const QTextCursor &c, int length = 0) const {
    if (c.isNull() || c.document() != document()) return {};
    const auto b = c.block();
    LineBox result;
    if (auto *layout = readLayout()) {
      result = layout->lineBox(b.blockNumber(), c.positionInBlock(), length);
      result.bounds.translate(-offset().x(), layout->scroll() - offset().y());
    } else {
      result = LineBox::at(b.layout(), blockOrigin(b), c.positionInBlock(), length);
    }
    if (body && result.number >= 0 && Markdown::verbatim(b)) {
      const auto f = displayBlockFormat(b);
      const auto ascent = f.intProperty(LayoutMeta::CodeAscent);
      if (ascent > 0) {
        result.bounds.translate(0, result.ascent-ascent);
        result.bounds.setHeight(f.lineHeight());
        result.ascent = ascent;
      }
    }
    return result;
  }
  std::optional<qreal> lineTop(const QTextCursor &c) const {
    const auto line = lineBox(c);
    if (line.number < 0) return {};
    return line.bounds.top();
  }
  QPoint offset() const {
    const auto *x = area().horizontalScrollBar();
    return {area().isRightToLeft() ? x->maximum()-x->value() : x->value(),
            area().verticalScrollBar()->value()};
  }
  // Qt's native control and IME continue to share its exact layout. No
  // estimated coordinate is ever passed through to native hit testing.
  QTextCursor hit(QPoint point) const {
    if (sourceHit) return sourceHit(point);
    return body ? body->cursorForPosition(point) : source->cursorForPosition(point);
  }
  // Resolve the y coordinate before the x coordinate. At a soft wrap
  // the trailing stop and the next leading stop share a logical offset.
  // lineForTextPosition() alone cannot identify which was clicked.
  struct EdgeHit {
    QPoint point;
    int position=-1;
    bool upstream=false;
  };
  EdgeHit visualEdge(QPoint point) const {
    EdgeHit result{point};
    const auto target=hit(point);
    if (target.isNull() || !area().viewport()->rect().contains(point)) return result;
    const auto block=target.block();
    if (!block.isValid() || block.textDirection()==Qt::RightToLeft) return result;
    const int number=block.blockNumber();
    auto resolve=[&] {
      const auto origin=blockOrigin(block);
      const auto local=QPointF(point)-origin;
      const auto *layout=ViewportLayout::visualLines(block);
      if (!layout || !layout->preeditAreaText().isEmpty()) return;
      for (int i=0;i<layout->lineCount();++i) {
        const auto line=layout->lineAt(i);
        const auto bottom=i+1<layout->lineCount() ? layout->lineAt(i+1).y() : line.y()+line.height();
        if (local.y()<line.y() || local.y()>=bottom) continue;
        const int first=line.textStart();
        const int end=qMin(first+line.textLength(),block.length()-1);
        if (first>=end) return;
        const auto left=line.cursorToX(first), right=line.cursorToX(end);
        if (right<=left) return;
        if (local.x()<=left) {
          result={QPoint(qCeil(origin.x()+left),point.y()),block.position()+first,false};
        } else {
          const int previous=layout->previousCursorPosition(end);
          if (previous<first || previous>=end) return;
          const auto last=line.cursorToX(previous);
          if (local.x()<(last+right)*.5 || right<=last) return;
          const int x=qMax(qFloor(origin.x()+last)+1,qCeil(origin.x()+right)-1);
          result={QPoint(qMin(point.x(),x),point.y()),block.position()+end,
                  i+1<layout->lineCount() && layout->lineAt(i+1).textStart()==end};
        }
        return;
      }
    };
    if (source) withSourceRows({number,number+1},resolve);
    else resolve();
    return result;
  }
  QRect wrapEndCaretRect(const QTextCursor &cursor, int width) const {
    if (!document() || cursor.isNull() || cursor.document() != document() || cursor.hasSelection())
      return {};
    const auto block = cursor.block();
    const auto *layout = ViewportLayout::visualLines(block);
    if (!layout || layout->lineCount() < 2 || !layout->preeditAreaText().isEmpty())
      return {};
    const int pos = cursor.positionInBlock();
    auto line = layout->lineForTextPosition(pos);
    if (!line.isValid())
      return {};
    int row = -1;
    if (line.textStart() == pos && line.lineNumber() > 0)
      row = line.lineNumber() - 1;
    else if (line.textStart() + line.textLength() == pos &&
             line.lineNumber() + 1 < layout->lineCount() &&
             layout->lineAt(line.lineNumber() + 1).textStart() == pos)
      row = line.lineNumber();
    if (row < 0 || row + 1 >= layout->lineCount())
      return {};
    const auto previous = layout->lineAt(row);
    const int start = previous.textStart();
    const int end = start + previous.textLength();
    if (end != pos || end <= start || layout->lineAt(row + 1).textStart() != pos)
      return {};
    QTextCursor last(block);
    const int prior=layout->previousCursorPosition(end);
    if (prior<start || prior>=end) return {};
    last.setPosition(block.position()+prior);
    QRect rect = caret(last);
    const qreal advance = previous.cursorToX(end) - previous.cursorToX(prior);
    if (advance <= 0)
      return {};
    return QRect(qRound(blockOrigin(block).x() + previous.cursorToX(end)), rect.top(), qMax(1, width), rect.height());
  }
  // ExactHit resolves the character under either half of a glyph. A
  // nearest-caret hit on its right half would select the following word.
  int characterAt(QPoint point) const {
    if (!body || !area().viewport()->rect().contains(point)) return -1;
    return document()->documentLayout()->hitTest(point + offset(), Qt::ExactHit);
  }
  // Qt can place the closing paragraph beside the final cell, at
  // x=frame.width()+margin. Use the published grid for both the caret
  // and the mouse target. An occupied paragraph owns its normal layout.
  QRect tableStop(const QTextCursor &c, QRect native) const {
    if (!body || native.isEmpty() || c.block().length()!=1 || c.currentTable()) return {};
    const auto previous=c.block().previous();
    auto *table=previous.isValid() ? QTextCursor(previous).currentTable() : nullptr;
    if (!table || table->lastPosition()+1!=c.position()) return {};
    const auto geometry=tableGeometry(table);
    const auto grid=geometry.gridRect();
    if (grid.isEmpty()) return {};
    const auto format=displayBlockFormat(c.block());
    const auto gap=qMax(0.,geometry.format.bottomMargin()-TableGeometry::tailHeight(document()));
    native.moveLeft(qRound(format.leftMargin()+format.textIndent())-offset().x());
    native.moveTop(qRound(grid.bottom()+TableGeometry::rim+gap));
    return native;
  }
  QRect caret(const QTextCursor &c) const {
    if (c.isNull() || c.document() != document())
      return {};
    if (auto *layout = readLayout(); layout && !layout->blocks().contains(c.blockNumber()))
      return {};
    if (sourceCaret) return sourceCaret(c);
    auto rect = body ? body->cursorRect(c) : source->cursorRect(c);
    if (auto stop=tableStop(c,rect); !stop.isEmpty()) return stop;
    if (body && Markdown::verbatim(c.block()) && rect.height()>0) {
      const auto box = lineBox(c);
      if (box.number >= 0) {
        rect.moveTop(qRound(box.bounds.top()));
        rect.setHeight(qRound(box.bounds.height()));
      }
    }
    return rect;
  }
  QTextCursor cursor() const { return body ? body->textCursor() : source->textCursor(); }
  Logical::Selection selection() const { return Logical::Selection(cursor()); }
  BlockRange visibleBlocks() const {
    if (auto *layout = readLayout())
      return layout->blocks();
    const auto viewport = area().viewport()->rect();
    // A fuzzy hit above the first line can report the last block in Qt's
    // partially wrapped chunk. The document origin is unambiguous.
    auto first = area().verticalScrollBar()->value() == 0 ? document()->begin()
                                                          : hit(viewport.topLeft()).block();
    auto last = hit(viewport.bottomRight()).block();
    if (!first.isValid() || !last.isValid())
      return {};
    // Table cells are not vertically ordered. Include all columns of
    // intersected frames, then reject offscreen cells by their exact boxes.
    if (body) {
      if (auto *table = outerTable(first))
        first = table->firstCursorPosition().block();
      if (auto *table = outerTable(last))
        last = table->lastCursorPosition().block();
    }
    if (first.blockNumber() > last.blockNumber()) {
      // A pending rewrap may still have a stale hit at one edge. Walk back
      // from the lower hit only until the viewport is covered.
      first = last;
      while (first.previous().isValid() && caret(QTextCursor(first)).top() > 0)
        first = first.previous();
    }
    return {first.blockNumber(), last.blockNumber()+1};
  }
  // 列边界命中和拖动必须取自同一个已发布的可见表格。逻辑表格保留
  // 作者的百分比/自动列宽，不能把它们当作像素，也不能为命中预排屏外行。
  TableGeometry tableGeometry(QTextTable *table) const {
    if (!body || !table || table->document() != document() || publishing()) return {};
    TableGeometry grid;
    if (const auto *layout = readLayout()) {
      grid.frame = layout->tableBounds(table, &grid);
    } else {
      grid.frame = document()->documentLayout()->frameBoundingRect(table);
      grid.read(table);
    }
    if (grid.frame.isEmpty() || grid.columns.size() != table->columns() ||
        grid.columns.contains(0)) return {};
    grid.frame.translate(-offset());
    return grid;
  }
  QList<QTextTable *> visibleTables() const {
    const auto span = visibleBlocks();
    QList<QTextTable *> tables;
    for (auto b = document()->findBlockByNumber(span.first);
         b.isValid() && b.blockNumber() < span.end;) {
      if (auto *table = outerTable(b)) {
        tables.append(table);
        b = table->lastCursorPosition().block().next();
      } else {
        b = b.next();
      }
    }
    return tables;
  }
private:
  bool matches(const Frame &frame) const {
    if (!matches() || frame.offset != offset()) return false;
    const auto c = cursor();
    const auto *layout = readLayout();
    const bool selection = frame.selection.anchor == c.anchor() && frame.selection.focus == c.position();
    return RenderKernel::sameView(selection, layout != nullptr, layout &&
        RenderKernel::projected(layout->current(),layout->updating(),layout->scroll()==frame.offset.y(),
                                frame.data->geometry==layout->frameGeneration()));
  }
public:
  bool current(const Frame &frame) const {
    // Even a geometry read can invalidate resident. Keep a value across
    // that call and validate its identity again after the last Qt query.
    if (!resident || frame.data != resident->data) return false;
    const Frame pinned = frame;
    return matches(pinned) && resident && pinned.data == resident->data;
  }
  // The returned value has no QTextBlock, cursor, document or neighbour API.
  std::optional<Render> read(const Frame &frame, int number) const {
    if (!current(frame) || !frame.row(number))
      return std::nullopt;
    const auto b = document()->findBlockByNumber(number);
    if (!b.isValid()) return std::nullopt;
    const auto text = b.text();
    QList<Render::Object> objects;
    if (text.contains(QChar::ObjectReplacementCharacter)) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto fragment = it.fragment();
        auto format = fragment.charFormat();
        if (!format.isImageFormat()) continue;
        if (const auto *layout = readLayout())
          format = layout->displayFormat(fragment.position());
        if (format.isImageFormat())
          objects.append({fragment.position(), fragment.length(), imageSnapshot(format)});
      }
    }
    return Render(text, std::move(objects));
  }
  // A passive query returns the document-space extent of the enclosing
  // structural leaf. Even a table row span never grants text or glyphs.
  std::optional<Band> estimate(int block) const {
    const auto *layout = readLayout();
    if (!layout || !layout->current() || layout->updating()) return {};
    const auto extent = layout->estimate(block);
    if (extent.bottom <= extent.top) return {};
    return extent;
  }
  Precision precision(int block) const {
    if (block < 0 || block >= count || !matches())
      return Precision::Estimate;
    if (resident && current(*resident) && resident->row(block))
      return Precision::Visible;
    return measured.contains(block) ? Precision::Geometry : Precision::Estimate;
  }
private:
  // QTextFormat can carry arbitrary QVariant payloads, including a live
  // QObject or cursor. Decode just the values used by the image overlay.
  static QTextImageFormat imageSnapshot(const QTextCharFormat &format) {
    const auto image = format.toImageFormat();
    QTextImageFormat result;
    result.setName(image.name());
    result.setWidth(image.width());
    result.setHeight(image.height());
    if (FormulaMeta::isFormula(format)) {
      if (format.foreground().style() != Qt::NoBrush)
        result.setForeground(format.foreground().color());
      result.setProperty(FormulaMeta::Source, format.stringProperty(FormulaMeta::Source));
      if (format.hasProperty(FormulaMeta::Expanded))
        result.setProperty(FormulaMeta::Expanded, format.stringProperty(FormulaMeta::Expanded));
      result.setProperty(FormulaMeta::Display, format.boolProperty(FormulaMeta::Display));
      for (const int key : {FormulaMeta::FontSize, FormulaMeta::HeightAt10, FormulaMeta::DescentFraction,
                            FormulaMeta::InlinePadTop, FormulaMeta::InlinePadBottom})
        if (format.hasProperty(key))
          result.setProperty(key, format.doubleProperty(key));
    }
    return result;
  }
  void collectDecorations(Frame::Data &frame, const QTextBlock &block, const QRectF &box) const {
    const auto *layout=ViewportLayout::visualLines(block);
    if (!layout) return;
    HighlightBands::collect(frame.highlights,block,layout,box,frame.viewport.translated(frame.offset));
    const auto preedit=MonoMetrics::Preedit::of(layout);
    QVector<TextDecoration::Segment> segments;
    using Kind=TextDecoration::Kind;
    for (const auto &range : layout->formats()) {
      if (!range.format.hasProperty(TextDecoration::Ink)) continue;
      int from = range.start;
      const int end = from+range.length;
      const auto initial = layout->lineForTextPosition(from);
      if (!initial.isValid()) continue;
      auto color = range.format.property(TextDecoration::Ink).value<QColor>();
      if (!color.isValid()) color = area().palette().text().color();
      const auto underInk = range.format.underlineColor().isValid() ? range.format.underlineColor() : color;
      for (int i = initial.lineNumber(); i < layout->lineCount() && from < end; ++i) {
        const auto line = layout->lineAt(i);
        const int to = qMin(end, line.textStart()+line.textLength());
        if (to <= from) continue;
        auto append = [&](Kind kind,const QRectF &rect,TextDecoration::Stroke stroke,QColor ink) {
          if (rect.width()>0) segments.append({i,kind,rect.left(),rect.right(),stroke,ink});
        };
        // A formula occupies a real advance but contributes no glyph run.
        // Join its exact cursor edges to the neighboring text before painting.
        const int logical=preedit.logical(from);
        if (logical<0) { from=to; continue; }
        if (block.document()->characterAt(block.position()+logical) == QChar::ObjectReplacementCharacter) {
          QTextCursor at(block);
          at.setPosition(block.position()+logical);
          const auto object = lineBox(at, to-from);
          at.setPosition(at.position()+1, QTextCursor::KeepAnchor);
          const auto image = displayFormat(at).toImageFormat();
          if (object.number >= 0 && FormulaMeta::isFormula(image)) {
            const auto rect = object.bounds.translated(frame.offset);
            const auto stroke = TextDecoration::formulaStroke(block, line, from, image, displayFont(),
                                                             rect.top(), object.ascent, dpr, preedit);
            append(Kind::Under, rect, stroke, underInk);
          }
          from = to;
          continue;
        }
        // Glyph positions include fallback fonts, visual bidi order and
        // justified advances. Keep fractions until the rasterizer runs.
        const auto runs = line.glyphRuns(from, to-from);
        for (const auto &run : runs) {
          const auto raw = run.rawFont();
          const auto rect = run.boundingRect().translated(box.topLeft());
          if (!raw.isValid() || rect.width() <= 0) continue;
          const auto em = range.format.hasProperty(TextDecoration::Em)
              ? range.format.doubleProperty(TextDecoration::Em) : raw.pixelSize();
          if (!(em > 0) || !std::isfinite(em)) continue;
          const auto positions = run.positions();
          const qreal baseline = positions.isEmpty() ? line.y()+line.ascent() : positions.first().y();
          const auto base = box.top()+baseline;
          const auto rule = TextDecoration::stroke(base, em, dpr);
          if (range.format.hasProperty(QTextFormat::TextUnderlineStyle))
            append(Kind::Under, rect, rule, underInk);
          if (range.format.hasProperty(QTextFormat::FontStrikeOut))
            append(Kind::Strike, rect, {base-em/3, rule.weight}, color);
          if (range.format.hasProperty(QTextFormat::FontOverline))
            append(Kind::Over, rect, {base-em*.9, rule.weight}, color);
        }
        from = to;
      }
    }
    TextDecoration::publish(segments,layout,frame.decorations);
  }
  struct RowGeometry { QRectF bounds, first, ink; };
  static RowGeometry rowGeometry(const QTextBlock &b,QRectF rect,int pitch) {
    const auto *lines=ViewportLayout::visualLines(b);
    const int count=lines ? lines->lineCount() : 0;
    const auto rows=RenderKernel::displayedLines(count,b.length()==1,rect.height()>0);
    if (RenderKernel::usePitch(pitch>0,rows)) rect.setHeight(qreal(pitch)*rows);
    // Width of visible text is allowed to vanish. Placement and
    // paragraph decorations still own the measured paragraph box.
    auto first=count ? lines->lineAt(0).rect().translated(rect.topLeft()) : rect;
    if (pitch>0 && rows) {
      first.moveTop(rect.top());
      first.setHeight(pitch);
    }
    const auto glyphs=count ? lines->boundingRect().translated(rect.topLeft()) : QRectF{};
    const auto ink=RenderKernel::useGlyphBox(glyphs.width()>0,glyphs.height()>0) ? glyphs : rect;
    return {rect,first,ink};
  }
  void collectBodyRows(Frame::Data &frame) {
    const QRectF clip = frame.viewport.translated(frame.offset);
    const auto *doc = document();
    QRectF previousInk;
    int previousRow = -2;
    for (auto b = doc->findBlockByNumber(frame.blocks.first);
         b.isValid() && b.blockNumber() < frame.blocks.end; b = b.next()) {
      const int n = b.blockNumber();
      if (!b.isVisible())
        continue;
      const auto measuredBox=doc->documentLayout()->blockBoundingRect(b);
      const bool mono = Markdown::verbatim(b);
      const int pitch = mono ? rowStep(b) : 0;
      const auto geometry=rowGeometry(b,measuredBox,pitch);
      const auto rect=geometry.bounds;
      if (!Band{rect.top(), rect.bottom()}.intersects({clip.top(), clip.bottom()}))
        continue;
      frame.rows.append({n,rect,rect.topLeft(),geometry.first});
      collectDecorations(frame, b, rect);
      // Code joins are frame data. Only inspect the neighbouring block's
      // semantic identity at an edge, never request its offscreen layout.
      if (mono) {
        const auto brush = displayBlockFormat(b).background();
        if (brush.style() != Qt::NoBrush) {
          auto ink=geometry.ink;
          // Native block backgrounds cover glyphs only. Include the
          // leading of the first and last row, even for a one-line block.
          if (pitch > 0) {
            ink.setTop(rect.top());
            ink.setHeight(rect.height());
            frame.codeShades.append({ink,brush});
          }
          const auto previous = b.previous();
          if (Markdown::sameVerbatim(previous, b) && displayBlockFormat(previous).background() == brush) {
            const bool adjacent = previousRow+1 == n;
            const auto left = adjacent ? qMax(ink.left(), previousInk.left()) : ink.left();
            const auto right = adjacent ? qMin(ink.right(), previousInk.right()) : ink.right();
            const auto top = adjacent ? previousInk.center().y() : qMax(clip.top(), rect.top());
            const QRectF join(left, top, right-left, ink.center().y()-top);
            if (join.isValid()) frame.codeShades.append({join, brush});
          }
          previousInk = ink;
          previousRow = n;
        }
      }
      if (!readLayout() && !b.textList() && !QTextCursor(b).currentTable())
        measured.insert(n, rect.height());
    }
    if (previousRow >= 0 && !frame.rows.isEmpty() && previousRow == frame.rows.constLast().number) {
      const auto b = doc->findBlockByNumber(previousRow);
      const auto brush = displayBlockFormat(b).background();
      if (Markdown::sameVerbatim(b, b.next()) && displayBlockFormat(b.next()).background() == brush) {
        const auto y = previousInk.center().y();
        const QRectF tail(previousInk.left(), y, previousInk.width(), clip.bottom()-y);
        if (tail.isValid()) frame.codeShades.append({tail, brush});
      }
    }
  }
  void collectSourceRows(Frame::Data &frame) const {
    const auto *doc = source->document();
    const auto *layout = doc->documentLayout();
    auto b = doc->findBlockByNumber(frame.blocks.first);
    // A native cursorRect walks from the top block for every request.
    // Anchor once, then use Qt's laid-out block heights in that same order.
    // The scrollbar counts lines, not pixels, and can start inside a wrap.
    bool walk = source->viewport()->isVisible() && !source->overwriteMode() &&
                b.isValid() && b.isVisible() && b == doc->findBlockByLineNumber(frame.offset.y());
    const int width = source->cursorWidth();
    QPoint caretOffset;
    QPointF origin;
    qreal y = 0;
    for (; b.isValid() && b.blockNumber() < frame.blocks.end; b = b.next()) {
      if (!b.isVisible()) continue;
      const auto box = layout->blockBoundingRect(b);
      if (frame.rows.isEmpty()) origin = sourceOrigin(b) + frame.offset;
      const auto *text = b.layout();
      // An IME may offset the caret within its preedit string. It must
      // never offset the layout or the rows following it.
      walk = walk && text->lineCount() && text->preeditAreaPosition() < 0;
      QRect native;
      if (walk) {
        const auto line = text->lineAt(0);
        // Qt rounds the complete caret rectangle before translating it
        // to viewport coordinates. Keep this rounding local to the caret.
        const auto rect = QRectF(box.x()+line.cursorToX(0), y+box.y()+line.y(),
                                 width, line.height()).toRect();
        if (frame.rows.isEmpty())
          caretOffset = caret(QTextCursor(b)).topLeft() - rect.topLeft();
        native = rect.translated(caretOffset);
      } else {
        native = caret(QTextCursor(b));
      }
      frame.rows.append({b.blockNumber(), native.translated(frame.offset), origin + QPointF(0, y)});
      y += box.height();
    }
  }
public:
  // Build privately. Never publish a partial frame or overwrite a newer
  // one if a Qt callback changed the viewport during measurement.
  Frame prepare() {
    revoke();
    auto snapshot = std::make_shared<Frame::Data>();
    preparing = snapshot;
    synchronize();
    auto &next = *snapshot;
    next.selection = selection().endpoints();
    if (auto *layout = readLayout()) next.geometry = layout->frameGeneration();
    next.offset = offset();
    next.viewport = area().viewport()->rect();
    next.blocks = visibleBlocks();
    if (source)
      withSourceRows(next.blocks, [&] { collectSourceRows(next); });
    else
      collectBodyRows(next);
    const Frame frame(std::move(snapshot));
    const auto ready = [&] {
      if (preparing.lock() != frame.data) return false;
      const bool unchanged = matches(frame);
      return RenderKernel::deliver((body || source) && bound == document(),
                                   preparing.lock() == frame.data,!resident.has_value(),unchanged);
    };
    if (ready()) {
      // Only inspect the published visual line. Asking for cursor x
      // positions would reshape the entire line for every inline object.
      const bool retained = pixels.retain([&](int block, int position) {
        if (preparing.lock() != frame.data || (!body && !source)) return false;
        const auto *row = frame.row(block);
        if (!row) return false;
        const auto b = document()->findBlockByNumber(block);
        if (!b.isValid() || position < 0 || position >= b.length() - 1) return false;
        const auto *layout=ViewportLayout::visualLines(b);
        if (!layout) return false;
        if (layout->preeditAreaPosition() >= 0 && position >= layout->preeditAreaPosition())
          position += int(qMin<qsizetype>(layout->preeditAreaText().size(),
                                           (std::numeric_limits<int>::max)()-position));
        const auto line = layout->lineForTextPosition(position);
        if (!line.isValid()) return true;
        const auto top = row->origin.y() + line.y();
        return top <= frame.clip().bottom() && top + line.height() >= frame.clip().top();
      },ready);
      if (retained) {
        preparing.reset();
        resident.emplace(frame);
      }
    }
    return frame;
  }
  template<class Body, class Overlays>
  void present(const Frame &frame, Body paintBody, Overlays paintOverlays) const {
    if (current(frame)) {
      if (auto *layout = readLayout())
        layout->paintWith(pixels, paintBody);
      else if (body)
        DocumentImages::paintWith(document(), &pixels, paintBody);
      else
        paintBody();
      if (current(frame)) {
        paintOverlays();
        // Either pass can synchronously revoke this frame. A partial
        // draw must never consume the last pending paint request.
        if (current(frame)) return;
      }
    }
    if (body || source) area().viewport()->update();
  }
};
static_assert(!std::is_constructible_v<Viewpoint, const QPlainTextEdit &>,
              "A plain-text host must supply its floating-point layout origin");
static_assert(!std::is_default_constructible_v<Viewpoint::Frame> &&
              std::is_copy_constructible_v<Viewpoint::Frame> &&
              !std::is_copy_assignable_v<Viewpoint::Frame> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().rows[0].number)), int> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().blocks.end)), int> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().codeShades[0].brush)), QBrush> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().decorations[0].ink)), QColor> &&
              !std::is_assignable_v<decltype((std::declval<Viewpoint::Frame &>().offset)), QPoint>,
              "Only Viewpoint can publish a frame and its immutable geometry");
// Qt 原语只能在此适配层调用。正文、源码、注音、公式各有自己的窗口，
// 共用同一套定位规则。子类可提供换行亲和性或延迟滚动，不能退回到
// 裸 QTextEdit / QPlainTextEdit。底层 Qt 控件内部发出的信号仍由宿主观察。
template<class Base> class ViewportControl : public ViewpointEdit<Base> {
  Viewpoint makeSurface() {
    if constexpr (std::is_base_of_v<QPlainTextEdit, Base>)
      // Retain the concrete host. Erasing Markdown to QPlainTextEdit here
      // would use unindented lines for hits on wrapped list continuations.
      return Viewpoint(*this, [this](const QTextBlock &b) {
                         return Base::blockBoundingGeometry(b).topLeft() + Base::contentOffset();
                       },
                       [this](int dy) { Base::scrollContentsBy(0, dy); },
                       [this](QPoint at) { return Base::cursorForPosition(at); },
                       [this](const QTextCursor &c) { return Base::cursorRect(c); });
    else
      return Viewpoint(*this);
  }
protected:
  Viewpoint surface = makeSurface();
  EditorInput::Composition compositionSelection;
  bool preeditDelivery = false;
  bool settlingPreedit = false;
  bool hasPreedit() const {
    const auto cursor=this->textCursor();
    const auto *layout=cursor.block().layout();
    return compositionSelection.active(cursor) || (layout && !layout->preeditAreaText().isEmpty());
  }
public:
  // Resolve a pending composition while its old caret and selection
  // still own it. A platform commit can deliver a real IME event
  // synchronously. Never insert the candidate string ourselves.
  void settlePreedit() {
    if (!TypingKernel::settle(settlingPreedit,hasPreedit())) return;
    QScopedValueRollback<bool> busy(settlingPreedit,true);
    const auto hold=surface.keepTrack();
    if (QGuiApplication::focusObject()==this) {
      auto *ime=QGuiApplication::inputMethod();
      ime->commit();
      if (TypingKernel::resetOwner(hasPreedit(),QGuiApplication::focusObject()==this)) ime->reset();
    }
    if (hasPreedit()) {
      QInputMethodEvent cancel;
      QCoreApplication::sendEvent(this,&cancel);
    }
  }
protected:
  bool event(QEvent *event) override {
    if (event->type()==QEvent::FocusAboutToChange || event->type()==QEvent::FocusOut) {
      const auto *focus=dynamic_cast<QFocusEvent *>(event);
      if (!focus || focus->reason()!=Qt::PopupFocusReason) settlePreedit();
    }
    return Base::event(event);
  }
  virtual void refreshCompositionFormats(const MonoMetrics::CompositionRows &) {}
  void inputMethodEvent(QInputMethodEvent *event) override {
    if (this->isReadOnly()) return event->ignore();
    const auto plan = EditorInput::inputPlan(inputCursor(),*event);
    if (!plan) return event->ignore();
    using Step = EditorInput::Composition::Step;
    auto cursor = this->textCursor();
    const MonoMetrics::CompositionRows affected(cursor,*event);
    const auto refresh = qScopeGuard([&] {
      if (!affected.active()) return;
      refreshCompositionFormats(affected);
      // Reinstalling display formats can invalidate the active line.
      // A press can arrive before the next paint needs that geometry.
      if constexpr (std::is_base_of_v<QPlainTextEdit,Base>) {
        const auto b=this->textCursor().block();
        if (b.isValid() && !b.layout()->lineCount())
          if (auto *layout=qobject_cast<QPlainTextDocumentLayout *>(this->document()->documentLayout()))
            layout->ensureBlockLayout(b);
      }
    });
    const bool writing = !event->commitString().isEmpty() || plan->erased();
    const auto preview=compositionSelection.preview(!writing && !event->preeditString().isEmpty());
    const auto step = compositionSelection.advance(cursor, writing, !event->preeditString().isEmpty());
    if (step==Step::Commit || step==Step::Cancel) {
      QInputMethodEvent clear;
      {
        QScopedValueRollback<bool> transient(preeditDelivery,true);
        Base::inputMethodEvent(step==Step::Cancel ? event : &clear);
      }
      setTextCursor(cursor);
      if (step==Step::Cancel) return;
    } else if (step==Step::Start) {
      setTextCursor(cursor);
    }
    QScopedValueRollback<bool> transient(preeditDelivery,!writing);
    Base::inputMethodEvent(event);
  }
  bool viewportEvent(QEvent *event) override {
    if (event->type()==QEvent::MouseButtonPress || event->type()==QEvent::MouseButtonDblClick) {
      const auto *mouse=static_cast<QMouseEvent *>(event);
      if (mouse->button()==Qt::LeftButton && hasPreedit() &&
          this->cursorForPosition(mouse->position().toPoint()).position()!=this->textCursor().position())
        settlePreedit();
    }
    // Let each editor resolve links, grips and other special targets first.
    const bool handled = Base::viewportEvent(event);
    if (event->type() == QEvent::Enter || event->type() == QEvent::MouseMove) {
      const auto *pointer = static_cast<QSinglePointEvent *>(event);
      if (!pointer->buttons())
        EditorInput::syncTextPointer(this->viewport(), pointer->position().toPoint());
    }
    return handled;
  }
  void mousePressEvent(QMouseEvent *event) override {
    surface.pointerSelection(*event, [&] { Base::mousePressEvent(event); });
  }
  void mouseDoubleClickEvent(QMouseEvent *event) override {
    surface.pointerSelection(*event, [&] { Base::mouseDoubleClickEvent(event); });
  }
  void mouseMoveEvent(QMouseEvent *event) override {
    surface.pointerSelection(*event, [&] { Base::mouseMoveEvent(event); });
  }
  void mouseReleaseEvent(QMouseEvent *event) override {
    surface.pointerSelection(*event, [&] { Base::mouseReleaseEvent(event); });
  }
  virtual bool canMoveCaret() const { return true; }
  virtual QFont inputMethodFont(const QFont &native) const { return native; }
  void keyPressEvent(QKeyEvent *event) override {
    // Markdown performs its own rectangular selection cleanup, then calls
    // our virtual selectAll(). Native Qt inputs otherwise bypass the host.
    if constexpr (std::is_same_v<Base, QPlainTextEdit> || std::is_base_of_v<QTextEdit, Base>) {
      if (event->matches(QKeySequence::SelectAll)) {
        selectAll();
        event->accept();
        return;
      }
    }
    Base::keyPressEvent(event);
  }
public:
  template<class... Args>
  explicit ViewportControl(Args &&...args) : ViewpointEdit<Base>(std::forward<Args>(args)...) {
    this->viewport()->setMouseTracking(true);
    compositionSelection.watch(this);
  }
  const Viewpoint &viewpoint() const final { return surface; }
  QTextCursor inputCursor() const { return compositionSelection.logical(this->textCursor()); }
  bool deliveringPreedit() const { return preeditDelivery; }
  void setDocument(QTextDocument *next) final {
    if (next != this->document()) {
      compositionSelection.clear();
      surface.detachDocument();
    }
    Base::setDocument(next);
  }
  // Only font choice is delegated. All hosts must validate IME geometry.
  QVariant inputMethodQuery(Qt::InputMethodQuery query) const final {
    const auto native = Base::inputMethodQuery(query);
    if (query == Qt::ImFont) return inputMethodFont(native.template value<QFont>());
    return surface.inputRectangle(query, native);
  }
  void setTextCursor(const QTextCursor &c) override {
    const auto target = surface.insertionStop(c);
    surface.placeCursor(target, canMoveCaret(), [&] { Base::setTextCursor(target); });
  }
  void ensureCursorVisible() override {
    surface.revealCursor([&] { Base::ensureCursorVisible(); });
  }
  void selectAll() override {
    const auto hold = surface.keepTrack();
    setTextCursor(surface.wholeSelection());
  }
  void insertPlainText(const QString &text) override { Base::insertPlainText(text); }
  QTextCursor cursorForPosition(const QPoint &p) const override { return surface.hit(p); }
  QRect cursorRect(const QTextCursor &c) const override { return surface.caret(c); }
  QRect cursorRect() const override { return cursorRect(this->textCursor()); }
};
static_assert(!std::is_abstract_v<ViewportControl<QTextEdit>> &&
              !std::is_abstract_v<ViewportControl<QPlainTextEdit>>);
using viewpoint = Viewpoint;
} // namespace Rendering
