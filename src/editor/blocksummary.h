#pragma once
#include "editor/formatting.h"
#include <memory>

namespace Logical {
// Facts about the logical document, independent of wrapping and residency.
// "every" is an intersection and "any" a union. Empty text does not veto a
// character style, but a selection of separators alone has no such style.
struct Summary {
  enum : unsigned {
    Bold = 1, Italic = 2, Underline = 4, Strike = 8, Disc = 16, Decimal = 32,
    Task = 64, Text = 128, Inline = 256, Heading = 512, Fence = 1024,
    Unsupported = 2048, NonCode = 4096, ColorText = 8192, Colored = 16384,
    Highlighted = 32768, Explicit = 65536, DefaultSize = 131072, MixedFamily = 262144
  };
  unsigned every = ~0u, any = 0;
  QString family;
  std::optional<QTextCharFormat> face;
  double minSize = 0, maxSize = 0;
  static QString signature(const QTextCharFormat &f) {
    if (f.fontFixedPitch())
      return QStringLiteral("F:") + MonoMeta::family(f, codeFontFamily());
    if (f.hasProperty(FontMeta::MissingFamilies))
      return QStringLiteral("M:") + f.property(FontMeta::MissingFamilies).toStringList().join(",");
    if (FontMeta::hasQueue(f))
      return QStringLiteral("Q:") + f.property(FontMeta::Queue).toStringList().join(",") +
             QLatin1Char('|') + f.property(FontMeta::English).toString();
    if (f.boolProperty(FontMeta::AutoFamily))
      return QStringLiteral("A");
    const auto families = f.fontFamilies().toStringList();
    return families.isEmpty() ? QStringLiteral("A") : QStringLiteral("F:") + families.join(",");
  }
  void size(double value) {
    if (value > 0.1) {
      minSize = minSize ? qMin(minSize, value) : value;
      maxSize = qMax(maxSize, value);
    }
  }
  void addFace(const QString &name, const QTextCharFormat &cf) {
    if (!face) {
      family = name;
      face = cf;
    } else if (family != name)
      any |= MixedFamily;
  }
  Summary operator+(const Summary &b) const {
    auto out = *this;
    out.every &= b.every;
    out.any |= b.any;
    out.size(b.minSize);
    out.size(b.maxSize);
    if (b.face)
      out.addFace(b.family, *b.face);
    return out;
  }
  constexpr bool style(unsigned flag) const { return (any & Text) && (every & flag); }
  static Summary read(const QTextBlock &b, Span span) {
    const auto kind = Formatting::listKind(b);
    const auto f = b.blockFormat();
    Summary s;
    if (kind != QTextListFormat::ListDisc) s.every &= ~Disc;
    if (kind != QTextListFormat::ListDecimal) s.every &= ~Decimal;
    if (!b.textList() || f.marker() == QTextBlockFormat::MarkerType::NoMarker) s.every &= ~Task;
    if (f.headingLevel()) s.any |= Heading;
    const bool code = Markdown::code(b);
    if (code)
      s.any |= Fence | Unsupported;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto part = it.fragment();
      if (part.position() >= span.end)
        break;
      if (part.position()+part.length() <= span.first)
        continue;
      const auto cf = part.charFormat();
      const bool formula = FormulaMeta::isFormula(cf);
      if (!cf.isImageFormat() || formula) {
        const auto points = Prose::Style(cf).points(0);
        if (!points) s.any |= DefaultSize;
        s.size(points);
        if (!cf.boolProperty(FontMeta::AutoSize) && (formula || cf.hasProperty(MonoMeta::BasePointSize) ||
            cf.hasProperty(QTextFormat::FontPixelSize) || ZoomMeta::basePointSize(cf) > 0))
          s.any |= Explicit;
        if (!cf.isImageFormat() && !(s.any & MixedFamily))
          s.addFace(signature(cf), cf);
      }
      if (code)
        continue;
      if (cf.fontFixedPitch()) s.any |= Inline;
      else s.any |= NonCode;
      const auto text = Markdown::textFormat(cf);
      if (!Markdown::special(text) || formula) {
        s.any |= ColorText;
        if (text.foreground().style() == Qt::NoBrush || !text.foreground().color().alpha())
          s.every &= ~Colored;
        if (text.background().style() == Qt::NoBrush || !text.background().color().alpha())
          s.every &= ~Highlighted;
      }
      if (!Markdown::supportsScriptFont(cf)) {
        s.any |= Unsupported;
        continue;
      }
      s.any |= Text;
      if (cf.fontWeight() < QFont::Bold) s.every &= ~Bold;
      if (!cf.fontItalic()) s.every &= ~Italic;
      if (!cf.fontUnderline()) s.every &= ~Underline;
      if (!cf.fontStrikeOut()) s.every &= ~Strike;
    }
    return s;
  }
};
// An implicit treap by paragraph rank. Nodes store neither text nor Qt
// cursors. A paste replaces one subtree without shifting subsequent keys.
class BlockSummary {
  struct Node;
  using Tree = std::unique_ptr<Node>;
  struct Node {
    Tree left, right;
    Summary value, total;
    quint32 priority;
    int size = 1;
    Node(Summary s, quint32 p) : value(s), total(s), priority(p) {}
  };
  Tree tree;
  QPointer<const QTextDocument> doc;
  quint32 seed = 0x59aca341;
  int revision = -1;
  static int count(const Tree &t) { return t ? t->size : 0; }
  static Summary sum(const Tree &t) { return t ? t->total : Summary{}; }
  static void pull(Node &n) {
    n.size = count(n.left)+1+count(n.right);
    n.total = sum(n.left) + n.value + sum(n.right);
  }
  static Tree join(Tree a, Tree b) {
    if (!a) return b;
    if (!b) return a;
    if (a->priority < b->priority) {
      a->right = join(std::move(a->right), std::move(b));
      pull(*a);
      return a;
    }
    b->left = join(std::move(a), std::move(b->left));
    pull(*b);
    return b;
  }
  static std::pair<Tree,Tree> split(Tree t, int k) {
    if (k <= 0) return {nullptr, std::move(t)};
    if (k >= count(t)) return {std::move(t), nullptr};
    const int n = count(t->left);
    if (k <= n) {
      auto halves = split(std::move(t->left), k);
      t->left = std::move(halves.second);
      pull(*t);
      return {std::move(halves.first), std::move(t)};
    }
    auto halves = split(std::move(t->right), k-n-1);
    t->right = std::move(halves.first);
    pull(*t);
    return {std::move(t), std::move(halves.second)};
  }
  // Cartesian tree construction. Each inserted node enters and leaves
  // the right spine at most once, including a single 100k-line paste.
  Tree build(QTextBlock b, int length) {
    Tree root;
    QVector<Node *> spine;
    for (int i = 0; i < length; ++i, b = b.next()) {
      seed ^= seed << 13;
      seed ^= seed >> 17;
      seed ^= seed << 5;
      auto n = std::make_unique<Node>(Summary::read(b, {b.position(), b.position()+b.length()}), seed);
      while (!spine.isEmpty() && spine.last()->priority > seed)
        pull(*spine.takeLast());
      auto &slot = spine.isEmpty() ? root : spine.last()->right;
      n->left = std::move(slot);
      spine.append(n.get());
      slot = std::move(n);
    }
    while (!spine.isEmpty())
      pull(*spine.takeLast());
    return root;
  }
  static Summary query(const Tree &t, int a, int b) {
    if (!t || b <= a || b <= 0 || a >= t->size) return {};
    if (a <= 0 && b >= t->size) return t->total;
    const int n = count(t->left);
    return query(t->left, a, b) + (a <= n && n < b ? t->value : Summary{}) +
           query(t->right, a-n-1, b-n-1);
  }
  template<class Visit>
  static void matching(const Tree &t, int start, unsigned flags, Visit &visit) {
    if (!t || !(t->total.any & flags))
      return;
    const int n = start + count(t->left);
    matching(t->left, start, flags, visit);
    if (t->value.any & flags)
      visit(n);
    matching(t->right, n+1, flags, visit);
  }
public:
  void reset(const QTextDocument *d) {
    doc = d;
    revision = d->revision();
    tree = build(d->begin(), d->blockCount());
  }
  void acknowledgeZoom(const QTextDocument *d) {
    if (doc == d && count(tree) == d->blockCount())
      revision = d->revision();
  }
  bool current(const QTextDocument *d) const {
    return d && doc == d && d->revision() == revision && count(tree) == d->blockCount();
  }
  // Qt supplies the replacement in document coordinates. The old extent
  // is recovered from the previous rank count, including split/join at EOF.
  unsigned changed(const QTextDocument *d, int pos, int added) {
    if (d != doc || !tree) {
      reset(d);
      return ~0u;
    }
    const auto first = d->findBlock(pos);
    const auto last = d->findBlock(qMin(pos+added, d->characterCount()-1));
    const int a = first.blockNumber();
    const int after = last.blockNumber()-a+1;
    const int before = count(tree)-d->blockCount()+after;
    if (!first.isValid() || !last.isValid() || before < 1 || after < 1 || a+before > count(tree)) {
      reset(d);
      return ~0u;
    }
    auto left = split(std::move(tree), a);
    auto right = split(std::move(left.second), before);
    auto replacement = build(first, after);
    const auto flags = sum(right.first).any | sum(replacement).any;
    tree = join(join(std::move(left.first), std::move(replacement)), std::move(right.second));
    revision = d->revision();
    return flags;
  }
  Summary selected(const QTextCursor &cursor) const {
    const Selection selection(cursor);
    const auto span = selection.endpoints().ordered();
    if (span.empty()) return {};
    if (selection.rectangular() || !current(cursor.document())) {
      Summary result;
      selection.visit([&](const QTextBlock &b, BlockSlice part) {
        result = result + Summary::read(b, part.text);
      });
      return result;
    }
    const auto a = doc->findBlock(span.first), b = doc->findBlock(span.end-1);
    if (a == b) return Summary::read(a, span);
    return Summary::read(a, span) + query(tree, a.blockNumber()+1, b.blockNumber()) +
           Summary::read(b, span);
  }
  template<class Visit> void visit(unsigned flags, Visit visitBlock) const {
    Q_ASSERT(current(doc));
    auto report = [&](int n) { visitBlock(doc->findBlockByNumber(n)); };
    matching(tree, 0, flags, report);
  }
};
} // namespace Logical
