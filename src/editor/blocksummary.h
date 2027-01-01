#pragma once
#include "editor/formatting.h"
#include "editor/layouttrace.h"
#include "editor/ranktree.h"

namespace Logical {
// Facts about the logical document, independent of wrapping and residency.
// "every" is an intersection and "any" a union. Empty text does not veto a
// character style, but a selection of separators alone has no such style.
struct Summary {
  enum : unsigned {
    Bold = 1, Italic = 2, Underline = 4, Strike = 8, Disc = 16, Decimal = 32,
    Task = 64, Text = 128, Inline = 256, Heading = 512, Fence = 1024,
    Unsupported = 2048, NonCode = 4096, ColorText = 8192, Colored = 16384,
    Highlighted = 32768, Explicit = 65536, DefaultSize = 131072, MixedFamily = 262144,
    NativeLayout = 524288, NonBody = 1048576, HasCharacters = 2097152, ListItem = 4194304,
    Underlinable = 8388608, SourceLine = 16777216, SourceFence = 33554432, MayReference = 67108864, Ruler = 134217728
  };
  unsigned every = ~0u, any = 0;
  int nonSpace = 0;
  // Ordinary repair rows and each fence family have independent ranks.
  // The candidate is verified against its container before projection.
  int literalCount[3]{};
  static constexpr int lane(int marker) { return marker ? 1+int(marker<0) : 0; }
  static int literalMarker(QStringView text) {
    SourceFormat::InlineContext context;
    return context.scan(text).kind==SourceFormat::InlineContext::Open ? context.delimiter() : 0;
  }
  struct Bounds {
    int shortest = std::numeric_limits<int>::max();
    int longestBare = 0;
  };
  Bounds fence[2];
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
    out.nonSpace += b.nonSpace;
    for (int i=0; i<3; ++i) out.literalCount[i]+=b.literalCount[i];
    for (int i=0; i<2; ++i) {
      out.fence[i].shortest = int(EditKernel::shortestOpener(out.fence[i].shortest,b.fence[i].shortest));
      out.fence[i].longestBare = int(EditKernel::longestCloser(out.fence[i].longestBare,b.fence[i].longestBare));
    }
    out.size(b.minSize);
    out.size(b.maxSize);
    if (b.face)
      out.addFace(b.family, *b.face);
    return out;
  }
  constexpr bool style(unsigned flag) const {
    return EffectKernel::checked(any & (flag == Underline ? Underlinable : Text),every & flag);
  }
  static unsigned layoutFlags(const QTextBlock &b, bool code) {
    return (code ? Fence : 0u) | (b.isVisible() ? 0u : NativeLayout);
  }
  static Summary read(const QTextBlock &b, Span span) {
    const auto kind = Formatting::listKind(b);
    const auto f = b.blockFormat();
    Summary s;
    if (kind != QTextListFormat::ListDisc) s.every &= ~Disc;
    if (kind != QTextListFormat::ListDecimal) s.every &= ~Decimal;
    if (!b.textList() || f.marker() == QTextBlockFormat::MarkerType::NoMarker) s.every &= ~Task;
    if (f.headingLevel()) s.any |= Heading;
    if (b.textList()) s.any |= ListItem;
    if (!Markdown::bodyLine(b)) s.any |= NonBody;
    if (Markdown::horizontalRule(b)) s.any |= Ruler;
    if (b.length() > 1) s.any |= HasCharacters;
    const bool code = Markdown::verbatim(b);
    if (Markdown::sourceLine(b)) {
      s.any |= SourceLine;
      const auto text=b.text();
      const auto token = RawCode::FenceBoundary::read(text);
      const bool cell=QTextCursor(b).currentTable()!=nullptr;
      if (!cell) s.literalCount[lane(token.marker ? token.marker : literalMarker(text))]=1;
      if (token.marker && !cell) {
        s.any |= SourceFence;
        auto &bounds = s.fence[token.marker<0];
        bounds.shortest = qAbs(token.marker);
        if (token.bare) bounds.longestBare = bounds.shortest;
      }
    }
    s.any |= layoutFlags(b, code);
    if (code) s.any |= Unsupported;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto part = it.fragment();
      if (part.position() >= span.end)
        break;
      if (part.position()+part.length() <= span.first)
        continue;
      const auto cf = part.charFormat();
      if (cf.isAnchor() || cf.isImageFormat()) s.any |= MayReference;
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
      if (s.any & SourceLine) continue;
      if (!code) s.any |= cf.fontFixedPitch() ? Inline : NonCode;
      const auto text = Markdown::textFormat(cf);
      if (Markdown::acceptsEffect(cf,code,Markdown::Effect::Ink)) {
        s.any |= ColorText;
        if (text.foreground().style() == Qt::NoBrush || !text.foreground().color().alpha())
          s.every &= ~Colored;
        if (text.background().style() == Qt::NoBrush || !text.background().color().alpha())
          s.every &= ~Highlighted;
      }
      if (Markdown::acceptsEffect(cf,code,Markdown::Effect::Underline)) {
        s.any |= Underlinable;
        if (!cf.fontUnderline()) s.every &= ~Underline;
      }
      if (!Markdown::supportsScriptFont(cf)) s.any |= Unsupported;
      if (!Markdown::acceptsEffect(cf,code,Markdown::Effect::Emphasis)) continue;
      s.any |= Text;
      if (!EffectKernel::heavy(cf.fontWeight(),QFont::Bold)) s.every &= ~Bold;
      if (!cf.fontItalic()) s.every &= ~Italic;
      if (!cf.fontStrikeOut()) s.every &= ~Strike;
    }
    return s;
  }
};

// A pre-layout hint from an existing import pass. It cannot answer a
// selection query. Fonts, baselines and code metrics are not final yet.
// Build the actual BlockSummary once, after all display formats settle.
class ImportLayout final {
  QPointer<const QTextDocument> document;
  int count = 0;
  unsigned flags = 0;
  QVector<int> fixedRows;
public:
  void block(const QTextBlock &row, bool code) {
    if (!count) document = row.document();
    ++count;
    flags |= Summary::layoutFlags(row, code);
    if (code) fixedPitch();
  }
  void fixedPitch() {
    if (fixedRows.isEmpty() || fixedRows.last() != count-1)
      fixedRows.append(count-1);
  }
  bool supportsWindow(const QTextDocument *doc) const {
    return doc && doc == document && count == doc->blockCount() && !(flags & Summary::NativeLayout);
  }
  const QVector<int> &monoRows() const { return fixedRows; }
  bool fences() const { return flags & Summary::Fence; }
};
class BlockSummary : private RankTree<Summary> {
  QPointer<const QTextDocument> doc;
  int revision = -1;
  static Summary readBlock(const QTextBlock &b) {
    auto result = Summary::read(b, {b.position(), b.position()+b.length()});
    for (const auto ch : b.text()) {
      result.nonSpace += !ch.isSpace();
      if (ch==u'[') result.any |= Summary::MayReference;
    }
    return result;
  }
  Tree build(QTextBlock b, int length, const std::function<void(int)> &advance = {}) {
    if (LayoutTrace::current)
      LayoutTrace::current->summaryRows += length;
    return buildRange(length, [&] {
      if (advance && !(b.blockNumber() % 4096))
        advance(int(100LL*b.blockNumber()/length));
      auto result = readBlock(b);
      b = b.next();
      return result;
    });
  }
  // Ignore complete runs of empty paragraphs at the start of a replacement.
  // A separator has no character format, even when its block has one.
  static int nextText(const Tree &t, int start, int from) {
    if (!t || start + count(t) <= from || !(t->total.any & Summary::HasCharacters))
      return -1;
    const int n = start + count(t->left);
    const int left = nextText(t->left, start, from);
    if (left >= 0) return left;
    if (n >= from && (t->value.any & Summary::HasCharacters)) return n;
    return nextText(t->right, n+1, from);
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
  int nonSpace(int first, int end) const { return query(tree, first, end).nonSpace; }
  bool any(unsigned flags) const { return (sum(tree).any & flags) != 0; }
  // A layout-only revision can occur after the content notification.
  // A rank is only a candidate: the caller rechecks the current frame,
  // source interval and payload before changing its presentation.
  template<class Visit>
  void visitReferenceCandidates(const QTextDocument *document, Visit visitBlock) const {
    if (!doc || doc!=document || doc->blockCount()!=count(tree)) return;
    auto report = [&](int n) { visitBlock(doc->findBlockByNumber(n)); };
    matching(tree,0,Summary::MayReference,report);
  }
  // A display-only layout update may advance Qt's revision between the
  // text command and projection. Ranks are hints only: recheck each live
  // block and never accept an index belonging to another document.
  template<class Visit>
  bool visitFences(const QTextDocument *document, Visit visitBlock) const {
    if (!doc || doc != document || doc->blockCount()!=count(tree)) return false;
    auto report = [&](int n) {
      const auto block = doc->findBlockByNumber(n);
      if (Markdown::verbatim(block)) visitBlock(block);
    };
    matching(tree,0,Summary::Fence,report);
    return true;
  }
  // The first changed transition can precede a whole code owner.
  // The subtree minimum for each kind is sufficient for one descent.
  QTextBlock affectedOpener(const QTextBlock &at, const RawCode::Closers &added) const {
    if (!doc || !at.isValid() || at.document()!=doc || doc->blockCount()!=count(tree) ||
        !any(Summary::SourceFence)) return {};
    const int n=firstMatching(tree,0,0,[&](const Summary &s) {
      for (int kind=0; kind<2; ++kind) {
        const int width=added.widest[kind];
        if (width>=3 && width<(std::numeric_limits<int>::max)() &&
            EditKernel::openerHere(s.fence[kind].shortest,width)) return true;
      }
      return false;
    });
    if (n<0 || n>=at.blockNumber()) return {};
    const auto peer=doc->findBlockByNumber(n);
    if (!Markdown::sourceLine(peer)) return {};
    if (revision==doc->revision()) return peer;
    const auto other=RawCode::FenceBoundary::read(peer.text());
    const int width=added.widest[other.marker<0];
    return RawCode::FenceBoundary{other.marker<0 ? -width : width,true}.closes(other.marker)
        ? peer : QTextBlock();
  }
  QTextBlock fencePeer(const QTextBlock &at, RawCode::FenceBoundary token) const {
    if (token.marker==std::numeric_limits<int>::min() || qAbs(token.marker)<3 ||
        qAbs(token.marker)==std::numeric_limits<int>::max() ||
        !doc || !at.isValid() || at.document()!=doc || doc->blockCount()!=count(tree)) return {};
    const int kind = token.marker<0, width = qAbs(token.marker), here = at.blockNumber();
    if (token.bare) {
      RawCode::Closers added;
      added.include(token);
      const auto earlier=affectedOpener(at,added);
      if (earlier.isValid()) return earlier;
    }
    const int n = firstMatching(tree,0,here+1,[&](const Summary &s) { return EditKernel::closerHere(s.fence[kind].longestBare,width); });
    if (n<0) return {};
    const auto peer = doc->findBlockByNumber(n);
    if (!Markdown::sourceLine(peer)) return {};
    if (revision==doc->revision()) return peer;
    const auto other = RawCode::FenceBoundary::read(peer.text());
    return other.closes(token.marker) ? peer : QTextBlock();
  }
  // Locate the adjacent source-only row by rank, even if thousands of
  // unrelated paragraphs are between the two delimiters.
  QTextBlock adjacentLiteral(int row, bool before, int marker) const {
    if (!doc || !any(Summary::SourceLine)) return {};
    const int index=Summary::lane(marker);
    const int ordinal = query(tree,0,row+int(!before)).literalCount[index] + int(!before);
    if (ordinal < 1 || ordinal > sum(tree).literalCount[index]) return {};
    return doc->findBlockByNumber(lowerBound([&](const Summary &s) { return s.literalCount[index] >= ordinal; }));
  }
  void reset(const QTextDocument *d, const std::function<void(int)> &advance = {}) {
    doc = d;
    revision = d->revision();
    tree = build(d->begin(), d->blockCount(), advance);
  }
  void acknowledgeDisplay(const QTextDocument *d) {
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
    if (before == 1 && after == 1) {
      if (LayoutTrace::current) ++LayoutTrace::current->summaryRows;
      Summary previous;
      const auto next=readBlock(first);
      modify(tree,a,next,&previous);
      revision = d->revision();
      return previous.any | next.any;
    }
    auto replacement = build(first, after);
    const auto incoming = sum(replacement).any;
    Summary previous;
    if (!spliceRanks(a,before,std::move(replacement),&previous)) {
      revision = -1;
      return ~0u;
    }
    revision = d->revision();
    return previous.any | incoming;
  }
  bool bodyLines(int first, int last) const {
    Q_ASSERT(current(doc));
    return !(query(tree, first, last+1).any & Summary::NonBody);
  }
  bool textOnly(const QTextCursor &cursor) const {
    if (cursor.isNull()) return false;
    const auto first = cursor.document()->findBlock(cursor.selectionStart());
    const auto last = cursor.document()->findBlock(qMax(cursor.selectionStart(),cursor.selectionEnd()-1));
    if (first == last) return Markdown::sourceLine(first);
    if (current(cursor.document()))
      return query(tree, first.blockNumber(), last.blockNumber()+1).any & Summary::SourceLine;
    for (auto b = first; b.isValid() && b.position() <= last.position(); b = b.next())
      if (Markdown::sourceLine(b)) return true;
    return false;
  }
  std::optional<QTextCharFormat> replacementFormat(QTextCursor c) const {
    if (c.isNull() || !c.hasSelection() || c.hasComplexSelection()) return {};
    if (current(c.document())) {
      const auto first = doc->findBlock(c.selectionStart());
      if (c.selectionStart() == first.position()+first.length()-1) {
        const int rank = nextText(tree, 0, first.blockNumber()+1);
        if (rank < 0) return {};
        const int pos = doc->findBlockByNumber(rank).position();
        if (pos >= c.selectionEnd()) return {};
        c.setPosition(c.selectionEnd());
        c.setPosition(pos, QTextCursor::KeepAnchor);
      }
    }
    return Formatting::replacementFormat(c);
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
