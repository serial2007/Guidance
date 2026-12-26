#pragma once
#include "editor/codesyntax.h"
#include "markdownhighlighter.h"
#include <QTextDocument>
#include <algorithm>
#include <array>

namespace Logical {
// Native lexers have one bit of continuation state per language. A
// candidate delimiter may be quoted or inside a line comment. Ask the
// actual lexer for both outcomes, never infer state from the characters.
struct SourceComments {
  using MH = MarkdownHighlighter;
  static_assert((MH::CodeVHDL-MH::CodeCpp)/2 < 32);
  quint32 normal = 0, continued = ~quint32(0);
  constexpr SourceComments operator+(SourceComments b) const {
    auto append = [&](quint32 bits) { return (~bits & b.normal) | (bits & b.continued); };
    return {append(normal), append(continued)};
  }
  static SourceComments line(const QString &text, CodeSyntax::NativeLexer &lexer) {
    SourceComments result;
    if (text.size() <= 4000 && (text.contains(u"/*") || text.contains(u"*/"))) {
      for (int lang = MH::CodeCpp; lang <= MH::CodeVHDL; lang += 2) {
        const quint32 bit = quint32(1) << ((lang-MH::CodeCpp)/2);
        const auto t = lexer.transition(text, lang);
        if (t.normal) result.normal |= bit;
        if (!t.continued) result.continued &= ~bit;
      }
    }
    return result;
  }
  int apply(int initial) const {
    if (initial < MH::CodeCpp) return initial;
    // Both fence characters use the same grammar and different state ids.
    const int language = initial >= MH::CodeCpp+300 ? initial-300 : initial;
    return initial + int((normal >> ((language-MH::CodeCpp)/2)) & 1u);
  }
};
// The link, escape and backtick rules already live in the Markdown
// lexer. Reuse them on one scratch row, with layout disabled, only when
// inline code and emphasis delimiters occur together.
class SourceTokens final : public MarkdownHighlighter {
  void highlightBlock(const QString &text) override {
    _ranges.clear();
    setCurrentBlockState(NoState);
    highlightInlineRules(text);
  }
public:
  SourceTokens() {
    _multilineInlineHighlightingEnabled = false;
    setDocument(new QTextDocument(this));
    document()->setUndoRedoEnabled(false);
    document()->setLayoutEnabled(false);
  }
  void read(const QString &text) {
    document()->setPlainText(text);
    rehighlightBlock(document()->begin());
  }
};

// A sequence is a function of its incoming Markdown state. Compose the
// functions in tree order. Fences retain the rank of their opener,
// never a QTextBlock or a generation belonging to an old frame.
struct SourceSyntax {
  enum State : quint32 { Start, Text, Paragraph, Header, Blank, Indent, IndentGap,
                        Comment, CommentGap, Front, FrontEnd, TickEnd, TildeEnd,
                        Tick, Tilde, NamedTick, NamedTilde, Count };
  using MH = MarkdownHighlighter;
  struct Path {
    // The tree stores two copies of every transition per row. Pack the
    // finite state and saturated count together, keeping full-width ranks
    // and marker lengths even for unusually long opening fences.
    State state : 5;
    quint32 unsafe : 1, nativeOpener : 1, payload : 17;
    MH::Spans spans;
    int opener = -1;
    int markerLength = 0;
    constexpr Path() : state(Text), unsafe(0), nativeOpener(0), payload(0) {}
    constexpr bool named() const { return state == NamedTick || state == NamedTilde; }
    constexpr bool nativeLanguage() const { return !named() && nativeOpener; }
    int previous() const {
      switch (state) {
        case Tick: return MarkdownHighlighter::CodeBlock;
        case Tilde: return MarkdownHighlighter::CodeBlockTilde;
        case Header: return MarkdownHighlighter::HeadlineEnd;
        case Indent: return MarkdownHighlighter::CodeBlockIndented;
        case CommentGap:
        case Comment: return MarkdownHighlighter::Comment;
        case Front: return MarkdownHighlighter::FrontmatterBlock;
        case FrontEnd: return MarkdownHighlighter::FrontmatterBlockEnd;
        case TickEnd: return MarkdownHighlighter::CodeBlockEnd;
        case TildeEnd: return MarkdownHighlighter::CodeBlockTildeEnd;
        default: return MarkdownHighlighter::NoState;
      }
    }
  };
  // readFence tests the length before appending the last LF. Our
  // aggregate counts the LF after each row, including the final one.
  static constexpr int payloadLimit = CodeSyntax::LexerLimit + 1;
  static_assert(Count <= (1u << 5) && payloadLimit+1 < (1u << 17) && sizeof(Path) <= 16);
  static constexpr int cap(int units) { return qMin(payloadLimit+1, units); }
  int rows = 0;
  // Input consumed before the first possible terminator of each kind.
  int prefix[2] = {};
  int firstClose[2] = {};
  bool nonNativeClose[2] = {};
  MH::Closers closers;
  std::array<Path, Count> paths{};
  constexpr SourceSyntax() {
    for (int i = 0; i < Count; ++i) paths[i].state = State(i);
  }
  constexpr SourceSyntax operator+(const SourceSyntax &b) const {
    if (!rows) return b;
    if (!b.rows) return *this;
    SourceSyntax r;
    r.rows = rows+b.rows;
    r.closers = closers+b.closers;
    for (int i = 0; i < 2; ++i) {
      const auto &left = paths[NamedTick+i];
      const bool stays = left.state == NamedTick+i && left.opener < 0;
      r.firstClose[i] = stays ? b.firstClose[i] : firstClose[i];
      r.nonNativeClose[i] = nonNativeClose[i] || (stays && b.nonNativeClose[i]);
      r.prefix[i] = cap(prefix[i]+(stays ? b.prefix[i] : 0));
    }
    for (int i = 0; i < Count; ++i) {
      const auto &a = paths[i];
      const auto &z = b.paths[a.state];
      auto &out = r.paths[i];
      out.state = z.state;
      out.spans = a.spans.then(z.spans, b.closers);
      out.unsafe = a.unsafe || z.unsafe;
      if (z.opener >= 0) {
        out.opener = rows+z.opener;
        out.payload = z.payload;
        out.nativeOpener = z.nativeOpener;
        out.markerLength = z.markerLength;
      }
      if (a.opener >= 0 && a.named()) {
        const int kind = a.state-NamedTick;
        const int used = a.payload+b.prefix[kind];
        // readFence accepts a closer at least as long as its opener.
        // A shorter candidate is literal code to that lexer, so only
        // this ambiguous case needs the sequential parser.
        out.unsafe |= b.firstClose[kind] && b.firstClose[kind] < a.markerLength;
        // CodeSyntax and the native lexer disagree about indentation
        // around delimiters. A long run may switch to the latter.
        out.unsafe |= used > payloadLimit &&
                      (!a.nativeOpener || b.nonNativeClose[kind]);
        if (out.named() && z.opener < 0) {
          out.opener = a.opener;
          out.nativeOpener = a.nativeOpener;
          out.markerLength = a.markerLength;
          out.payload = cap(used);
        }
      } else if (a.opener >= 0 && z.state == a.state && z.opener < 0) {
        // Even a plain native opener gets a rank. Closing and reopening
        // with the same marker must forget an earlier language.
        out.opener = a.opener;
        out.nativeOpener = a.nativeOpener;
      }
    }
    return r;
  }
  static SourceSyntax line(const QString &text, QStringView trimmed, std::unique_ptr<SourceTokens> &tokens) {
    SourceSyntax result;
    result.rows = 1;
    const bool tick = trimmed.startsWith(u"```"), tilde = trimmed.startsWith(u"~~~");
    const bool pure = (tick || tilde) && trimmed.count(trimmed.front()) == trimmed.size();
    const bool indented = text.startsWith(u"    ") || text.startsWith(u'\t');
    const bool native = text.startsWith(u"```") || text.startsWith(u"~~~");
    const bool named = (tick || tilde) && !pure && CodeSyntax::supportsFence(text);
    const bool inlineTicks = native && text.size() > 3 && text.endsWith(u"```");
    int markerLength = 0;
    if (named)
      while (markerLength < trimmed.size() && trimmed[markerLength] == trimmed.front())
        ++markerLength;
    const bool nativeLanguage = native && !inlineTicks && !named && !pure &&
                                MH::nativeFenceState(text) >= MH::CodeCpp;
    const bool dash = text == u"---";
    const bool blank = trimmed.isEmpty();
    const bool list = indented && MarkdownHighlighter::indentedList(trimmed.toString());
    const bool atx = trimmed.startsWith(u'#') && MarkdownHighlighter::atxDepth(text);
    const bool setext = !indented && (trimmed.startsWith(u'=') || trimmed.startsWith(u'-')) &&
                        text.endsWith(trimmed) && trimmed.count(trimmed.front()) == trimmed.size();
    const bool paragraph = !blank && !atx && (!native || inlineTicks) && MH::isParagraph(text);
    const bool html = trimmed.startsWith(u"<!--");
    const bool ignoreComment = indented || (html ? trimmed.contains(u"-->") : trimmed.contains(u"<!--"));
    MH::Spans spans;
    const bool markers = text.contains(u'*') || text.contains(u'_') || text.contains(u"~~");
    if (blank) result.closers.pass = 0;
    else if (markers) {
      const bool mixed = !native && text.size() <= 4000 && text.contains(u'`');
      if (mixed) {
        if (!tokens) tokens = std::make_unique<SourceTokens>();
        tokens->read(text);
      }
      MH::scanSpans(text, result.closers, spans, mixed ? tokens.get() : nullptr);
    }
    const bool listRow = !blank && MH::listMarkerEnd(text, int(trimmed.data()-text.constData())) >= 0;
    const int units = text.size() > 4000 ? payloadLimit+1 : int(text.size())+1;
    result.prefix[0] = tick && pure ? 0 : units;
    result.prefix[1] = tilde && pure ? 0 : units;
    if (pure) result.firstClose[tilde ? 1 : 0] = int(trimmed.size());
    const bool nativeEnd = native && pure && std::all_of(text.begin()+trimmed.size(), text.end(),
        [](QChar c) { return c == u' ' || c == u'\t'; });
    result.nonNativeClose[0] = tick && pure && !nativeEnd;
    result.nonNativeClose[1] = tilde && pure && !nativeEnd;
    for (int i = 0; i < Count; ++i) {
      auto &p = result.paths[i];
      p.spans = {0, 0, 0, 0};
      if (i == NamedTick || i == NamedTilde) {
        if (!result.prefix[i-NamedTick]) p.state = tick ? TickEnd : TildeEnd;
      } else if (i == Tick || i == Tilde) {
        if (nativeEnd && (i == Tick) == tick) p.state = tick ? TickEnd : TildeEnd;
      } else if (named) {
        p.state = tick ? NamedTick : NamedTilde;
        p.opener = 0;
        p.nativeOpener = native && !inlineTicks && i != Front;
        p.markerLength = markerLength;
      } else {
        const bool carry = i == Indent || i == IndentGap;
        const bool comment = i == Comment || i == CommentGap;
        const bool starts = i == Start || i == Header || i == Blank || i == CommentGap;
        if (text.size() > 4000 && !native) p.state = Text;
        else if (i == Front || (i == Start && dash)) p.state = i == Front && dash ? FrontEnd : Front;
        else if (native && !inlineTicks) {
          p.state = tick ? Tick : Tilde;
          p.opener = 0;
          p.nativeOpener = nativeLanguage;
        } else if (!ignoreComment && (html || (comment && !trimmed.endsWith(u"-->")))) {
          p.state = blank ? CommentGap : Comment;
        } else if (indented && (carry || (starts && !list))) {
          p.state = Indent;
        } else if (blank) p.state = carry ? IndentGap : Blank;
        else if (atx || (setext && i == Paragraph)) p.state = Header;
        else {
          p.state = paragraph ? Paragraph : Text;
          if (!native && !listRow) p.spans = spans;
        }
      }
    }
    return result;
  }
};
static_assert(SourceSyntax::cap(65537) == SourceSyntax::payloadLimit &&
              SourceSyntax::cap(65538) > SourceSyntax::payloadLimit &&
              SourceSyntax::cap(100000) == SourceSyntax::cap(65538));
static_assert((MarkdownHighlighter::Closers{2, 29}+MarkdownHighlighter::Closers{4, 27}).apply(1) == 7);
static_assert(MarkdownHighlighter::Spans{0, 31, 2, 31}
                  .then({0, 29, 0, 29}, {2, 29}).apply(0, 0) == 0);
} // namespace Logical
