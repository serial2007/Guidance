#pragma once
#include "editor/codesyntax.h"
#include "document/formulasource.h"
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
  enum State : quint32 { Start, Text, Paragraph, Header, Comment, Front, FrontEnd, TickEnd, TildeEnd, Dollars, Brackets,
                        Tick, Tilde, NamedTick, NamedTilde, WideTick, WideTilde, Count };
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
    constexpr bool named() const { return state >= NamedTick && state < Count; }
    constexpr bool nativeLanguage() const { return !named() && nativeOpener; }
    int previous() const {
      switch (state) {
        case Dollars: return MH::MathDollars;
        case Brackets: return MH::MathBrackets;
        case Tick: return MarkdownHighlighter::CodeBlock;
        case Tilde: return MarkdownHighlighter::CodeBlockTilde;
        case Header: return MarkdownHighlighter::HeadlineEnd;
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
  int prefix[4] = {};
  int firstClose[4] = {};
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
    for (int i = 0; i < 4; ++i) {
      const auto &left = paths[NamedTick+i];
      const bool stays = left.state == NamedTick+i && left.opener < 0;
      r.firstClose[i] = stays ? b.firstClose[i] : firstClose[i];
      // Anonymous wide fences carry a marker only. No lexer budget or
      // forward payload is needed to restart them, regardless of length.
      r.prefix[i] = i < 2 ? cap(prefix[i]+(stays ? b.prefix[i] : 0))
                          : int(stays && b.prefix[i]);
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
        const int used = kind < 2 ? a.payload+b.prefix[kind] : 0;
        // readFence accepts a closer at least as long as its opener.
        // A shorter candidate is literal code to that lexer, so only
        // this ambiguous case needs the sequential parser.
        out.unsafe |= b.firstClose[kind] && b.firstClose[kind] < a.markerLength;
        out.unsafe |= used > payloadLimit && !a.nativeOpener;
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
    const auto boundary = RawCode::FenceBoundary::read(text);
    const bool tick = boundary.marker > 0;
    const int markerLength = qAbs(boundary.marker);
    const bool native = boundary.marker != 0;
    const bool named = native && !boundary.bare && CodeSyntax::supportsFence(text);
    const bool wide = !named && markerLength > 3;
    const bool nativeLanguage = native && !named && !boundary.bare &&
                                MH::nativeFenceState(text) >= MH::CodeCpp;
    const bool indented = text.startsWith(u"    ") || text.startsWith(u'\t');
    const bool dash = text == u"---";
    const bool blank = trimmed.isEmpty();
    const bool atx = trimmed.startsWith(u'#') && MarkdownHighlighter::atxDepth(text);
    const bool setext = !indented && (trimmed.startsWith(u'=') || trimmed.startsWith(u'-')) &&
                        text.endsWith(trimmed) && trimmed.count(trimmed.front()) == trimmed.size();
    const bool paragraph = !blank && !atx && !native && MH::isParagraph(text);
    const bool html = trimmed.startsWith(u"<!--");
    const bool ignoreComment = indented || (html ? trimmed.contains(u"-->") : trimmed.contains(u"<!--"));
    const auto syntax=native ? Formula::Syntax{text} : Formula::syntax(text);
    const auto &prose=syntax.text;
    MH::Spans spans;
    const bool markers = prose.contains(u'*') || prose.contains(u'_') || prose.contains(u"~~");
    if (blank) result.closers.pass = 0;
    else if (markers) {
      const bool mixed = !native && text.size() <= 4000 && text.contains(u'`');
      if (mixed) {
        if (!tokens) tokens = std::make_unique<SourceTokens>();
        tokens->read(prose);
      }
      MH::scanSpans(prose, result.closers, spans, mixed ? tokens.get() : nullptr);
    }
    const bool listRow = !blank && MH::listMarkerEnd(text, int(trimmed.data()-text.constData())) >= 0;
    const int units = text.size() > 4000 ? payloadLimit+1 : int(text.size())+1;
    // A three-unit run cannot close any wider fence. Keep both
    // transitions in the existing restart index, including anonymous runs.
    constexpr int delimiters[] = {3, -3, 4, -4};
    for (int k = 0; k < 4; ++k) {
      result.prefix[k] = boundary.closes(delimiters[k]) ? 0 : k < 2 ? units : 1;
      if (!result.prefix[k]) result.firstClose[k] = markerLength;
    }
    for (int i = 0; i < Count; ++i) {
      auto &p = result.paths[i];
      p.spans = {0, 0, 0, 0};
      if (i >= NamedTick) {
        if (!result.prefix[i-NamedTick]) p.state = tick ? TickEnd : TildeEnd;
      } else if (i == Tick || i == Tilde) {
        if (boundary.closes(i == Tick ? 3 : -3)) p.state = tick ? TickEnd : TildeEnd;
      } else if (named || wide) {
        p.state = wide ? (tick ? WideTick : WideTilde) : (tick ? NamedTick : NamedTilde);
        p.opener = 0;
        p.nativeOpener = i != Front && !text.startsWith(u' ');
        p.markerLength = markerLength;
      } else {
        if (text.size() > 4000 && !native) p.state = Text;
        else if (i == Front || (i == Start && dash)) p.state = i == Front && dash ? FrontEnd : Front;
        else if (native) {
          p.state = tick ? Tick : Tilde;
          p.opener = 0;
          p.nativeOpener = nativeLanguage;
        } else if (!ignoreComment && (html || (i == Comment && !trimmed.endsWith(u"-->")))) {
          p.state = Comment;
        } else if (i==Dollars || i==Brackets) {
          using State=Formula::Continuation;
          const auto next=Formula::syntax(text,i==Dollars ? State::Dollars : State::Brackets).next;
          p.state=next==State::Dollars ? Dollars : next==State::Brackets ? Brackets : Text;
        } else if (syntax.next!=Formula::Continuation::None) {
          p.state=syntax.next==Formula::Continuation::Dollars ? Dollars : Brackets;
        } else if (blank) p.state = Text;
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
