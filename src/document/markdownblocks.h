#pragma once
#include "document/markdown.h"

namespace Markdown {
// A source separator and a paragraph supplied by the document structure
// are different units. Only the remaining line feeds own editable rows.
enum class BlockKind { Start, Body, Continuation, Item, Quote, Heading, Code, Rule, Table };
struct BlockBoundary final {
  int separators;
  int implicit;
  constexpr int additional(int feeds) const { return feeds > separators ? feeds - separators : 0; }
  constexpr int lineFeeds(int blocks) const { return separators + (blocks > implicit ? blocks - implicit : 0); }

  static constexpr BlockBoundary end(BlockKind kind) {
    switch (kind) {
    case BlockKind::Start: return {0, 1}; // The root always owns a paragraph.
    case BlockKind::Body:
    case BlockKind::Continuation: return {0, 0};
    case BlockKind::Item: return {1, 0};
    case BlockKind::Table:
    case BlockKind::Rule: return {2, 1}; // The closing edge supplies a paragraph.
    case BlockKind::Heading:
    case BlockKind::Quote:
    case BlockKind::Code: return {2, 0};
    }
    Q_UNREACHABLE();
  }
};
static_assert([] {
  for (auto kind : {BlockKind::Start, BlockKind::Body, BlockKind::Continuation, BlockKind::Item,
                    BlockKind::Table, BlockKind::Rule, BlockKind::Heading, BlockKind::Quote, BlockKind::Code}) {
    const auto boundary = BlockBoundary::end(kind);
    for (int extra = 0; extra < 32; ++extra)
      if (boundary.additional(boundary.lineFeeds(boundary.implicit + extra)) != extra) return false;
  }
  return BlockBoundary::end(BlockKind::Body).additional(1) == 1;
}(), "End-of-document spacing must round-trip every editable paragraph");

inline BlockKind blockKind(const QTextBlock &block) {
  const auto f = block.blockFormat();
  if (code(block)) return BlockKind::Code;
  if (horizontalRule(block)) return BlockKind::Rule;
  if (block.textList()) return BlockKind::Item;
  if (f.headingLevel()) return BlockKind::Heading;
  if (f.intProperty(QTextFormat::BlockQuoteLevel)) return BlockKind::Quote;
  return f.indent() ? BlockKind::Continuation : BlockKind::Body;
}

void appendEmptyParagraphs(QTextDocument *doc, int count);
QString writeAfterTable(QTextBlock first, QTextBlock last, bool pure);

// An edit may begin or end inside an owner. Only the two cut edges
// supply pre-encoded payload. Interior owners always use writeSequence.
struct CutEdge final {
  QTextBlock block;
  QString payload;
  bool withPrefix=false;
};
struct CutSequence final {
  CutEdge before, after;
};
QString writeInterval(QTextBlock first, QTextBlock last, bool pure, const CutSequence &cuts);


// A block owns its structural prefix. Inline runs have no access to the
// current list, quote or fence, even when a paragraph changes fonts.
class BlockWriter final {
  using Kind = BlockKind;
  Kind previous = Kind::Start;
  int blanks = 0, quote = 0;
  // The first frame already supplies its empty opening block. Any
  // earlier editable paragraphs additionally need a structural separator.
  static constexpr int beforeFirstTable(int count) {
    return count>1 ? count+1 : 0;
  }
  bool hard = false;
  // Until a source-only repair is projected the opening and closing
  // delimiters are still literal rows. The terminal separator already
  // belongs to the newly completed construct, not to a prose paragraph.
  int pendingDelimiter = 0;
  bool completedFence = false;
  QVector<int> columns;
  QString fence, codePrefix;

  static constexpr int separator(Kind before, Kind after, bool hardBreak, bool sameQuote, int empty) {
    if (empty) return BlockBoundary{2, 0}.lineFeeds(empty);

    // A single LF only separates top-level prose. Within a list Markdown
    // would fold it into a space, including when leaving an indented block.
    return ParagraphKernel::structural(hardBreak,before==Kind::Body,after==Kind::Body,
                                       before==Kind::Item,after==Kind::Item,sameQuote) ? 1 : 2;
  }
  static QString quoted(int depth) {
    return QStringLiteral("> ").repeated(depth);
  }
  void closeFence() {
    if (!fence.isEmpty()) {
      result += u'\n' + codePrefix + fence;
      fence.clear();
    }
  }
  void begin(Kind kind, int depth = 0, bool nextHard = false) {
    static_assert(separator(Kind::Body, Kind::Body, true, true, 0) == 1 &&
                  separator(Kind::Body, Kind::Body, true, true, 1) == 3 &&
                  separator(Kind::Continuation, Kind::Body, true, true, 0) == 2 &&
                  separator(Kind::Body, Kind::Continuation, true, true, 0) == 2 &&
                  separator(Kind::Item, Kind::Item, false, true, 0) == 1);
    closeFence();
    if (previous == Kind::Start) {
      // There is always an opening root block before the first frame.
      result += QString(kind==Kind::Table ? beforeFirstTable(blanks) : blanks, '\n');
    } else {
      // Adjacent frames share a mandatory empty paragraph. A nonempty
      // closing frame block is part of the table's own source boundary.
      if (previous == Kind::Table && !blanks && kind != Kind::Table)
        result += u'\n' + SourceFormat::tableContinuation.toString();
      const int empty = previous == Kind::Table && kind == Kind::Table ? qMax(0, blanks-1) : blanks;
      const int count = separator(previous, kind, hard, depth == quote, empty);
      result += u'\n';
      if (count > 1)
        result += (quoted(qMin(depth, quote)) + u'\n').repeated(count-1);
    }
    if (quote!=depth) columns.clear();
    previous = kind;
    quote = depth;
    blanks = 0;
    hard = nextHard;
  }
  // Follow the actual parent marker, including multi-digit numbers. Tabs
  // precede nested markers but continuation lines use their content column.
  QString prefix(const QTextBlock &b, int depth) {
    QString text = quoted(depth);
    if (auto *list = b.textList()) {
      const int level = qMax(1, list->format().indent());
      columns.resize(level);
      const int parent=level>1 ? columns.at(level-2) : 0;
      return text + listPrefix(b, &columns.last(),parent);
    }
    const int level = b.blockFormat().indent();
    if (level > 0 && level <= columns.size()) {
      columns.resize(level);
      text += QString(columns.last(), ' ');
    } else if (level <= 0)
      columns.clear();
    return text;
  }
  static bool continuesFence(const QTextBlock &first, const QTextBlock &next) {
    return sameCodeBlock(first, next) && !next.textList() &&
           first.blockFormat().intProperty(QTextFormat::BlockQuoteLevel) ==
               next.blockFormat().intProperty(QTextFormat::BlockQuoteLevel);
  }
  static QString delimiter(const QTextBlock &first) {
    const auto f = first.blockFormat();
    const auto hint = f.stringProperty(QTextFormat::BlockCodeFence);
    const auto language = f.stringProperty(QTextFormat::BlockCodeLanguage);
    const bool tilde = hint.startsWith('~') || language.contains('`');
    qint64 width = 3;
    // A literal delimiter in the payload must not close the outer fence.
    for (auto b = first; b == first || continuesFence(first, b); b = b.next()) {
      const auto boundary = RawCode::FenceBoundary::read(b.text());
      width = boundary.enclosingWidth(tilde,width);
    }
    return QString(width, tilde ? '~' : '`');
  }

public:
  QString result;

  // Inserting a frame at an empty terminal paragraph has no neighbouring
  // glyph to locate. Count actual block edges and reuse existing final LFs.
  static int tablePrefix(QTextBlock edge, QStringView source) {
    int empty = 0;
    while (bodyLine(edge) && edge.length()==1) {
      ++empty;
      edge = edge.previous();
    }
    const auto prior = !edge.isValid() ? Kind::Start :
                       QTextCursor(edge).currentTable() ? Kind::Table : blockKind(edge);
    const int needed = prior == Kind::Start ? beforeFirstTable(empty)
        : separator(prior,Kind::Table,false,false,qMax(0,empty-int(prior==Kind::Table)));
    int existing = 0;
    while (existing < needed && existing < source.size() && source.at(source.size()-existing-1)==u'\n')
      ++existing;
    return needed-existing;
  }

  // All consumers use the same ordinal, decimal digit encoder and
  // punctuation, including the short path for a newly inserted sibling.
  static QString orderedToken(const QTextBlock &b, qint64 *ordinal=nullptr) {
    auto *list=b.textList();
    if (!list) return {};
    const auto f=list->format();
    const int rank=ListMarkers::rank(list,b);
    const auto number=qint64(ListMarkers::start(f))+rank;
    if (ordinal) *ordinal=number;
    if (f.style()!=QTextListFormat::ListDecimal || rank<0 || number<0)
      return list->itemText(b);
    const auto suffix=f.numberSuffix().isEmpty() ? QStringLiteral(".") : f.numberSuffix();
    return f.numberPrefix()+LinkText::digits(unsigned(number))+suffix;
  }
  static QString listPrefix(const QTextBlock &b, int *column = nullptr, int parent = 0) {
    auto *list = b.textList();
    if (!list) return {};
    const auto f = list->format();
    const int tabs = qMax(0, f.indent()-1);
    QString marker;
    switch (f.style()) {
    case QTextListFormat::ListDisc: marker += "- "; break;
    case QTextListFormat::ListCircle: marker += "* "; break;
    case QTextListFormat::ListSquare: marker += "+ "; break;
    default: {
      qint64 number=0;
      marker+=orderedToken(b,&number);
      marker += number < 10 ? "  " : " ";
      break;
    }
    }
    // A checkbox belongs to the item text, outside the structural indent.
    // A large parent ordinal can extend beyond the next tab stop.
    const int indent=qMax(4*tabs,parent);
    if (column) *column = indent + int(marker.size());
    using Mark = QTextBlockFormat::MarkerType;
    if (b.blockFormat().marker() == Mark::Checked) marker += "[x] ";
    if (b.blockFormat().marker() == Mark::Unchecked) marker += "[ ] ";
    return (indent>4*tabs ? QString(indent,' ') : QString(tabs,'\t')) + marker;
  }

  static bool explicitParagraph(const QTextBlock &b, const QTextBlockFormat &format, Kind kind) {
    return b.length()==1 &&
           (format.boolProperty(BlockMeta::LegacyEmpty) || kind==Kind::Continuation || kind==Kind::Quote);
  }

  static bool ownedBreak(const QTextBlock &b, const QTextBlockFormat &f) {
    const auto kind=blockKind(b);
    const bool empty=b.length()==1 && !sourceLine(b) &&
        f.property(BlockMeta::Anchors).toStringList().isEmpty() && paragraphStyle(b).isEmpty();
    const bool counted=ParagraphKernel::countedBlank(kind==Kind::Body,explicitParagraph(b,f,kind),
                                                    empty,b.length()==1);
    return ParagraphKernel::ownedBreak(counted,f.boolProperty(BlockMeta::HardBreak));
  }

  void append(const QTextBlock &b, const QString &inlineText) {
    const auto format = b.blockFormat();
    const int depth = format.intProperty(QTextFormat::BlockQuoteLevel);
    const auto kind = blockKind(b);
    if (kind == Kind::Code) {
      if (previous == Kind::Code && continuesFence(b.previous(), b)) {
        result += u'\n' + codePrefix + inlineText;
        return;
      }
      begin(Kind::Code, depth);
      auto start = prefix(b, depth);
      codePrefix = b.textList() ? quoted(depth) + QString(columns.last(), ' ') : start;
      fence = delimiter(b);
      const auto css = fenceCss(b);
      const auto label = format.stringProperty(QTextFormat::BlockCodeLanguage);
      result += start + fence + FenceStyle::write(RawCode::languageToken(label),css);
      result += u'\n' + codePrefix + inlineText;
      return;
    }
    const bool rule = kind == Kind::Rule;
    const int heading = format.headingLevel();
    // Markdown consumes blank lines within lists and quotes. Use the
    // existing empty paragraph spelling to keep them in their container.
    const bool explicitEmpty=explicitParagraph(b,format,kind);
    if (ParagraphKernel::countedBlank(kind==Kind::Body,explicitEmpty,inlineText.isEmpty(),b.length()==1)) {
      // Only count real empty paragraphs here. The following block or
      // EOF determines whether a separator or a frame already owns one.
      ++blanks;
      return;
    }
    completedFence = false;
    if (sourceLine(b)) {
      const auto boundary = RawCode::FenceBoundary::read(inlineText);
      completedFence = boundary.closes(pendingDelimiter);
      boundary.consume(pendingDelimiter);
    }
    begin(kind, depth, explicitEmpty || format.boolProperty(BlockMeta::HardBreak));
    result += prefix(b, depth);
    if (rule) {
      result += "---";
      if (inlineText.isEmpty()) return;
      // An imported or merged paragraph may carry both a native ruler
      // and text. Give the content a real paragraph, never discard it.
      begin(Kind::Body, depth);
    }
    if (heading)
      result += QString(heading, '#') + u' ';
    if (explicitEmpty && inlineText.isEmpty())
      result += format.hasProperty(BlockMeta::LegacyStyle)
          ? "<span data-guidance-block style=\"\"></span>" : "<p style=\"\"></p>";
    else
      result += inlineText;
  }

  void appendTable(const QString &table) {
    completedFence = false;
    begin(Kind::Table);
    columns.clear();
    result += table;
  }

  void appendEdge(const CutEdge &edge) {
    const auto &b=edge.block;
    if (!b.isValid()) return;
    if (QTextCursor(b).currentTable()) {
      appendTable(edge.payload);
    } else if (edge.withPrefix) {
      append(b,edge.payload);
    } else {
      // The retained spelling owns the prefix or fence. Still pass the
      // actual container to begin() for the seam on the edited side.
      const auto f=b.blockFormat();
      completedFence=false;
      begin(blockKind(b),f.intProperty(QTextFormat::BlockQuoteLevel),
            f.boolProperty(BlockMeta::HardBreak));
      result+=edge.payload;
    }
  }

  void finishInterval() {
    // A trailing editable empty row needs its separator. A nonempty
    // endpoint has no authority over the separator outside the grant.
    finish(blanks!=0);
  }

  void finish(bool includeSeparators=true) {
    closeFence();
    if (!includeSeparators) return;
    const auto owner = completedFence && blanks ? Kind::Code : previous;
    result += QString(BlockBoundary::end(owner).lineFeeds(blanks), '\n');
  }
};
} // namespace Markdown
