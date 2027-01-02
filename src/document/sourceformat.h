#pragma once
#include "document/editkernel.h"
#include "document/locationkernel.h"
#include "document/ownerkernel.h"
#include "document/columnkernel.h"
#include <QHash>
#include <QSet>
#include <QStringList>
#include "storage/sessioncache.h"
#include <algorithm>
#include <array>
#include <limits>
#include <memory>
#include <optional>

namespace TextDiff { struct Change; }
namespace SourceEdit { class GapWriter; }

namespace SourceFormat {
// The cursor map and its inverse must agree on the width of an entity.
inline constexpr int entityLimit = 34;
QString cursorEntity(QStringView name);
// One pass over unescaped HTML text or attribute values. Unknown references stay literal.
QString decodeEntities(QStringView text);
// Markdown allows escaped punctuation in addition to literal entities.
QString decodeDestination(QStringView text);
struct CursorMap {
  QString plain;
  QList<int> sourceStart;
  // The navigation anchor is a glyph position, not necessarily a cut.
  // Keep the spelling of each compound token when lexing it, including
  // a single entity which decodes to several UTF-16 units. Ordinary
  // documents need no extra entry per character.
  struct Token { int anchor, first, last; }; // inclusive raw offsets
  QList<Token> compounds;
  using Interval=QPair<int,int>;
  // Stable endpoints in the two pre-edit coordinate spaces. An ambiguous
  // interval cannot acquire an owner by hash iteration order.
  QHash<Interval,Interval> owners;
  void bindOwner(int start,int stop,int first,int past,qsizetype size) {
    if (start<0 || stop<0 || first<0 || past<0 ||
        !ColumnKernel::owner(start,stop,plain.size(),first,past,size)) return;
    const Interval old{start,stop}, raw{first,past};
    auto it=owners.find(old);
    if (it==owners.end()) owners.insert(old,raw);
    else if (it.value()!=raw) it.value()=Interval{-1,-1};
  }
  std::optional<Interval> ownerAt(int start,int stop) const {
    const auto it=owners.constFind({start,stop});
    if (it==owners.cend() || it->first<0) return {};
    return *it;
  }
  // Pairs observed by the source scanner, in unprojected coordinates.
  // A literal backtick (including one inside code) is not an endpoint.
  struct CodeSpan { int first, past; };
  QList<CodeSpan> codeSpans;

  // An object has one cursor column even when both delimiters and
  // the complete payload occupy many source units.
  void appendObject(int first, int past) {
    compounds.append({first,first,int(LocationKernel::lastUnit(past))});
    plain.append(QChar::ObjectReplacementCharacter);
    sourceStart.append(first);
  }

  // Copy a monotone slice of the lexical map. Translate the whole token
  // along with its anchor, once even for a multi-unit decoded entity.
  void copyColumns(int target, const CursorMap &from, int column, int count, int base) {
    if (!count) return;
    for (int k=0; k<count; ++k)
      sourceStart[target+k] = base+from.sourceStart.at(column+k);
    const int low=from.sourceStart.at(column), high=from.sourceStart.at(column+count-1);
    auto it=std::lower_bound(from.compounds.cbegin(),from.compounds.cend(),low,
        [](const Token &t, int at) { return t.anchor < at; });
    for (; it!=from.compounds.cend() && it->anchor<=high; ++it)
      compounds.append({base+it->anchor,base+it->first,base+it->last});
  }

  [[nodiscard]] Token token(int raw) const {
    const auto it = std::lower_bound(compounds.cbegin(), compounds.cend(), raw,
        [](const Token &t, int at) { return t.anchor < at; });
    return it != compounds.cend() && it->anchor == raw ? *it : Token{raw,raw,raw};
  }
  [[nodiscard]] Token at(int column) const { return token(sourceStart.value(column,-1)); }

  // A whole-token edit is closed on both sides: no retained column
  // may share either selected token. This also excludes cuts through
  // entities that decode to several UTF-16 units.
  struct Cut { int low, first, past, high; };
  [[nodiscard]] std::optional<Cut> replacement(int pos, int removed, int size) const {
    if (size<0 || plain.size()!=sourceStart.size() ||
        !EditKernel::permits(0,plain.size(),pos,removed)) return {};
    const int end=pos+removed;
    const auto before=at(pos-1), after=at(end);
    if ((pos && (before.last<0 || before.last>=size)) ||
        (end<plain.size() && (after.first<0 || after.first>=size))) return {};
    const int low=pos ? before.last+1 : 0;
    const int high=end<plain.size() ? after.first : size;
    const int first=removed ? at(pos).first : pos ? low : high;
    const int last=removed ? at(end-1).last : first-1;
    if (first<0 || last>=size || (removed && last<0)) return {};
    const int past=last+1;
    if (!OwnerKernel::completeCut(low,first,past,high,size,removed!=0)) return {};
    return Cut{low,first,past,high};
  }

  // Literal replacement requires one consecutive source unit per
  // displayed unit. Equal endpoints can conceal a hole and a duplicate.
  // The adjacent form also proves both existing insertion seams. A
  // nonliteral span stays with the structural Markdown writer.
  enum class Edges { Selected, Adjacent };
  template<class Offsets>
  static constexpr int literal(const Offsets &offsets, qsizetype visible,
                               qsizetype raw, int pos, int count, Edges edges) {
    constexpr int limit = (std::numeric_limits<int>::max)();
    if (visible <= 0 || visible > limit || raw < 0 || raw > limit ||
        qsizetype(offsets.size()) != visible || !EditKernel::permits(0,visible,pos,count))
      return -1;
    int start = 0;
    if (pos == visible) {
      const int last = offsets[pos-1];
      if (last < 0 || last >= raw) return -1;
      start = last+1;
    } else {
      start = offsets[pos];
    }
    if (!EditKernel::permits(0,raw,start,count)) return -1;
    for (int j=0; j<count; ++j)
      if (offsets[pos+j] != start+j) return -1;
    if (edges == Edges::Adjacent) {
      if (pos && (!start || offsets[pos-1] != start-1)) return -1;
      if (pos+count < visible && offsets[pos+count] != start+count) return -1;
    }
    return start;
  }
  [[nodiscard]] int literalOffset(int pos, int count, qsizetype raw,
                                  Edges edges = Edges::Selected) const {
    const int at = literal(sourceStart,plain.size(),raw,pos,count,edges);
    if (at < 0 || compounds.isEmpty()) return at;
    const auto it = std::lower_bound(compounds.cbegin(), compounds.cend(), at,
        [](const Token &t, int cut) { return t.last < cut; });
    if (it != compounds.cend() && it->first < at+count)
      return -1;
    return at;
  }
};
static_assert([] {
  constexpr std::array<int,4> consecutive{5,6,7,8}, hole{5,5,7,8};
  using Edges = CursorMap::Edges;
  return CursorMap::literal(consecutive,4,9,1,2,Edges::Adjacent)==6 &&
         CursorMap::literal(consecutive,4,9,4,0,Edges::Adjacent)==9 &&
         CursorMap::literal(hole,4,9,0,4,Edges::Selected)<0 &&
         CursorMap::literal(hole,4,9,2,1,Edges::Adjacent)<0 &&
         CursorMap::literal(consecutive,4,9,3,(std::numeric_limits<int>::max)(),Edges::Selected)<0;
}(), "Literal input must not skip hidden source units or overrun the selection");

// A persistent B+ tree shared by live draft, history and committed versions.
// Only the leaves store pieces. Immutable child edges carry a lazy offset,
// so shifting a suffix does not rewrite its pages. Locators retain a root
// and an ancestor stack, never a mutable sibling link across versions.
class OriginRuns {
public:
  struct Run { int start, original, length; };
  // A body insertion may own hidden source symbols as well as visible
  // units. The source interval is resolved at input, never by saving the
  // edited view. A clipped piece cannot keep its parent's whole spelling.
  struct Writeback {
    int body, consumed, units;
    int first, last;
    QString source;
    // When literal input would close its containing fence, the command
    // owns two additional zero-width sites at the ends of the markers.
    int openingEnd = -1, closingEnd = -1, requiredWidth = 0;
    int appendFeeds = 0;
    // A structural separator can be separated from the altered paragraph
    // by invisible source (e.g. a reference definition). Never grant the
    // intervening units to either replacement.
    struct Boundary { int first, last; QString source; };
    std::shared_ptr<const Boundary> boundary;
  };
  class Gap final {
    friend class OriginRuns;
    // A gap is a short-lived capability for the exact immutable view.
    // A weak reference to a retired page must never equal an empty tree.
    std::shared_ptr<const void> revision;
    std::shared_ptr<const Writeback> tail;
    int shift;
    Gap(const OriginRuns &runs, int left, int taken, int pos, int count)
        : revision(runs.root.node), tail(runs.endWriting), shift(runs.root.shift),
          before(left), removed(taken), start(pos), length(count) {}
    bool current(const OriginRuns &runs) const {
      return revision == runs.root.node && shift == runs.root.shift && tail == runs.endWriting;
    }
  public:
    const int before, removed, start, length;
  };
  static_assert(!std::is_default_constructible_v<Gap>);
private:
  friend class PieceText;
  struct Piece : Run {
    // original always names the input, even after releasing unused storage.
    int bufferStart = 0;
    QString buffer;
    std::shared_ptr<const Writeback> writing;
    int offset() const { return original-bufferStart; }
    void slice(int skip, int count);
    bool retained() const { return buffer.isNull(); }
    int end() const { return start+length; }
    bool adjacent(const Piece &b) const {
      return end() == b.start && original+length == b.original &&
             retained() == b.retained() && writing == b.writing &&
             bufferStart == b.bufferStart && buffer.constData() == b.buffer.constData();
    }
  };
  static constexpr int fanout = 16;
  static constexpr int minimum = fanout/2;
  static_assert(minimum >= 2 && minimum*2 == fanout);
  struct Page;
  struct Tree {
    std::shared_ptr<const Page> node;
    int shift = 0;
    int first() const;
    int end() const;
    int count() const;
    int lower(int pos) const;
    Tree child(int index) const;
    Piece piece(int index) const;
  };
  Tree root;
  // A zero-width structural input has no leaf to annotate. This point
  // travels with the same immutable history endpoint as the run tree.
  bool editedEnd = false;
  // The immutable right-hand owner of a deletion at EOF. There is
  // no following character to carry a leaf attachment at this point.
  std::shared_ptr<const Writeback> endWriting;
  static Tree leaf(QVector<Piece> entries);
  static Tree branch(QVector<Tree> children);
  static Tree build(const Run *runs, qsizetype size);
  template<class Items, class Make>
  static QVector<Tree> pack(Items entries, Make make) {
    if (entries.size() <= fanout) return {make(std::move(entries))};
    const int mid = int(entries.size()/2);
    return {make(entries.first(mid)), make(entries.sliced(mid))};
  }
  static QVector<Tree> stitch(Tree left, Tree right);
  static Tree join(Tree left, Tree right);
  static Tree clip(Tree tree, int pos, bool prefix);
  static Piece edge(Tree tree, bool last);
  static Tree splice(Tree tree, int pos, int removed, int added, const QString &buffer,
                     const std::shared_ptr<const Writeback> &writing = {});
  static std::optional<Run> neighbour(Tree tree, int at, bool previous);
  static bool read(Tree tree, int &at, int end, QString &out, const QString *basis);
  static std::optional<Piece> lookup(Tree tree, int pos);
public:
  OriginRuns() = default;
  void measure(SessionCache::Usage &usage) const;
  void park(SessionCache::Writer &writer);
  OriginRuns(std::initializer_list<Run> values) : root(build(values.begin(), values.size())) {}
  OriginRuns(const QList<Run> &values) : root(build(values.constData(), values.size())) {}
  bool isEmpty() const;
  void clear() { root = {}; editedEnd = false; endWriting.reset(); }
  void noteTerminal(const Gap &gap) {
    if (gap.current(*this)) editedEnd = gap.start+gap.length==covered();
  }
  bool terminalEdited() const { return editedEnd; }
  bool sameRoot(const OriginRuns &other) const {
    return root.node == other.root.node && root.shift == other.root.shift &&
           editedEnd == other.editedEnd && endWriting == other.endWriting;
  }
  void replace(int pos, int removed, int added);
  void replace(int pos, int removed, QString inserted);
  std::optional<QString> text(int first, int length) const;
  std::optional<QString> materialize(const QString &basis, int first, int length) const;
  int covered() const;
  std::optional<Gap> gapAt(int at, int originalLength) const;
  [[nodiscard]] bool describe(Gap gap, int originalLength, Writeback writing);
  const Writeback *description(Gap gap) const;
  // Hidden syntax has a source interval but consumes no body text. Attach
  // its spelling to a surviving unit in this same root, not to a parallel
  // edit log. A subsequent deletion of that unit retires the attachment.
  [[nodiscard]] bool annotate(QStringView source, int position, int original, Writeback writing);
  std::shared_ptr<const Writeback> annotationAt(int pos) const;
  Run containing(int pos) const;
  bool intact(int length) const;

  // Existing formatting callers see only original ranges. The full version
  // visits authored leaves as well, in source order, in one pass.
  class Iterator {
    struct Level { Tree tree; int index; };
    QVector<Level> path;
    bool includeInput;
    void advance();
    friend class PieceText;
    Piece current() const { return path.constLast().tree.piece(path.constLast().index); }
  public:
    explicit Iterator(Tree tree, bool all = false);
    Run operator*() const { return current(); }
    std::shared_ptr<const Writeback> annotation() const {
      const auto part = current();
      return part.retained() && part.writing && !part.writing->consumed ? part.writing : nullptr;
    }
    Iterator &operator++() { ++path.last().index; advance(); return *this; }
    bool operator!=(std::nullptr_t) const { return !path.isEmpty(); }
  };
  Iterator begin() const { return Iterator(root); }
  std::nullptr_t end() const { return nullptr; }
};

// Published snapshots can outlive any importing buffer, including a
// QString::fromRawData view. Regular Qt-owned strings stay implicitly shared.
inline QString ownedText(QString text) {
  if (!text.isEmpty() && !text.capacity()) text.detach();
  return text;
}

// 【完备性约束】文档版本只有两种片段：初始原文和已写入的不可变内容。
// 不接受“只知道新增长度”的通知。旧版与新版共享未改的子树；删除后也
// 必须保留初始原文坐标，不能通过内容相等猜测重复行的归属。
class PieceText final {
  friend class SourceEdit::GapWriter;
  void splice(int at, int removed, QString value);
  SessionCache::Text basis;
  OriginRuns pieces;
  int length = 0;
  bool boundary(int at) const;
public:
  explicit PieceText(QString text = {});
  int size() const { return length; }
  const QString &original() const { return basis.get(); }
  void measure(SessionCache::Usage &usage) const { basis.measure(usage); pieces.measure(usage); }
  void park(SessionCache::Writer &writer) { basis.park(writer); pieces.park(writer); }
  const OriginRuns &ranges() const { return pieces; }
  [[nodiscard]] bool replace(int at, int removed, QString value);
  // before is the published text paired with this root. Only the supplied
  // changes may differ; a rejected batch never changes the live root.
  [[nodiscard]] bool applyChanges(QStringView before, QStringView after,
                                  const QList<TextDiff::Change> &changes);
  bool sharesLeafWith(int at, const PieceText &other, int there) const;
  std::optional<QString> text(int first, int length) const;
  template<class Keep, class Write> void visit(Keep keep, Write write) const {
    OriginRuns::Iterator it(pieces.root, true);
    for (; it != nullptr; ++it) {
      const auto piece = it.current();
      if (piece.retained()) keep(piece.original, piece.length);
      else write(piece.buffer.mid(piece.offset(), piece.length));
    }
  }
};

// Only surviving source ranges own cached formatting. Inserted text, even
// another copy of the same line, never acquires an old range by equality.
struct Origins {
  using Run = OriginRuns::Run;
  QString text, rich;
  OriginRuns runs;
  void reset(const QString &source, const QString &html);
  void replace(int pos, int removed, int added);
  void reformat(const QString &before, const QString &after);
  int original(int pos) const;
  bool intact() const;
};

QStringView literalFence(QStringView line, int overhang = 0);
bool proseLine(QStringView s);
// Reference definitions consume source units but produce no text. A
// partial reader gets their spelling, never their write coordinates.
class References final {
  QHash<int,int> past;
  QHash<int,int> joined, displayStops;
  QSet<int> silent;
  QHash<int,int> gaps;
  QString definitions;
public:
  void bind(const QString &source, QStringView body, bool hasRepair, const OriginRuns *retained);
  int skip(int start) const { return past.value(start,start); }
  int displayEnd(int lf) const { return displayStops.value(lf,lf); }
  int continuation(int lf) const { return joined.value(lf,lf); }
  bool hasPayload(int first) const { return !silent.contains(first); }
  bool adjacent(int lf,int start) const { return lf+1==start || gaps.value(lf,-1)==start; }
  QString contextual(const QString &part) const {
    if (definitions.isEmpty() || !part.contains(u'[')) return part;
    return definitions + part;
  }
};
// Track the structural column independently of authored indentation.
class InlineContext {
  // Zero denotes a quote prefix. Positive widths are relative list
  // indentation, in the same order as the containers in the source.
  QList<int> containers;
  int fence = 0, openingIndent = 0;
public:
  enum Kind { Prose, Open, Payload, Close };
  // A tab belongs to a single source offset but its expansion can
  // straddle the final list content column. Keep the unused columns.
  struct Line { Kind kind; int overhang; qsizetype prefix; };
private:
  Line scanWithParents(QStringView line,bool &intact);
public:
  Line scan(QStringView line);
  bool tableContinuation(QStringView row) const;
  bool allowsMarkup(QStringView line) { return scan(line).kind == Prose; }
  int delimiter() const { return fence; }
  int fenceIndent() const { return openingIndent; }
};
// Coordinates in the original Markdown, before inserting parser markers.
struct TableRows {
  int first, rows, columns;
  QSet<int> literalRows; // physical line numbers, including the full original spelling
};
QList<TableRows> tableRows(const QString &text);
QStringView tablePayload(QStringView line);
struct BlockSources {
  QList<TableRows> tables;
  QVector<int> starts, items;
};
BlockSources blockSources(const QString &text);
// Once a header is known its arity precedes optional inline syntax.
// With no header, recognize complete inline spans in isolation.
QList<QPair<int, int>> tableCells(const QString &line, int expected = 0);
inline constexpr QStringView cellBreak=u"&#x2029;";
// An entity inside code is literal. An unmatched opener cannot take the
// start of a complete span in the next paragraph. Use the same ownership
// to find both column boundaries and paragraph separators.
class CellCode final {
  struct Run { int past, paragraph; bool pairedHere; };
  QHash<int,int> ends;
public:
  static constexpr bool owns(bool same, bool pairedHere) { return same || !pairedHere; }
  explicit CellCode(QStringView field) {
    if (!field.contains(u'`')) return;
    QHash<int,Run> next;
    int paragraph=0;
    for (int i=int(field.size());i>0;) {
      if (field[i-1]!=u'`') {
        --i;
        if (field[i]==u'&' && field.sliced(i).startsWith(cellBreak)) {
          int first=i;
          while (first>0 && field[first-1]==u'\\') --first;
          if ((i-first)%2==0) ++paragraph;
        }
        continue;
      }
      const int past=i;
      while (i>0 && field[i-1]==u'`') --i;
      const int width=past-i;
      const auto later=next.constFind(width);
      const bool same=later!=next.cend() && later->paragraph==paragraph;
      if (later!=next.cend() && owns(same,later->pairedHere)) ends.insert(i,later->past);
      next.insert(width,{past,paragraph,same});
    }
  }
  int end(int start) const { return ends.value(start,start); }
};
static_assert(CellCode::owns(true,true) && CellCode::owns(false,false) && !CellCode::owns(false,true));
inline QList<QPair<int,int>> cellParagraphs(QStringView field) {
  if (!field.contains(cellBreak)) return {{0,int(field.size())}};
  const CellCode code(field);
  QList<QPair<int,int>> result;
  int start=0;
  for (int i=0; i<field.size();) {
    if (field[i]==u'\\' && i+1<field.size()) {
      i+=2;
    } else if (field[i]==u'`' && code.end(i)>i) {
      i=code.end(i);
    } else if (field[i]==u'&' && field.sliced(i).startsWith(cellBreak)) {
      result.append({start,i});
      i+=cellBreak.size();
      start=i;
    } else ++i;
  }
  result.append({start,int(field.size())});
  return result;
}
// A bare checkbox occupies its whole field. A task with a label needs
// a list prefix and a space after the closing bracket.
constexpr int tableTaskPrefix(QStringView field) {
  const bool bullet = field.size() >= 5 && field[0] == u'-' && field[1] == u' ';
  const int at = bullet ? 2 : 0;
  if (field.size() < at+3 || field[at] != u'[' || field[at+2] != u']') return 0;
  const auto mark = field[at+1];
  if (mark != u'x' && mark != u'X' && mark != u' ') return 0;
  if (field.size() == at+3) return at+3;
  return bullet && field[at+3] == u' ' ? at+4 : 0;
}
static_assert(tableTaskPrefix(u"[ ]") == 3 && tableTaskPrefix(u"- [X]") == 5 &&
              tableTaskPrefix(u"- [x] label") == 6 && !tableTaskPrefix(u"[x](target)") &&
              !tableTaskPrefix(u"- [x]label") && !tableTaskPrefix(u"&#91;x&#93;"));
// Markdown padding is horizontal ASCII whitespace. Other spaces, in
// particular NBSP and U+3000, are authored content even in an empty cell.
inline constexpr bool horizontalPadding(QChar c) {
  return c==u' ' || c==u'\t';
}
inline void trimCellPadding(QStringView line, int &left, int &right) {
  while (left < right && horizontalPadding(line.at(left))) ++left;
  while (right > left && horizontalPadding(line.at(right-1))) --right;
}
inline QString cellValue(QStringView line, QPair<int,int> range) {
  auto [left,right] = range;
  trimCellPadding(line,left,right);
  return line.sliced(left,right-left).toString();
}
QList<int> tableStarts(const QString &text);
QStringList declarations(QString css);
QString withoutProperty(const QString &css, const QString &property);
QString anchorId(const QString &tag);
// Punctuation at both ends keeps adjacent Markdown emphasis delimiters valid.
inline QString tabToken(const QString &marker) { return ":" + marker + "tab:"; }
bool balancedStyles(const QString &text);
QString splitStyles(const QString &text, const QString &marker = {}, QStringList *anchors = nullptr,
                    QStringList *paragraphs = nullptr, QSet<int> *legacy = nullptr);
// Empty marker = unspecified, L/C/R = explicit Markdown alignment.
struct TableLayout {
  QString alignment;
  int blankLines;
  bool joinsNext = false;
  // A literal task prefix is syntax only in the original GFM field.
  // A code span, escape or entity can render as exactly the same text.
  struct Task { int row, column; QString prefix; };
  QList<Task> tasks;
  // Physical row numbers in the prepared parser input, not in the file.
  int preparedFirst = -1;
  int preparedRows = 0;
};
// A frame inserted *within* a paragraph shares its closing boundary
// with the text that follows. A regular GFM table always ends a block.
inline constexpr QStringView tableContinuation = u"<!--guidance-table-continues-->";
using Columns = QList<TableLayout>;
// Already serialized fields, one per column. The first row is the header.
QString formatTable(const QList<QStringList> &rows, const QString &alignment,
                    const QString &indent = {}, const QHash<int,QString> &literal = {});
QString format(const QString &text, bool formulas = false,
               const Columns &alignments = {}, int first = 0, int last = -1);
QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak = {},
                      Columns *columns = nullptr, int *terminalFeeds = nullptr);
}
