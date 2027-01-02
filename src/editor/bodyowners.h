#pragma once
#include "document/sourceformat.h"
#include "document/columnkernel.h"
#include "document/switchkernel.h"
#include "document/formulasource.h"
#include "document/fenceboundary.h"
#include "document/markupkernel.h"
#include "document/ruleownership.h"
#include "document/tablecss.h"
#include "editor/blocksummary.h"

namespace Logical {
// This is the immutable correspondence at the last import/commit, not
// navigation data. Keys are surviving body positions, never screen rows,
// equal neighbouring text, live Qt object addresses or current table ranks.
class BodyOwners final {
  SourceFormat::BlockSources index;
  SourceFormat::References references;
  QHash<int, int> frames, items;
  QHash<int,int> emptyItems; // physical row start -> old paragraph boundary
  QVector<int> frameEdges, frameEnds;
  // Object identity belongs to the imported revision. Capturing the
  // metadata here makes deletion independent of the post-edit Qt view.
  struct Object {
    QString payload, alt, title;
    bool formula=false, display=false;
    ImageMeta::Placement placement;
    static Object read(const QTextCharFormat &format) {
      if (FormulaMeta::isFormula(format))
        return {format.stringProperty(FormulaMeta::Source),{},{},true,format.boolProperty(FormulaMeta::Display)};
      return {format.toImageFormat().name(),format.stringProperty(QTextFormat::ImageAltText),
              format.stringProperty(QTextFormat::ImageTitle),false,false,ImageMeta::Placement::read(format)};
    }
  };
  QHash<int,Object> objects;
  void bindObjects(QTextDocument *doc, QStringView body) {
    objects.clear();
    QTextCursor cursor(doc);
    for (qsizetype i=body.indexOf(QChar::ObjectReplacementCharacter); i>=0;
         i=body.indexOf(QChar::ObjectReplacementCharacter,i+1)) {
      if (i>=doc->characterCount()-1) break;
      cursor.setPosition(int(i));
      cursor.setPosition(int(i)+1,QTextCursor::KeepAnchor);
      const auto format=cursor.charFormat();
      if (format.isImageFormat()) objects.insert(int(i),Object::read(format));
    }
  }
  int terminalPoint = -1;
  // The native reader preserves the character but discards its count.
  // Bind the *paired source* width to the existing code group. A
  // subsequent paragraph split retains the group, not its old rank.
  QMap<quint64,int> pairedMarkers;
public:
  struct Slice { int first, last; };
  struct Fence {
    Slice opener, closer;
    int minimum;
  };
  static quint64 groupOf(const QTextBlock &b) {
    return b.blockFormat().property(BlockMeta::FenceOwner).toULongLong();
  }
  const Fence *extended(quint64 group) const {
    const auto it = extendedMarkers.constFind(group);
    return it == extendedMarkers.cend() ? nullptr : &it.value();
  }
  struct Line {
    Slice body, raw;
    int fence = 0;
    // Adjacent delimiters have an editable payload of length zero but
    // no line terminator yet. Its first insertion supplies this LF.
    bool implicit = false;
    int openingEnd = -1, closingEnd = -1;
    // The whole delimiter line owns its indentation and trailing spaces.
    // Only the marker interval may change when minimizing the width.
    Slice enclosure{-1,-1};
    // Only the final payload row owns the transition out of the group.
    bool finalRow = false;
  };
  struct Closure {
    int matchedEnd; // end of the physical delimiter which consumed the opener
    int sourceEnd;  // end of the whole old owner
    int bodyEnd;    // start of its last displayed block
  };
private:
  QHash<quint64,Fence> extendedMarkers;
  QVector<Line> lines;
  // An immutable binding has no QTextBlock handles. Bare delimiters inside
  // a code run are source positions even when none of their glyphs are
  // displayed. Index them together with literal rows, in source order.
  struct Edge {
    Closure scope;
    int marker;
    std::array<int,2> maxima{};
  };
  QVector<Edge> edges;
  std::array<int,2> summarize(int a,int z) {
    if (a>=z) return {};
    const int m=a+(z-a)/2;
    auto l=summarize(a,m), r=summarize(m+1,z);
    auto &node=edges[m];
    for (int i=0;i<2;++i)
      node.maxima[i]=int(EditKernel::longestCloser(l[i],r[i]));
    auto &width=node.maxima[node.marker<0];
    width=int(EditKernel::longestCloser(width,qAbs(node.marker)));
    return node.maxima;
  }
  const Edge *nextEdge(int a,int z,int from,int marker) const {
    if (a>=z || edges[z-1].scope.matchedEnd<=from) return nullptr;
    const int m=a+(z-a)/2;
    const auto &node=edges[m];
    if (!EditKernel::closerHere(node.maxima[marker<0],qAbs(marker))) return nullptr;
    if (node.scope.matchedEnd>from) {
      if (const auto *earlier=nextEdge(a,m,from,marker)) return earlier;
      if (RawCode::FenceBoundary{node.marker,true}.closes(marker)) return &node;
    }
    return nextEdge(m+1,z,from,marker);
  }
  // Structure is bound to the projection which received the edit. A pair
  // just completed in that projection is still two literal boundary rows
  // until the replacement has been installed. Letting it hide intermediate
  // frames here would destroy the positions needed to install that very
  // replacement. Mask only in the analysis input, at unchanged offsets.
  static QString projectedStructure(const QString &source, const QTextDocument *doc,
                                    const BlockSummary &blocks) {
    if (!blocks.any(Summary::SourceFence)) return source;
    QString structure = source;
    int cursor = 0;
    bool valid = true;
    auto nextBoundary = [&]() -> QStringView {
      while (cursor < source.size()) {
        const int start = cursor;
        const int lf = source.indexOf(u'\n',start);
        const int end = lf < 0 ? int(source.size()) : lf;
        cursor = end+1;
        const auto row = QStringView(source).sliced(start,end-start);
        if (RawCode::FenceBoundary::read(row).marker) return row;
      }
      return {};
    };
    const bool bound = blocks.visitFences(doc,[&](const QTextBlock &block) {
      if (!valid) return;
      if (Markdown::sourceLine(block)) {
        const auto value = block.text();
        if (!RawCode::FenceBoundary::read(value).marker) return;
        const auto row = nextBoundary();
        if (row!=value) { valid=false; return; }
        const auto start = row.data()-source.constData();
        std::fill_n(structure.begin()+start,row.size(),u' ');
      } else if (Markdown::code(block) && !Markdown::sameCodeBlock(block.previous(),block)) {
        const auto open = RawCode::FenceBoundary::read(nextBoundary());
        if (!open.marker) { valid=false; return; }
        for (;;) {
          const auto close = RawCode::FenceBoundary::read(nextBoundary());
          if (!close.marker) { valid=false; return; }
          if (close.closes(open.marker)) break;
        }
      }
    });
    return bound && valid && nextBoundary().isNull() ? structure : source;
  }
  // A code run consumes all its source rows, including rows without
  // glyphs. Only a complete verified run publishes its insertion sites.
  bool bindFence(QStringView raw, QStringView body, const QTextDocument *document,
                 int marker, int &x, int &y) {
    int at = y;
    while (at < body.size() && body[at]==u'\n' && !Markdown::code(document->findBlock(at))) ++at;
    auto block = document->findBlock(at);
    if (!Markdown::code(block) || block.position()!=at) return false;
    const auto group = block.blockFormat().property(BlockMeta::FenceOwner).toULongLong();
    const auto checkpoint = lines.size();
    const int header = int(raw.lastIndexOf(u'\n',x-2))+1;
    const auto edgeStart=edges.size();
    const auto opening = RawCode::FenceBoundary::read(raw.sliced(header,x-1-header));
    if (opening.marker!=marker) return false;
    if (opening.bare)
      edges.append({{x-1,0,0},marker});
    int openingEnd=header;
    while (openingEnd<x-1 && raw[openingEnd]==u' ') ++openingEnd;
    openingEnd+=qAbs(marker);
    qint64 minimum = 3;
    for (int pos=x; pos<=raw.size();) {
      const auto lf = raw.indexOf(u'\n',pos);
      const int end = lf<0 ? int(raw.size()) : int(lf);
      const auto row = raw.sliced(pos,end-pos);
      const auto token=RawCode::FenceBoundary::read(row);
      if (token.bare) edges.append({{end,0,0},token.marker});
      if (token.closes(marker)) {
        if (lines.size()==checkpoint && block.length()==1) {
          lines.append({{at,at},{pos,pos},marker,true});
          ++at;
          block = block.next();
        }
        if (lines.size()==checkpoint || (block.isValid() && Markdown::sameCodeBlock(block.previous(),block))) break;
        int closingEnd=end;
        while (closingEnd>pos && raw[closingEnd-1].isSpace()) --closingEnd;
        for (int n=checkpoint; n<lines.size(); ++n) {
          lines[n].openingEnd=openingEnd;
          lines[n].closingEnd=closingEnd;
          lines[n].enclosure={header,end};
        }
        lines.last().finalRow=true;
        for (auto n=edgeStart; n<edges.size(); ++n) {
          edges[n].scope.sourceEnd=end;
          edges[n].scope.bodyEnd=lines.last().body.first;
        }
        x = end+1;
        y = at;
        if (group && qAbs(token.marker)>3)
          extendedMarkers.insert(group, {{openingEnd-qAbs(marker),openingEnd},
                                         {closingEnd-qAbs(token.marker),closingEnd},int(minimum)});
        if (group) pairedMarkers.insert(group,opening.marker);
        return true;
      }
      // Already visiting the exact payload for this binding. A closing
      // row never contributes to the width of its own container.
      minimum = token.enclosingWidth(marker<0,minimum);
      if (!Markdown::code(block) || block.position()!=at ||
          (lines.size()!=checkpoint && !Markdown::sameCodeBlock(block.previous(),block)) ||
          at+block.length()-1>body.size() || row!=body.sliced(at,block.length()-1)) break;
      lines.append({{at,at+block.length()-1},{pos,end},marker});
      at += block.length();
      block = block.next();
      pos = end+1;
    }
    edges.resize(edgeStart);
    lines.resize(checkpoint);
    return false;
  }
  struct RuleRow { int lower; Slice source; };
  QHash<int,Slice> rulers;
  void bindRules(const QList<RuleRow> &rows,QStringView body,const QTextDocument *document) {
    for (qsizetype i=0;i<rows.size();) {
      const auto start=i;
      const int lower=rows.at(i).lower;
      while (i<rows.size() && rows.at(i).lower==lower) ++i;
      QList<int> points;
      for (int p=lower;p<body.size() && body[p]==u'\n';++p) {
        const auto b=document->findBlock(p);
        if (b.position()==p && b.length()==1 && Markdown::horizontalRule(b) && !QTextCursor(b).currentTable())
          points.append(p);
      }
      if (!RuleKernel::aligned(i-start,points.size())) continue;
      for (qsizetype k=0;k<points.size();++k)
        rulers.insert(points.at(k),rows.at(start+k).source);
    }
  }
  // Spaces and tabs at the physical end of the file may lie beyond
  // the last visible character. Keep that suffix outside the raw grant
  // even after an initial insertion turns the blank into a populated row.
  static int paddingStart(QStringView raw,int lower) {
    int at=int(raw.size());
    while (at>lower && (raw[at-1]==u' ' || raw[at-1]==u'\t')) --at;
    return at;
  }
  // Bind item ranks before pairing visible text. A glyphless item has a
  // physical marker but no text for the ordinary line iterator to consume.
  void bindItems(const BlockSummary &blocks) {
    int i=0;
    blocks.visit(Summary::ListItem,[&](const QTextBlock &b) {
      if (i<index.items.size()) {
        const int row=index.items.at(i);
        const int end=b.position()+b.length()-1;
        items.insert(end,row);
        if (b.length()==1 && !Markdown::verbatim(b) && !QTextCursor(b).currentTable())
          emptyItems.insert(index.starts.at(row),end);
      }
      ++i;
    });
    if (i!=index.items.size()) {
      items.clear();
      emptyItems.clear();
    }
  }
  // Record ordinal pairs only where every nonempty body line has exactly
  // one source row. The actual row is checked again at the insertion seam.
  // In particular, a repeated line cannot borrow an equal neighbour.
  void bindLines(QStringView raw, QStringView body, const QTextDocument *document, int x = 0, int y = 0) {
    const auto checkpoint = lines.size();
    const auto edgeStart=edges.size();
    const auto rollback=[&] { lines.resize(checkpoint); edges.resize(edgeStart); };
    auto next = [this,document,&y,body](QStringView input, int &at, bool physical=false) -> std::optional<Slice> {
      while (at < input.size()) {
        if (physical) {
          const auto past=references.skip(at);
          if (past!=at) {
            // The definition can still be visible while leaving its E
            // row. Only that literal projection retains a body interval.
            int probe=y;
            while (probe<body.size() && body[probe]==u'\n') ++probe;
            const int start=std::exchange(at,past);
            if (document && probe<body.size()) {
              const auto b=document->findBlock(probe);
              if (Markdown::sourceLine(b) && b.position()==probe && b.length()==past-start &&
                  input.sliced(start,past-start-1)==b.text()) return Slice{start,past-1};
            }
            continue;
          }
        }
        const int start = at;
        const int lf = int(input.indexOf(u'\n', start));
        const int end = lf < 0 ? int(input.size()) : lf;
        at = end+1;
        if (end > start) return Slice{start, end};
      }
      return {};
    };
    QList<RuleRow> candidates;
    int delimiter = 0;
    while (auto left = next(raw, x, true)) {
      const auto line = raw.sliced(left->first, left->last-left->first);
      const auto boundary = RawCode::FenceBoundary::read(line);
      const bool display = line.trimmed().startsWith(u"$$") || line.trimmed().startsWith(u"\\[");
      // A pending E row still owns its physical source even if the
      // freshly committed spelling will be silent in the next projection.
      const bool silent=!references.hasPayload(left->first);
      if (document && !delimiter && (boundary.marker || display || silent)) {
        int probe = y;
        const auto right = next(body, probe);
        if (right && Markdown::sourceLine(document->findBlock(right->first)) &&
            body.sliced(right->first,right->last-right->first) == line) {
          lines.append({*right,*left});
          if (boundary.bare) edges.append({{left->last,left->last,right->first},boundary.marker});
          y = probe;
          continue;
        }
      }
      if (document && !delimiter && boundary.marker && bindFence(raw,body,document,boundary.marker,x,y))
        continue;
      // A fence contributes its contents but not its delimiters to the
      // logical line rank. Never drop a literal fence inside a longer one.
      const int previous = delimiter;
      boundary.consume(delimiter);
      if (previous != delimiter) continue;
      if (!delimiter) {
        const int at=emptyItems.value(left->first,-1);
        if (at>=0) {
          while (y<at && y<body.size() && body.at(y)==u'\n') ++y;
          if (y!=at || at>body.size() || (at<body.size() && body.at(at)!=u'\n')) { rollback(); return; }
          lines.append({{at,at},*left});
          y=at+int(at<body.size());
          continue;
        }
      }
      if (!delimiter && !display && silent) {
        if (document && (Markdown::RuleOwnership::candidate(line) ||
                         Markdown::RuleOwnership::candidate(SourceFormat::tablePayload(line))))
          candidates.append(RuleRow{y,*left});
        continue;
      }
      if (!delimiter) {
        while (left->last<raw.size()) {
          const int past=references.displayEnd(left->last);
          if (past<=left->last || past>raw.size()) break;
          const int lf=int(raw.indexOf(u'\n',past));
          left->last=lf<0 ? int(raw.size()) : lf;
          x=left->last+1;
        }
      }
      const auto right = next(body, y);
      if (!right) { rollback(); return; }
      // A pending literal still owns one physical row until the render
      // projection is installed. Only a rendered inline run consumes LFs.
      if (!delimiter && !display && (!document || !Markdown::sourceLine(document->findBlock(right->first)))) {
        const int end=references.continuation(left->last);
        if (end>left->last && end<=raw.size()) {
          left->last=end;
          x=end+1;
        }
      }
      if (!delimiter && !display && left->last==raw.size() && right->last==body.size() &&
          !body.back().isSpace() && (!document || !Markdown::verbatim(document->findBlock(right->first)))) {
        const int end=paddingStart(raw,left->first);
        if (end>left->first) left->last=end;
      }
      lines.append({*right, *left});
    }
    if (next(body, y)) rollback();
    else if (!candidates.isEmpty()) bindRules(candidates,body,document);
  }
public:
  // Compare at the original column, never by searching for an equal
  // glyph. Literal U+FFFC and encoded entities are not inline objects.
  bool sameObject(int at, QStringView raw) const {
    const auto expected=objects.constFind(at);
    const bool dollar=raw.startsWith(u'$');
    const bool formula=dollar || raw.startsWith(u"\\(") || raw.startsWith(u"\\[");
    const bool image=raw.startsWith(u"![") || raw.startsWith(u"<img",Qt::CaseInsensitive);
    if (!formula && !image) return expected==objects.cend();
    if (expected==objects.cend()) return false;
    Object actual;
    if (formula) {
      const bool display=raw.startsWith(u"$$") || raw.startsWith(u"\\[");
      const int width=dollar && !display ? 1 : 2;
      if (raw.size()<=2*width) return false;
      actual={Formula::Payload::read(raw.sliced(width,raw.size()-2*width).trimmed()),{},{},true,display};
    } else {
      QTextDocument parsed;
      parsed.setUndoRedoEnabled(false);
      parsed.setLayoutEnabled(false);
      Markdown::read(&parsed,raw.toString());
      const auto part=parsed.begin().begin();
      if (part.atEnd() || !part.fragment().charFormat().isImageFormat()) return false;
      actual=Object::read(part.fragment().charFormat());
    }
    return OwnerKernel::occupied(true,true,actual.formula==expected->formula,
        actual.payload==expected->payload && actual.alt==expected->alt && actual.title==expected->title &&
        actual.placement==expected->placement,
        actual.display==expected->display);
  }
  bool objectColumns(const SourceFormat::CursorMap &map, QStringView source, int offset) const {
    for (qsizetype i=map.plain.indexOf(QChar::ObjectReplacementCharacter); i>=0;
         i=map.plain.indexOf(QChar::ObjectReplacementCharacter,i+1)) {
      const auto token=map.at(int(i));
      if (token.first<0 || token.last<token.first || token.last>=source.size() ||
          !sameObject(offset+int(i),source.sliced(token.first,token.last-token.first+1))) return false;
    }
    return true;
  }
  QString contextual(const QString &part) const { return references.contextual(part); }
  bool adjacent(int lf,int start) const { return references.adjacent(lf,start); }
  bool hides(const QTextBlock &block) const {
    const auto line=lineAt(block.position());
    return line && line->body.first==block.position() && line->body.last==block.position()+block.length()-1 &&
           references.skip(line->raw.first)==line->raw.last+1;
  }
  std::optional<Slice> ruleAt(int oldPosition) const {
    const auto it=rulers.constFind(oldPosition);
    if (it==rulers.cend()) return {};
    return it.value();
  }
  int terminal() const { return terminalPoint; }
  // Projecting the caret after a final fence moves no existing owner.
  void setTerminal(int sourceEnd) { terminalPoint=sourceEnd; }
  int opening(const QTextBlock &block) const {
    const auto format = block.blockFormat();
    const auto group = format.property(BlockMeta::FenceOwner).toULongLong();
    return pairedMarkers.value(group,format.intProperty(BlockMeta::NewFence));
  }
  std::optional<Closure> nextClosure(int after,int marker) const {
    if (marker)
      if (const auto *edge=nextEdge(0,int(edges.size()),after,marker)) return edge->scope;
    return {};
  }
  std::optional<Line> lineAt(int body) const {
    const auto it = std::lower_bound(lines.cbegin(), lines.cend(), body,
        [](const Line &line, int pos) { return line.body.last < pos; });
    if (it == lines.cend() || body < it->body.first) return {};
    return *it;
  }
  // Reverse the same ordered binding, without assigning a hidden gap
  // or a skipped reference definition to an equal-looking neighbour.
  std::optional<Line> sourceLineAt(int raw) const {
    if (raw<0) return {};
    const auto it=std::lower_bound(lines.cbegin(),lines.cend(),raw,
        [](const Line &line,int pos) { return line.raw.last<pos; });
    if (it==lines.cend() || it->raw.first<0 || it->raw.last<0 ||
        !SwitchKernel::contains(it->raw.first,it->raw.last,raw)) return {};
    return *it;
  }
  // Compute the two neighbours in pre-command coordinates. An empty
  // paragraph is replaced in place. A populated one stays on the left
  // and the new paragraph will be inserted after its final character.
  struct BlockSite {
    int at;
    QString leading, trailing;
  };
  std::optional<BlockSite> blankSite(const QTextBlock &row, const QString &raw, int inserted=0) const {
    if (!row.isValid() || QTextCursor(row).currentTable() || inserted<0 ||
        (inserted && (inserted!=row.length() || !row.position()))) return {};
    // For a draft paragraph the leading LF and all its glyphs are new.
    // Only later neighbours need translation to pre-input coordinates.
    auto before=inserted || row.length()==1 ? row.previous() : row;
    auto after=row.next();
    const auto blank=[](const QTextBlock &b) {
      return b.isValid() && b.length()==1 && Markdown::bodyLine(b) &&
             !Markdown::sourceLine(b) && !QTextCursor(b).currentTable();
    };
    int left=0, right=0;
    while (blank(before)) { ++left; before=before.previous(); }
    while (blank(after)) { ++right; after=after.next(); }
    int low=0, high=int(raw.size());
    bool frame=false;
    bool emptyLeft=false, emptyRight=false;
    if (before.isValid()) {
      if (auto *table=QTextCursor(before).currentTable()) {
        low=frameEnd(table->firstPosition()-1,*table);
        if (low<0) return {};
        frame=!left;
        if (left) --left; // the table already owns one exit row
      } else {
        const auto line=lineAt(before.position());
        if (line) low=line->fence ? line->enclosure.last : line->raw.last;
        else if (before.length()==1) emptyLeft=true;
        else return {};
      }
      left+=2;
    }
    if (after.isValid()) {
      if (auto *table=QTextCursor(after).currentTable()) {
        const auto bound=this->frame(table->firstPosition()-1-inserted,*table);
        if (!bound) return {};
        high=TableCss::attached(raw,bound->start).first;
      } else {
        const auto line=lineAt(after.position()-inserted);
        if (line) high=line->fence ? line->enclosure.first : line->raw.first;
        else if (after.length()==1) emptyRight=true;
        else return {};
      }
      right+=2;
    } else if (right) right+=2;
    if (low<0 || high<low || high>raw.size() || (emptyLeft && emptyRight)) return {};
    // A glyphless structural neighbour has no text rank. The gap ends
    // at its first physical unit, never at the next visible glyph.
    if (emptyRight) {
      high=low;
      while (high<raw.size() && raw.at(high)==u'\n') ++high;
      if (high==raw.size() || references.hasPayload(high)) return {};
    }
    if (emptyLeft) {
      low=high;
      while (low && raw.at(low-1)==u'\n') --low;
      if (!low || references.hasPayload(int(raw.lastIndexOf(u'\n',low-1))+1)) return {};
    }
    // A previous save during a partial input may have already written
    // the frame continuation. The marker is an owner, never an empty LF.
    if (frame) {
      int start=low;
      while (start<high && raw.at(start)==u'\n') ++start;
      const auto gap=QStringView(raw).sliced(start,high-start);
      if (gap.startsWith(SourceFormat::tableContinuation)) {
        const int end=start+int(SourceFormat::tableContinuation.size());
        if (end>=high || raw.at(end)!=u'\n') return {};
        low=end;
        frame=false;
      }
    }
    for (int p=low;p<high;++p) {
      if (raw.at(p)==u'\n') continue;
      if (p-low<left || (references.hasPayload(p) && references.skip(p)==p)) return {};
      high=p;
      right=2;
      break;
    }
    const int reused=int(MarkupKernel::gapPrefix(frame,left,high-low));
    QString leading((frame ? 1 : left)-reused,u'\n');
    if (frame) leading+=SourceFormat::tableContinuation.toString()+QStringLiteral("\n\n");
    return BlockSite{low+reused,leading,QString(qMax(0,right-(high-low-reused)),u'\n')};
  }
  void bind(const QString &source, QTextDocument *doc, const BlockSummary &blocks, QStringView body,
            const SourceFormat::OriginRuns *retained=nullptr) {
    // Bind before any command runs. Padding can occupy physical space
    // past the final empty caret. It belongs to the original spelling.
    terminalPoint = -1;
    const auto last = doc->lastBlock();
    if (last.length()==1 && Markdown::bodyLine(last) && !Markdown::sourceLine(last)) {
      const int at=paddingStart(source,0);
      if (!at || source[at-1]==u'\n') terminalPoint = at;
      else if (!body.isEmpty()) terminalPoint = int(source.size());
    }
    frames.clear();
    pairedMarkers.clear();
    extendedMarkers.clear();
    references.bind(source,body,blocks.any(Summary::SourceLine),retained);
    bindObjects(doc,body);
    frameEdges.clear();
    items.clear();
    index = {};
    const auto tables = Markdown::tables(doc);
    lines.clear();
    edges.clear();
    rulers.clear();
    const auto *literal = blocks.any(Summary::Fence | Summary::Ruler) ? doc : nullptr;
    const bool lists = blocks.current(doc) && blocks.any(Summary::ListItem);
    emptyItems.clear();
    if (lists || !tables.isEmpty())
      index = SourceFormat::blockSources(projectedStructure(source,doc,blocks));
    if (lists) bindItems(blocks);
    if (tables.isEmpty()) {
      bindLines(source,body,literal);
      summarize(0,int(edges.size()));
      return;
    }
    if (index.tables.size() == tables.size()) {
      frameEdges.fill(-1, tables.size());
      frameEnds.fill(-1, tables.size());
      for (int i = 0; i < tables.size(); ++i) {
        const auto *t = tables.at(i);
        auto &grid = index.tables[i];
        // A saved repair may already parse as the complete table while
        // the live projection still holds part of it as source rows.
        // The old frame owns only its actual rows until that projection
        // is replaced. Verify each held line at its original address.
        if (grid.columns==t->columns() && grid.rows>t->rows()) {
          auto pending=doc->findBlock(t->lastPosition()+1).next();
          int n=t->rows()+1;
          while (n<=grid.rows && Markdown::sourceLine(pending)) {
            const auto first=index.starts.at(grid.first+n);
            const auto end=index.starts.at(grid.first+n+1)-1;
            if (QStringView(source).sliced(first,end-first)!=pending.text()) break;
            pending=pending.next();
            ++n;
          }
          if (n>grid.rows) grid.rows=t->rows();
        }
        if (t->rows() == grid.rows && t->columns() == grid.columns) {
          frameEdges[i] = t->firstPosition()-1;
          frames.insert(t->firstPosition()-1, i);
          frameEnds[i]=t->lastPosition();
        }
      }
    }
    // A table is an exact synchronisation point. Neither the number of
    // paragraphs in a cell nor the adjacent hidden CSS affects the next
    // prose range. An unpaired interval cannot shift another interval.
    if (!tables.isEmpty() && frames.size() == tables.size()) {
      int x = 0, y = 0;
      for (int i = 0; i < tables.size(); ++i) {
        const auto grid = index.tables.at(i);
        const int left = TableCss::attached(source, index.starts.at(grid.first)).first;
        const int right = tables.at(i)->firstPosition()-1;
        if (left >= x && right >= y)
          bindLines(QStringView(source).first(left), body.first(right), literal, x, y);
        x = index.starts.at(grid.first+grid.rows+1);
        y = tables.at(i)->lastPosition()+1;
      }
      bindLines(source, body, literal, x, y);
    }
    summarize(0,int(edges.size()));
  }
  bool empty() const { return frames.isEmpty() && items.isEmpty(); }
  // Store the complete old extent once. An interior payload row never
  // acquires the outer fence. Frame styles stay in their own raw pieces.
  void bindOwners(const QString &source,SourceFormat::CursorMap &map) const {
    int start=-1;
    for (const auto &line:lines) {
      if (!line.fence) {
        map.bindOwner(line.body.first,line.body.last,line.raw.first,line.raw.last,source.size());
        continue;
      }
      if (start<0) start=line.body.first;
      if (line.finalRow) {
        map.bindOwner(start,line.body.last,line.enclosure.first,line.enclosure.last,source.size());
        start=-1;
      }
    }
    // Structural ranks survive a failed lexical alignment elsewhere in
    // the section. Repeated evidence for the same interval is idempotent.
    for (auto it=emptyItems.cbegin();it!=emptyItems.cend();++it) {
      const auto range=item(it.value());
      if (range && range->first==it.key())
        map.bindOwner(it.value(),it.value(),range->first,range->last,source.size());
    }
    for (auto it=rulers.cbegin();it!=rulers.cend();++it)
      map.bindOwner(it.key(),it.key(),it->first,it->last,source.size());
    for (int i=0;i<frameEdges.size();++i) {
      if (frameEdges.at(i)<0) continue;
      const auto grid=index.tables.at(i);
      map.bindOwner(frameEdges.at(i)+1,frameEnds.at(i),index.starts.at(grid.first),
                    index.starts.at(grid.first+grid.rows+1)-1,source.size());
    }
  }
  // Resolve glyphless rows using the frozen binding, after text alignment.
  // A visible LF at the end of a run is not the last payload LF in Markdown.
  // Keep both sides of the token so the edits on either side cannot claim
  // any of the delimiter. A retained ruler likewise owns every marker.
  void constrainSeparators(const QString &source, const SourceFormat::OriginRuns &runs,
                           SourceFormat::CursorMap &map) const {
    bindOwners(source,map);
    QList<SourceFormat::CursorMap::Token> fixed;
    auto retain=runs.begin();
    for (const auto &line:lines) {
      if (!line.finalRow) continue;
      const int i=line.body.last;
      if (i<0 || i>=map.plain.size() || map.plain.at(i)!=u'\n') continue;
      while (retain!=nullptr && (*retain).original+(*retain).length<=i) ++retain;
      const bool kept=retain!=nullptr && (*retain).original<=i;
      const int outer=line.enclosure.last;
      if (line.raw.last<0 || line.raw.last>=outer || outer>source.size()) continue;
      const bool physical=outer<source.size() && source.at(outer)==u'\n';
      if (!ColumnKernel::edgeAvailable(kept,physical)) {
        map.sourceStart[i]=-1;
        continue;
      }
      const int a=int(ColumnKernel::edgeFirst(line.raw.last,outer,kept));
      const int z=int(ColumnKernel::edgeLast(outer,physical));
      map.sourceStart[i]=a;
      fixed.append({a,a,z});
    }
    for (auto it=rulers.cbegin();it!=rulers.cend();++it) {
      const int i=it.key();
      const auto range=it.value();
      if (i<0 || i>=map.plain.size() || map.plain.at(i)!=u'\n' ||
          range.first<0 || range.first>=range.last || range.last>source.size()) continue;
      map.sourceStart[i]=range.first;
      fixed.append({range.first,range.first,range.last-1});
    }
    if (fixed.isEmpty()) return;
    // Keep structural bindings ahead of lexical hints at the same offset.
    fixed.append(map.compounds);
    std::stable_sort(fixed.begin(),fixed.end(),[](const auto &a,const auto &b) {
      return a.anchor<b.anchor;
    });
    map.compounds=std::move(fixed);
  }
  // A retained frame marker belongs to the first physical source unit,
  // even when diff alignment only found the text of the first cell.
  // Restrict the right edge of the preceding edit before Edit stages it.
  void constrainFrameStarts(const QString &source,const SourceFormat::OriginRuns &runs,
                            SourceFormat::CursorMap &map) const {
    if (frames.isEmpty()) return;
    int oldStop=0, newStop=0;
    for (const auto run : runs) {
      const int edge=run.original;
      if ((edge!=oldStop || run.start!=newStop) && edge>=0 && edge<map.sourceStart.size()) {
        const int ordinal=frames.value(edge,-1);
        if (ordinal>=0) {
          const int first=index.starts.at(index.tables.at(ordinal).first);
          const int limit=TableCss::attached(source,first).first;
          map.sourceStart[edge]=map.sourceStart.at(edge)<0 ? limit : qMin(map.sourceStart.at(edge),limit);
        }
      }
      oldStop=edge+run.length;
      newStop=run.start+run.length;
    }
  }
  struct Grid { int ordinal, start; };
  // Only an unchanged snapshot can use these original coordinates. The
  // caller verifies the live frame again before navigating to a cell.
  int originalFrameEdge(int sourceRow) const {
    if (frameEdges.isEmpty()) return -1;
    const auto it = std::upper_bound(index.tables.cbegin(), index.tables.cend(), sourceRow,
        [](int row, const auto &table) { return row < table.first; });
    if (it == index.tables.cbegin() || sourceRow > (it-1)->first + (it-1)->rows) return -1;
    return frameEdges.at(it-index.tables.cbegin()-1);
  }
  std::optional<Grid> frame(int original, const QTextTable &table) const {
    const int number = frames.value(original, -1);
    if (number < 0) return {};
    const auto grid = index.tables.at(number);
    if (grid.columns != table.columns() || grid.rows != table.rows()) return {};
    return Grid{number, index.starts.at(grid.first)};
  }
  // A row with ambiguous separators has one literal owner. No individual
  // field can borrow this grant. The live marker survives a save until leave.
  std::optional<Slice> physicalRow(int original, const QTextTable &table, int row) const {
    const auto bound=frame(original,table);
    if (!bound || row<=0 || row>=table.rows()) return {};
    const int n=index.tables.at(bound->ordinal).first+1+row;
    return Slice{index.starts.at(n),index.starts.at(n+1)-1};
  }
  int frameEnd(int original, const QTextTable &table) const {
    const auto bound=frame(original,table);
    if (!bound) return -1;
    const auto grid=index.tables.at(bound->ordinal);
    return index.starts.at(grid.first+grid.rows+1)-1;
  }
  std::optional<Slice> item(int end) const {
    const int n = items.value(end, -1);
    if (n < 0) return {};
    return Slice{index.starts.at(n), index.starts.at(n+1)-1};
  }
  std::optional<Slice> cell(const QString &source, const SourceFormat::Origins &visible,
                            const QTextTable &table, const QTextTableCell &cell) const {
    const int edge = visible.original(table.firstPosition()-1);
    const int number = frames.value(edge, -1);
    if (number < 0 || !cell.isValid() || cell.rowSpan() != 1 || cell.columnSpan() != 1) return {};
    const auto grid = index.tables.at(number);
    if (grid.columns != table.columns() || grid.rows != table.rows()) return {};
    const int row = grid.first+cell.row()+int(cell.row() > 0);
    const int at = index.starts.at(row);
    const auto line = source.mid(at, index.starts.at(row+1)-1-at);
    const auto cells = SourceFormat::tableCells(line,grid.columns);
    if (cells.size() != grid.columns) return {};
    auto [left, right] = cells.at(cell.column());
    const int padding = left;
    SourceFormat::trimCellPadding(line, left, right);
    if (left == right && right-padding > 1) left = right = padding+(right-padding)/2;
    return Slice{at+left, at+right};
  }
  // A cell paragraph marker is one logical LF but several source units.
  // Use the original point: a paste can already have split the live row.
  std::optional<Line> cellParagraph(const QString &source,const SourceFormat::Origins &visible,
                                    const QTextTable &table,const QTextTableCell &slot,int point) const {
    const auto field=cell(source,visible,table,slot);
    if (!field) return {};
    const int begin=visible.original(slot.firstPosition()-1)+1;
    const int end=visible.original(slot.lastPosition());
    if (begin<=0 || point<begin || point>end || end>visible.text.size()) return {};
    const auto body=QStringView(visible.text).sliced(begin,end-begin);
    const auto raw=QStringView(source).sliced(field->first,field->last-field->first);
    const auto parts=SourceFormat::cellParagraphs(raw);
    if (body.count(u'\n')+1!=parts.size()) return {};
    const int offset=point-begin;
    const auto preceding=body.first(offset);
    const auto part=parts.at(preceding.count(u'\n'));
    const int first=int(preceding.lastIndexOf(u'\n'))+1;
    const int lf=int(body.indexOf(u'\n',offset));
    return Line{{begin+first,lf<0 ? end : begin+lf},
                {field->first+part.first,field->first+part.second}};
  }
};
} // namespace Logical
