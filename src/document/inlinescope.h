#pragma once
#include "document/htmlmask.h"
#include "document/inlinekernel.h"
#include "document/location.h"
#include "document/escapekernel.h"
#include "document/parserbytes.h"
#include "document/sourceformat.h"
#include <QBitArray>
#include <QByteArrayView>
#include <QStringList>
#include <md4c.h>
#include <algorithm>
#include <cstdint>
#include <limits>

namespace Markdown {
static_assert(std::numeric_limits<MD_SIZE>::digits==32 && !std::numeric_limits<MD_SIZE>::is_signed);
inline constexpr unsigned readerFlags = MD_FLAG_NOINDENTEDCODEBLOCKS | MD_FLAG_PERMISSIVEAUTOLINKS |
                                        MD_FLAG_TABLES | MD_FLAG_STRIKETHROUGH |
                                        MD_FLAG_TASKLISTS | MD_FLAG_UNDERLINE;

struct InlineSpan { qsizetype first=-1, last=-1; };

// A table code block owns exactly one complete field. Its payload is
// literal even if the source being edited is incomplete code. Use this
// same recognizer before diagnostics, TeX tokenization and object import.
struct CodeCell {
  qsizetype start;
  QString spelling, language, body;
  static constexpr QStringView opening=u"<pre><code class=\"language-";
  static constexpr QStringView closing=u"</code></pre>";
  static constexpr QStringView style=u"\" style=\"";

  static qsizetype separator(QStringView field) {
    if (!field.startsWith(opening) || !field.endsWith(closing)) return -1;
    const auto stop=field.size()-closing.size();
    bool styled=false;
    for (auto i=opening.size(); i<stop; ++i) {
      const auto c=field.at(i);
      if (c==u'"') {
        if (!styled && field.sliced(i,stop-i).startsWith(style)) {
          styled=true;
          i+=style.size()-1;
          continue;
        }
        if (i+1>=stop || field.at(i+1)!=u'>') return -1;
        const auto text=field.sliced(i+2,stop-i-2);
        if (text.contains(u'<') || text.contains(u'\n')) return -1;
        return i;
      }
      if (c==u'<' || c==u'>' || c==u'|' || c==u'\r' || c==u'\n') return -1;
    }
    return -1;
  }
  static bool owns(QStringView field) { return separator(field)>=0; }
  // Coordinates always refer to the original physical row. Trimming
  // and paragraph splitting must be identical for shielding, formula
  // scanning and repair. A separator inside a code span is not a cut.
  struct Field {
    int first, stop;
    qsizetype separator;
    bool literal() const { return separator>=0; }
  };
  static QList<Field> fields(const QString &line,int columns) {
    QList<Field> result;
    for (auto [a,z]:SourceFormat::tableCells(line,columns)) {
      SourceFormat::trimCellPadding(line,a,z);
      const auto cell=QStringView(line).sliced(a,z-a);
      for (auto [p,q]:SourceFormat::cellParagraphs(cell))
        result.append({a+p,a+q,separator(cell.sliced(p,q-p))});
    }
    return result;
  }
  static QList<CodeCell> collect(const QString &source) {
    QList<CodeCell> result;
    if (!source.contains(opening)) return result;
    const auto index=SourceFormat::blockSources(source);
    for (const auto &table:index.tables) {
      for (int row=table.first; row<=table.first+table.rows; ++row) {
        if (row==table.first+1) continue;
        const int start=index.starts.at(row);
        const auto line=source.mid(start,index.starts.at(row+1)-1-start);
        if (!line.contains(opening)) continue;
        for (const auto part:fields(line,table.columns)) {
          if (!part.literal()) continue;
          const auto field=QStringView(line).sliced(part.first,part.stop-part.first);
          const auto at=part.separator;
          result.append({start+part.first,field.toString(),field.sliced(opening.size(),at-opening.size()).toString(),
                         field.sliced(at+2,field.size()-closing.size()-at-2).toString()});
        }
      }
    }
    return result;
  }
};

// MD4C sees one connected input. Its unmatched *literal* events, unlike
// delimiters of successfully parsed spans, retain their original byte
// offsets. Store damage in physical rows, not in parser paragraph numbers.
class InlineRows final {
  struct Row {
    qsizetype first;
    qsizetype unresolved = 0, past = 0;
    bool fault = false;
    bool ink = false;
    bool opaqueBreak = false;
    bool soft = false, lineBreak = false;
    bool glyph = false;
    void literal(QByteArrayView part) {
      if (part.contains('$') || part.contains('`') || part.contains("](") || part.contains("![")) {
        fault = true;
        return;
      }
      const auto underscores = part.count('_');
      for (qsizetype i = 0; i < part.size();) {
        const char c = part[i++];
        if (!InlineKernel::punctuation(c)) continue;
        const auto start = i-1;
        while (i < part.size() && part[i] == c) ++i;
        const bool left = start && !QChar::fromLatin1(part[start-1]).isSpace();
        const bool right = i < part.size() && !QChar::fromLatin1(part[i]).isSpace();
        if (InlineKernel::unfinished(c,i-start,underscores,left,right)) fault = true;
      }
    }
  };
  QByteArrayView bytes;
  QList<Row> rows;
  QList<InlineSpan> active, spans;
  QBitArray literalBytes;
  // An unmatched TeX opener may instead be a quoted Markdown bracket.
  // Only literal MD4C events can supply its closer. Code, link targets,
  // inline HTML and neighbours outside the same row cannot do so.
  struct EscapeScope {
    struct Mark { unsigned char unit; bool needed, label; };
    qsizetype owner=-1;
    QList<Mark> stack;
    void feed(qsizetype row, Row &target, unsigned char c, bool literal, bool escaped) {
      if (row!=owner) { stack.clear(); owner=row; }
      const bool pending=!stack.isEmpty();
      const auto top=pending ? stack.last().unit : 0;
      switch (EscapeKernel::step(pending,pending && stack.last().label,literal,escaped,top,c)) {
      case EscapeKernel::Step::Ignore: break;
      case EscapeKernel::Step::Push: {
        const bool needed=EscapeKernel::owes(literal,escaped,c);
        stack.append(Mark{c,needed,EscapeKernel::label(literal,c)});
        if (needed) ++target.unresolved;
        break;
      }
      case EscapeKernel::Step::Drop:
        if (stack.takeLast().needed) --target.unresolved;
        break;
      case EscapeKernel::Step::Clear: stack.clear(); break;
      }
    }
  };
  EscapeScope root;
  QList<EscapeScope> isolated;
  bool nested() const { return !isolated.isEmpty(); }
  bool quotedEvent(MD_TEXTTYPE type, qsizetype point, qsizetype count, qsizetype end, Row &target) {
    if (type!=MD_TEXT_NORMAL && type!=MD_TEXT_ENTITY) return false;
    auto &scope=nested() ? isolated.last() : root;
    const auto c=bytes[point];
    if (type==MD_TEXT_ENTITY) {
      if (!scope.stack.isEmpty() && count<=end-point && count>2 && c=='&' && bytes[point+count-1]==';') {
        const auto name=QString::fromLatin1(bytes.sliced(point+1,count-2));
        const auto value=SourceFormat::cursorEntity(name);
        if (value.size()==1) scope.feed(row,target,value[0].toLatin1(),false,false);
      }
      return false;
    }
    if (count==1 && c!='\\' && point>target.first && bytes[point-1]=='\\') {
      auto from=point-1;
      while (from>target.first && bytes[from-1]=='\\') --from;
      if ((point-from)%2) {
        scope.feed(row,target,c,false,true);
        return true;
      }
    }
    if (!scope.stack.isEmpty() || bytes.sliced(point,count).contains('['))
      for (auto i=point; i<point+count && i<end; ++i) scope.feed(row,target,bytes[i],true,false);
    return false;
  }
  void include(const InlineSpan &s) {
    if (!active.isEmpty()) {
      auto &p=active.last();
      if (p.first<0) p.first=s.first;
      p.last=s.last;
    }
  }
  void close() {
    const auto s=active.takeLast();
    if (s.first<0) return;
    if (s.first<s.last) spans.append(s);
    include(s);
  }
  qsizetype row = 0, previous = -1;
  int listDepth = 0;
  InlineSpan outerList;
  QList<InlineSpan> lists;
  void blockEdge(MD_BLOCKTYPE kind,bool enter) {
    previous=-1;
    emitted=false;
    root.stack.clear();
    if (kind!=MD_BLOCK_OL && kind!=MD_BLOCK_UL) return;
    if (enter) {
      if (++listDepth==1) outerList={};
    } else if (--listDepth==0 && outerList.first>=0) {
      lists.append(outerList);
    }
  }
  bool emitted = false, opaqueAtBreak = false;
  static bool opaque(MD_SPANTYPE span) {
    return span == MD_SPAN_A || span == MD_SPAN_IMG || span == MD_SPAN_CODE;
  }
  void text(MD_TEXTTYPE type, const char *p, MD_SIZE count) {
    if (type == MD_TEXT_BR || type == MD_TEXT_SOFTBR) {
      if (previous>=0) {
        rows[previous].lineBreak=true;
        if (type==MD_TEXT_SOFTBR) rows[previous].soft=true;
      }
      emitted = true;
      opaqueAtBreak = nested();
      return;
    }
    const auto offset = reinterpret_cast<std::uintptr_t>(p) -
                        reinterpret_cast<std::uintptr_t>(bytes.data());
    if (!InlineKernel::addressed(offset,count,bytes.size())) return;
    const auto point = qsizetype(offset);
    // Source events advance monotonically. Recover a previous rank if
    // the library ever supplies an out-of-order source slice.
    if (point < rows.at(row).first)
      row = std::upper_bound(rows.cbegin(),rows.cend(),point,
          [](qsizetype pos,const Row &r) { return pos<r.first; })-rows.cbegin()-1;
    while (row+1 < rows.size() && rows.at(row+1).first <= point) ++row;
    auto &target = rows[row];
    const auto end = row+1 < rows.size() ? rows.at(row+1).first-1 : bytes.size();
    if (!InlineKernel::inRow(target.first,end,point)) return;
    if (InlineKernel::joinedBreak(type==MD_TEXT_CODE,nested(),
                                 InlineKernel::syntaxBreak(previous>=0,emitted,opaqueAtBreak)))
      for (auto i=previous; i<row; ++i) rows[i].opaqueBreak=true;
    emitted=false;
    previous=row;
    target.ink=true;
    if (type!=MD_TEXT_HTML) target.glyph=true;
    if (listDepth>0) {
      if (outerList.first<0) outerList.first=row;
      outerList.last=row;
    }
    include({row,row});
    target.past=qMax(target.past,qMin(end,point+count));
    if (InlineKernel::claimed(type==MD_TEXT_CODE,nested()) && !literalBytes.isEmpty()) {
      // Unclaimed source bytes belong to hidden syntax (including
      // escaped or multiline link attributes stored outside this buffer).
      // An escaped marker is delivered without the preceding slash.
      const auto first=point-int(point>target.first && bytes[point-1]=='\\');
      literalBytes.fill(false,first,point+count);
    }
    if (quotedEvent(type,point,count,end,target) || type!=MD_TEXT_NORMAL) return;
    // Damage belongs to the row owning this callback, even when
    // an event crosses its LF. Use the same extent as quotedEvent.
    const auto part=bytes.sliced(point,qMin(qsizetype(count),end-point));
    // A successfully consumed definition is invisible to this callback.
    // A standalone label ending in a colon is missing its destination.
    if (count<=end-point && part.startsWith('[') && part.trimmed().endsWith("]:") &&
        bytes.sliced(target.first,point-target.first).trimmed().isEmpty() &&
        bytes.sliced(point+count,end-point-count).trimmed().isEmpty()) target.fault=true;
    target.literal(part);
  }
  // A complete same-row link cannot claim the LF after it. Only a
  // destination opener in the invisible suffix can cross that LF.
  qsizetype targetEnd(const QStringList &lines, qsizetype start, qsizetype stop) const {
    if (!start) return start;
    const auto &prior=rows.at(start-1);
    const auto &head=lines.at(start-1);
    if (!InlineKernel::targetContinuation(prior.lineBreak,head.contains(u"]("),head.contains(u"]["))) return start;
    qsizetype first=0;
    for (auto p=prior.first; p<prior.past; ++p) {
      const auto b=static_cast<unsigned char>(bytes[p]);
      if ((b&0xc0)!=0x80) first+=b>=0xf0 ? 2 : 1;
    }
    while (first+1<head.size() &&
           (head[first]!=u']' || (head[first+1]!=u'(' && head[first+1]!=u'['))) ++first;
    if (first+1>=head.size()) return start;
    using Location=SourceFormat::Location;
    QString target=head.mid(first+1);
    const auto edge=target.size();
    for (auto n=start; n<stop; ++n) target+=u'\n'+lines.at(n);
    const auto kind=target.front()==u'(' ? Location::Syntax::Target : Location::Syntax::Label;
    const int close=Location::close(target,0,kind);
    if (close<edge) return start;
    return start+QStringView(target).first(close).count(u'\n');
  }
public:
  explicit InlineRows(QByteArrayView text, bool capture=false)
      : bytes(text), literalBytes(capture ? text.size() : 0,true) {
    rows.append(Row{0});
    for (qsizetype i=0; i<bytes.size(); ++i)
      if (bytes[i]=='\n') rows.append(Row{i+1});
    MD_PARSER parser{};
    parser.flags=readerFlags;
    parser.enter_block=[](MD_BLOCKTYPE kind,void*,void *self) {
      static_cast<InlineRows *>(self)->blockEdge(kind,true);
      return 0;
    };
    parser.leave_block=[](MD_BLOCKTYPE kind,void*,void *self) {
      static_cast<InlineRows *>(self)->blockEdge(kind,false);
      return 0;
    };
    parser.enter_span=[](MD_SPANTYPE kind,void*,void *self) {
      static_cast<InlineRows *>(self)->active.append(InlineSpan{});
      if (opaque(kind)) static_cast<InlineRows *>(self)->isolated.append(EscapeScope{});
      return 0;
    };
    parser.leave_span=[](MD_SPANTYPE kind,void*,void *self) {
      static_cast<InlineRows *>(self)->close();
      if (opaque(kind)) static_cast<InlineRows *>(self)->isolated.removeLast();
      return 0;
    };
    parser.text=[](MD_TEXTTYPE kind,const char *p,MD_SIZE n,void *self) {
      static_cast<InlineRows *>(self)->text(kind,p,n);
      return 0;
    };
    if (bytes.size()>std::numeric_limits<MD_SIZE>::max() ||
        md_parse(bytes.data(),MD_SIZE(bytes.size()),&parser,this))
      for (auto &r:rows) r.fault=true;
  }
  QBitArray damage(QList<InlineSpan> &paired, qsizetype offset) const {
    QBitArray result(rows.size());
    for (qsizetype i=0;i<rows.size();++i) {
      const auto &r=rows.at(i);
      result.setBit(i,InlineKernel::unfinishedLabel(r.unresolved,r.fault));
    }
    for (const auto span:spans)
      paired.append({offset+span.first,offset+span.last});
    return result;
  }
  bool visible(qsizetype index) const { return rows.at(index).ink; }
  bool softBreak(qsizetype index) const { return rows.at(index).soft; }
  bool glyph(qsizetype index) const { return rows.at(index).glyph; }
  const QList<InlineSpan> &listScopes() const { return lists; }
  QBitArray continuations(const QStringList &lines, bool preparing) const {
    QBitArray result(rows.size());
    for (qsizetype i=0; i<rows.size();) {
      if (rows[i].opaqueBreak) result.setBit(i);
      if (rows[i].ink || lines[i].trimmed().isEmpty()) { ++i; continue; }
      // Definition labels, destinations and titles produce no text
      // callbacks at all. An inline target may follow a visible label.
      const auto start=i;
      bool definition=false;
      while (i<rows.size() && !rows[i].ink && !lines[i].trimmed().isEmpty()) {
        definition |= lines[i].contains(u"]:");
        ++i;
      }
      // Mark the last target row for parser preparation, but never
      // publish the LF after that row as part of a source join.
      const auto past=targetEnd(lines,start,i);
      for (auto n=start;n<i;++n) {
        const bool inside=n<past && (preparing || n+1<past);
        if (rows[n].opaqueBreak || InlineKernel::hiddenDefinition(rows[n].ink,lines[n].trimmed().isEmpty(),
                                                                  (preparing && definition) || inside))
          result.setBit(n);
      }
      if (start && start<past) result.setBit(start-1);
    }
    return result;
  }
  // Raw Markdown is immutable. Only punctuation read by another lexer is
  // masked, and only while building its observations. Byte offsets from
  // MD4C and UTF-16 offsets in the source can differ even on one row.
  static QString shield(const QString &source) {
    QString syntax=source;
    for (const auto &cell:CodeCell::collect(source))
      std::fill_n(syntax.begin()+cell.start,cell.spelling.size(),u'x');
    // A bypass must be a fixed point even for a parser which reports
    // no visible bytes. Inspect the actual post-cell spelling.
    if (std::none_of(syntax.cbegin(),syntax.cend(),
                     [](QChar c) { return InlineKernel::hiddenMarker(c.unicode()); })) return syntax;
    const auto raw=ParserBytes::encode(syntax);
    InlineRows scan(raw,true);
    qsizetype unit=0;
    for (qsizetype pos=0;pos<raw.size();++pos) {
      const auto ch=static_cast<unsigned char>(raw[pos]);
      if ((ch&0xc0)==0x80) continue;
      if (InlineKernel::hiddenMarker(ch) && scan.literalBytes.testBit(pos))
        syntax[unit]=u'x';
      unit+=ch>=0xf0 ? 2 : 1;
    }
    return syntax;
  }
  // HTML attributes, comments and complete stylesheets cannot supply TeX
  // delimiters. Preserve markup for the HTML/CSS validator and keep this
  // second, same-length projection private to the formula scanner.
  static QString mathSyntax(QString text) {
    return HtmlMask::apply(std::move(text));
  }
};
} // namespace Markdown
