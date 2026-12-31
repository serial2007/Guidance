#pragma once
#include "document/cssbalance.h"
#include "document/inlinekernel.h"
#include "document/sourceformat.h"
#include <QBitArray>
#include <QByteArrayView>
#include <QRegularExpression>
#include <QStringList>
#include <md4c.h>
#include <algorithm>
#include <cstdint>
#include <limits>

namespace Markdown {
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
        for (auto [a,z]:SourceFormat::tableCells(line,table.columns)) {
          SourceFormat::trimCellPadding(line,a,z);
          const auto field=QStringView(line).sliced(a,z-a);
          const auto at=separator(field);
          if (at<0) continue;
          result.append({start+a,field.toString(),field.sliced(opening.size(),at-opening.size()).toString(),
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
    qsizetype brackets = 0;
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
        if (c == '[') ++brackets;
        if (c == ']' && brackets) --brackets;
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
  // A paired TeX span has already been masked. A surviving \[ or \(
  // can quote literal Markdown, but only a matching ordinary closer at
  // the same depth supports that reading. Keep one row of matches, not
  // a fresh suffix search for each incomplete opener.
  QBitArray literalPairs;
  qsizetype pairStart = -1;
  bool pairedEscape(qsizetype first, qsizetype end, qsizetype point) {
    if (pairStart!=first) {
      pairStart=first;
      literalPairs.fill(false,end-first);
      QList<QPair<qsizetype,char>> stack;
      for (auto i=first; i<end; ++i) {
        auto c=bytes[i];
        if (c=='&') {
          const auto token=bytes.sliced(i,qMin<qsizetype>(end-i,SourceFormat::entityLimit));
          const auto semi=token.indexOf(';');
          if (semi>1) {
            const auto decoded=SourceFormat::cursorEntity(QString::fromLatin1(token.sliced(1,semi-1)));
            if (decoded.size()==1) c=decoded.front().toLatin1();
          }
        }
        if (c=='(' || c=='[') stack.append({i,c});
        else if ((c==')' || c==']') && !stack.isEmpty()) {
          const auto open=stack.takeLast();
          if (open.second==(c==')' ? '(' : '[')) literalPairs.setBit(open.first-first);
          else stack.clear();
        }
      }
    }
    return literalPairs.testBit(point-first);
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
  int depth = 0;
  int listDepth = 0;
  InlineSpan outerList;
  QList<InlineSpan> lists;
  void blockEdge(MD_BLOCKTYPE kind,bool enter) {
    previous=-1;
    emitted=false;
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
      opaqueAtBreak = depth>0;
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
    if (InlineKernel::joinedBreak(type==MD_TEXT_CODE,depth>0,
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
    if (InlineKernel::claimed(type==MD_TEXT_CODE,depth>0) && !literalBytes.isEmpty()) {
      // Unclaimed source bytes belong to hidden syntax (including
      // escaped or multiline link attributes stored outside this buffer).
      // An escaped marker is delivered without the preceding slash.
      const auto first=point-int(point>target.first && bytes[point-1]=='\\');
      literalBytes.fill(false,first,point+count);
    }
    if (type != MD_TEXT_NORMAL) return;
    // The parser emits escaped punctuation as a one-byte text event.
    // Check its true spelling, including parity of a backslash run.
    if (count == 1 && *p!='\\' && point > target.first && bytes[point-1]=='\\') {
      auto from=point-1;
      while (from>target.first && bytes[from-1]=='\\') --from;
      if ((point-from)%2) {
        if (*p=='(' || *p=='[') {
          if (!pairedEscape(target.first,end,point)) target.fault=true;
        }
        return;
      }
    }
    const QByteArrayView part(p,count);
    // A successfully consumed definition is invisible to this callback.
    // A standalone label ending in a colon is missing its destination.
    if (count<=end-point && part.startsWith('[') && part.trimmed().endsWith("]:") &&
        bytes.sliced(target.first,point-target.first).trimmed().isEmpty() &&
        bytes.sliced(point+count,end-point-count).trimmed().isEmpty()) target.fault=true;
    target.literal(part);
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
      if (opaque(kind)) ++static_cast<InlineRows *>(self)->depth;
      return 0;
    };
    parser.leave_span=[](MD_SPANTYPE kind,void*,void *self) {
      static_cast<InlineRows *>(self)->close();
      if (opaque(kind)) --static_cast<InlineRows *>(self)->depth;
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
      result.setBit(i,InlineKernel::unfinishedLabel(r.brackets,r.fault));
    }
    for (const auto span:spans)
      paired.append({offset+span.first,offset+span.last});
    return result;
  }
  bool visible(qsizetype index) const { return rows.at(index).ink; }
  bool softBreak(qsizetype index) const { return rows.at(index).soft; }
  bool glyph(qsizetype index) const { return rows.at(index).glyph; }
  const QList<InlineSpan> &listScopes() const { return lists; }
  QBitArray continuations(const QStringList &lines) const {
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
      // An explicit hard or soft break cannot be swallowed by a target.
      // A visible object can have no text callback (e.g. empty alt text).
      const bool target=start>0 && InlineKernel::targetContinuation(
          rows[start-1].lineBreak,lines[start-1].contains(u"]("),lines[start-1].contains(u"]["));
      for (auto n=start;n<i;++n)
        if (rows[n].opaqueBreak || InlineKernel::hiddenDefinition(rows[n].ink,lines[n].trimmed().isEmpty(),definition||target))
          result.setBit(n);
      if (target) result.setBit(start-1);
    }
    return result;
  }
  // Raw Markdown is immutable. Only punctuation read by another lexer is
  // masked, and only while building its observations. Byte offsets from
  // MD4C and UTF-16 offsets in the source can differ even on one row.
  static QString shield(const QString &source) {
    const bool refs=source.contains(u"]:") || source.contains(u"](");
    QString syntax=source;
    for (const auto &cell:CodeCell::collect(source))
      std::fill_n(syntax.begin()+cell.start,cell.spelling.size(),u'x');
    if ((!refs && !source.contains(u'`')) ||
        (!source.contains(u'<') && !source.contains(u'$') && !source.contains(u'\\'))) return syntax;
    const auto raw=syntax.toUtf8();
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
    if (!text.contains(u'<') || (!text.contains(u'$') && !text.contains(u'\\'))) return text;
    static const QRegularExpression elements(
        R"rx(<!--(?s:.*?)-->|<([a-zA-Z][\w:-]*)(?=[\s/>])(?:[^<>"']++|"[^"]*"|'[^']*')*+>)rx");
    const auto original=text;
    const StyleBoundary styles(original);
    qsizetype stop=0;
    for (const auto &tag:elements.globalMatch(original)) {
      if (tag.capturedStart()<stop) continue;
      stop=tag.capturedEnd();
      if (tag.capturedView(1).compare(u"style",Qt::CaseInsensitive)==0) {
        const auto close=styles.close(stop);
        if (close.hasMatch()) stop=close.capturedEnd();
      }
      for (qsizetype i=tag.capturedStart();i<stop;++i)
        if (original[i]==u'$' || original[i]==u'\\') text[i]=u'x';
    }
    return text;
  }
};
} // namespace Markdown
