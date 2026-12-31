#pragma once
#include "document/fenceboundary.h"
#include "document/mathkernel.h"
#include "document/location.h"
#include "document/linktext.h"
#include "document/inlinescope.h"
#include "document/scopekernel.h"
#include "document/sourceformat.h"
#include <QList>
#include <algorithm>
#include <array>
#include <utility>
#include <QRegularExpression>
#include <QString>

// Shared by Markdown import, source highlighting and its window restart
// index. The ranges below always use the original UTF-16 coordinates.
namespace Formula {
// The outer scanner always works on the original source. Only after
// taking its complete interval may the owner decode a quoted payload.
// The suffix keeps the last source unit independent of trim().
struct Payload {
  static constexpr QStringView prefix=u":guidance-tex-v1:";
  static QString protect(QStringView source) {
    return prefix.toString()+Markdown::LinkText::attribute(source,false,false)+u':';
  }
  static QString read(QStringView value) {
    if (value.size()>prefix.size() && value.startsWith(prefix) && value.endsWith(u':'))
      return SourceFormat::decodeEntities(value.sliced(prefix.size()).chopped(1));
    return value.toString();
  }
  static bool needsProtection(QStringView source, bool cell, bool label) {
    return source.isEmpty() || source.trimmed()!=source || source.startsWith(prefix) ||
           source.contains(u'\r') || source.contains(u'\n') || source.contains(u'`') ||
           source.contains(u"](") || source.contains(u"<!--") ||
           (cell && source.contains(u'|')) ||
           (label && (source.contains(u'[') || source.contains(u']') ||
                      source.contains(u'\\') || source.contains(u'$')));
  }
};

struct MarkdownSource {
  QString source;
  bool display = false;
  int start = 0, end = 0;
};

// A bounded scanner never tests a unit in another field. Only structure
// touches the original row offsets, never the shorter masked string.
class MathScope {
  struct Span { int first, stop; bool opaque; };
  QList<Span> spans;
  int cursor = 0;
  std::array<int,4> failedUntil{};
public:
  MathScope() {}  // Single field, with no nested document scopes.
  explicit MathScope(const QString &text) {
    if (!text.contains(u'\n')) return;
    const bool grids = text.contains(u'|');
    const bool fences = text.contains(u"```") || text.contains(u"~~~");
    if (!grids && !fences && !text.contains(u"$$") && !text.contains(u"\\[")) return;
    const auto tables = grids ? SourceFormat::tableRows(text) : QList<SourceFormat::TableRows>{};
    int row = 0, table = 0, opening = -1;
    SourceFormat::InlineContext context;
    for (auto line : QStringView(text).tokenize(u'\n')) {
      const int first = int(line.data()-text.constData());
      const int end = first+int(line.size());
      const int past = end+int(end<text.size());
      while (table < tables.size() && row > tables[table].first+tables[table].rows) ++table;
      const bool grid = table < tables.size() && row >= tables[table].first;
      ++row;
      const auto kind = fences ? context.scan(line).kind : SourceFormat::InlineContext::Prose;
      if (kind == SourceFormat::InlineContext::Open) opening = first;
      if (kind == SourceFormat::InlineContext::Close && opening >= 0)
        spans.append({std::exchange(opening,-1),past,true});
      if (ScopeKernel::crossMath(true,line.trimmed().isEmpty(),
                                 kind!=SourceFormat::InlineContext::Prose,grid)) continue;
      if (kind != SourceFormat::InlineContext::Prose) continue;
      if (grid) {
        // Match the table reader, including TeX bars, escaped pipes and
        // optional outer pipes. A bare vertical bar is not a grid.
        for (auto [left,right] : SourceFormat::tableCells(line.toString(),tables[table].columns)) {
          const auto field=line.sliced(left,right-left);
          for (auto [a,z]:SourceFormat::cellParagraphs(field))
            if (a<z) spans.append({first+left+a,first+left+z,false});
        }
      } else if (first<past) spans.append({first,past,true});
    }
  }
  Span at(int pos, int end) {
    while (cursor<spans.size() && spans.at(cursor).stop<=pos) ++cursor;
    if (cursor==spans.size()) return {pos,end,false};
    const auto here = spans.at(cursor);
    if (pos<here.first) return {pos,here.first,false};
    return here;
  }
  static int close(QStringView text, int from, bool dollar, bool display) {
    for (int i=from; i<text.size(); ++i) {
      const auto unit = text.at(i).unicode();
      const auto next = i+1<text.size() ? text.at(i+1).unicode() : 0;
      if (MathKernel::closesMath(dollar,display,unit,next)) return i;
      if (MathKernel::stopsInline(display,unit)) return -1;
      if (MathKernel::quotesNext(unit,next) && i+1<text.size()) ++i;
    }
    return -1;
  }
  int search(QStringView text, int from, bool dollar, bool display) {
    // An unmatched opener cannot find a closer by starting later in
    // the same suffix. Never rescan it for a run of incomplete openers.
    int &past = failedUntil[2*int(dollar)+int(display)];
    if (from<past) return -1;
    const int found = close(text,from,dollar,display);
    if (found<0) {
      past = from;
      while (past<text.size() && !MathKernel::stopsInline(display,text.at(past).unicode())) ++past;
    }
    return found;
  }
};

inline QString formulaPlaceholder(int index,
                                  const QString &prefix =
                                      QStringLiteral("GuidanceFormulaToken")) {
  // A placeholder represents punctuation at both edges. A word would
  // fuse with '_' and '~' on either side before span recognition.
  return u':' + prefix + QString::number(index) + QStringLiteral("End:");
}

inline bool maskMarkdown(const QString &source, QList<MarkdownSource> &items,
                         QString &masked, QString *tokenPrefixOut = nullptr, int *openDisplay = nullptr,
                         const QString *shield = nullptr) {
  items.clear();
  QString tokenPrefix = QStringLiteral("GuidanceFormulaToken");
  while (source.contains(tokenPrefix))
    tokenPrefix += QLatin1Char('X');
  if (tokenPrefixOut)
    *tokenPrefixOut = tokenPrefix;
  QString out;
  out.reserve(source.size());
  int i = 0;
  MathScope scopes(source);
  const auto syntax=Markdown::InlineRows::mathSyntax(
      shield && shield->size()==source.size() ? *shield : Markdown::InlineRows::shield(source));
  while (i < source.size()) {
    const auto span = scopes.at(i,int(source.size()));
    if (span.opaque) {
      out += QStringView(source).sliced(i,span.stop-i);
      i = span.stop;
      continue;
    }
    const auto raw = QStringView(source).first(span.stop);
    const auto text = QStringView(syntax).first(span.stop);
    const auto unit = text.at(i).unicode();
    const auto next = i+1<text.size() ? text.at(i+1).unicode() : 0;
    const auto lead=InlineKernel::leading(unit,next,MathKernel::openMath(unit,next));
    // A quoted parenthesis in a URL is not a formula delimiter.
    if (lead==InlineKernel::Lead::DestinationStart) {
      const int end=SourceFormat::Location::close(raw,i+1,SourceFormat::Location::Syntax::Target);
      if (end>=0) {
        out+=raw.sliced(i,end+1-i);
        i=end+1;
        continue;
      }
    }
    if (lead==InlineKernel::Lead::CodeStart) {
      const int start = i++;
      while (i < text.size() && text.at(i)==u'`') ++i;
      const int n = i-start;
      // A longer run is not a closing code span of this length.
      int scan = i;
      while (scan < text.size() && text.at(scan)!=u'\n') {
        if (text.at(scan)!=u'`') { ++scan; continue; }
        const int run = scan;
        while (scan<text.size() && text.at(scan)==u'`') ++scan;
        if (scan-run == n) { i = scan; break; }
      }
      out += raw.sliced(start,i-start);
      continue;
    }
    if (lead!=InlineKernel::Lead::MathStart) {
      const int width = MathKernel::quotesNext(unit,next) && i+1<text.size() ? 2 : 1;
      out += raw.sliced(i,width);
      i += width;
      continue;
    }
    const bool dollar = unit==u'$';
    const bool display = MathKernel::displayMath(unit,next);
    const int width = int(MathKernel::mathWidth(dollar,display));
    const int from = i+width;
    const int close = scopes.search(text,from,dollar,display);
    if (close<0 && display && openDisplay) {
      *openDisplay=i;
      break;
    }
    const auto payload = close>from ? raw.sliced(from,close-from).trimmed() : QStringView{};
    if (payload.isEmpty()) {
      // Do not retry half an incomplete display opener as inline math.
      out += raw.sliced(i,width);
      i = from;
      continue;
    }
    const int index = int(items.size());
    const int after = close+width;
    items.append({Payload::read(payload),display,i,after});
    if (display) {
      // Consume adjacent padding only if it is the sole non-math text
      // on those physical lines. A field's edges are not line edges.
      int start=i, stop=after;
      while (start && source.at(start-1)!=u'\n' && source.at(start-1).isSpace()) --start;
      while (stop<source.size() && source.at(stop)!=u'\n' && source.at(stop).isSpace()) ++stop;
      if ((!start || source.at(start-1)==u'\n') && (stop==source.size() || source.at(stop)==u'\n')) {
        while (!out.isEmpty() && (out.endsWith(' ') || out.endsWith('\t'))) out.chop(1);
        i = stop;
      } else i = after;
    } else i = after;
    out += formulaPlaceholder(index,tokenPrefix);
  }
  masked = out;
  return !items.isEmpty();
}

inline bool mayHaveFormula(const QString &source) {
  return source.contains('$') || source.contains("\\(") || source.contains("\\[");
}

enum class Continuation { None, Dollars, Brackets };
struct Syntax {
  QString text;
  Continuation next=Continuation::None;
};
// Replace ink only in the lexer's private input. Preserve every position
// so native formatting ranges and the editor's caret use identical units.
inline Syntax syntax(const QString &line,Continuation incoming={}) {
  if (incoming==Continuation::None && !mayHaveFormula(line)) return {line};
  Syntax result{line};
  auto cover=[&](int start,int end) {
    if (end>start) std::fill_n(result.text.data()+start,end-start,QChar(u'x'));
  };
  int first=0;
  if (incoming!=Continuation::None) {
    if (line.trimmed().isEmpty()) return {line};
    const auto end=MathScope::close(line,0,incoming==Continuation::Dollars,true);
    if (end<0) {
      cover(0,line.size());
      result.next=incoming;
      return result;
    }
    first=end+2;
    cover(0,first);
  }
  if (first==line.size()) return result;
  const auto body=first ? line.mid(first) : line;
  if (!mayHaveFormula(body)) return result;
  QList<MarkdownSource> ranges;
  QString ignored;
  int open=-1;
  maskMarkdown(body,ranges,ignored,nullptr,&open);
  for (const auto &item:ranges) cover(first+item.start,first+item.end);
  if (open>=0) {
    cover(first+open,line.size());
    result.next=body.at(open)==u'$' ? Continuation::Dollars : Continuation::Brackets;
  }
  return result;
}
} // namespace Formula
