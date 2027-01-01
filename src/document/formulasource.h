#pragma once
#include "document/fenceboundary.h"
#include "document/mathkernel.h"
#include "document/markuptoken.h"
#include "document/formulaguard.h"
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
    if (source.isEmpty() || source.trimmed()!=source || source.startsWith(prefix)) return true;
    for (qsizetype i=0; i<source.size(); ++i) {
      const auto c=source[i].unicode();
      const auto next=i+1<source.size() ? source[i+1].unicode() : 0;
      if (FormulaGuard::conflict(c,next,HtmlKernel::alpha(next),cell,label)) return true;
    }
    return false;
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
        for (const auto part:Markdown::CodeCell::fields(line.toString(),tables[table].columns))
          if (part.first<part.stop)
            spans.append({first+part.first,first+part.stop,part.literal()});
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

inline QString formulaPlaceholder(int index,const QString &prefix) {
  // A placeholder represents punctuation at both edges. A word would
  // fuse with '_' and '~' on either side before span recognition.
  return u':' + prefix + QString::number(index) + QStringLiteral("End:");
}

inline bool maskMarkdown(const QString &source, QList<MarkdownSource> &items,
                         QString &masked, QString *tokenPrefixOut = nullptr, int *openDisplay = nullptr,
                         const QString *shield = nullptr) {
  items.clear();
  const auto tokenPrefix=Markdown::MarkupToken::reserve(Markdown::MarkupToken::Role::Math,source);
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
    // MD4C has already removed competing code and destination markers
    // from this projection. A visible ]( or backtick has no authority
    // to skip the raw suffix, even when a matching closer exists there.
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
      while (start && SourceFormat::horizontalPadding(source.at(start-1))) --start;
      while (stop<source.size() && SourceFormat::horizontalPadding(source.at(stop))) ++stop;
      if ((!start || source.at(start-1)==u'\n') && (stop==source.size() || source.at(stop)==u'\n')) {
        while (!out.isEmpty() && SourceFormat::horizontalPadding(out.back())) out.chop(1);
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
  QString projection;
  if (incoming!=Continuation::None) {
    if (line.trimmed().isEmpty()) return {line};
    // A continuation is still subject to the same code, reference and
    // HTML ownership as the opening line. Keep that projection across
    // the closing seam instead of reparsing a detached suffix.
    projection=Markdown::InlineRows::shield(line);
    const auto syntax=Markdown::InlineRows::mathSyntax(projection);
    const auto end=MathScope::close(syntax,0,incoming==Continuation::Dollars,true);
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
  if (first) projection=projection.mid(first);
  maskMarkdown(body,ranges,ignored,nullptr,&open,first ? &projection : nullptr);
  for (const auto &item:ranges) cover(first+item.start,first+item.end);
  if (open>=0) {
    cover(first+open,line.size());
    result.next=body.at(open)==u'$' ? Continuation::Dollars : Continuation::Brackets;
  }
  return result;
}
} // namespace Formula
