#pragma once
#include "document/fenceboundary.h"
#include <QList>
#include <algorithm>
#include <QRegularExpression>
#include <QString>

// Shared by Markdown import, source highlighting and its window restart
// index. The ranges below always use the original UTF-16 coordinates.
namespace Formula {
struct MarkdownSource {
  QString source;
  bool display = false;
  int start = 0, end = 0;
};

// Display math can span lines, but a paragraph or a code fence starts
// an independent parsing context. An escaped LF cannot extend inline math.
inline bool endsMathContext(const QString &text, int lf) {
  const auto end = text.indexOf(u'\n', lf+1);
  const auto line = QStringView(text).mid(lf+1, end < 0 ? -1 : end-lf-1);
  return line.trimmed().isEmpty() || RawCode::FenceBoundary::read(line).marker;
}
inline int findUnescapedDollar(const QString &text, int from, bool doubleDollar) {
  for (int i = from; i < text.size(); ++i) {
    if (text.at(i) == '\\') {
      if (i+1 < text.size() && text.at(i+1) != u'\n') ++i;
      continue;
    }
    if (text.at(i) == '$') {
      if (!doubleDollar)
        return i;
      if (i + 1 < text.size() && text.at(i + 1) == '$')
        return i;
    }
    if (text.at(i) == '\n' && (!doubleDollar || endsMathContext(text, i)))
      return -1;
  }
  return -1;
}

inline int findBackslashDelimiterClose(const QString &text, int from,
                                        QChar closeChar, bool allowNewline) {
  for (int i = from; i + 1 < text.size(); ++i) {
    const QChar ch = text.at(i);
    if (!allowNewline && (ch == '\n' || ch == '\r'))
      return -1;
    if (allowNewline && ch == '\n' && endsMathContext(text, i)) return -1;
    if (ch != '\\')
      continue;
    if (text.at(i + 1) == closeChar)
      return i;
    if (text.at(i+1) != u'\n') ++i;
  }
  return -1;
}

inline QString formulaPlaceholder(int index,
                                  const QString &prefix =
                                      QStringLiteral("GuidanceFormulaToken")) {
  return prefix + QString::number(index) + QStringLiteral("End");
}

inline bool maskMarkdown(const QString &source, QList<MarkdownSource> &items,
                         QString &masked, QString *tokenPrefixOut = nullptr, int *openDisplay = nullptr) {
  items.clear();
  QString tokenPrefix = QStringLiteral("GuidanceFormulaToken");
  while (source.contains(tokenPrefix))
    tokenPrefix += QLatin1Char('X');
  if (tokenPrefixOut)
    *tokenPrefixOut = tokenPrefix;
  QString out;
  out.reserve(source.size());
  int i = 0;
  int fence = 0;
  while (i < source.size()) {
    if (i == 0 || source.at(i - 1) == u'\n') {
      const auto lf = source.indexOf(u'\n', i);
      const int end = int(lf < 0 ? source.size() : lf);
      if (RawCode::FenceBoundary::read(QStringView(source).sliced(i, end-i)).consume(fence)) {
        const int past = end + int(lf >= 0);
        out += QStringView(source).sliced(i, past-i);
        i = past;
        continue;
      }
    }
    const QChar ch = source.at(i);
    // Escaped parentheses inside a link destination are URL syntax.
    // They must not become an inline formula or a new opening marker.
    if (ch==u']' && i+1<source.size() && source.at(i+1)==u'(') {
      int j=i+2,depth=1;
      for (;j<source.size() && depth && source.at(j)!=u'\n';++j) {
        if (source.at(j)==u'\\' && j+1<source.size()) ++j;
        else if (source.at(j)==u'(') ++depth;
        else if (source.at(j)==u')') --depth;
      }
      if (!depth) {
        out+=QStringView(source).sliced(i,j-i);
        i=j;
        continue;
      }
    }
    if (ch == '\\' && i + 1 < source.size()) {
      const QChar next = source.at(i + 1);
      if (next == '(' || next == '[') {
        const bool display = next == '[';
        const QChar closeChar = display ? QChar(']') : QChar(')');
        const int close =
            findBackslashDelimiterClose(source, i + 2, closeChar, display);
        if (close < 0 && display && openDisplay) {
          *openDisplay=i;
          break;
        }
        if (close > i + 1) {
          const QString src = source.mid(i + 2, close - (i + 2)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, display, i, close + 2});
            if (display) {
              const int afterClose = close + 2;
              int lineStart = source.lastIndexOf('\n', i);
              lineStart = lineStart < 0 ? 0 : lineStart + 1;
              int lineEnd = source.indexOf('\n', afterClose);
              if (lineEnd < 0)
                lineEnd = source.size();
              const QString before = source.mid(lineStart, i - lineStart);
              const QString after =
                  source.mid(afterClose, lineEnd - afterClose);
              if (before.trimmed().isEmpty() && after.trimmed().isEmpty()) {
                while (!out.isEmpty() &&
                       (out.endsWith(' ') || out.endsWith('\t')))
                  out.chop(1);
                out += formulaPlaceholder(index, tokenPrefix);
                i = lineEnd;
                if (i < source.size() && source.at(i) == '\n') {
                  out += QLatin1Char('\n');
                  ++i;
                }
                continue;
              }
            }
            out += formulaPlaceholder(index, tokenPrefix);
            i = close + 2;
            continue;
          }
        }
      }
      out += source.mid(i, 2);
      i += 2;
      continue;
    }
    if (ch == '`') {
      const int runStart = i;
      int n = 0;
      while (i < source.size() && source.at(i) == '`') {
        ++n;
        ++i;
      }
      // A stray inline opener cannot consume a block boundary. A longer
      // run is not a closing code span of the requested length.
      int scan = i;
      while (scan < source.size() && source.at(scan) != u'\n') {
        if (source.at(scan) != ch) { ++scan; continue; }
        const int start = scan;
        while (scan < source.size() && source.at(scan) == ch) ++scan;
        if (scan-start == n) { i = scan; break; }
      }
      out += QStringView(source).sliced(runStart, i-runStart);
      continue;
    }
    if (ch == '$') {
      if (i + 1 < source.size() && source.at(i + 1) == '$') {
        const int close = findUnescapedDollar(source, i + 2, true);
        if (close < 0 && openDisplay) {
          *openDisplay=i;
          break;
        }
        if (close >= 0) {
          const QString src = source.mid(i + 2, close - (i + 2)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, true, i, close + 2});
            int lineStart = source.lastIndexOf('\n', i);
            lineStart = lineStart < 0 ? 0 : lineStart + 1;
            const int afterClose = close + 2;
            int lineEnd = source.indexOf('\n', afterClose);
            if (lineEnd < 0)
              lineEnd = source.size();
            const QString before = source.mid(lineStart, i - lineStart);
            const QString after = source.mid(afterClose, lineEnd - afterClose);
            if (before.trimmed().isEmpty() && after.trimmed().isEmpty()) {
              while (!out.isEmpty() &&
                     (out.endsWith(' ') || out.endsWith('\t')))
                out.chop(1);
              out += formulaPlaceholder(index, tokenPrefix);
              i = lineEnd;
              if (i < source.size() && source.at(i) == '\n') {
                out += QLatin1Char('\n');
                ++i;
              }
              continue;
            }
            out += formulaPlaceholder(index, tokenPrefix);
            i = afterClose;
            continue;
          }
        }
      } else {
        const int close = findUnescapedDollar(source, i + 1, false);
        if (close > i + 1) {
          const QString src = source.mid(i + 1, close - (i + 1)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, false, i, close + 1});
            out += formulaPlaceholder(index, tokenPrefix);
            i = close + 1;
            continue;
          }
        }
      }
    }
    out += ch;
    ++i;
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
    const auto end=incoming==Continuation::Dollars ? findUnescapedDollar(line,0,true)
                                                  : findBackslashDelimiterClose(line,0,']',true);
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
