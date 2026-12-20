#include "document/sourceformat.h"
#include "document/rawcode.h"
#include <QVarLengthArray>
#include <algorithm>
#include "editor/monometrics.h"
#include <QRegularExpression>

namespace SourceFormat {
// CommonMark punctuation flanking fails for e.g. **设备（LUT）**保存.
// Scan delimiter runs once. Only the display copy quotes unmatched marks;
// the saved source receives only unambiguous paired corrections.
QString repairEmphasis(const QString &source, bool display, QList<int> *spaces,
                       QList<EmphasisPair> *pairs, bool clipboard, const QString &literalToken) {
  if (!source.contains('*') && !source.contains('~') && !source.contains('_'))
    return source;
  const QStringView text(source);
  QString result, fence;
  int copied = 0;
  auto insert = [&](int at, QChar ch) {
    if (result.isNull())
      result.reserve(source.size());
    result += text.mid(copied, at - copied);
    result += ch;
    copied = at;
    if (spaces && ch == ' ')
      spaces->append(at);
  };
  struct Mark {
    int at, width;
    bool paired = false, spaceBefore = false, spaceAfter = false, literal = false;
  };
  QVarLengthArray<Mark, 32> marks;
  QStringView protectedEnd;
  for (int base = 0, next; base < text.size(); base = next) {
    int end = text.indexOf('\n', base);
    if (end < 0)
      end = text.size();
    next = end + 1;
    const auto line = text.mid(base, end - base);
    auto trimmed = line.trimmed();
    while (trimmed.startsWith('>'))
      trimmed = trimmed.mid(1).trimmed();
    if (protectedEnd.isEmpty() && RawCode::fencedLine(trimmed, fence))
      continue;
    if (protectedEnd.isEmpty() && (line.startsWith(u"    ") || line.startsWith('\t')))
      continue;
    if (trimmed.isEmpty())
      continue;
    if (protectedEnd.isEmpty() && !line.contains('*') && !line.contains('_') &&
        !line.contains('~') && !line.contains(u"$$") && !line.contains('<'))
      continue;
    if ((trimmed.front() == '*' || trimmed.front() == '_') && trimmed.size() >= 3 &&
        std::all_of(trimmed.begin(), trimmed.end(), [&](QChar c) { return c == trimmed.front() || c.isSpace(); }))
      continue; // thematic break
    marks.clear();
    int pending[3][4] = {};
    auto flushMarks = [&](int count) {
      for (int n = 0; n < count; ++n) {
        const auto &m = marks[n];
        if (m.literal) {
          if (result.isNull())
            result.reserve(source.size());
          result += text.mid(copied, base + m.at - copied);
          result += literalToken;
          result += QChar('0' + (line[m.at + 1] == '*' ? 0 : line[m.at + 1] == '~' ? 1 : 2));
          copied = base + m.at + 2;
          continue;
        }
        if (m.spaceBefore)
          insert(base + m.at, ' ');
        if (m.spaceAfter)
          insert(base + m.at + m.width, ' ');
        if (display && !m.paired)
          for (int k = 0; k < m.width; ++k)
            insert(base + m.at + k, '\\');
      }
    };
    auto at = [&](int i) -> QChar { return i < 0 || i >= line.size() ? QChar(' ') : line[i]; };
    auto punctuation = [](QChar c) { return c.isPunct() || c.isSymbol(); };
    auto han = [](QChar c) { return c.script() == QChar::Script_Han; };
    for (int i = 0; i < line.size();) {
      const auto ch = line[i];
      if (!protectedEnd.isEmpty()) {
        const int close = line.indexOf(protectedEnd, i, Qt::CaseInsensitive);
        if (close < 0)
          break;
        i = close + protectedEnd.size();
        protectedEnd = {};
        continue;
      }
      if (marks.size() >= 256) {
        constexpr int batch = 128;
        flushMarks(batch);
        marks.remove(0, batch);
        for (auto &group : pending)
          for (auto &index : group)
            index = qMax(0, index - batch);
      }
      if (ch == '\\') {
        // Preserve authors' escapes across a second Markdown export. The
        // backslashes introduced solely for display never get this token.
        if (!literalToken.isEmpty() && (at(i + 1) == '*' || at(i + 1) == '~' || at(i + 1) == '_'))
          marks.append({i, 2, false, false, false, true});
        i += 2;
        continue;
      }
      if (ch == '<') {
        if (line.mid(i).startsWith(u"<!--")) {
          protectedEnd = u"-->";
          i += 4;
          continue;
        }
        if (line.mid(i).startsWith(u"<pre", Qt::CaseInsensitive))
          protectedEnd = u"</pre>";
        else if (line.mid(i).startsWith(u"<code", Qt::CaseInsensitive))
          protectedEnd = u"</code>";
        const int close = line.indexOf('>', i + 1);
        if (close < 0)
          break;
        i = close + 1;
        continue;
      }
      if (ch == ']' && at(i + 1) == '(') {
        int depth = 1;
        i += 2;
        while (i < line.size() && depth) {
          const auto c = line[i++];
          if (c == '\\') ++i;
          else if (c == '(') ++depth;
          else if (c == ')') --depth;
        }
        continue;
      }
      if (ch == ':' && line.mid(i).startsWith(u"://")) {
        while (i < line.size() && !line[i].isSpace()) ++i;
        continue;
      }
      if (ch == '$' && at(i + 1) == '$') {
        protectedEnd = u"$$";
        i += 2;
        continue;
      }
      if (ch == '$' || ch == QChar(0x60)) {
        const int start = i++;
        while (at(i) == ch) ++i;
        const int length = i - start;
        while (i < line.size()) {
          if (ch == '$' && line[i] == '\\') {
            i += 2;
            continue;
          }
          if (line[i] != ch) {
            ++i;
            continue;
          }
          const int close = i++;
          while (at(i) == ch) ++i;
          if (i - close == length)
            break;
        }
        continue;
      }
      if (ch != '*' && ch != '~' && ch != '_') {
        ++i;
        continue;
      }
      const int start = i++;
      while (at(i) == ch) ++i;
      const int width = i - start;
      const auto before = at(start - 1), after = at(i);
      if (width > (ch == '~' ? 2 : 3) ||
          (ch == '*' && width == 1 && after.isSpace() && line.data() + start == trimmed.data()))
        continue;
      if (ch == '_' && before.isLetterOrNumber() && after.isLetterOrNumber() && !han(before) && !han(after))
        continue; // identifiers
      auto &slot = pending[ch == '*' ? 0 : ch == '_' ? 1 : 2][width];
      marks.append({start, width});
      if (ch == '~' && before.isDigit() && after.isDigit())
        continue;
      if (slot && !before.isSpace()) {
        auto &open = marks[slot - 1];
        const auto inside = line.mid(open.at + width, start - open.at - width);
        if (!inside.isEmpty() && inside.size() <= MaxEmphasisLength) {
          const auto left = at(open.at - 1);
          const bool cjk = han(left) || han(after) || han(inside.front()) || han(inside.back());
          open.paired = marks.last().paired = true;
          if (cjk) {
            open.spaceBefore = left.isLetterOrNumber() && (punctuation(inside.front()) || ch == '_');
            marks.last().spaceAfter = after.isLetterOrNumber() && (punctuation(inside.back()) || ch == '_');
          }
          if (pairs && (open.spaceBefore || marks.last().spaceAfter || (clipboard && cjk)))
            pairs->append({base + open.at, base + i, width, open.spaceBefore, marks.last().spaceAfter});
          slot = 0;
          continue;
        }
      }
      slot = after.isSpace() ? 0 : int(marks.size());
    }
    flushMarks(marks.size());
  }
  if (result.isNull())
    return source;
  result += text.mid(copied);
  return result;
}

void Origins::reset(const QString &source, const QString &html) {
  *this = {};
  if (html.isEmpty() && !source.contains("<!--guidance-"))
    return;
  text = source;
  rich = html;
  runs.append({0, 0, int(text.size())});
}

void Origins::replace(int pos, int removed, int added) {
  if (runs.isEmpty() || (!added && !removed))
    return;
  QList<Run> next;
  auto append = [&](int start, int original, int length) {
    if (length <= 0)
      return;
    if (!next.isEmpty() && next.last().start + next.last().length == start &&
        next.last().original + next.last().length == original)
      next.last().length += length;
    else
      next.append({start, original, length});
  };
  for (const auto &r : std::as_const(runs)) {
    const int end = r.start + r.length;
    append(r.start, r.original, qMin(end, pos) - r.start);
    const int right = qMax(pos + removed, r.start);
    append(right + added - removed, r.original + right - r.start, end - right);
  }
  runs = std::move(next);
}

int Origins::original(int pos) const {
  auto it = std::upper_bound(runs.cbegin(), runs.cend(), pos,
                             [](int p, const Run &r) { return p < r.start; });
  if (it == runs.cbegin())
    return -1;
  --it;
  return pos < it->start + it->length ? it->original + pos - it->start : -1;
}

bool Origins::intact() const {
  return text.isEmpty() || (runs.size() == 1 && runs.first().start == 0 &&
                            runs.first().original == 0 && runs.first().length == text.size());
}

// Format All rewrites the whole selection as one Qt edit, even when
// only formula whitespace and table padding/separators changed.
void Origins::reformat(const QString &before, const QString &after) {
  if (runs.isEmpty())
    return;
  QList<Run> next;
  auto padding = [](QChar ch) { return ch.isSpace() || ch == '|' || ch == '-'; };
  int i = 0, j = 0;
  while (i < before.size() && j < after.size()) {
    if (before[i] != after[j]) {
      if (padding(after[j]))
        ++j;
      else if (padding(before[i]))
        ++i;
      else
        break;
      continue;
    }
    const int old = original(i);
    if (old >= 0) {
      if (!next.isEmpty() && next.last().start + next.last().length == j &&
          next.last().original + next.last().length == old)
        ++next.last().length;
      else
        next.append({j, old, 1});
    }
    ++i;
    ++j;
  }
  runs = std::move(next);
}

namespace {
int width(const QString &text) {
  int cells = 0;
  for (const auto cp : text.toUcs4()) {
    if (QChar::combiningClass(cp) || QChar::category(cp) == QChar::Other_Format)
      continue;
    cells += MonoMetrics::isWideCodePoint(cp) ? 2 : 1;
  }
  return cells;
}

QStringList row(const QString &line) {
  const auto text = line.trimmed();
  if (!text.contains('|') || line.startsWith("    ") || line.startsWith('\t'))
    return {};
  QStringList cells;
  int start = text.startsWith('|') ? 1 : 0;
  for (int i = start; i < text.size(); ++i) {
    if (text[i] == '\\') {
      ++i;
    } else if (text[i] == '`' || text[i] == '$') {
      const int from = i;
      while (i + 1 < text.size() && text[i + 1] == text[from])
        ++i;
      const auto delim = text.mid(from, i - from + 1);
      const int end = text.indexOf(delim, i + 1);
      if (end > i)
        i = end + delim.size() - 1;
    } else if (text[i] == '|') {
      cells << text.mid(start, i - start).trimmed();
      start = i + 1;
    }
  }
  if (start < text.size())
    cells << text.mid(start).trimmed();
  return cells;
}

QString separator(const QStringList &cells, bool exported) {
  static const QRegularExpression rule("^:?-+:?$");
  QString result;
  for (const auto &cell : cells) {
    if (!(exported && cell.isEmpty()) && !rule.match(cell).hasMatch())
      return {};
    result += cell.startsWith(':') ? (cell.endsWith(':') ? 'C' : 'L')
                                  : (cell.endsWith(':') ? 'R' : '-');
  }
  return result;
}

QString formatTable(const QList<QStringList> &rows, const QString &alignment,
                    const QString &indent) {
  QList<int> widths(alignment.size(), 3);
  for (const auto &cells : rows)
    for (int col = 0; col < cells.size(); ++col)
      widths[col] = qMax(widths[col], width(cells[col]));
  QStringList result;
  for (int r = 0; r < rows.size(); ++r) {
    QString line = indent + '|';
    for (int c = 0; c < widths.size(); ++c) {
      const auto a = alignment[c];
      const auto &cell = rows[r][c];
      const int gap = widths[c] - width(cell);
      const int left = a == 'R' ? gap : a == 'C' ? gap / 2 : 0;
      line += ' ' + QString(left, ' ') + cell + QString(gap - left, ' ') + " |";
    }
    result << line;
    if (r == 0) {
      line = indent + '|';
      for (int c = 0; c < widths.size(); ++c) {
        QString bar(widths[c] + 2, '-');
        if (alignment[c] == 'L' || alignment[c] == 'C')
          bar.front() = ':';
        if (alignment[c] == 'R' || alignment[c] == 'C')
          bar.back() = ':';
        line += bar + '|';
      }
      result << line;
    }
  }
  return result.join('\n');
}

QString transform(const QString &text, bool formulas, const Columns &alignments,
                  int first, int last, const QString &marker, const QString &lineBreak = {},
                  QList<int> *tables = nullptr) {
  const bool tabs = !marker.isEmpty() && text.contains('\t');
  const auto tab = tabToken(marker);
  const bool tasks = !marker.isEmpty() && text.contains('[');
  if (!tabs && !tasks && !text.contains('|') && !formulas && (lineBreak.isEmpty() || !text.contains('\n')))
    return text;
  const auto lines = text.split('\n');
  if (last < 0)
    last = lines.size() - 1;
  QStringList output;
  static const QRegularExpression fence(R"(^ {0,3}(`{3,}|~{3,}))");
  // Preserve a physical newline between prose lines. Structural Markdown
  // (including setext headings and indented code) keeps its own rules.
  static const QRegularExpression structural(
      R"(^((    |\t)| {0,3}(#{1,6}(\s|$)|>|[-+*]\s|\d+[.)]\s|`{3,}|~{3,}|[-=*_]{2,}\s*$|<(?!(?:span|a)\b)|\[[^\]]+\]:)))");
  static const QRegularExpression item(R"(^(\t*)(?:[-+*]|(\d{1,9})[.)])(?:[ \t]+|$))");
  static const QRegularExpression headingOrQuote(R"(^(\t*)((?:> *)+(?:#{1,6} +)?|#{1,6} +)(\t*))");
  auto prose = [tabs](const QString &s) {
    if (tabs && s.startsWith('\t'))
      return !item.match(s).hasMatch() && !headingOrQuote.match(s).hasMatch();
    return !s.trimmed().isEmpty() && !structural.match(s).hasMatch();
  };
  QString delimiter;
  int listDepth = -1;
  int table = 0;
  for (int i = 0; i < lines.size(); ++i) {
    auto line = lines[i];
    const auto trimmed = line.trimmed();
    if (!delimiter.isEmpty()) {
      output << line;
      if (trimmed.startsWith(delimiter) && trimmed.count(delimiter[0]) == trimmed.size())
        delimiter.clear();
      continue;
    }
    if (tasks && trimmed.endsWith(']')) {
      static const QRegularExpression emptyTask(R"(^[ \t]*(?:[-+*]|\d{1,9}[.)])\h+\[[ xX]\]\h*$)");
      if (emptyTask.match(line).hasMatch())
        line += " " + marker + "empty";
    }
    if (tabs && !line.isEmpty()) {
      // Qt drops trailing whitespace and consumes whitespace following
      // heading/quote markers. Hide literal tabs only in the parser input.
      if (line.back().isSpace() && !trimmed.isEmpty() && !fence.match(line).hasMatch()) {
        int end = line.size();
        while (end && line.at(end - 1).isSpace())
          --end;
        if (end >= item.match(line).capturedEnd())
          line.replace(end, line.size() - end, line.mid(end).replace('\t', tab));
      }
      if (line.contains('\t')) {
        const auto prefix = headingOrQuote.match(line);
        if (prefix.hasMatch()) {
          const int count = prefix.capturedLength(1) + prefix.capturedLength(3);
          if (count)
            line.replace(0, prefix.capturedEnd(), prefix.captured(2) + tab.repeated(count));
        }
      }
      const auto m = item.match(line);
      const int depth = m.hasMatch() ? m.capturedLength(1) : -1;
      // Without a parent Qt parses a leading tab as indented code. Supply
      // missing levels only to the parser; Markdown::read removes them.
      if (depth > 0 && depth <= 32) {
        for (int level = listDepth + 1; level < depth; ++level)
          output << QString(level, '\t') + "- " + marker + "parent";
        // A number other than 1 cannot interrupt a Markdown paragraph.
        // Separate the first nested item from its parent for Qt only.
        if (depth > listDepth && m.hasCaptured(2) && m.captured(2).toInt() != 1)
          output << QString();
        output << (m.capturedEnd() == line.size() ? line + " " + marker + "empty" : line);
        listDepth = depth;
        continue;
      }
      listDepth = depth;
      // Guidance uses literal tabs for body indentation. Qt would otherwise
      // expand them into spaces or treat the whole paragraph as code.
      if (depth < 0 && line.startsWith('\t')) {
        int n = 1;
        while (n < line.size() && line.at(n) == '\t')
          ++n;
        line.replace(0, n, tab.repeated(n));
      }
    }
    const auto match = fence.match(line);
    if (match.hasMatch()) {
      delimiter = match.captured(1);
      output << line;
      continue;
    }
    if (trimmed.startsWith("$$") || trimmed.startsWith("\\[")) {
      const auto open = trimmed.left(2);
      const QString close = open == "$$" ? "$$" : "\\]";
      int end = i;
      while (end < lines.size() && lines[end].indexOf(close, end == i ? line.indexOf(open) + 2 : 0) < 0)
        ++end;
      if (end < lines.size() && lines[end].trimmed().endsWith(close)) {
        const auto block = lines.mid(i, end - i + 1).join('\n');
        if (formulas && i >= first && end <= last && !line.startsWith("    ")) {
          const auto body = block.trimmed().mid(2).chopped(2).trimmed();
          if (!body.isEmpty() && !body.contains(close)) {
            const auto indent = line.left(line.indexOf(open));
            output << indent + open << body << indent + close;
          } else
            output << block;
        } else
          output << block;
        i = end;
        continue;
      }
    }
    const auto header = i >= first && i < last ? row(line) : QStringList();
    auto alignment = header.isEmpty() ? QString() : separator(row(lines[i+1]), !alignments.isEmpty());
    if (alignment.isEmpty() || alignment.size() != header.size()) {
      if (!lineBreak.isEmpty() && prose(line) && i+2 <= last && lines[i+1].isEmpty()) {
        int next = i+2;
        while (next <= last && lines[next].isEmpty())
          ++next;
        // Markdown collapses repeated blank lines. Carry the extra body
        // lines through Qt as empty hard breaks, never inside a fence/table.
        if (next > last || (next > i+2 && prose(lines[next]) &&
            !(next < last && lines[next].contains('|') &&
              !separator(row(lines[next+1]), false).isEmpty()))) {
          output << line + lineBreak + "  ";
          for (++i; i < next; ++i)
            output << (i == last ? lineBreak : lineBreak + "  ");
          --i;
          continue;
        }
      }
      if (!lineBreak.isEmpty() && i < last && !line.endsWith('\\') &&
          prose(line) && prose(lines[i+1]) &&
          !(i + 2 <= last && lines[i+1].contains('|') &&
            !separator(row(lines[i+2]), false).isEmpty())) {
        // Only Qt's in-memory parser input needs a hard-break suffix.
        auto body = line;
        while (body.endsWith(' '))
          body.chop(1);
        output << body + lineBreak + "  ";
      } else
        output << line;
      continue;
    }
    if (tables)
      tables->append(i);
    const auto indent = line.left(line.indexOf(trimmed));
    if (!marker.isEmpty()) {
      // One empty line separates Markdown blocks. Preserve additional
      // editable paragraphs through Qt's whitespace collapsing.
      if (!lineBreak.isEmpty()) {
        int start = i;
        while (start > 0 && lines[start - 1].trimmed().isEmpty())
          --start;
        for (int n = start + 1; n < i; ++n)
          output << lineBreak << QString();
      }
      // Qt forces bold on the first row, losing explicit **...** boundaries.
      // Parse every user row as body data and discard this sentinel afterwards.
      output << indent + '|' + marker + QString(header.size(), '|')
             << lines[i+1] << line;
      ++i;
      while (i < last && !row(lines[i+1]).isEmpty())
        output << lines[++i];
      continue;
    }
    if (table < alignments.size() && alignments[table].alignment.size() == alignment.size()) {
      const auto &layout = alignments[table];
      alignment = layout.alignment;
      // Qt emits the same whitespace for a frame boundary and an empty
      // paragraph before a table. Use the actual document's paragraph count.
      while (!output.isEmpty() && output.last().isEmpty())
        output.removeLast();
      const int count = layout.blankLines + int(!output.isEmpty());
      for (int n = 0; n < count; ++n)
        output << QString();
    }
    ++table;
    QList<QStringList> rows{header};
    ++i;
    while (i < last) {
      auto cells = row(lines[i+1]);
      if (cells.size() != header.size())
        break;
      rows << cells;
      ++i;
    }
    if (!tables)
      output << formatTable(rows, alignment, indent);
  }
  return output.join('\n');
}
}

QList<int> tableStarts(const QString &text) {
  QList<int> result;
  transform(text, false, {}, 0, -1, {}, {}, &result);
  int line = 0, pos = 0;
  for (auto &start : result) {
    while (line < start) {
      pos = text.indexOf('\n', pos) + 1;
      ++line;
    }
    start = pos;
  }
  return result;
}

// CSS strings and functions can contain literal semicolons.
static QStringList declarations(QString css) {
  QStringList rules;
  int start = 0, depth = 0;
  QChar quote;
  css += ';';
  for (int i = 0; i < css.size(); ++i) {
    const auto ch = css.at(i);
    if (ch == '\\')
      ++i;
    else if (!quote.isNull()) {
      if (ch == quote)
        quote = {};
    } else if (ch == '"' || ch == '\'')
      quote = ch;
    else if (ch == '(')
      ++depth;
    else if (ch == ')' && depth)
      --depth;
    else if (ch == ';' && !depth) {
      const QString rule = css.mid(start, i - start).trimmed();
      if (!rule.isEmpty())
        rules << rule;
      start = i + 1;
    }
  }
  return rules;
}

QString withoutProperty(const QString &css, const QString &property) {
  auto rules = declarations(css);
  rules.removeIf([&](const QString &rule) {
    return rule.section(':', 0, 0).trimmed().compare(property, Qt::CaseInsensitive) == 0;
  });
  return rules.join(';');
}

// Keep declarations the Markdown writer does not generate.
static QString extraCss(QString &tag) {
  static const QRegularExpression attribute(R"rx(\sstyle\s*=\s*(["'])(.*?)\1)rx",
                                            QRegularExpression::CaseInsensitiveOption);
  const auto attr = attribute.match(tag);
  auto css = attr.captured(2);
  css.replace("&quot;", "\"").replace("&#39;", "'").replace("&lt;", "<")
     .replace("&gt;", ">").replace("&amp;", "&");
  static const QRegularExpression native(
      R"(^(?:font-family:\s*.+|font-size:\s*[\d.]+pt|font-weight:\s*(?:700|bold)|font-style:\s*italic|(?:background-)?color:\s*(?:#[\da-f]{3,8}|[a-z]+)|vertical-align:\s*(?:sub|super)|text-decoration:\s*(?:none|underline|line-through|underline line-through))$)",
      QRegularExpression::CaseInsensitiveOption);
  QStringList keep, render;
  for (const auto &rule : declarations(css)) {
    // Qt rejects the entire style attribute on a CSS variable.
    const bool variable = rule.startsWith("--") || rule.contains("var(", Qt::CaseInsensitive);
    if (!variable)
      render << rule;
    if (variable || !native.match(rule).hasMatch())
      keep << rule;
  }
  if (!keep.isEmpty())
    tag.replace(attr.capturedStart(2), attr.capturedLength(2),
                render.join(';').toHtmlEscaped().replace('\'', "&#39;"));
  return keep.join(';');
}

QString anchorId(const QString &tag) {
  static const QRegularExpression anchor(
      R"rx(^<(?:a|span)\s+(?:id|name)\s*=\s*(?:"([^"]+)"|'([^']+)'|([^\s>]+))\s*>)rx",
      QRegularExpression::CaseInsensitiveOption);
  const auto match = anchor.match(tag);
  return (match.captured(1) + match.captured(2) + match.captured(3))
      .replace("&quot;", "\"").replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&");
}

// Qt buffers inline HTML until the closing tag. A Markdown hard break
// inside that buffer moves ahead of the text, and an orphan opener can
// swallow the rest of the document. Balance each physical line for Qt
// only; leave the editable source and code samples untouched.
QString splitStyles(const QString &text, const QString &marker, QStringList *extra, QStringList *anchors,
                    const QString &tab) {
  if (!text.contains("style", Qt::CaseInsensitive) && !text.contains("</span", Qt::CaseInsensitive) &&
      !text.contains("</a>", Qt::CaseInsensitive))
    return text;
  static const QRegularExpression token(
      R"rx((^ {0,3}(`{3,}|~{3,})[^\n]*)|\\.|(`+)[^\n]*?\3|<(/?)(span|a)\b(?:[^>"'\n]|"[^"\n]*"|'[^'\n]*')*>)rx",
      QRegularExpression::MultilineOption | QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression style(R"(\sstyle\s*=)", QRegularExpression::CaseInsensitiveOption);
  QString fence;
  QList<QRegularExpressionMatch> stack;
  struct Edit { int start, length; QString replacement; };
  QList<Edit> edits;
  auto discardOpeners = [&] {
    for (const auto &open : std::as_const(stack))
      if (style.match(open.captured()).hasMatch())
        edits.append(Edit{int(open.capturedStart()), int(open.capturedLength()), {}});
    stack.clear();
  };
  for (const auto &m : token.globalMatch(text)) {
    if (m.hasCaptured(2)) {
      if (fence.isEmpty()) {
        discardOpeners();
        fence = m.captured(2);
      } else if (m.captured(2).startsWith(fence) && m.captured().trimmed() == m.captured(2))
        fence.clear();
      continue;
    }
    if (!fence.isEmpty() || !m.hasCaptured(5))
      continue;
    if (m.captured(4).isEmpty()) {
      stack.append(m);
      continue;
    }
    if (stack.isEmpty()) {
      edits.append(Edit{int(m.capturedStart()), int(m.capturedLength()), {}});
      continue;
    }
    if (stack.last().captured(5).compare(m.captured(5), Qt::CaseInsensitive))
      continue;
    const auto open = stack.takeLast();
    // Qt drops empty HTML anchors. Pass their IDs through the Markdown
    // importer without interpreting code samples as destinations.
    if (anchors && open.capturedEnd() == m.capturedStart()) {
      const auto id = anchorId(open.captured());
      if (!id.isEmpty()) {
        edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()),
                      marker + "a" + QString::number(anchors->size()) + marker});
        anchors->append(id);
        continue;
      }
    }
    const auto body = text.mid(open.capturedEnd(), m.capturedStart() - open.capturedEnd());
    // Qt's inline HTML importer collapses tabs to spaces, including inside links.
    const bool protectTabs = !tab.isEmpty() && body.contains('\t');
    if (!protectTabs && !style.match(open.captured()).hasMatch())
      continue;
    auto tag = open.captured();
    const auto css = extra ? extraCss(tag) : QString();
    if ((!protectTabs && css.isEmpty() && !body.isEmpty() && !body.contains('\n')) || body.contains('<'))
      continue;
    auto lines = body.split('\n');
    for (auto &line : lines) {
      if (line.isEmpty())
        continue;
      if (protectTabs)
        line.replace('\t', tab);
      if (!css.isEmpty()) {
        const auto token = marker + QString::number(extra->size()) + marker;
        extra->append(css);
        line = token + line + token;
      }
      line = tag + line + m.captured();
    }
    edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()), lines.join('\n')});
  }
  discardOpeners();
  std::sort(edits.begin(), edits.end(), [](const Edit &a, const Edit &b) { return a.start > b.start; });
  auto result = text;
  for (const auto &edit : std::as_const(edits))
    result.replace(edit.start, edit.length, edit.replacement);
  return result;
}

QString format(const QString &text, bool formulas, const Columns &alignments,
               int first, int last) {
  return transform(text, formulas, alignments, first, last, {});
}

QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak) {
  return transform(text, false, {}, 0, -1, marker, lineBreak);
}
}
