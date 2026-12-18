#include "sourceformat.h"
#include "monometrics.h"
#include <QRegularExpression>

namespace SourceFormat {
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
                  int first, int last, const QString &marker, const QString &lineBreak = {}) {
  const bool tabs = !marker.isEmpty() && text.contains('\t');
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
  static const QRegularExpression item(R"(^(\t*)(?:[-+*]|\d{1,9}[.)])(?:[ \t]+|$))");
  auto prose = [tabs](const QString &s) {
    if (tabs && s.startsWith('\t'))
      return !item.match(s).hasMatch();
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
      const auto m = item.match(line);
      const int depth = m.hasMatch() ? m.capturedLength(1) : -1;
      // Without a parent Qt parses a leading tab as indented code. Supply
      // missing levels only to the parser; Markdown::read removes them.
      if (depth > 0 && depth <= 32) {
        for (int level = listDepth + 1; level < depth; ++level)
          output << QString(level, '\t') + "- " + marker + "parent";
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
        line.replace(0, n, (marker + "tab").repeated(n));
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
    output << formatTable(rows, alignment, indent);
  }
  return output.join('\n');
}
}

QString format(const QString &text, bool formulas, const Columns &alignments,
               int first, int last) {
  return transform(text, formulas, alignments, first, last, {});
}

QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak) {
  return transform(text, false, {}, 0, -1, marker, lineBreak);
}
}
