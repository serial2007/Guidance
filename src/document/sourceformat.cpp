#include "document/sourceformat.h"
#include <algorithm>
#include <limits>
#include "editor/monometrics.h"
#include <QRegularExpression>
#include <QTextDocumentFragment>
#include <QHash>

namespace SourceFormat {
QString cursorEntity(QStringView name, bool inlineCell) {
  if (name == u"amp") return QStringLiteral("&");
  if (name == u"lt") return QStringLiteral("<");
  if (name == u"gt") return QStringLiteral(">");
  if (name == u"quot") return QString(QChar(34));
  if (name == u"apos") return QStringLiteral("'");
  if (name == u"nbsp") return QString(inlineCell ? QChar(QChar::Nbsp) : QChar(u' '));
  if (name.startsWith(u'#')) {
    const bool hex = name.startsWith(u"#x", Qt::CaseInsensitive);
    const auto digits = name.mid(hex ? 2 : 1);
    // The Markdown tokenizer accepts at most six hex or seven decimal digits.
    if (digits.isEmpty() || digits.size() > (hex ? 6 : 7) ||
        digits.trimmed() != digits || digits.startsWith(u'+')) return {};
    bool ok = false;
    const char32_t v = digits.toUInt(&ok, hex ? 16 : 10);
    if (!ok || !v || v > 0x10ffff || QChar::isSurrogate(v)) return {};
    return QString::fromUcs4(&v, 1);
  }
  // Less common names must agree with the actual Markdown reader. Ask
  // about a single bounded token, never the owning cell or document.
  if (!inlineCell || name.isEmpty() || name.size()+2 > entityLimit) return {};
  for (auto c : name)
    if (c.unicode() > 127 || !c.isLetterOrNumber()) return {};
  static thread_local QHash<QString, QString> names;
  const auto key = name.toString();
  const auto found = names.constFind(key);
  if (found != names.cend()) return *found;
  const auto token = u'&' + key + u';';
  const auto text = QTextDocumentFragment::fromMarkdown(token).toRawText();
  const auto decoded = text != token && text.size() <= 4 ? text : QString{};
  if (names.size() >= 256) names.clear();
  names.insert(key, decoded);
  return decoded;
}
void Origins::reset(const QString &source, const QString &html) {
  *this = {};
  if (html.isEmpty() && !source.contains("<!--guidance-"))
    return;
  text = source;
  rich = html;
  runs = {{0, 0, int(text.size())}};
}

struct OriginRuns::Node {
  Tree left, right;
  Piece value;
  int height, units;
};

int OriginRuns::Tree::height() const { return node ? node->height : 0; }
OriginRuns::Tree OriginRuns::Tree::left() const {
  Tree t = node->left;
  t.shift += shift;
  return t;
}
OriginRuns::Tree OriginRuns::Tree::right() const {
  Tree t = node->right;
  t.shift += shift;
  return t;
}
OriginRuns::Piece OriginRuns::Tree::run() const {
  auto result = node->value;
  result.start += shift;
  return result;
}
OriginRuns::Tree OriginRuns::make(Tree left, Piece run, Tree right) {
  const int height = 1 + qMax(left.height(), right.height());
  const int units = (left.node ? left.node->units : 0) + run.length + (right.node ? right.node->units : 0);
  return {std::make_shared<Node>(Node{std::move(left), std::move(right), std::move(run), height, units})};
}
OriginRuns::Tree OriginRuns::build(const Run *runs, qsizetype size) {
  if (!size || (size == 1 && !runs->length))
    return {};
  const auto mid = size/2;
  return make(build(runs, mid), Piece{runs[mid], {}}, build(runs+mid+1, size-mid-1));
}
OriginRuns::Tree OriginRuns::balanced(Tree a, Piece r, Tree b) {
  if (a.height() > b.height()+1) {
    const auto inner = a.right();
    if (inner.height() > a.left().height())
      return make(make(a.left(), a.run(), inner.left()), inner.run(),
                  make(inner.right(), r, b));
    return make(a.left(), a.run(), make(inner, r, b));
  }
  if (b.height() > a.height()+1) {
    const auto inner = b.left();
    if (inner.height() > b.right().height())
      return make(make(a, r, inner.left()), inner.run(),
                  make(inner.right(), b.run(), b.right()));
    return make(make(a, r, inner), b.run(), b.right());
  }
  return make(a, r, b);
}
OriginRuns::Tree OriginRuns::join(Tree a, Piece r, Tree b) {
  if (a.height() > b.height()+1)
    return balanced(a.left(), a.run(), join(a.right(), r, b));
  if (b.height() > a.height()+1)
    return balanced(join(a, r, b.left()), b.run(), b.right());
  return make(a, r, b);
}

// Clip at the two boundaries independently. Entire surviving subtrees
// retain their original source coordinates and formatting ownership.
OriginRuns::Tree OriginRuns::prefix(Tree t, int end) {
  if (!t.node) return {};
  auto r = t.run();
  if (r.start >= end) return prefix(t.left(), end);
  if (r.start + r.length <= end)
    return join(t.left(), r, prefix(t.right(), end));
  r.length = end - r.start;
  return join(t.left(), r, {});
}
OriginRuns::Tree OriginRuns::suffix(Tree t, int start) {
  if (!t.node) return {};
  auto r = t.run();
  if (r.start + r.length <= start) return suffix(t.right(), start);
  if (r.start >= start)
    return join(suffix(t.left(), start), r, t.right());
  const int cut = start-r.start;
  r.start = start;
  r.original += cut;
  r.length -= cut;
  return join({}, r, t.right());
}
OriginRuns::Piece OriginRuns::edge(Tree t, bool last) {
  while (true) {
    auto next = last ? t.right() : t.left();
    if (!next.node) return t.run();
    t = std::move(next);
  }
}
OriginRuns::Tree OriginRuns::splice(Tree tree, int pos, int removed, int added, QString buffer) {
  if ((!removed && !added) || (!tree.node && buffer.isEmpty())) return tree;
  auto a = prefix(tree, pos);
  auto b = suffix(tree, pos + removed);
  b.shift += added - removed;
  if (!buffer.isEmpty()) {
    Q_ASSERT(buffer.size() == added);
    return join(a, Piece{{pos, 0, added}, std::move(buffer)}, b);
  }
  if (!a.node || !b.node) return a.node ? a : b;
  auto tail = edge(a, true);
  const auto head = edge(b, false);
  if (tail.start + tail.length == head.start && tail.original + tail.length == head.original &&
      tail.buffer.constData() == head.buffer.constData()) {
    tail.length += head.length;
    b = suffix(b, head.start + head.length);
  }
  return join(prefix(a, tail.start), tail, b);
}
void OriginRuns::replace(int pos, int removed, int added) {
  root = splice(root, pos, removed, added);
  authored = splice(authored, pos, removed, added);
}
void OriginRuns::replace(int pos, int removed, QString inserted) {
  // QString::fromRawData does not retain the caller's backing buffer.
  if (!inserted.isEmpty() && !inserted.capacity()) inserted.detach();
  const int size = int(inserted.size());
  auto kept = splice(root, pos, removed, size);
  auto written = splice(authored, pos, removed, size, std::move(inserted));
  root = std::move(kept);
  authored = std::move(written);
}
bool OriginRuns::read(Tree t, int &at, int end, QString &out) {
  if (!t.node || at == end) return true;
  const auto r = t.run();
  if (at < r.start && !read(t.left(), at, end, out)) return false;
  if (at == end) return true;
  if (at < r.start) return false;
  if (at < r.start+r.length) {
    const int past = qMin(end, r.start+r.length);
    out += QStringView(r.buffer).sliced(r.original+at-r.start, past-at);
    at = past;
  }
  return at == end || read(t.right(), at, end, out);
}
std::optional<QString> OriginRuns::text(int first, int length) const {
  if (first < 0 || length < 0 || length > (std::numeric_limits<int>::max)()-first) return {};
  QString result;
  const int end = first+length;
  if (!read(authored, first, end, result) || first != end) return {};
  Q_ASSERT(result.size() == length);
  return result;
}
int OriginRuns::covered() const {
  return (root.node ? root.node->units : 0) + (authored.node ? authored.node->units : 0);
}
OriginRuns::Run OriginRuns::containing(int pos) const {
  auto t = root;
  while (t.node) {
    const auto r = t.run();
    if (pos < r.start) t = t.left();
    else if (pos >= r.start + r.length) t = t.right();
    else return r;
  }
  return {0, -1, 0};
}
bool OriginRuns::intact(int length) const {
  if (!length) return true;
  if (root.height() != 1) return false;
  const auto r = root.run();
  return !r.start && !r.original && r.length == length;
}
void OriginRuns::Iterator::descend(Tree t) {
  while (t.node) {
    path.append(t);
    t = t.left();
  }
}

PieceText::PieceText(QString text) : basis(std::move(text)), length(int(basis.size())) {
  if (!basis.isEmpty() && !basis.capacity()) basis.detach();
  pieces = {{0, 0, length}};
}
bool PieceText::boundary(int at) const {
  if (!at || at == length) return true;
  auto unit = [&](int i) -> QChar {
    const auto r = pieces.containing(i);
    if (r.length) return basis.at(r.original + i-r.start);
    return pieces.text(i, 1).value().at(0);
  };
  const auto a = unit(at-1);
  if (a.isHighSurrogate()) return !unit(at).isLowSurrogate();
  return a != u'\r' || unit(at) != u'\n';
}
bool PieceText::replace(int at, int removed, QString value) {
  if (at < 0 || removed < 0 || at > length || removed > length-at ||
      value.size() > (std::numeric_limits<int>::max)()-(length-removed) ||
      !boundary(at) || (removed && !boundary(at+removed)) || !value.isValidUtf16()) return false;
  const int next = length-removed+int(value.size());
  pieces.replace(at, removed, std::move(value));
  length = next;
  Q_ASSERT_X(length == pieces.covered(), "PieceText", "Each UTF-16 unit must have exactly one owner");
  return true;
}

void Origins::replace(int pos, int removed, int added) { runs.replace(pos, removed, added); }
int Origins::original(int pos) const {
  const auto r = runs.containing(pos);
  return r.length ? r.original + pos - r.start : -1;
}
bool Origins::intact() const { return runs.intact(text.size()); }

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

bool proseLine(QStringView s) {
  // Preserve a physical newline between prose lines. Structural Markdown
  // (including setext headings and indented code) keeps its own rules.
  static const QRegularExpression structural(
      R"(^((    |\t)| {0,3}(#{1,6}(\s|$)|>|[-+*]\s|\d+[.)]\s|`{3,}|~{3,}|[-=*_]{2,}\s*$|<(?!(?:span|a)\b)|\[[^\]]+\]:)))");
  return !s.trimmed().isEmpty() && !structural.matchView(s).hasMatch();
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

// Parsing, editing and formatting must agree on the original cell edges.
// Preserve indentation and optional outer pipes as absolute row offsets.
template<class Emit> void visitCells(const QString &line, Emit emitCell) {
  const auto text = QStringView(line).trimmed();
  if (!text.contains('|') || line.startsWith("    ") || line.startsWith('\t')) return;
  const int offset = int(text.data()-line.constData());
  int start = text.startsWith('|') ? 1 : 0;
  for (int i = start; i < text.size(); ++i) {
    if (text[i] == '\\') {
      ++i;
    } else if (text[i] == '`' || text[i] == '$') {
      const int from = i;
      while (i + 1 < text.size() && text[i + 1] == text[from]) ++i;
      const auto delim = text.mid(from, i - from + 1);
      const int end = text.indexOf(delim, i + 1);
      if (end > i) i = end + delim.size() - 1;
    } else if (text[i] == '|') {
      emitCell(offset+start, offset+i);
      start = i + 1;
    }
  }
  if (start < text.size()) emitCell(offset+start, offset+int(text.size()));
}
QStringList row(const QString &line) {
  QStringList cells;
  visitCells(line, [&](int first, int end) {
    cells.append(QStringView(line).sliced(first, end-first).trimmed().toString());
  });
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
                  QList<TableRows> *tables = nullptr) {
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
  static const QRegularExpression item(R"(^(\t*)(?:[-+*]|(\d{1,9})[.)])(?:[ \t]+|$))");
  static const QRegularExpression emptyItem(R"(^ {0,3}(?:[-+*]|[0-9]{1,9}[.)])[ \t]*$)");
  static const QRegularExpression headingOrQuote(R"(^(\t*)((?:> *)+(?:#{1,6} +)?|#{1,6} +)(\t*))");
  auto prose = [tabs](const QString &s) {
    if (tabs && s.startsWith('\t'))
      return !item.match(s).hasMatch() && !headingOrQuote.match(s).hasMatch();
    return proseLine(s);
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
    // Qt skips an empty item between siblings. Keep the marker in the
    // parser input only, and don't reinterpret a Setext heading underline.
    if (!marker.isEmpty() && emptyItem.match(line).hasMatch() &&
        (!i || lines[i - 1].trimmed().isEmpty() || item.match(lines[i - 1].trimmed()).hasMatch())) {
      line.truncate(line.indexOf(trimmed) + trimmed.size());
      line += " " + marker + "empty";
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
          if (next > last) {
            // At EOF every additional LF is one trailing empty paragraph.
            for (++i; i < next; ++i)
              output << (i == last ? lineBreak : lineBreak + "  ");
            --i;
          } else {
            // Between prose paragraphs, "\n\n" is the ordinary separator
            // and each extra LF is one empty paragraph.
            for (int n = next - i - 2; n > 0; --n)
              output << lineBreak + "  ";
            i = next - 1;
          }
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
    const int firstRow = i;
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
      // Qt coalesces consecutive empty cells in individual rows. Give
      // each a nonempty parser token, including in the discarded header.
      // Preserve explicit edge spaces through the same parser-only path.
      // Neither these tokens nor the header ever enter the saved source.
      const auto parserRow = [&](const QString &input) {
        QString result;
        int copied = 0;
        visitCells(input, [&](int first, int end) {
          int left = first, right = end;
          trimCellPadding(input, left, right);
          const auto value = QStringView(input).sliced(left, right-left);
          if (value.isEmpty()) {
            result += QStringView(input).sliced(copied, first-copied);
            result += marker + "empty";
            copied = end;
            return;
          }
          // Qt drops whitespace entities even inside styled inline text.
          // Qt can also end emphasis early at a punctuation entity. Protect
          // the literal writer's escapes, skipping code spans and link URLs.
          if (!value.contains(u'&')) return;
          const int start = int(value.data()-input.constData());
          for (int p = 0; p < value.size(); ++p) {
            const auto ch = value.at(p);
            if (ch == u'\\') { ++p; continue; }
            if (ch == QChar(96) || ch == u'$') {
              const int at = p;
              while (p+1 < value.size() && value.at(p+1) == ch) ++p;
              const auto token = value.sliced(at, p-at+1);
              const auto close = value.indexOf(token, p+1);
              if (close >= 0) p = int(close+token.size()-1);
              continue;
            }
            if (ch == u'<' || (ch == u'(' && p && value.at(p-1) == u']')) {
              const auto close = value.indexOf(ch == u'<' ? u'>' : u')', p+1);
              if (close >= 0) p = int(close);
              continue;
            }
            if (ch != u'&') continue;
            const auto entity = value.mid(p, entityLimit);
            const int semi = int(entity.indexOf(u';'));
            if (semi < 3) continue;
            const auto decoded = cursorEntity(entity.sliced(1, semi-1), true);
            if (decoded.isEmpty() || decoded.contains(u'\r') || decoded.contains(u'\n') ||
                decoded.contains(QChar::ParagraphSeparator) || decoded.contains(QChar::LineSeparator) ||
                decoded.contains(QChar::ObjectReplacementCharacter)) continue;
            result += QStringView(input).sliced(copied, start+p-copied);
            result += marker + "ws";
            for (auto unit : decoded) result += QString::number(unit.unicode(), 16).rightJustified(4, u'0');
            result += marker;
            copied = start+p+semi+1;
            p += semi;
          }
        });
        if (!copied) return input;
        result += QStringView(input).mid(copied);
        return result;
      };
      output << indent + '|' + (marker + '|').repeated(header.size())
             << lines[i+1] << parserRow(line);
      ++i;
      while (i < last && !row(lines[i+1]).isEmpty())
        output << parserRow(lines[++i]);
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
      // In an open-sided GFM row, Qt still creates a final empty cell.
      // Only the structural index needs it. Never change the source row.
      if (tables && cells.size()+1 == header.size() && trailingEmptyCell(lines[i+1]))
        cells.append(QString());
      if (cells.size() != header.size())
        break;
      rows << cells;
      ++i;
    }
    if (tables)
      tables->append({firstRow, int(rows.size()), int(header.size())});
    else
      output << formatTable(rows, alignment, indent);
  }
  return output.join('\n');
}
}

QList<QPair<int, int>> tableCells(const QString &line) {
  QList<QPair<int, int>> cells;
  visitCells(line, [&](int first, int end) { cells.append({first, end}); });
  return cells;
}

QList<TableRows> tableRows(const QString &text) {
  QList<TableRows> spans;
  transform(text, false, {}, 0, -1, {}, {}, &spans);
  return spans;
}
QList<int> tableStarts(const QString &text) {
  QList<int> result;
  int line = 0, pos = 0;
  for (auto table : tableRows(text)) {
    while (line < table.first) {
      pos = text.indexOf('\n', pos) + 1;
      ++line;
    }
    result.append(pos);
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
static QString extraCss(QString &tag, bool preserveSpaces) {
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
  // Only the parser copy gets this rule. Qt would otherwise drop a
  // leading space and collapse repeated spaces inside each HTML fragment.
  if (preserveSpaces) {
    if (!attr.hasMatch()) {
      tag.insert(tag.size() - 1, " style=\"white-space:pre-wrap\"");
      return {};
    }
    render << "white-space:pre-wrap";
  }
  if (preserveSpaces || !keep.isEmpty())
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
static QString processStyles(const QString &text, const QString &marker, QStringList *extra, QStringList *anchors,
                             const QString &tab, QStringList *paragraphs, bool *balanced) {
  if (!text.contains('<') || (!balanced && !text.contains("style", Qt::CaseInsensitive) &&
      !text.contains("</span", Qt::CaseInsensitive) && !text.contains("</a>", Qt::CaseInsensitive)))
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
    if (balanced) {
      *balanced &= stack.isEmpty();
      stack.clear();
      return;
    }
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
    if (stack.isEmpty() || stack.last().captured(5).compare(m.captured(5), Qt::CaseInsensitive)) {
      if (balanced) {
        *balanced = false;
        return text;
      }
      if (stack.isEmpty())
        edits.append(Edit{int(m.capturedStart()), int(m.capturedLength()), {}});
      continue;
    }
    const auto open = stack.takeLast();
    if (balanced)
      continue;
    // Qt drops empty HTML anchors. Pass their IDs through the Markdown
    // importer without interpreting code samples as destinations.
    if (anchors && open.capturedEnd() == m.capturedStart()) {
      if (paragraphs && open.captured().startsWith("<span data-guidance-block style=\"")) {
        const auto css = open.captured().section('"', 1, 1);
        edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()),
                      marker + "p" + QString::number(paragraphs->size()) + marker});
        paragraphs->append(css);
        continue;
      }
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
    // A shared style can move full-width spaces from the start of a
    // span into its interior. Qt collapses them there as well.
    const bool protectSpaces = extra && (body.startsWith(' ') || body.contains("  ") ||
                                         body.contains("\n ") || body.contains(u'\u3000'));
    if (!protectSpaces && !protectTabs && !style.match(open.captured()).hasMatch())
      continue;
    auto tag = open.captured();
    const auto css = extra ? extraCss(tag, protectSpaces) : QString();
    if ((!protectSpaces && !protectTabs && css.isEmpty() && !body.isEmpty() && !body.contains('\n')) || body.contains('<'))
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

QString splitStyles(const QString &text, const QString &marker, QStringList *extra, QStringList *anchors,
                    const QString &tab, QStringList *paragraphs) {
  return processStyles(text, marker, extra, anchors, tab, paragraphs, nullptr);
}

bool balancedStyles(const QString &text) {
  bool balanced = true;
  processStyles(text, {}, nullptr, nullptr, {}, nullptr, &balanced);
  return balanced;
}

QString format(const QString &text, bool formulas, const Columns &alignments,
               int first, int last) {
  return transform(text, formulas, alignments, first, last, {});
}

QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak) {
  return transform(text, false, {}, 0, -1, marker, lineBreak);
}
}
