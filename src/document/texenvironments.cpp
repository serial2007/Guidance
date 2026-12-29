// Environments lay out rows in TeX units. Cell, label and rule positions
// are computed only after all column widths and row extents are known.
#include "document/texlayout_p.h"
#include <QScopedValueRollback>
#include <numeric>

namespace Formula::TeX::Layout {
namespace {
QString divider(double x, double y, double dx, double dy, bool dashed) {
  return "<path d=\"M" + number(x) + " " + number(y) + "l" + number(dx) + " " + number(dy) +
         "\" fill=\"none\" stroke-width=\"60\"" + (dashed ? " stroke-dasharray=\"120 120\"" : "") + "/>";
}
struct Row {
  QList<Box> cells;
  QList<QString> colors;
  Box tag;
  double ascent = 750, descent = 250, after = 0;
  QChar align;
  QString background;
  bool rule = false, dashed = false;
};
int bracket(QString token) {
  if (token == ".") return 0;
  if (token.startsWith('\\')) token.remove(0, 1);
  if (token.size() == 1) return token.at(0).unicode();
  if (auto s = lookup(token)) return s->code;
  const auto &spec = find(commands, token);
  return spec.op == OpCode::EmpheqMO ? value(spec).at(0).unicode() : 0;
}
// BaseMethods.Array uses the same argument reader as other commands.
// Filter alignment letters *after* taking the argument. A delimiter at
// either end contributes a frame; consecutive rules keep the first one.
struct Columns {
  QString alignment;
  struct Rule {
    int index;
    bool dashed;
  };
  QList<Rule> bars;
  void parse(QStringView spec) {
    for (const auto c : spec) {
      if (c == 'c' || c == 'l' || c == 'r')
        alignment += c;
      else if ((c == '|' || c == ':') && (bars.isEmpty() || bars.last().index != alignment.size()))
        bars.append(Rule{int(alignment.size()), c == ':'});
    }
  }
};
} // namespace
Box Parser::proof(Style style, const Definition &def) {
  if (def.op == OpCode::RootAtTop) {
    rootAbove = def.args[0] == "true";
    return {};
  }
  if (def.op == OpCode::SetLine) {
    lineType = value(def);
    if (def.args[1] == "true") defaultLine = lineType;
    return {};
  }
  if (def.op == OpCode::FCenter) return space(0);
  if (def.op == OpCode::Label) {
    auto &label = def.args[0] == "left" ? leftLabel : rightLabel;
    label = parseText(token(), style);
    return {};
  }
  const bool math = def.op == OpCode::InferenceF || def.op == OpCode::AxiomF;
  const int count = value(def).toInt();
  if (count > proofs.size()) {
    failed = true;
    return {};
  }
  Box conclusion;
  skip();
  if (math && take('$'))
    conclusion = subparse(until(u"$"), style);
  else if (math)
    conclusion = argument(style);
  else
    conclusion = parseText(token(), style);
  if (!count) {
    proofs.append(conclusion);
    return {};
  }
  Box premises;
  for (int i = int(proofs.size()) - count; i < proofs.size(); ++i)
    premises.combine(proofs.at(i), premises.w + (premises.w ? 1000 : 0), 0);
  proofs.remove(proofs.size() - count, count);
  const double w = std::max(premises.w, conclusion.w);
  const double left = leftLabel.w ? leftLabel.w + 250 : 0;
  const double y = rootAbove ? -conclusion.d - 250 : conclusion.h + 250;
  Box result;
  result.combine(conclusion, left + (w - conclusion.w) / 2, 0);
  result.combine(premises, left + (w - premises.w) / 2,
                 rootAbove ? y - 250 - premises.h : y + 250 + premises.d);
  if (lineType != "none") result.ink += divider(left, y, w, 0, lineType == "dashed");
  if (leftLabel.w) result.combine(leftLabel, 0, y - (leftLabel.h - leftLabel.d) / 2);
  if (rightLabel.w) result.combine(rightLabel, left + w + 250, y - (rightLabel.h - rightLabel.d) / 2);
  proofs.append(result);
  lineType = defaultLine;
  leftLabel = {};
  rightLabel = {};
  return {};
}

Box Parser::diagram(Style style) {
  // amscd uses @ as a cell boundary. Horizontal arrows take two labels
  // delimited by their direction, vertical arrows take left/right labels.
  QString expanded;
  int start = at;
  bool vertical = false;
  while (at < text.size() && !failed) {
    if (ahead(u"end") && text.mid(at, 8) == u"\\end{CD}") break;
    if (text.mid(at, 2) == u"\\\\") {
      expanded += text.mid(start, at - start);
      expanded += "\\\\";
      at += 2;
      start = at;
      vertical = false;
      continue;
    }
    if (take('\\')) {
      control();
      continue;
    }
    if (peek() != '@') {
      ++at;
      continue;
    }
    expanded += text.mid(start, at - start);
    ++at;
    if (at >= text.size()) {
      failed = true;
      break;
    }
    const auto code = text[at++];
    if (code == '@') {
      expanded += "@";
      start = at;
      continue;
    }
    const bool up = code == 'A', down = code == 'V';
    const bool v = up || down || code == '|' || (code == '.' && (vertical || expanded.endsWith("\\\\")));
    QString spec;
    if (code == '>' || code == '<' || up || down) {
      const QString sep(code);
      const auto a = until(sep), b = until(sep);
      if (v) {
        spec = "{\\scriptstyle " + a + "}\\Big" +
               (up ? QStringLiteral("\\uparrow") : QStringLiteral("\\downarrow")) + "{\\scriptstyle " + b + "}";
      } else {
        const auto pad = QStringLiteral("\\mathmakebox[%1em]{%2}").arg(arrowWidth / 1000).arg(a);
        spec = (code == '>' ? QStringLiteral("\\xrightarrow") : QStringLiteral("\\xleftarrow")) + "[{" + b +
               "}]{" + pad + "}";
      }
    } else if (code == '=')
      spec = "\\xlongequal{\\hspace{" + number(arrowWidth / 1000, 3) + "em}}";
    else if (code == '|')
      spec = "\\Big\\Vert";
    else if (code != '.') {
      failed = true;
      break;
    }
    if (v) {
      if (vertical) expanded += "&&";
      expanded += spec + "\\Rule{0pt}{" + number(arrowHeight / 2000, 3) + "em}{" +
                  number(arrowHeight / 2000, 3) + "em}";
      vertical = true;
    } else
      expanded += "&" + spec + "&";
    start = at;
  }
  expanded += text.mid(start, at - start);
  if (!keyword(u"end") || raw() != "CD") {
    failed = true;
    return {};
  }
  return subparse("\\begin{matrix}" + expanded + "\\end{matrix}", style);
}

// BaseMethods.Entry: the second column in plain \cases and the
// mathtools starred cases environments uses internal text with inline math.
Box Parser::casesText(Style style) {
  int start = at, level = 0;
  while (at < text.size()) {
    if (!level && (ahead(u"end") || ahead(u"cr") || text.mid(at, 2) == u"\\\\")) break;
    if (!level && peek() == '&') {
      failed = true;
      return {};
    }
    if (take('\\')) {
      control();
      continue;
    }
    if (peek() == '{') ++level;
    if (peek() == '}' && --level < 0) break;
    ++at;
  }
  const auto label = text.mid(start, at - start).trimmed().toString();
  style.level = 0;
  return parseText(label, style);
}

Box Parser::matrix(Style style, const QString &name, const Definition *plain) {
  const auto &def = plain ? *plain : find(environments, name);
  const auto op = def.op;
  if (op == OpCode::CD) return diagram(style);
  if (op == OpCode::Prooftree) {
    QScopedValueRollback<QList<Box>> stack(proofs, {});
    QScopedValueRollback<bool> orientation(rootAbove, false);
    QScopedValueRollback<QString> primary(defaultLine, QStringLiteral("solid")),
        next(lineType, QStringLiteral("solid"));
    sequence(style, End::Cell);
    if (!keyword(u"end") || raw() != name || proofs.size() != 1) {
      failed = true;
      return {};
    }
    return proofs.constFirst();
  }
  if (op == OpCode::Empheq || op == OpCode::SpreadLines) {
    const auto options = op == OpCode::Empheq ? option() : QString();
    const auto arg = token();
    const auto contents = until("\\end{" + name + "}");
    if (op == OpCode::SpreadLines) {
      QScopedValueRollback<double> spacing(extraLeading, dimension(arg));
      return subparse(contents, style);
    }
    const auto env = arg.section('=', 0, 0);
    auto inner =
        subparse("\\begin{" + env + "}" + arg.section('=', 1) + contents + "\\end{" + env + "}", style);
    Box left, right;
    bool box = false;
    for (const auto &field : options.split(',')) {
      const auto where = field.section('=', 0, 0).trimmed();
      const auto spec = field.section('=', 1).trimmed();
      if (where == "box")
        box = true;
      else {
        const int code = bracket(spec);
        auto b =
            code ? stretch(code, inner.h + inner.d, where == "left" ? Open : Close) : subparse(spec, style);
        (where == "left" ? left : right) = b;
      }
    }
    auto body = row({left, inner, right}, false);
    return box ? decorated(body, "box", 200, 40) : body;
  }
  if (op == OpCode::Unknown) {
    failed = true;
    return {};
  }
  QScopedValueRollback<RowStyle> previous(rowStyle, RowStyle{});
  const bool ordinary = op == OpCode::Array;
  const bool small = op == OpCode::MtSmallMatrix || (ordinary && def.args[4].substr(0, 1) == "S");
  const bool textCases = op == OpCode::Cases || (plain && def.args[6] == "true");
  const bool multiple = op == OpCode::Multline || op == OpCode::MtMultlined;
  const bool atPairs = op == OpCode::AlignAt || op == OpCode::XalignAt;
  const bool equationArray =
      op == OpCode::EqnArray || op == OpCode::AmsEqnArray || op == OpCode::FlalignArray || atPairs;
  const bool eqnarray = equationArray && def.args[1] == "rcl";
  const bool align = equationArray && (atPairs || def.args[1] == "rl" || op == OpCode::FlalignArray);
  const bool numbered = op == OpCode::NumCases;
  Columns columns;
  QString valign;
  double minWidth = 0;
  double rowSpacing = 400, columnSpacing = 1000;
  if (op == OpCode::AlignedArray || op == OpCode::AmsEqnArray ||
      (op == OpCode::AlignAt && def.args[0] == "false"))
    valign = option().trimmed();
  if (plain) {
    for (const auto &pos : value(def, 2).split(' ', Qt::SkipEmptyParts))
      columns.alignment += pos.front();
    columnSpacing = dimension(value(def, 3), 1000);
    rowSpacing = dimension(value(def, 4), 400);
    style.display = def.args[5] == "D";
  } else if (ordinary || op == OpCode::AlignedArray || op == OpCode::MtMatrix || op == OpCode::MtSmallMatrix) {
    QString spec = value(def, 2);
    if (spec.isEmpty() && (op == OpCode::MtMatrix || op == OpCode::MtSmallMatrix)) {
      spec = option();
      if (spec.isNull()) spec = small ? tools.smallMatrixAlign : QStringLiteral("c");
    }
    if (spec.isEmpty()) spec = token();
    columns.parse(spec);
    rowSpacing = dimension(value(def, 3), small ? 200 : 400);
    style.display = def.args[4] == "D";
    style.prime = def.args[4] == "S'";
  } else if (equationArray) {
    rowSpacing = 300;
    style.display = true;
    if (atPairs) {
      const auto n = token();
      if (n.isEmpty() || std::any_of(n.cbegin(), n.cend(), [](QChar c) { return c < '0' || c > '9'; })) {
        failed = true;
        return {};
      }
      // The alignment repeats per pair. Do not allocate based on a count
      // supplied by the document before any actual cells have been read.
      columns.alignment = "rl";
    } else if (op == OpCode::FlalignArray)
      columns.alignment = "rl";
    else
      columns.parse(value(def, 1));
  } else if (multiple) {
    rowSpacing = 500;
    style.display = true;
    if (op == OpCode::MtMultlined) {
      valign = option();
      if (valign.isNull()) valign = tools.multlinedPos;
      auto width = valign.isEmpty() ? QString() : option();
      if (!valign.isEmpty() && valign != "c" && valign != "t" && valign != "b") valign.swap(width);
      minWidth = dimension(width);
    }
  } else if (textCases || numbered) {
    columns.alignment = "ll";
    rowSpacing = 200;
    style.display = def.args[2] == "D";
  } else if (op == OpCode::Equation)
    style.display = true;
  if (columns.alignment.isEmpty()) columns.alignment = "c";
  Box prefix;
  if (numbered) prefix = argument(style);
  if (small) style = style.script(style.prime);
  QList<Row> grid;
  QList<double> widths;
  bool closed = false, bottom = false, dashed = false;
  while (at < text.size() && !failed) {
    skip();
    if (!plain && keyword(u"end")) {
      closed = token() == name;
      break;
    }
    if (ahead(u"hline") || ahead(u"hdashline")) {
      dashed = keyword(u"hdashline");
      if (!dashed) keyword(u"hline");
      bottom = true;
      continue;
    }
    Row r;
    r.rule = bottom;
    r.dashed = dashed;
    bottom = false;
    rowStyle.rowColor.clear();
    rowStyle.shove = {};
    rowStyle.tag = {};
    rowStyle.noTag = false;
    rowStyle.above = rowStyle.below = 0;
    rowStyle.advance = 0;
    rowStyle.endRow = false;
    do {
      int column = r.cells.size();
      rowStyle.column = column;
      rowStyle.cellColor.clear();
      auto cell = textCases && column == 1 ? casesText(style) : sequence(style, End::Cell);
      for (int k = 0; k < rowStyle.advance; ++k) {
        r.cells.append(Box{});
        r.colors.append(QString());
        if (widths.size() <= column) widths.append(0.);
        ++column;
      }
      if (align && column % 2 && !cell.ink.isEmpty()) {
        // The initial empty TeX atom in an aligned right cell restores
        // normal relation spacing across the alignment marker.
        const auto first = cell.type;
        if (first == Rel || first == Bin) cell = row({Box{}, cell}, false);
      }
      if (plain && !def.args[7].empty() && column == 2) {
        rowStyle.tag = std::move(cell);
        break;
      }
      if (widths.size() <= column) widths.append(0.);
      widths[column] = std::max(widths.at(column), cell.w);
      r.ascent = std::max(r.ascent, cell.h);
      r.descent = std::max(r.descent, cell.d);
      r.cells.append(std::move(cell));
      r.colors.append(rowStyle.cellColor);
    } while (!rowStyle.endRow && take('&') && !failed);
    r.background = rowStyle.rowColor;
    if (!rowStyle.noTag) {
      r.tag = rowStyle.tag;
      if (numbered && r.tag.ink.isEmpty()) r.tag = literal("(" + QString::number(grid.size() + 1) + ")");
    }
    r.align = rowStyle.shove;
    if (!grid.isEmpty()) grid.last().after += rowStyle.above;
    r.after += rowStyle.below;
    grid.append(std::move(r));
    if (rowStyle.endRow) continue;
    if (plain && at == text.size()) break;
    if (!plain && keyword(u"end")) {
      closed = token() == name;
      break;
    }
    if (!take('\\')) {
      failed = true;
      break;
    }
    const auto sep = control();
    const auto &separator = find(commands, sep);
    if (separator.op == OpCode::CrLaTeX)
      grid.last().after += rowBreak(separator);
    else if (separator.op != OpCode::Cr) {
      failed = true;
      break;
    }
  }
  if (plain && at == text.size()) closed = true;
  if (!closed || grid.isEmpty()) {
    failed = true;
    return {};
  }
  const double gap = extraLeading + rowSpacing;
  double total = 0;
  for (int i = 0; i < grid.size(); ++i) {
    auto &r = grid[i];
    r.after = i + 1 < grid.size() ? std::max(0., gap + r.after) : 0.;
    total += r.ascent + r.descent + r.after;
  }
  if (op == OpCode::MtMultlined && grid.size() > 1 && widths.size() == 1) {
    auto &first = grid.first(), &last = grid.last();
    if (first.align != 'r') first.cells.first().w += tools.afterFirst.value_or(tools.multlineGap);
    if (last.align != 'l') {
      const auto shift = tools.beforeLast.value_or(tools.multlineGap);
      auto &cell = last.cells.first();
      cell.ink = placed(cell.ink, shift, 0);
      cell.w += shift;
    }
    widths[0] = std::max({widths.at(0), first.cells.first().w, last.cells.first().w});
  }
  if (widths.size() == 1) widths[0] = std::max(widths.at(0), minWidth);
  double y = total / 2 + axis;
  if (valign == "t") y = grid.first().ascent;
  if (valign == "b") y = total - grid.last().descent;
  const double top = y;
  const bool tagLeft = plain && def.args[7] == "left";
  double labelWidth = 0;
  if (tagLeft)
    for (const auto &r : std::as_const(grid))
      if (r.tag.w) labelWidth = std::max(labelWidth, r.tag.w + 800);
  QList<double> x{labelWidth};
  for (int i = 0; i < widths.size(); ++i) {
    const double space = atPairs || name == "split" || op == OpCode::FlalignArray ? 0
                         : align                                                  ? (i % 2 ? 2000 : 0)
                         : small                                                  ? 1000. / 3
                         : eqnarray                                               ? (i ? thick : 0.)
                                                                                  : columnSpacing;
    x.append(x.last() + widths[i] + (i + 1 < widths.size() ? space : 0));
  }
  const double width = x.last();
  Box b;
  QString backgrounds;
  for (int i = 0; i < grid.size(); ++i) {
    const auto &r = grid.at(i);
    if (r.rule) b.ink += divider(0, y + gap / 2, width, 0, r.dashed);
    y -= r.ascent;
    for (int j = 0; j < r.cells.size(); ++j) {
      const auto &cell = r.cells[j];
      const int count = columns.alignment.size();
      auto alignTo = columns.alignment.at(align ? j % count : std::min(j, count - 1));
      if (multiple) alignTo = i == 0 ? 'l' : i + 1 == grid.size() ? 'r' : 'c';
      if (!r.align.isNull()) alignTo = r.align;
      const double pad = (widths[j] - cell.w) * (alignTo == 'l' ? 0. : alignTo == 'r' ? 1. : .5);
      const auto c = !r.colors[j].isEmpty()    ? r.colors[j]
                     : !r.background.isEmpty() ? r.background
                                               : rowStyle.columnColors.value(j);
      if (!c.isEmpty()) {
        const double left = j ? (x.at(j) + x.at(j - 1) + widths[j - 1]) / 2 : 0;
        const double right = j + 1 < x.size() - 1 ? (x.at(j + 1) + x.at(j) + widths[j]) / 2 : width;
        backgrounds += "<g fill=\"" + c + "\">" +
                       line(left, y - r.descent - (i + 1 < grid.size() ? gap / 2 : 0), right - left,
                            r.ascent + r.descent + (i ? gap / 2 : 0) + (i + 1 < grid.size() ? gap / 2 : 0)) +
                       "</g>";
      }
      b.combine(cell, x[j] + pad, y);
    }
    if (r.tag.w) b.combine(r.tag, tagLeft ? 0 : width + 800, y);
    y -= r.descent + r.after;
  }
  b.w = std::max(b.w, width);
  if (bottom) b.ink += divider(0, top - total, width, 0, dashed);
  for (auto [col, dashedLine] : std::as_const(columns.bars)) {
    if (col > widths.size()) continue;
    const auto pos = col == 0 ? 0. : col == widths.size() ? width : (x[col] + x[col - 1] + widths[col - 1]) / 2;
    b.ink += divider(pos, top - total, 0, total, dashedLine);
  }
  b.ink.prepend(backgrounds);
  b.h = std::max(b.h, top);
  b.d = std::max(b.d, total - top);
  if (small) b = scaleBox(std::move(b), std::sqrt(.5));
  if (numbered) return row({prefix, fenced(b, '{', 0)}, false);
  if (plain || ordinary || op == OpCode::Cases || op == OpCode::MtMatrix || op == OpCode::MtSmallMatrix) {
    const auto left = bracket(value(def)), right = bracket(value(def, 1));
    if (left || right) return fenced(b, left, right);
  }
  return b;
}
} // namespace Formula::TeX::Layout
