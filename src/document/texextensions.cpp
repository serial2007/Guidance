// TeX text boxes, colors and enclosures. Package data is immutable. In
// particular no markup supplied by a document is interpolated as raw SVG.
#include "document/texlayout_p.h"
#include <QScopedValueRollback>
#include <QUrl>

namespace Formula::TeX::Layout {
namespace {
QString paint(QString ink, const QString &color) {
  if (color.isEmpty() || ink.isEmpty()) return ink;
  return "<g stroke=\"" + color + "\" fill=\"" + color + "\">" + ink + "</g>";
}
QString stroke(double x, double y, double xx, double yy, double weight, const QString &extra = {}) {
  return "<path d=\"M" + number(x) + " " + number(y) + "L" + number(xx) + " " + number(yy) +
         "\" fill=\"none\" stroke-width=\"" + number(weight) + "\" " + extra + "/>";
}
int delim(QString token) {
  if (token.isEmpty() || token == ".") return 0;
  if (token.startsWith('\\')) token.remove(0, 1);
  if (token.size() == 1) return token.front().unicode();
  if (auto *s = lookup(token)) return s->code;
  const auto &cmd = find(commands, token);
  if (cmd.op == OpCode::Insert || cmd.op == OpCode::EmpheqMO) return value(cmd).at(0).unicode();
  return 0;
}
} // namespace
QString Parser::color(const QString &model, const QString &spec) const {
  auto s = spec.trimmed();
  if (model == "HTML" && !s.startsWith('#')) s.prepend('#');
  if (model.isEmpty() || model == "named" || model == "HTML") {
    if (colors.contains(s)) return colors.value(s);
    for (const auto &pair : namedColors)
      if (s == QLatin1StringView(pair.first.data(), pair.first.size()))
        return QString::fromLatin1(pair.second.data(), pair.second.size());
    QColor paint(s);
    return paint.isValid() ? paint.name() : QString();
  }
  const auto components = s.split(',');
  double c[4] = {};
  if (components.size() > 4) return {};
  for (int i = 0; i < components.size(); ++i) {
    bool ok;
    c[i] = components[i].trimmed().toDouble(&ok) / (model == "RGB" ? 255. : 1.);
    if (!ok || !std::isfinite(c[i]) || c[i] < 0 || c[i] > 1) return {};
  }
  if (model == "gray" && components.size() == 1)
    c[2] = c[1] = c[0];
  else if (model == "cmyk" && components.size() == 4) {
    for (int i = 0; i < 3; ++i)
      c[i] = 1 - std::min(1., c[i] + c[3]);
  } else if ((model != "rgb" && model != "RGB") || components.size() != 3)
    return {};
  return QColor(int(255 * c[0]), int(255 * c[1]), int(255 * c[2])).name();
}
QString Parser::readColor() {
  auto model = option();
  return color(model, token());
}

Box decorated(Box body, const QString &notation, double pad, double weight, const QString &strokeColor,
              const QString &fill) {
  const auto marks = notation.split(' ', Qt::SkipEmptyParts);
  const double w = std::max(.0, body.w + 2 * pad), h = std::max(.0, body.h + body.d + 2 * pad),
               bottom = -(body.d + pad);
  const double y = bottom + h;
  QString before, after;
  if (!fill.isEmpty()) before = paint(line(0, bottom, w, h), fill);
  if (marks.contains("box") || marks.contains("roundedbox") || marks.contains("circle")) {
    if (marks.contains("circle"))
      after += "<ellipse cx=\"" + number(w / 2) + "\" cy=\"" + number(bottom + h / 2) + "\" rx=\"" +
               number(w / 2) + "\" ry=\"" + number(h / 2) + "\"";
    else {
      after +=
          "<rect x=\"0\" y=\"" + number(bottom) + "\" width=\"" + number(w) + "\" height=\"" + number(h) + "\"";
      if (marks.contains("roundedbox")) after += " rx=\"" + number(pad) + "\"";
    }
    after += " fill=\"none\" stroke-width=\"" + number(weight) + "\"/>";
  }
  if (marks.contains("top") || marks.contains("actuarial") || marks.contains("longdiv") ||
      marks.contains("radical"))
    after += stroke(0, y, w, y, weight);
  if (marks.contains("bottom") || marks.contains("madruwb")) after += stroke(0, bottom, w, bottom, weight);
  if (marks.contains("left") || marks.contains("longdiv")) after += stroke(0, bottom, 0, y, weight);
  if (marks.contains("right") || marks.contains("actuarial") || marks.contains("madruwb"))
    after += stroke(w, bottom, w, y, weight);
  if (marks.contains("radical"))
    after += stroke(-pad, 0, 0, bottom, weight) + stroke(0, bottom, pad, y, weight);
  if (marks.contains("updiagonalstrike") || marks.contains("updiagonalarrow"))
    after += stroke(0, bottom, w, y, weight);
  if (marks.contains("downdiagonalstrike")) after += stroke(0, y, w, bottom, weight);
  if (marks.contains("horizontalstrike")) after += stroke(0, bottom + h / 2, w, bottom + h / 2, weight);
  if (marks.contains("verticalstrike")) after += stroke(w / 2, bottom, w / 2, y, weight);
  if (marks.contains("updiagonalarrow"))
    after += stroke(w, y, w - 140, y - 20, weight) + stroke(w, y, w - 20, y - 140, weight);
  body.ink = before + placed(body.ink, pad, 0) + paint(after, strokeColor);
  body.w = w;
  body.h += pad;
  body.d += pad;
  body.single = false;
  body.ic = 0;
  return body;
}
Box Parser::enclosure(const QString &cmd, Style style) {
  const auto &def = find(commands, cmd);
  QString marks = "box", fill, outline, options;
  double pad = 200, weight = 40;
  std::optional<Box> target;
  if (def.op == OpCode::BBox) {
    marks.clear();
    options = option();
  } else if (def.op == OpCode::Enclose) {
    marks = token();
    options = option();
  } else if (def.op == OpCode::Cancel || def.op == OpCode::CancelTo) {
    pad = 0;
    weight = 67;
    marks = cmd == "bcancel"   ? "downdiagonalstrike"
            : cmd == "xcancel" ? "updiagonalstrike downdiagonalstrike"
                               : "updiagonalstrike";
    if (def.op == OpCode::CancelTo) {
      target = argument(style.script(false));
      marks = "updiagonalarrow";
    }
  } else if (def.op == OpCode::ColorBox || def.op == OpCode::FColorBox) {
    marks.clear();
    if (def.op == OpCode::FColorBox) {
      outline = readColor();
      marks = "box";
    }
    fill = readColor();
  }
  for (auto item : options.split(',', Qt::SkipEmptyParts)) {
    item = item.trimmed();
    item.remove('"');
    item.remove('\'');
    const auto key = item.section('=', 0, 0);
    const auto data = item.section('=', 1);
    if (key == "mathbackground" || key == "background")
      fill = color({}, data);
    else if (key == "mathcolor" || key == "color")
      outline = color({}, data);
    else if (key == "padding")
      pad = dimension(data, pad);
    else if (key == "thickness")
      weight = dimension(data, weight);
    else if (item.startsWith("border:")) {
      const auto border = item.mid(7).simplified().split(' ');
      marks = "box";
      weight = dimension(border.first(), weight);
      outline = color({}, border.last());
    } else if (!color({}, item).isEmpty())
      fill = color({}, item);
    else
      pad = dimension(item, pad);
  }
  const bool frame = def.op == OpCode::FrameBox;
  const auto width = frame ? option() : QString();
  const auto align = frame ? option() : QString();
  auto body = (frame || def.op == OpCode::FBox || def.op == OpCode::ColorBox || def.op == OpCode::FColorBox)
                  ? parseText(token(), style)
                  : argument(style);
  if (!width.isEmpty()) {
    const double w = dimension(width, body.w);
    body.ink = placed(body.ink, (w - body.w) * (align == "l" ? 0. : align == "r" ? 1. : .5), 0);
    body.w = w;
  }
  body = decorated(body, marks, pad, weight, outline, fill);
  if (target) body.combine(*target, body.w, body.h, style.scale());
  return body;
}
Box Parser::parseText(const QString &valueText, Style style) {
  if (depth >= 80) {
    failed = true;
    return {};
  }
  QScopedValueRollback<QStringView> source(text, QStringView(valueText));
  QScopedValueRollback<int> position(at, 0), nest(depth, depth + 1);
  Box result;
  if (style.face < 0) style.face = Normal;
  const double initial = style.size;
  auto append = [&](Box part) {
    part.ink = paint(part.ink, style.color);
    result.combine(part, result.w, 0, style.size / initial);
  };
  while (at < text.size() && !failed) {
    if (take('$')) {
      append(subparse(until(u"$"), style));
      continue;
    }
    if (peek() == '{') {
      append(parseText(token(), style));
      continue;
    }
    if (take('~')) {
      result.w += 250;
      continue;
    }
    if (take('\\')) {
      const auto cmd = control();
      const auto &def = find(textCommands, cmd);
      if (cmd.size() && cmd[0].isLetter()) skip();
      switch (def.op) {
      case OpCode::Math:
        append(subparse(until(u"\\)"), style));
        break;
      case OpCode::Insert:
        append(literal(value(def), style.face));
        break;
      case OpCode::SelfQuote:
        append(literal(cmd, style.face));
        break;
      case OpCode::SetFont:
        style.face = faceFor(def.args[0]);
        break;
      case OpCode::SetSize:
        style.size = value(def).toDouble();
        break;
      case OpCode::Emph: {
        auto next = style;
        next.face = style.face == Italic ? Normal : Italic;
        append(parseText(token(), next));
        break;
      }
      case OpCode::Accent: {
        static const QHash<QString, int> combining{{"'", 0x301}, {"’", 0x301},  {"‘", 0x300}, {"\x60", 0x300},
                                                   {"^", 0x302}, {"\"", 0x308}, {"~", 0x303}, {"=", 0x304},
                                                   {".", 0x307}, {"u", 0x306},  {"v", 0x30c}};
        append(literal((token() + QChar(combining.value(cmd))).normalized(QString::NormalizationForm_C),
                       style.face));
        break;
      }
      default:
        if (cmd == "color")
          style.color = readColor();
        else if (cmd == "textcolor") {
          auto next = style;
          next.color = readColor();
          append(parseText(token(), next));
        } else if (cmd == "Bbb") {
          auto next = style;
          next.face = DoubleStruck;
          append(parseText(token(), next));
        } else
          append(command(cmd, style, find(commands, cmd)));
        break;
      }
    } else {
      const int first = at++;
      while (at < text.size() && !QStringView(u"\\{$~").contains(peek()))
        ++at;
      auto run = text.mid(first, at - first).toString();
      run.replace("''", QStringLiteral("”")).replace("\x60\x60", QStringLiteral("“"));
      append(literal(run, style.face));
    }
  }
  return result;
}
Box arrow(int code, const Box &top, const Box &bottom, double left, double right, Style style) {
  const auto symbol = glyph(code, Normal, Rel);
  const double k = style.scale();
  const double width = std::max(symbol.w, k * std::max(top.w, bottom.w) + (left + right) * 1000. / 18);
  Box b = horizontal(code, width);
  b.type = Rel;
  auto add = [&](const Box &x, bool above) {
    if (x.ink.isEmpty()) return;
    const double dx = (width - k * x.w + (left - right) * 1000. / 18) / 2;
    b.combine(x, dx, above ? b.h + 111 + k * x.d : -b.d - 167 - k * x.h, k);
    (above ? b.h : b.d) += 100;
  };
  add(top, true);
  add(bottom, false);
  return b;
}
Box Parser::fractionCommand(const Definition &def, Style style) {
  int left = delim(value(def)), right = delim(value(def, 1));
  auto thickness = value(def, 2), level = value(def, 3);
  QChar align = 'c';
  if (def.name == u"genfrac") {
    left = delim(token());
    right = delim(token());
    thickness = token();
    level = token();
  } else if (def.op == OpCode::CFrac) {
    const auto opt = option();
    if (!opt.isEmpty()) align = opt.front();
    level = "0";
  }
  if (!level.isEmpty()) {
    style.display = level == "0";
    style.level = qBound(0, level.toInt() - 1, 2);
  }
  auto inner = style.display ? style : style.script(false);
  inner.display = false;
  auto num = argument(inner);
  inner.prime = true;
  auto den = argument(inner);
  const double thick = dimension(thickness, rule);
  auto b = fraction(num, den, style, thick > 0, thick, align);
  return left || right ? fenced(b, left, right) : b;
}

Box Parser::command(const QString &cmd, Style style, const Definition &def) {
  const auto op = def.op;
  if (op == OpCode::xArrow || (!arrows.isEmpty() && arrows.contains(cmd))) {
    const auto spec = arrows.contains(cmd)
                          ? arrows.value(cmd)
                          : Arrow{delim(value(def)), value(def, 1).toInt(), value(def, 2).toInt()};
    const auto below = option();
    const auto top = argument(style.script(false));
    const auto bottom = below.isEmpty() ? Box{} : subparse(below, style.script(true));
    return arrow(spec.code, top, bottom, spec.left, spec.right, style);
  }
  auto mark = [&](const QString &name) {
    auto b = argument(style);
    return accent(std::move(b), name);
  };
  switch (op) {
  case OpCode::Insert:
    return literal(value(def), Normal);
  case OpCode::SelfQuote:
    return literal(cmd);
  case OpCode::Tilde:
    return space(250);
  case OpCode::Spacer:
    return space(dimension(value(def)));
  case OpCode::Hskip:
    return space(length());
  case OpCode::MathFont: {
    style.face = faceFor(def.args[0]);
    auto b = argument(style);
    b.type = Ord;
    return b;
  }
  case OpCode::Boldsymbol:
    style.face = BoldItalic;
    return argument(style);
  case OpCode::HBox:
  case OpCode::Emph:
    style.face = op == OpCode::Emph ? Italic : faceFor(def.args[1]);
    return parseText(token(), style);
  case OpCode::MathMBox:
    style.level = 0;
    style.display = false;
    return argument(style);
  case OpCode::BeginEnd: {
    if (cmd == "end") {
      failed = true;
      return {};
    }
    return matrix(style, token());
  }
  case OpCode::Matrix: {
    // BaseMethods.Matrix supplies a delimited token list, not an
    // environment with an implied name or a column argument.
    const auto body = token();
    QScopedValueRollback<QStringView> source(text, QStringView(body));
    QScopedValueRollback<int> position(at, 0);
    return matrix(style, cmd, &def);
  }
  case OpCode::LeftRight: {
    if (cmd == "middle") return glyph(delimiter());
    if (cmd != "left") {
      failed = true;
      return {};
    }
    const int l = delimiter();
    auto inner = sequence(style, End::Right);
    if (!keyword(u"right")) {
      failed = true;
      return {};
    }
    return fenced(inner, l, delimiter());
  }
  case OpCode::MakeBig: {
    int variant = (cmd.front() == 'B' ? LargeOp : SmallOp) + (cmd.mid(3).startsWith('g') ? 2 : 0);
    return glyph(delimiter(), variant, classFor(def.args[0]));
  }
  case OpCode::Genfrac:
  case OpCode::CFrac:
    return fractionCommand(def, style);
  case OpCode::Root:
  case OpCode::Sqrt: {
    const auto n = op == OpCode::Root ? until(u"\\of") : option();
    auto arg = token();
    // BaseMethods.Sqrt also accepts a bare \frac followed by its
    // numerator and denominator; ordinary arguments remain isolated.
    if (op == OpCode::Sqrt && arg == "\\frac") {
      const auto numerator = token();
      const auto denominator = token();
      arg += "{" + numerator + "}{" + denominator + "}";
    }
    auto inner = style;
    inner.prime = true;
    const auto radicand = subparse(arg, inner);
    std::optional<Box> index;
    RootShift shift;
    if (!n.isEmpty()) {
      QScopedValueRollback<RootShift *> scope(rootShift, &shift);
      index = subparse(n, style.script(false).script(false));
    }
    return radical(radicand, style, index, shift);
  }
  case OpCode::Overset:
  case OpCode::Underset:
  case OpCode::Overunderset: {
    std::optional<Box> top, bottom;
    if (op != OpCode::Underset) top = argument(style.script(false));
    if (op != OpCode::Overset) bottom = argument(style.script(true));
    auto body = argument(style);
    body.limits = true;
    return scripts(body, bottom, top, style);
  }
  case OpCode::Accent:
  case OpCode::UnderOver:
    return mark(cmd);
  case OpCode::UnderOverBracket: {
    const auto weight = dimension(option(), 100), height = dimension(option(), 200);
    auto b = argument(style);
    const bool under = cmd.startsWith("under");
    auto y = under ? -b.d - 150 - height : b.h + 150 + height;
    b.ink += stroke(0, y, b.w, y, weight) + stroke(0, y, 0, y + (under ? height : -height), weight) +
             stroke(b.w, y, b.w, y + (under ? height : -height), weight);
    (under ? b.d : b.h) += 200 + height;
    b.limits = true;
    return b;
  }
  case OpCode::BBox:
  case OpCode::Enclose:
  case OpCode::Cancel:
  case OpCode::CancelTo:
  case OpCode::FBox:
  case OpCode::FrameBox:
  case OpCode::ColorBox:
  case OpCode::FColorBox:
    return enclosure(cmd, style);
  case OpCode::Strut: {
    Box b;
    b.h = 860;
    b.d = 300;
    return b;
  }
  case OpCode::Phantom: {
    auto b = argument(style);
    b.ink.clear();
    if (def.args[1] == "1") b.h = b.d = 0;
    if (def.args[0] == "1") b.w = 0;
    return b;
  }
  case OpCode::Smash: {
    const auto part = option();
    auto b = argument(style);
    if (part != "b") b.h = 0;
    if (part != "t") b.d = 0;
    return b;
  }
  case OpCode::TextColor: {
    const auto c = readColor();
    auto b = argument(style);
    b.ink = paint(b.ink, c);
    return b;
  }
  case OpCode::NamedFn:
  case OpCode::NamedOp:
  case OpCode::HandleOperatorName: {
    const bool custom = op == OpCode::HandleOperatorName;
    const bool limits = custom ? take('*') : op == OpCode::NamedOp;
    auto name = custom ? token() : def.args[0].empty() ? cmd : value(def);
    Box b;
    if (custom) {
      style.face = Normal;
      b = subparse(name, style);
    } else
      for (const auto &part : name.split("&thinsp;")) {
        if (!b.ink.isEmpty()) b.w += 167;
        b.combine(literal(part), b.w, 0);
      }
    b.type = Op;
    b.limits = style.display && limits;
    return b;
  }
  case OpCode::TeXAtom: {
    auto b = argument(style);
    b.type = classFor(def.args[0]);
    if (cmd == "vcenter") {
      double dy = axis - (b.h - b.d) / 2;
      b.h += dy;
      b.d -= dy;
      b.ink = placed(b.ink, 0, dy);
    }
    if (cmd == "mathop") b.limits = style.display;
    return b;
  }
  case OpCode::Dots: {
    auto b = glyph(0x2026, Normal, Inner);
    b.pendingDots = true;
    return b;
  }
  case OpCode::Not: {
    skip();
    int n = 0;
    const int begin = at;
    if (take('\\')) {
      if (const auto *s = lookup(control())) n = s->code;
    } else if (at < text.size())
      n = text[at++].unicode();
    for (auto [from, to] : negations)
      if (from == char32_t(n)) return glyph(int(to), Normal, Rel);
    at = begin;
    auto b = argument(style);
    b.ink += placed(glyph('/').ink, (b.w - 500) / 2, 0);
    return b;
  }
  case OpCode::CenterOver: {
    auto b = argument(style);
    const auto overlay = argument(style);
    b.ink += placed(overlay.ink, (b.w - overlay.w) / 2, 0);
    return b;
  }
  case OpCode::Braket: {
    const bool variable = def.args[2] == "true";
    const auto arg = token();
    QString inner;
    int depth = 0, bars = 0;
    for (int i = 0; i < arg.size(); ++i) {
      if (arg[i] == '\\' && i + 1 < arg.size()) {
        inner += arg[i];
        inner += arg[++i];
        continue;
      }
      if (arg[i] == '{') ++depth;
      if (arg[i] == '}') --depth;
      if (arg[i] != '|' || depth || (bars && def.args[3] == "1")) {
        inner += arg[i];
        continue;
      }
      ++bars;
      const bool twice = i + 1 < arg.size() && arg[i + 1] == '|';
      if (twice) ++i;
      inner += twice ? "\\;\\Vert\\;" : "\\;\\vert\\;";
    }
    const auto middle = subparse(inner, style);
    const auto left = delim(value(def)), right = delim(value(def, 1));
    if (variable) return fenced(middle, left, right);
    return row({glyph(left, Normal, Open), middle, glyph(right, Normal, Close)}, style.level > 0);
  }
  case OpCode::Lap:
  case OpCode::MathLap:
  case OpCode::MtLap: {
    const auto original = style.displayScale();
    if (op == OpCode::MathLap) setDisplayLevel(style);
    if (def.args[1] == "true") style.prime = true;
    auto b = op == OpCode::MtLap ? parseText(token(), style) : argument(style);
    b = scaleBox(std::move(b), style.displayScale() / original);
    const auto dir = op == OpCode::Lap ? cmd.front() : value(def).front();
    b.ink = placed(b.ink, dir == 'l' ? -b.w : dir == 'c' ? -b.w / 2 : 0, 0);
    b.w = 0;
    return b;
  }
  case OpCode::MoveLeftRight:
  case OpCode::RaiseLower: {
    const double amount = length() * (cmd == "lower" || cmd == "moveleft" ? -1 : 1);
    auto b = argument(style);
    if (op == OpCode::RaiseLower) {
      b.h += amount;
      b.d -= amount;
      b.ink = placed(b.ink, 0, amount);
    } else
      b.ink = placed(b.ink, amount, 0);
    return b;
  }
  case OpCode::rule:
  case OpCode::Rule: {
    const double dy = op == OpCode::rule ? dimension(option()) : 0;
    Box b;
    b.w = length();
    b.h = length();
    b.d = op == OpCode::Rule ? length() : 0;
    if (def.args[0] != "blank") b.ink = line(0, dy - b.d, b.w, b.h + b.d);
    b.h += dy;
    b.d -= dy;
    return b;
  }
  case OpCode::XMathStrut: {
    const auto bottom = option();
    auto top = token().toDouble();
    const auto paren = glyph('(');
    Box b;
    b.h = paren.h * (1 + top);
    b.d = paren.d * (1 + (bottom.isEmpty() ? top : bottom.toDouble()));
    return b;
  }
  case OpCode::BuildRel: {
    const auto mark = subparse(until(u"\\over"), style.script(false));
    auto b = argument(style);
    b.type = Rel;
    b.limits = true;
    return scripts(b, {}, mark, style);
  }
  case OpCode::MathChoice: {
    QString choices[4];
    for (auto &choice : choices)
      choice = token();
    return subparse(choices[style.level > 1 ? 3 : style.level ? 2 : style.display ? 0 : 1], style);
  }
  case OpCode::MmlToken: {
    const auto kind = token();
    const auto attributes = option();
    auto b = literal(token(), kind == "mi" ? Normal : style.face < 0 ? Normal : style.face);
    if (kind == "mo") b.type = Rel;
    static const QRegularExpression spacing(R"((lspace|rspace)\s*=\s*["']([^"']+)["'])");
    for (const auto &m : spacing.globalMatch(attributes)) {
      const double w = dimension(m.capturedView(2));
      if (m.captured(1) == "lspace") b.ink = placed(b.ink, w, 0);
      b.w += w;
    }
    return b;
  }
  case OpCode::Unicode: {
    auto metrics = option();
    if (metrics.contains(',')) option();
    auto arg = token().trimmed();
    bool hex = arg.startsWith('x', Qt::CaseInsensitive);
    if (hex) arg.remove(0, 1);
    bool ok;
    const auto n = arg.toUInt(&ok, hex ? 16 : 10);
    if (!ok || n > 0x10ffff || QChar::isSurrogate(n)) {
      failed = true;
      return {};
    }
    auto b = glyph(int(n));
    if (metrics.contains(',')) {
      b.h = 1000 * metrics.section(',', 0, 0).toDouble();
      b.d = 1000 * metrics.section(',', 1, 1).toDouble();
    }
    return b;
  }
  case OpCode::Verb: {
    if (at == text.size()) {
      failed = true;
      return {};
    }
    const auto marker = text[at++];
    const int end = text.indexOf(marker, at);
    if (end < 0) {
      failed = true;
      return {};
    }
    const auto data = text.mid(at, end - at).toString();
    at = end + 1;
    return literal(data, Mono);
  }
  case OpCode::MultiIntegral:
    return subparse(value(def), style);
  case OpCode::SideSet:
  case OpCode::Prescript: {
    Box l, r;
    if (op == OpCode::SideSet) {
      l = subparse("{}" + token(), style);
      r = subparse("{}" + token(), style);
    } else {
      auto readPart = [&](const QString &format, Style partStyle) -> std::optional<Box> {
        auto arg = token().trimmed();
        if (arg.isEmpty()) return std::nullopt;
        if (!format.isEmpty()) arg = format + "{" + arg + "}";
        return subparse(arg, partStyle);
      };
      auto top = readPart(tools.prescriptSup, style.script(false));
      auto bottom = readPart(tools.prescriptSub, style.script(true));
      auto core = readPart(tools.prescriptArg, style).value_or(Box{});
      if (!top && !bottom) return core;
      auto before = scripts({}, bottom, top, style);
      auto result = row({before, core}, style.level > 0);
      result.type = core.type;
      return result;
    }
    auto core = argument(style);
    auto b = row({l, core, r}, style.level > 0);
    b.type = core.type;
    return b;
  }
  case OpCode::NArrow: {
    auto b = glyph(delim(value(def)), Normal, Rel);
    const auto dy = dimension(value(def, 1));
    b.ink += stroke(b.w / 2 - 200, dy, b.w / 2 + 200, dy + 200, 50);
    return b;
  }
  case OpCode::Relation: {
    if (tools.useUnicode && !def.args[1].empty()) return glyph(delim(value(def, 1)), Normal, Rel);
    auto b = subparse(value(def).replace(':', "\\MTThinColon "), style);
    b.type = Rel;
    return b;
  }
  case OpCode::CenterColon:
    return colon(def.args[0] == "true" && (tools.centerColon || def.args[1] == "true"), def.args[2] == "true");
  case OpCode::Cramped: {
    const auto original = style.displayScale();
    setDisplayLevel(style);
    style.prime = true;
    return scaleBox(argument(style), style.displayScale() / original);
  }
  case OpCode::HandleShove: {
    rowStyle.shove = def.args[0] == "LEFT" ? 'l' : 'r';
    const double shift = dimension(option());
    auto b = argument(style);
    if (rowStyle.shove == 'l') b.ink = placed(b.ink, shift, 0);
    b.w += shift;
    return b;
  }
  case OpCode::SplitFrac: {
    style.display = def.args[0] == "true";
    auto a = argument(style);
    auto b = argument(style);
    const auto width = std::max(a.w, b.w) + 1000;
    Box result;
    result.combine(a, 0, 650);
    result.combine(b, width - b.w, -400);
    return result;
  }
  case OpCode::MathMakeBox: {
    const auto width = option();
    const auto pos = option();
    auto b = argument(style);
    auto w = dimension(width, b.w);
    b.ink = placed(b.ink, (w - b.w) * (pos == "l" ? 0 : pos == "r" ? 1 : .5), 0);
    b.w = w;
    return b;
  }
  case OpCode::Aboxed: {
    auto arg = token();
    arg.replace('&', "");
    return decorated(subparse(arg, style), "box", 200, 40);
  }
  case OpCode::ShortVDotsWithin:
  case OpCode::VDotsWithin: {
    const bool flush = op == OpCode::ShortVDotsWithin;
    const bool star = flush && take('*');
    auto base = subparse("{}" + token() + "{}", style);
    if (flush) {
      rowStyle.above = -tools.dotsAbove;
      rowStyle.below = -tools.dotsBelow;
      rowStyle.endRow = true;
      rowStyle.advance = !star;
    }
    const auto dots = glyph(0x22ee);
    const bool tight = flush || rowStyle.above < 0;
    base.ink = placed(dots.ink, (base.w - dots.w) / 2, tight ? -180 : 0);
    base.h = std::max(base.h, dots.h - (tight ? 600 : 0));
    base.d = std::max(base.d, dots.d);
    return base;
  }
  case OpCode::ArrowBetweenLines: {
    const bool star = take('*');
    const auto expr = option();
    auto arrow = subparse(expr.isNull() ? QStringLiteral("\\Updownarrow") : expr, style);
    rowStyle.endRow = true;
    rowStyle.advance = star ? 2 : 0;
    return star ? row({space(1000), arrow}, false) : row({arrow, space(1000)}, false);
  }
  case OpCode::EmpheqMO:
    return glyph(delim(value(def)));
  case OpCode::EmpheqDelim:
    return argument(style);
  case OpCode::Toggle: {
    auto first = argument(style);
    while (at < text.size() && !failed) {
      skip();
      if (keyword(u"endtoggle")) return first;
      token();
    }
    failed = true;
    return {};
  }
  case OpCode::Mathtip: {
    auto b = argument(style);
    const auto title = token();
    b.ink = "<g><title>" + title.toHtmlEscaped() + "</title>" + b.ink + "</g>";
    return b;
  }
  case OpCode::Href:
  case OpCode::Class:
  case OpCode::Id:
  case OpCode::Style: {
    const auto spec = token();
    auto b = argument(style);
    // The output is a static image. Do not pass a style sheet or an
    // active URL through to an SVG viewer, including clipboard consumers.
    if (op == OpCode::Style) {
      for (auto declaration : spec.split(';')) {
        const auto key = declaration.section(':', 0, 0).trimmed();
        const auto c = color({}, declaration.section(':', 1).trimmed());
        if (key == "color") b.ink = paint(b.ink, c);
        if (key == "background-color" || key == "background") b = decorated(b, {}, 0, 0, {}, c);
      }
    } else if (op == OpCode::Href) {
      const QUrl url(spec);
      if ((url.scheme() == "https" || url.scheme() == "http") && url.isValid())
        b.ink = "<a href=\"" + url.toString(QUrl::FullyEncoded).toHtmlEscaped() + "\">" + b.ink + "</a>";
    } else
      b.ink = "<g " + (op == OpCode::Id ? QStringLiteral("id") : QStringLiteral("class")) + "=\"" +
              spec.toHtmlEscaped() + "\">" + b.ink + "</g>";
    return b;
  }
  case OpCode::HandleRef:
    token();
    return literal(cmd == "eqref" ? "(??"
                                    "?)"
                                  : "???");
  case OpCode::Label:
  case OpCode::Inference:
  case OpCode::InferenceF:
  case OpCode::Axiom:
  case OpCode::AxiomF:
  case OpCode::RootAtTop:
  case OpCode::SetLine:
  case OpCode::FCenter:
    return proof(style, def);
  case OpCode::FlushSpaceAbove:
    rowStyle.above = -tools.dotsAbove;
    return {};
  case OpCode::FlushSpaceBelow:
    rowStyle.below = -tools.dotsBelow;
    rowStyle.endRow = true;
    return {};
  case OpCode::HFill:
  case OpCode::HLine:
  case OpCode::Cr:
    return space(0);
  case OpCode::CrLaTeX: {
    Box gap;
    gap.d = rowBreak(def);
    return gap;
  }
  default:
    break;
  }
  if (cmd == "|") return glyph(0x2016);
  if (const auto *symbol = lookup(cmd)) {
    int face = symbol->variant && style.face < 0 ? Italic : Normal;
    if (symbol->variant && style.face >= 0) face = style.face;
    if (symbol->type == Op) face = style.display ? LargeOp : SmallOp;
    auto b = glyph(symbol->code, face, symbol->type);
    if (symbol->type == Op) {
      b.limits = style.display && !cmd.contains("int");
      const double adjust = axis - (b.h - b.d) / 2;
      b.ink = placed(b.ink, 0, adjust);
      b.h += adjust;
      b.d -= adjust;
      b.single = false;
    }
    return b;
  }
  if (cmd.size() == 1 && !cmd.front().isLetter()) return glyph(cmd.front().unicode(), Normal, Ord);
  // NoUndefinedConfiguration leaves an unknown name visible in red.
  auto undefined = literal("\\" + cmd);
  undefined.ink = paint(undefined.ink, QStringLiteral("red"));
  return undefined;
}
} // namespace Formula::TeX::Layout
