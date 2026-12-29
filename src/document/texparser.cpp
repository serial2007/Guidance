// C++ translation of MathJax TexParser, ParseUtil and BaseMethods.
// See third_party/mathjax/LICENSE (Apache-2.0).
#include "document/texlayout_p.h"
#include <QScopedValueRollback>
namespace Formula::TeX::Layout {
using namespace Rules;
bool Parser::take(QChar c) {
  if (at >= text.size() || text[at] != c) return false;
  ++at;
  return true;
}
void Parser::skip() {
  while (at < text.size()) {
    if (peek().isSpace())
      ++at;
    else if (take('%')) {
      while (at < text.size() && peek() != '\n')
        ++at;
    } else
      break;
  }
}
// GetCS consumes a control word and one optional ASCII space, or a
// single Unicode scalar. GetArgument uses the same scalar boundary.
QString Parser::control() {
  const int start = at;
  while (at < text.size() && peek().unicode() < 128 && peek().isLetter())
    ++at;
  if (start == at) {
    if (at == text.size()) return QStringLiteral(" ");
    if (text[at++].isHighSurrogate() && peek().isLowSurrogate()) ++at;
    return text.mid(start, at - start).toString();
  }
  const int end = at;
  take(' ');
  return text.mid(start, end - start).toString();
}
bool Parser::keyword(QStringView name) {
  if (peek() != '\\' || text.mid(at + 1, name.size()) != name) return false;
  const int end = at + 1 + int(name.size());
  if (end < text.size() && text[end].unicode() < 128 && text[end].isLetter()) return false;
  at = end;
  return true;
}
// GetArgument / GetBrackets. Only braces affect group depth inside
// optional arguments. An escaped closing delimiter is data.
QString Parser::raw(QChar l, QChar r) {
  skip();
  if (!take(l)) {
    failed = true;
    return {};
  }
  const int start = at;
  int braces = 0;
  while (at < text.size()) {
    const auto c = text[at++];
    if (c == '\\') {
      if (at < text.size()) ++at;
      continue;
    }
    if (!braces && c == r) return text.mid(start, at - start - 1).toString();
    if (c == '{') ++braces;
    if (c == '}' && --braces < 0) break;
  }
  failed = true;
  return {};
}
int Parser::delimiter() {
  skip();
  if (at >= text.size()) {
    failed = true;
    return 0;
  }
  if (!take('\\')) return text[at++].unicode();
  const auto name = control();
  if (name == "lparen") return '(';
  if (name == "rparen") return ')';
  if (name == "|") return 0x2016;
  if (name.size() == 1) return name.front().unicode();
  if (const auto *s = lookup(name)) return s->code;
  failed = true;
  return 0;
}
// TexParser.ParseArg parses an isolated argument. A script instead
// receives the next complete atom from the parent stream.
Box Parser::argument(Style style) { return subparse(token(), style); }
Box Parser::scriptAtom(Style style) {
  skip();
  if (at >= text.size() || peek() == '}') {
    failed = true;
    return {};
  }
  return atom(style);
}
Box Parser::literal(const QString &value, int face) {
  Box b;
  for (int i = 0; i < value.size();) {
    if (value.at(i).isSpace()) {
      b.w += 250;
      ++i;
      continue;
    }
    const int ch = value.at(i).unicode();
    if (character(ch)) {
      b.combine(glyph(ch, face, Ord), b.w, 0);
      ++i;
      continue;
    }
    int stop = i + 1;
    while (stop < value.size() && !character(value.at(stop).unicode()))
      ++stop;
    b.combine(textRun(value.mid(i, stop - i)), b.w, 0);
    i = stop;
  }
  return b;
}
Box Parser::atom(Style style) {
  if (failed || ++depth > 80) {
    failed = true;
    return {};
  }
  struct Pop {
    int &depth;
    ~Pop() { --depth; }
  } pop{depth};
  if (take('{')) {
    auto b = sequence(style, End::Brace);
    b.type = Ord;
    return b;
  }
  if (take('\\')) {
    const auto name = control();
    return command(name, style, find(commands, name));
  }
  if (at >= text.size() || peek() == '}') {
    failed = true;
    return {};
  }
  int code = text[at++].unicode();
  if (QChar::isHighSurrogate(code) && peek().isLowSurrogate()) {
    code = QChar::surrogateToUcs4(code, peek().unicode());
    ++at;
  }
  if (code == '~') return space(250);
  if (code == '-') code = 0x2212;
  if (code == '*') code = 0x2217;
  if (code == ':') return colon(tools.centerColon, false);
  const bool letter = QChar::isLetter(code);
  const auto face = style.face < 0 ? (letter ? Italic : Normal) : style.face;
  return glyph(code, face);
}

bool Parser::ahead(QStringView word) const {
  if (peek() != '\\' || text.mid(at + 1, word.size()) != word) return false;
  int edge = at + 1 + word.size();
  return edge >= text.size() || !text[edge].isLetter() || text[edge].unicode() >= 128;
}
QString Parser::option() {
  skip();
  return peek() == '[' ? raw('[', ']') : QString();
}
QString Parser::token() {
  skip();
  if (peek() == '{') return raw();
  if (take('\\')) return "\\" + control();
  if (at == text.size() || peek() == '}') {
    failed = true;
    return {};
  }
  const int start = at;
  if (text[at++].isHighSurrogate() && peek().isLowSurrogate()) ++at;
  return text.mid(start, at - start).toString();
}
QString Parser::until(QStringView marker) {
  const int start = at;
  int braces = 0;
  while (at < text.size()) {
    if (!braces && text.mid(at, marker.size()) == marker) {
      auto result = text.mid(start, at - start);
      at += marker.size();
      return result.toString();
    }
    if (take('\\')) {
      control();
      continue;
    }
    if (peek() == '{') ++braces;
    if (peek() == '}' && --braces < 0) break;
    ++at;
  }
  failed = true;
  return {};
}
Box Parser::subparse(QStringView value, Style style) {
  if (depth >= 80) {
    failed = true;
    return {};
  }
  QScopedValueRollback<QStringView> input(text, value);
  QScopedValueRollback<int> index(at, 0), level(depth, depth + 1);
  return sequence(style, End::Input);
}
// length2em values in the SVG coordinate system (1000 units per em).
double dimension(QStringView s, double fallback) {
  s = s.trimmed();
  if (s.isEmpty()) return fallback;
  if (s.endsWith(u"mathspace")) {
    constexpr QStringView names[] = {u"veryverythin", u"verythin",  u"thin",         u"medium",
                                     u"thick",        u"verythick", u"veryverythick"};
    const bool negative = s.startsWith(u"negative");
    const auto name = s.chopped(9).mid(negative ? 8 : 0);
    for (size_t i = 0; i < std::size(names); ++i)
      if (name == names[i]) return (negative ? -1. : 1.) * (i + 1) * 1000. / 18;
    return fallback;
  }
  if (s == u"thin") return 40;
  if (s == u"medium") return 60;
  if (s == u"thick") return 100;
  if (s == u"normal") return 1000;
  if (s == u"big") return 2000;
  if (s == u"small") return 1000 * Style::scriptFactor;
  const auto unit = s.right(2);
  const bool percent = s.endsWith('%');
  const bool suffix = unit.size() == 2 && unit[0].isLetter();
  bool ok;
  const auto arg = s.chopped(percent ? 1 : suffix ? 2 : 0).trimmed();
  double n = arg.contains(',') ? arg.toString().replace(',', '.').toDouble(&ok) : arg.toDouble(&ok);
  if (!ok || !std::isfinite(n)) return fallback;
  const double k = unit == u"pt"   ? 100.
                   : unit == u"pc" ? 1200.
                   : unit == u"mu" ? 1000. / 18
                   : unit == u"ex" ? 431.
                   : unit == u"px" ? 62.5
                   : unit == u"in" ? 6000.
                   : unit == u"cm" ? 6000. / 2.54
                   : unit == u"mm" ? 6000. / 25.4
                   : percent       ? fallback / 100.
                                   : 1000.;
  return std::clamp(n * k, -1.e7, 1.e7);
}

// ParseUtil.matchDimen and TexParser.GetDimen use the same unit grammar
// for a delimited dimension and a prefix of a longer token stream.
static std::optional<double> matchDimension(QStringView input, int *consumed = nullptr) {
  static const QRegularExpression pattern(
      QStringLiteral(R"(^\s*([-+]?(?:[.,]\d+|\d+(?:[.,]\d*)?))\s*(pt|em|ex|mu|px|mm|cm|in|pc) ?)"));
  const auto m = pattern.matchView(input);
  if (!m.hasMatch() || (!consumed && !input.mid(m.capturedEnd()).trimmed().isEmpty())) return {};
  if (consumed) *consumed = int(m.capturedEnd());
  return dimension(m.captured(1) + m.captured(2));
}
double Parser::length() {
  skip();
  int consumed = 0;
  const auto n = peek() == '{' ? matchDimension(token()) : matchDimension(text.mid(at), &consumed);
  if (!n) {
    failed = true;
    return 0;
  }
  at += consumed;
  return *n;
}

// CrLaTeX checks the next character before GetBrackets. In particular
// an intervening space or newline starts a new row, even if it begins '['.
double Parser::rowBreak(const Definition &def) {
  if (def.args[0] == "true") return 0;
  take('*');
  if (peek() != '[') return 0;
  const auto dim = option();
  if (dim.isEmpty()) return 0;
  const auto n = matchDimension(dim);
  if (!n) failed = true;
  return n.value_or(0);
}
Box Parser::colon(bool center, bool thin) const {
  auto b = glyph(':', Normal, thin ? Ord : Rel);
  if (center) {
    b.ink = placed(b.ink, thin ? tools.thinColonX : 0, tools.colonOffset);
    b.h += tools.colonOffset;
    b.d -= tools.colonOffset;
    if (thin) b.w += tools.thinColonWidth;
  }
  return b;
}
void Parser::setDisplayLevel(Style &style) {
  const auto name = option().trimmed();
  if (!name.startsWith('\\')) return;
  const auto &level = find(commands, QStringView(name).mid(1));
  if (level.op == OpCode::SetStyle) {
    style.display = level.args[1] == "true";
    style.level = value(level, 2).toInt();
  }
}
int faceFor(std::string_view variant) {
  if (variant == "BOLD") return Bold;
  if (variant == "BOLDITALIC") return BoldItalic;
  if (variant == "ITALIC") return Italic;
  if (variant == "MATHITALIC" || variant == "-tex-mathit") return MathItalic;
  if (variant == "BOLDFRAKTUR") return BoldFraktur;
  if (variant == "BOLDSCRIPT") return BoldScript;
  if (variant == "BOLDCALLIGRAPHIC") return BoldCalligraphic;
  if (variant == "BOLDSANSSERIF") return BoldSans;
  if (variant == "SANSSERIFITALIC") return ItalicSans;
  if (variant == "SANSSERIFBOLDITALIC") return BoldItalicSans;
  if (variant == "OLDSTYLE") return OldStyle;
  if (variant == "DOUBLESTRUCK") return DoubleStruck;
  if (variant == "SCRIPT") return Script;
  if (variant == "FRAKTUR") return Fraktur;
  if (variant == "MONOSPACE") return Mono;
  if (variant == "CALLIGRAPHIC") return Calligraphic;
  if (variant.find("SANSSERIF") != std::string_view::npos) return Sans;
  return variant.empty() ? -1 : Normal;
}
int classFor(std::string_view key) {
  if (key == "OP") return Op;
  if (key == "BIN") return Bin;
  if (key == "REL") return Rel;
  if (key == "OPEN") return Open;
  if (key == "CLOSE") return Close;
  if (key == "PUNCT") return Punct;
  if (key == "INNER") return Inner;
  return Ord;
}
Box scaleBox(Box b, double k) {
  if (k == 1) return b;
  b.w *= k;
  b.h *= k;
  b.d *= k;
  b.ic *= k;
  b.ink = placed(b.ink, 0, 0, k, k);
  return b;
}
bool Parser::declaration(Style &style, const QString &, const Definition &entry) {
  switch (entry.op) {
  case OpCode::MoveRoot: {
    bool ok;
    const int amount = token().toInt(&ok);
    if (!rootShift || !ok)
      failed = true;
    else
      (entry.args[0] == "leftRoot" ? rootShift->left : rootShift->up) = amount * 1000. / 15;
    return true;
  }
  case OpCode::SetStyle:
    style.display = entry.args[1] == "true";
    style.level = value(entry, 2).toInt();
    return true;
  case OpCode::SetFont:
    style.face = faceFor(entry.args[0]);
    return true;
  case OpCode::SetSize:
    style.size = value(entry).toDouble();
    return true;
  case OpCode::Color:
    style.color = readColor();
    return true;
  case OpCode::NewExtArrow: {
    const auto id = token();
    const auto padding = token().split(',');
    const auto code = token();
    bool numeric = false, leftOK = false, rightOK = false;
    const auto scalar = code.toUInt(&numeric, code.startsWith("0x", Qt::CaseInsensitive) ? 16 : 10);
    const int left = padding.value(0).toInt(&leftOK), right = padding.value(1).toInt(&rightOK);
    if (!numeric || !scalar || scalar > 0x10ffff || QChar::isSurrogate(scalar) || !id.startsWith('\\') ||
        id.size() < 2 || padding.size() != 2 || !leftOK || !rightOK || left < 0 || right < 0) {
      failed = true;
      return true;
    }
    arrows.insert(id.mid(1), Arrow{int(scalar), left, right});
    return true;
  }
  case OpCode::DefineColor: {
    const auto id = token(), model = token(), spec = token();
    colors.insert(id, color(model, spec));
    return true;
  }
  case OpCode::TableColor: {
    const auto paint = readColor();
    if (entry.args[0] == "column")
      rowStyle.columnColors.insert(rowStyle.column, paint);
    else if (entry.args[0] == "row")
      rowStyle.rowColor = paint;
    else
      rowStyle.cellColor = paint;
    return true;
  }
  case OpCode::HandleTag: {
    const bool rawTag = take('*');
    const auto t = tagForms.value(activeTag);
    const auto label = token();
    const auto tag =
        rawTag ? label : t.left + (t.font.isEmpty() ? label : t.font + "{" + label + "}") + t.right;
    rowStyle.tag = parseText(tag, Style{});
    rowStyle.noTag = false;
    return true;
  }
  case OpCode::HandleLabel:
    token();
    return true;
  case OpCode::HandleNoTag:
    rowStyle.noTag = true;
    return true;
  case OpCode::NewTagForm: {
    auto id = token();
    auto font = option();
    auto left = token();
    auto right = token();
    tagForms.insert(id, {left, right, font});
    return true;
  }
  case OpCode::UseTagForm:
    activeTag = token();
    return true;
  case OpCode::SetOptions: {
    for (auto field : token().split(',')) {
      auto key = field.section('=', 0, 0).trimmed();
      auto val = field.section('=', 1).trimmed();
      if (val.startsWith('{') && val.endsWith('}')) val = val.mid(1, val.size() - 2);
      if (key == "centercolon")
        tools.centerColon = val != "false";
      else if (key == "use-unicode")
        tools.useUnicode = val != "false";
      else if (key == "centercolon-offset")
        tools.colonOffset = dimension(val);
      else if (key == "thincolon-dx")
        tools.thinColonX = dimension(val);
      else if (key == "thincolon-dw")
        tools.thinColonWidth = dimension(val);
      else if (key == "smallmatrix-align")
        tools.smallMatrixAlign = val;
      else if (key == "multlined-pos")
        tools.multlinedPos = val;
      else if (key == "shortvdotsadjustabove")
        tools.dotsAbove = dimension(val);
      else if (key == "shortvdotsadjustbelow")
        tools.dotsBelow = dimension(val);
      else if (key == "multlinegap")
        tools.multlineGap = dimension(val);
      else if (key == "firstline-afterskip")
        tools.afterFirst = dimension(val);
      else if (key == "lastline-preskip")
        tools.beforeLast = dimension(val);
      else if (key == "prescript-sup-format")
        tools.prescriptSup = val;
      else if (key == "prescript-sub-format")
        tools.prescriptSub = val;
      else if (key == "prescript-arg-format")
        tools.prescriptArg = val;
    }
    return true;
  }
  case OpCode::minCDarrowwidth:
    arrowWidth = length();
    return true;
  case OpCode::minCDarrowheight:
    arrowHeight = length();
    return true;
  default:
    return false;
  }
}
Box Parser::tagged(Box body) const {
  if (!rowStyle.noTag && !rowStyle.tag.ink.isEmpty()) body.combine(rowStyle.tag, body.w + 800, 0);
  return body;
}
Box Parser::sequence(Style style, End end) {
  QList<Box> items;
  const double initial = style.displayScale();
  bool nonscript = false;
  while (at < text.size() && !failed) {
    skip();
    if (at == text.size()) break;
    if (end == End::Brace && take('}')) return row(items, style.level > 0);
    if (end == End::Right && ahead(u"right")) break;
    if (end == End::Cell && (rowStyle.endRow || peek() == '&' || text.mid(at, 2) == u"\\\\" || ahead(u"end") ||
                             ahead(u"cr") || ahead(u"newline")))
      break;
    Box b;
    if (take('\\')) {
      const auto op = control();
      const auto &def = find(commands, op);
      if (declaration(style, op, def)) continue;
      if (def.op == OpCode::Nonscript) {
        nonscript = style.level > 0;
        continue;
      }
      if (def.op == OpCode::Over) {
        int left = 0, right = 0;
        if (op.endsWith("withdelims")) {
          left = delimiter();
          right = delimiter();
        } else if (!def.args[0].empty()) {
          left = value(def)[0].unicode();
          right = value(def, 1)[0].unicode();
        }
        const double t = op.startsWith("above") ? length() : op.startsWith("over") ? rule : 0;
        if (++depth > 80) {
          failed = true;
          return {};
        }
        const auto top = row(items, style.level > 0);
        const auto den = sequence(style, end);
        --depth;
        auto b = fraction(top, den, style, t > 0, t);
        return left || right ? fenced(b, left, right) : b;
      }
      if (depth >= 80) {
        failed = true;
        return {};
      }
      ++depth;
      b = command(op, style, def);
      --depth;
    } else if (peek().isDigit() || (peek() == '.' && at + 1 < text.size() && text[at + 1].isDigit())) {
      const int start = at;
      while (peek().isDigit())
        ++at;
      if (peek() == '.' && at + 1 < text.size() && text[at + 1].isDigit()) {
        ++at;
        while (peek().isDigit())
          ++at;
      }
      b = literal(text.mid(start, at - start).toString(), style.face < 0 ? Normal : style.face);
      b.single = (at == start + 1);
    } else if (peek() != '_' && peek() != '^')
      b = atom(style);
    // DotsItem.checkItem chooses the glyph from the following atom,
    // before TeX demotes binary operators at the edge of a row.
    if (!items.isEmpty() && items.constLast().pendingDots && (b.type == Bin || b.type == Rel))
      items.last() = scaleBox(glyph(0x22ef, Normal, Inner), style.displayScale() / initial);
    if (nonscript && b.type == Space) {
      nonscript = false;
      continue;
    }
    nonscript = false;
    std::optional<Box> sub, sup;
    while (!failed) {
      skip();
      if (keyword(u"limits")) {
        b.limits = true;
        continue;
      }
      if (keyword(u"nolimits")) {
        b.limits = false;
        continue;
      }
      if (take('_'))
        sub = scriptAtom(style.script(true));
      else if (take('^'))
        sup = scriptAtom(style.script(false));
      else if (take('\'') || take(QChar(0x2019))) {
        int count = 1;
        while (take('\'') || take(QChar(0x2019)))
          ++count;
        sup = literal(QString(count, QChar(0x2032)));
      } else
        break;
    }
    if (sub || sup) b = scripts(std::move(b), sub, sup, style);
    if (!style.color.isEmpty() && !b.ink.isEmpty())
      b.ink = "<g fill=\"" + style.color + "\" stroke=\"" + style.color + "\">" + b.ink + "</g>";
    const double scale = style.displayScale() / initial;
    if (!b.ink.isEmpty() || b.w || b.h || b.d || b.type != Ord) items.append(scaleBox(std::move(b), scale));
  }
  if (end == End::Brace) failed = true;
  return row(items, style.level > 0);
}
std::optional<Box> Parser::parse(bool display) {
  auto b = sequence({display}, End::Input);
  if (failed) return std::nullopt;
  return tagged(std::move(b));
}
} // namespace Formula::TeX::Layout
