// TeX math layout and SVG output, ported from the bundled MathJax TeX
// processor, CommonWrappers and SVG wrappers (Apache-2.0, see third_party/mathjax).
#include "document/texsvg.h"
#include "document/texcommands.h"
#include "document/texinput.h"
#include <QColor>
#include <QFont>
#include <QFontMetricsF>
#include <QHash>
#include <QPainterPath>
#include <QRegularExpression>
#include <QSet>
#include <QStringList>
#include <algorithm>
#include <cmath>
#include <optional>
#include <string_view>

#include "document/texlayout_p.h"
namespace Formula::TeX::Layout {
using namespace Rules;
struct Glyph {
  int h, d, w, ic;
  double skew;
  const char *path;
};
#include "../../third_party/mathjax/texdata.inc"

static_assert(
    [] {
      for (size_t i = 1; i < std::size(symbols); ++i)
        if (symbols[i - 1].name >= symbols[i].name) return false;
      for (size_t i = 0; i < std::size(characters); ++i) {
        if (i && characters[i - 1].code >= characters[i].code) return false;
        for (auto index : characters[i].faces)
          if (index < -1 || index >= int(std::size(glyphs))) return false;
      }
      return true;
    }(),
    "TeX symbol/character tables must be ordered with valid glyph indices");

constexpr int spaces[8][8] = {{0, -1, 2, 3, 0, 0, 0, 1}, {-1, -1, 0, 3, 0, 0, 0, 1}, {2, 2, 0, 0, 2, 0, 0, 2},
                              {3, 3, 0, 0, 3, 0, 0, 3},  {0, 0, 0, 0, 0, 0, 0, 0},   {0, -1, 2, 3, 0, 0, 0, 1},
                              {1, 1, 0, 1, 1, 1, 1, 1},  {1, -1, 2, 3, 1, 0, 1, 1}};
constexpr double spacing(int prior, int next, bool script) {
  if (prior < 0 || prior >= Space || next < 0 || next >= Space) return 0;
  const int s = spaces[prior][next];
  return script && s > 0 ? 0 : s == 1 || s == -1 ? thin : s == 2 ? medium : s == 3 ? thick : 0;
}
static_assert(spacing(Ord, Bin, false) == medium && spacing(Ord, Rel, true) == 0 &&
              spacing(Ord, Op, true) == thin && spacing(-1, Open, false) == 0);
const Character *character(int n) {
  const auto it = std::lower_bound(std::begin(characters), std::end(characters), n,
                                   [](const Character &a, int b) { return a.code < b; });
  return it != std::end(characters) && it->code == n ? it : nullptr;
}
const Symbol *lookup(const QString &cmd) {
  const std::u16string_view key(QStringView(cmd).utf16(), cmd.size());
  const auto it = std::lower_bound(std::begin(symbols), std::end(symbols), key,
                                   [](const Symbol &a, std::u16string_view b) { return a.name < b; });
  return it != std::end(symbols) && it->name == key ? it : nullptr;
}
QString number(double n, int decimals) {
  auto s = QString::number(n, 'f', decimals);
  while (s.endsWith('0'))
    s.chop(1);
  if (s.endsWith('.')) s.chop(1);
  return s == "-0" ? QString("0") : s;
}
QString placed(const QString &ink, double x, double y, double sx, double sy) {
  if (ink.isEmpty()) return {};
  QString transform;
  if (x || y) transform = "translate(" + number(x) + "," + number(y) + ")";
  if (sx != 1 || sy != 1) {
    if (!transform.isEmpty()) transform += ' ';
    transform += "scale(" + number(sx, 3) + (sx == sy ? QString() : "," + number(sy, 3)) + ")";
  }
  return transform.isEmpty() ? ink : "<g transform=\"" + transform + "\">" + ink + "</g>";
}
QString line(double x, double y, double width, double height) {
  return "<rect x=\"" + number(x) + "\" y=\"" + number(y) + "\" width=\"" + number(width) + "\" height=\"" +
         number(height) + "\"/>";
}
Box space(double w) {
  Box b;
  b.w = w;
  b.type = Space;
  return b;
}

// Font fallback is limited to text not covered by the TeX font (notably CJK).
// Outlines keep the output portable across the screen, PDF and clipboard.
Box textRun(const QString &text) {
  if (text.isEmpty()) return {};
  QFont font("serif");
  font.setPixelSize(1000);
  font.setHintingPreference(QFont::PreferNoHinting);
  QPainterPath path;
  path.addText(0, 0, font, text);
  const auto bounds = path.boundingRect();
  Box b;
  b.w = std::max(bounds.right(), QFontMetricsF(font).horizontalAdvance(text));
  b.h = std::max(0., -bounds.top());
  b.d = std::max(0., bounds.bottom());
  QString data;
  for (int i = 0; i < path.elementCount(); ++i) {
    const auto e = path.elementAt(i);
    data += e.isMoveTo() ? 'M' : e.isLineTo() ? 'L' : e.isCurveTo() ? 'C' : ' ';
    data += number(e.x) + ' ' + number(-e.y);
  }
  if (!data.isEmpty()) b.ink = "<path d=\"" + data + "\"/>";
  return b;
}
Box glyph(int code, int face, int type) {
  auto c = character(code);
  int index = c && face >= 0 && face < FaceCount ? c->faces[face] : -1;
  if (c && index < 0) index = c->faces[Normal];
  if (index < 0) {
    const auto unit = char32_t(code);
    return textRun(QString::fromUcs4(&unit, 1));
  }
  const auto &g = glyphs[index];
  Box b;
  b.w = g.w + g.ic;
  b.ic = g.ic;
  b.skew = g.skew;
  b.h = g.h;
  b.d = g.d;
  b.type = type < 0 ? c->type : type;
  b.single = true;
  b.ink = "<path d=\"" + QString::fromLatin1(g.path) + "\"/>";
  return b;
}
// Stretching follows the font's assembly descriptors. End caps and
// centers retain their natural aspect; only the joining bars change size.
struct Assembly {
  int code, horizontal, first, ext, last, mid, height, depth, width, minimum;
};
#include "../../third_party/mathjax/texstretch.inc"
// SVGmo.addExtH/addExtV join each side 0.1 em inside its neighbouring
// glyph. Do this before scaling, independent of device pixels and DPI.
constexpr double joinOverlap = 100;
const Assembly *assembly(int code) {
  const auto it = std::lower_bound(std::begin(assemblies), std::end(assemblies), code,
                                   [](const auto &a, int b) { return a.code < b; });
  return it == std::end(assemblies) || it->code != code ? nullptr : it;
}
Box piece(int code) {
  if (!code) return {};
  if (code == 0xe155 || code == 0xe156) {
    Box b;
    const int l = code == 0xe155 ? 0xe153 : 0xe151;
    b.combine(glyph(l, Size4), 0, 0);
    b.combine(glyph(l - 1, Size4), 450, 0);
    b.w = 900;
    return b;
  }
  auto b = glyph(code, Size4);
  b.w -= b.ic;
  b.ic = 0;
  return b;
}
Box horizontal(int code, double width) {
  auto data = assembly(code);
  const bool brace = code == 0x23de || code == 0x23df || code == 0x23dc || code == 0x23dd;
  auto native = brace ? Box{} : glyph(code);
  if (!data || !data->horizontal) {
    const auto scale = std::max(1., width / std::max(1., native.w));
    native.ink = placed(native.ink, 0, 0, scale, 1);
    native.w *= scale;
    return native;
  }
  if (!brace && native.w >= width) return native;
  const auto l = piece(data->first), r = piece(data->last), m = piece(data->mid), ext = piece(data->ext);
  Box b;
  b.h = data->height;
  b.d = data->depth;
  b.w = std::max({width, l.w + r.w + m.w, double(data->minimum)});
  b.ink = l.ink + placed(r.ink, b.w - r.w, 0);
  auto bar = [&](double a, double z) {
    a = std::max(0., a - joinOverlap);
    z = std::min(b.w, z + joinOverlap);
    if (z > a && ext.w > 0) b.ink += placed(ext.ink, a, 0, (z - a) / ext.w, 1);
  };
  if (data->mid) {
    const auto x = (b.w - m.w) / 2;
    b.ink += placed(m.ink, x, 0);
    bar(l.w, x);
    bar(x + m.w, b.w - r.w);
  } else
    bar(l.w, b.w - r.w);
  return b;
}
Box stretch(int code, double height, int type) {
  if (!code || code == '.') return {};
  auto b = glyph(code, Normal, type);
  for (auto face : {SmallOp, LargeOp, Size3, Size4}) {
    if (b.h + b.d >= height) break;
    auto next = glyph(code, face, type);
    if (next.h + next.d > b.h + b.d) b = std::move(next);
  }
  const auto *data = assembly(code);
  if (height > b.h + b.d && data && !data->horizontal) {
    const auto top = piece(data->first), bottom = piece(data->last), mid = piece(data->mid),
               ext = piece(data->ext);
    height = std::max(height, double(data->minimum));
    b.w = data->width;
    b.h = height / 2 + axis;
    b.d = height - b.h;
    b.ic = 0;
    b.ink = placed(top.ink, (b.w - top.w) / 2, b.h - top.h) +
            placed(bottom.ink, (b.w - bottom.w) / 2, bottom.d - b.d);
    auto bar = [&](double a, double z) {
      a = std::max(-b.d, a - joinOverlap);
      z = std::min(b.h, z + joinOverlap);
      if (z <= a || ext.h + ext.d <= 0) return;
      const double s = (z - a) / (ext.h + ext.d);
      b.ink += placed(ext.ink, (b.w - ext.w) / 2, a + s * ext.d, 1, s);
    };
    const double a = bottom.h + bottom.d - b.d, z = b.h - top.h - top.d;
    if (data->mid) {
      const double y = axis + (mid.d - mid.h) / 2;
      b.ink += placed(mid.ink, (b.w - mid.w) / 2, y);
      bar(a, y - mid.d);
      bar(y + mid.h, z);
    } else
      bar(a, z);
    return b;
  }
  const auto extent = std::max(1., b.h + b.d);
  const auto k = std::max(1., height / extent);
  const double h = extent * k / 2 + axis;
  b.ink = placed(b.ink, 0, h - k * b.h, 1, k);
  b.h = h;
  b.d = extent * k - h;
  return b;
}

Box row(QList<Box> items, bool script) {
  if (items.size() == 1) return items.first();
  // TeX demotes a binary operator at either edge or after an operator.
  int prev = -1;
  for (int i = 0; i < items.size(); ++i) {
    auto &type = items[i].type;
    if (type == Space) continue;
    const int prior = prev < 0 ? -1 : items[prev].type;
    if (type == Bin &&
        (prior < 0 || prior == Bin || prior == Op || prior == Rel || prior == Open || prior == Punct))
      type = Ord;
    if (prior == Bin && (type == Rel || type == Close || type == Punct)) items[prev].type = Ord;
    prev = i;
  }
  if (prev >= 0 && items[prev].type == Bin) items[prev].type = Ord;
  Box b;
  prev = -1;
  for (const auto &part : std::as_const(items)) {
    if (part.type == Space) {
      b.w += part.w;
      continue;
    }
    b.combine(part, b.w + spacing(prev, part.type, script), 0);
    prev = part.type;
  }
  return b;
}
Box scripts(Box base, const std::optional<Box> &sub, const std::optional<Box> &sup, Style style) {
  const double k = style.scale();
  if (base.limits) {
    const double w = std::max({base.w, sub ? sub->w * k : 0., sup ? sup->w * k : 0.});
    Box result;
    result.type = base.type;
    result.combine(base, (w - base.w) / 2, 0);
    if (sup)
      result.combine(*sup, (w - k * sup->w + base.ic) / 2, base.h + std::max(111. + sup->d * k, 200.), k);
    if (sub)
      result.combine(*sub, (w - k * sub->w - base.ic) / 2, -base.d - std::max(167. + sub->h * k, 600.), k);
    if (sup) result.h += 100;
    if (sub) result.d += 100;
    return result;
  }
  const double w = base.baseWidth() + 33;
  const double ic = base.ic ? 1.05 * base.ic + 50 : 0;
  double u = sup ? std::max({base.single ? 0. : base.h - 386 * k,
                             style.prime     ? 289.
                             : style.display ? 413.
                                             : 363.,
                             sup->d * k + xHeight / 4})
                 : 0;
  double v =
      sub ? std::max(base.single ? 0. : base.d + 50 * k, sup ? 247. : std::max(150., sub->h * k - .8 * xHeight))
          : 0;
  if (sub && sup) {
    const double q = (u - sup->d * k) - (sub->h * k - v);
    if (q < 3 * rule) {
      v += 3 * rule - q;
      const double p = std::max(0., .8 * xHeight - (u - sup->d * k));
      u += p;
      v -= p;
    }
  }
  if (sup) base.combine(*sup, w + ic, u, k);
  if (sub) base.combine(*sub, w, -v, k);
  base.w += scriptSpace;
  base.ic = 0;
  base.single = false;
  return base;
}
Box fraction(const Box &num, const Box &den, Style style, bool bar, double thickness, QChar align) {
  const bool display = style.display && !style.level;
  const double k = display ? 1. : style.scale();
  const double T = (display ? 3.5 : 1.5) * thickness;
  double u = std::max(display ? 676. : 394., axis + T + num.d * k);
  double v = std::max(display ? 686. : 345., T + den.h * k - axis);
  if (!bar) {
    u = display ? 676. : 444.;
    v = display ? 686. : 345.;
    const double diff = std::max(0., (display ? 7. : 3.) * rule - (u + v - (num.d + den.h) * k));
    u += diff / 2;
    v += diff / 2;
  }
  const double width = std::max(num.w, den.w) * k;
  const double pad = bar ? 220. : 0.;
  Box b;
  const double offset = align == 'l' ? 0. : align == 'r' ? 1. : .5;
  b.combine(num, pad + (width - num.w * k) * offset, u, k);
  b.combine(den, pad + (width - den.w * k) * offset, -v, k);
  b.w = width + 2 * pad;
  if (bar) b.ink += line(120, axis - thickness / 2, width + 200, thickness);
  return b;
}
Box radical(const Box &base, Style style, const std::optional<Box> &index, RootShift shift) {
  const double p = style.display ? xHeight : rule;
  const double need = base.h + base.d + 2 * rule + p / 4;
  auto surd = glyph(0x221a);
  for (auto face : {SmallOp, LargeOp, Size3, Size4}) {
    if (surd.h + surd.d >= need) break;
    auto next = glyph(0x221a, face);
    if (next.h + next.d > surd.h + surd.d) surd = std::move(next);
  }
  const double size = surd.h + surd.d;
  const double q = size > need ? (size - need + 2 * rule + p / 2) / 2 : rule + p / 4;
  const double h = base.h + q + rule;
  const double scale = std::max(1., need / std::max(1., size));
  const double indent = index ? index->w * .5 - surd.w * .5 + shift.left : 0.;
  const double x = std::max(0., indent);
  Box b;
  b.combine(base, x + surd.w, 0);
  b.ink += placed(surd.ink, x, h - surd.h * scale, 1, scale) + line(x + surd.w, h - rule, base.w, rule);
  b.h = h + rule;
  b.d = std::max(base.d, size * scale - h);
  if (index) b.combine(*index, std::max(0., -indent), h * .6 + shift.up, .5);
  return b;
}

Box fenced(Box body, int left, int right) {
  const double delta = std::max(body.h - axis, body.d + axis);
  const double extent = std::max(1.802 * delta, 2 * delta - 300);
  Box b;
  b.combine(stretch(left, extent, Open), 0, 0);
  b.combine(body, b.w, 0);
  b.combine(stretch(right, extent, Close), b.w, 0);
  b.type = Inner;
  return b;
}
Box accent(Box body, const QString &command) {
  const bool under = command.startsWith("under");
  if (command == "overline" || command == "underline") {
    // The TeX font stretches U+2013 to 150% and clips the middle. Emit
    // the equivalent flat transform used for legacy nested SVGs.
    const auto dash = glyph(0x2013);
    const double w = std::max(body.w, dash.w);
    body.ink = placed(body.ink, (w - body.w) / 2, 0);
    body.w = w;
    if (!under) body.h = std::max(body.h, xHeight);
    const double origin = under ? -body.d - 3 * rule - dash.h : body.h + 3 * rule + dash.d;
    if (w == dash.w)
      body.ink += placed(dash.ink, 0, origin);
    else {
      const double length = number(w).toDouble();
      const double crop = number(w / 4).toDouble();
      const auto flat = QStringLiteral("<g transform=\"translate(%1,0) scale(%2,1)\">")
                            .arg(length / 6 - 2 * crop / 3)
                            .arg(2. / 3) +
                        placed(dash.ink, 0, 0, 1.5 * w / dash.w, 1) + "</g>";
      body.ink += placed(flat, 0, origin);
    }
    (under ? body.d : body.h) += 3 * rule + dash.h + dash.d + 100;
  } else {
    const auto &def = find(commands, command);
    const bool compound = def.op == OpCode::UnderOver;
    const bool wide = compound || def.args[1] == "1";
    int code = value(def).toUInt(nullptr, 16);
    if (command == "vec") code = 0x20d7;
    if (command == "widehat") code = 0x2c6;
    if (command == "widetilde") code = 0x2dc;
    auto mark = glyph(code);
    if (compound)
      mark = horizontal(code, body.w);
    else if (wide) {
      for (auto f : {SmallOp, LargeOp, Size3, Size4}) {
        if (mark.w >= body.w) break;
        const auto larger = glyph(code, f);
        if (larger.w > mark.w) mark = larger;
      }
    }
    if (!under) body.h = std::max(body.h, xHeight);
    const double w = std::max(mark.w, body.w);
    const double x = (w - mark.w) / 2 + (compound ? 0. : body.skew + body.ic / 2);
    const double dy = under ? -body.d - 105 - mark.h : body.h + 105 + mark.d;
    body.ink = placed(body.ink, (w - body.w) / 2, 0) + placed(mark.ink, x, dy);
    body.w = w;
    (under ? body.d : body.h) += 105 + mark.h + mark.d + 100;
    if (compound && def.args[1] == "1") body.limits = true;
  }
  body.single = false;
  return body;
}

} // namespace Formula::TeX::Layout
namespace Formula::TeX {
using namespace Layout;
QString svg(const QString &source, bool display) {
  if (source.isEmpty()) return {};
  const auto expanded = expand(source);
  auto parsed = expanded.isNull() ? std::nullopt : Parser(expanded).parse(display);
  // NoErrorsConfiguration and SVGmerror display the expression itself as
  // text. Never pass the error payload back through the command parser.
  if (!parsed) {
    auto diagnostic = textRun(QString(source).replace('\n', ' '));
    diagnostic.ink = QStringLiteral("<g data-mml-node=\"merror\"><g fill=\"yellow\" stroke=\"none\">") +
                     line(0, -diagnostic.d, diagnostic.w, diagnostic.h + diagnostic.d) +
                     "</g><g fill=\"red\" stroke=\"red\">" + diagnostic.ink + "</g></g>";
    parsed = std::move(diagnostic);
  }
  // A declaration, strut or phantom has a valid box even without any ink.
  const auto &b = *parsed;
  if (!std::isfinite(b.w + b.h + b.d)) return {};
  const auto w = std::max(1., b.w), h = std::max(1., b.h + b.d);
  return "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"" + number(w / xHeight, 3) + "ex\" height=\"" +
         number(h / xHeight, 3) + "ex\" viewBox=\"0 " + number(-b.h) + " " + number(w) + " " + number(h) +
         "\"><g stroke=\"currentColor\" fill=\"currentColor\" stroke-width=\"0\" transform=\"scale(1,-1)\">" +
         b.ink + "</g></svg>";
}
} // namespace Formula::TeX
