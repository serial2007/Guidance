#pragma once
#include "document/texcommands.h"
#include "document/texfacekernel.h"
#include <QColor>
#include <QHash>
#include <QRegularExpression>
#include <QSet>
#include <QStringList>
#include <cmath>
#include <optional>
namespace Formula::TeX::Layout {
using namespace Rules;
// All coordinates are in 1/1000 em, positive y upwards. The baseline
// remains y=0, including for embedded fractions and multiline environments.
enum Class { Ord, Op, Bin, Rel, Open, Close, Punct, Inner, Space };
enum Face {
  Normal,
  Italic,
  Bold,
  BoldItalic,
  DoubleStruck,
  Script,
  Fraktur,
  Sans,
  Mono,
  SmallOp,
  LargeOp,
  Size3,
  Size4,
  Calligraphic,
  BoldFraktur,
  BoldScript,
  BoldSans,
  ItalicSans,
  BoldItalicSans,
  BoldCalligraphic,
  OldStyle,
  BoldOldStyle,
  MathItalic,
  Variant,
  FaceCount
};
static_assert(TexFaceKernel::resolve(false,Normal,true,Normal,Italic)==Italic &&
              TexFaceKernel::resolve(false,Italic,false,Normal,Italic)==Normal &&
              TexFaceKernel::resolve(true,Normal,true,Normal,Italic)==Normal);
struct Character {
  int code, type;
  int faces[FaceCount];
};
struct Symbol {
  std::u16string_view name;
  int code, type, variant;
};
constexpr double axis = 250, rule = 60, xHeight = 442, scriptSpace = 50;
constexpr double medium = 4. / 18 * 1000, thick = 5. / 18 * 1000, thin = 3. / 18 * 1000;

const Character *character(int n);
const Symbol *lookup(const QString &cmd);
QString number(double n, int decimals = 1);
QString placed(const QString &ink, double x, double y, double sx = 1, double sy = 1);
QString line(double x, double y, double width, double height);
struct Box {
  double w = 0, h = 0, d = 0, ic = 0, skew = 0;
  QString ink;
  int type = Ord;
  bool single = false, limits = false, pendingDots = false;
  double baseWidth() const { return w - ic; }
  void combine(const Box &child, double x, double y, double factor = 1) {
    ink += placed(child.ink, x, y, factor, factor);
    w = std::max(w, x + child.w * factor);
    h = std::max(h, y + child.h * factor);
    d = std::max(d, child.d * factor - y);
  }
};
struct Style {
  bool display = false, prime = false;
  int level = 0, face = -1;
  double size = 1;
  QString color;
  constexpr int resolvedFace(bool variable) const {
    return int(TexFaceKernel::resolve(face>=0,face<0 ? 0 : face,variable,Normal,Italic));
  }
  Style script(bool below) const { return {false, prime || below, level + 1, face, size, color}; }
  static constexpr double scriptFactor = .70710678118654752440;
  constexpr double scale() const { return level < 2 ? scriptFactor : 1.; }
  constexpr double displayScale() const { return size * (level == 0 ? 1. : level == 1 ? scriptFactor : .5); }
};

Box space(double width);
Box textRun(const QString &text);
Box glyph(int code, int face = Normal, int type = -1);
Box horizontal(int code, double width);
Box stretch(int code, double height, int type);
Box row(QList<Box> items, bool script);
Box scripts(Box base, const std::optional<Box> &sub, const std::optional<Box> &sup, Style style);
Box fraction(const Box &num, const Box &den, Style style, bool bar = true, double thickness = rule,
             QChar align = 'c');
struct RootShift {
  double left = 0, up = 0;
};
Box radical(const Box &base, Style style, const std::optional<Box> &index, RootShift shift);
Box fenced(Box body, int left, int right);
Box accent(Box body, const QString &command);
Box scaleBox(Box body, double scale);
Box decorated(Box body, const QString &notation, double pad, double weight, const QString &stroke = {},
              const QString &fill = {});
Box arrow(int code, const Box &top, const Box &bottom, double paddingLeft, double paddingRight, Style style);
int faceFor(std::string_view key);
int classFor(std::string_view key);
double dimension(QStringView s, double fallback = 0);
struct Tag {
  QString left = "(", right = ")", font;
};
struct RowStyle {
  Box tag;
  QString rowColor, cellColor;
  QHash<int, QString> columnColors;
  int column = 0;
  QChar shove;
  bool noTag = false;
  double above = 0, below = 0;
  bool endRow = false;
  int advance = 0;
};

class Parser final {
  enum class End { Input, Brace, Right, Cell };
  QStringView text;
  int at = 0, depth = 0;
  bool failed = false;
  struct Arrow {
    int code;
    int left, right;
  };
  QHash<QString, Arrow> arrows;
  QHash<QString, QString> colors;
  QHash<QString, Tag> tagForms;
  QString activeTag;
  RowStyle rowStyle;
  double extraLeading = 0, arrowWidth = 2750, arrowHeight = 1750;
  struct Mathtools {
    bool centerColon = false, useUnicode = false;
    double colonOffset = 40, thinColonX = -40, thinColonWidth = -80;
    double dotsAbove = 200, dotsBelow = 200, multlineGap = 1000;
    QString smallMatrixAlign = "c", multlinedPos = "c", prescriptSup, prescriptSub, prescriptArg;
    std::optional<double> afterFirst, beforeLast;
  } tools;
  RootShift *rootShift = nullptr;
  QString lineType = "solid", defaultLine = "solid";
  bool rootAbove = false;
  Box leftLabel, rightLabel;
  QList<Box> proofs;
  QChar peek() const { return at < text.size() ? text[at] : QChar(); }
  bool take(QChar c);
  void skip();
  QString control();
  bool keyword(QStringView name);
  bool ahead(QStringView word) const;
  QString raw(QChar l = '{', QChar r = '}');
  QString option();
  QString token();
  QString until(QStringView marker);
  int delimiter();
  Box argument(Style style);
  Box scriptAtom(Style style);
  Box literal(const QString &value, int face = Normal);
  Box parseText(const QString &value, Style style, int textFace = -1);
  Box subparse(QStringView value, Style style);
  Box matrix(Style style, const QString &name, const Definition *plain = nullptr);
  Box casesText(Style style);
  Box proof(Style style, const Definition &def);
  Box diagram(Style style);
  Box command(const QString &cmd, Style style, const Definition &def);
  Box atom(Style style);
  Box sequence(Style style, End end);
  double length();
  double rowBreak(const Definition &def);
  Box colon(bool center, bool thin) const;
  void setDisplayLevel(Style &style);
  QString color(const QString &model, const QString &value) const;
  QString readColor();
  Box enclosure(const QString &cmd, Style style);
  Box fractionCommand(const Definition &def, Style style);
  Box tagged(Box b) const;
  bool declaration(Style &style, const QString &name, const Definition &entry);

public:
  explicit Parser(QStringView source) : text(source) {}
  std::optional<Box> parse(bool display);
};
} // namespace Formula::TeX::Layout
