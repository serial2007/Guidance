#pragma once

#include "document/fenceboundary.h"
#include <QString>
#include <QStringView>

namespace RawCode {

inline bool fencedLine(QStringView line, QString &fence) {
  const auto token = FenceBoundary::read(line);
  int active = fence.isEmpty() ? 0 : int(fence.size()) * (fence.front()==u'~' ? -1 : 1);
  const bool inside = token.consume(active);
  if (!active) fence.clear();
  else if (fence.isEmpty()) fence = QString(qAbs(active), active < 0 ? u'~' : u'`');
  return inside;
}

inline QString normalized(QString text) {
  text.replace("\r\n", "\n");
  text.replace('\r', '\n');
  return text;
}

// A fence info string supplies one language token. A literal '&' must
// itself be escaped, so decoding the token exactly once is reversible.
// The same token can be embedded in the quoted class of a GFM code cell.
constexpr QStringView languageEscape(char16_t unit) {
  switch (unit) {
  case u'\t': return u"&#009;";
  case u'\n': return u"&#010;";
  case u'\r': return u"&#013;";
  case u' ': return u"&#032;";
  case u'"': return u"&#034;";
  case u'$': return u"&#036;";
  case u'&': return u"&#038;";
  case u'<': return u"&#060;";
  case u'>': return u"&#062;";
  case u'\\': return u"&#092;";
  case u'`': return u"&#096;";
  case u'|': return u"&#124;";
  case u'~': return u"&#126;";
  default: return {};
  }
}
inline QString languageToken(QStringView language) {
  QString result;
  result.reserve(language.size());
  for (const auto ch : language) {
    const auto escaped = languageEscape(ch.unicode());
    if (escaped.isEmpty()) result += ch;
    else result += escaped;
  }
  return result;
}

// A label owns exactly the first token after the opening run. Preserve
// authored spacing and any following attributes, including on removal.
struct LanguageField {
  qsizetype first, end;
  bool suffix;
  static constexpr bool space(QChar c) { return c == u' ' || c == u'\t'; }
  static constexpr LanguageField read(QStringView info) {
    qsizetype i = 0;
    while (i < info.size() && space(info[i])) ++i;
    const auto first = i;
    while (i < info.size() && !space(info[i])) ++i;
    const auto end = i;
    while (i < info.size() && space(info[i])) ++i;
    return {first, end, i < info.size()};
  }
  QString spelling(const QString &label) const {
    // Markdown otherwise promotes the next attribute to the language.
    return label.isEmpty() && suffix ? languageToken(u" ") : languageToken(label);
  }
};
static_assert([] {
  constexpr auto field = LanguageField::read(u" \tjs\tflag ");
  return field.first == 2 && field.end == 4 && field.suffix &&
         LanguageField::read(u"\t").first == 1 && LanguageField::read(u"").end == 0;
}());

// The grammar owns a pair of delimiters even for an empty body. A
// complete unit is constructed before a view or a source patch sees it.
class FencedUnit final {
public:
  static QString encode(const QString &body, QStringView language, bool tilde) {
    qint64 width = 3;
    for (auto line : QStringView(body).tokenize(u'\n'))
      width = FenceBoundary::read(line).enclosingWidth(tilde,width);
    const QString edge(width, tilde ? u'~' : u'`');
    return edge + languageToken(language) + u'\n' + body + u'\n' + edge;
  }
};
inline QString fenced(const QString &input, const QString &language) {
  QString code = normalized(input);
  // The newline preceding the closer terminates the last source line.
  // Any earlier line feeds are empty lines within the code block.
  if (code.endsWith('\n'))
    code.chop(1);
  return FencedUnit::encode(code,language,false) + u'\n';
}

} // namespace RawCode
