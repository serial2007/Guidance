#pragma once
#include <QString>

namespace Markdown {
// Encode only the author's text. Delimiters, emphasis and link targets
// are emitted by their own writers, never scanned out of the label.
struct LinkText {
  // Only an entire unstyled label may use the self-delimiting form.
  // A fragment can acquire an adjacent reference or destination later.
  static bool plain(QStringView value, bool independent) {
    const bool wrapped = value.startsWith(u'[') && value.endsWith(u']');
    if (wrapped && !independent) return false;
    if (wrapped) value = value.sliced(1, value.size()-2);
    if (value.isEmpty()) return false;
    for (qsizetype i = 0; i < value.size(); ++i) {
      const auto ch = value.at(i);
      if (ch.isLetterOrNumber() || ch == u' ') continue;
      if (ch == u'~' && i > 0 && i+1 < value.size() &&
          value.at(i-1).isDigit() && value.at(i+1).isDigit()) continue;
      return false;
    }
    return true;
  }
  static QString encode(QStringView value) {
    QString out;
    out.reserve(value.size());
    for (const QChar ch : value) {
      if (ch==u'&') out+="&#38;";
      else if (ch==u'[') out+="&#91;";
      else if (ch==u']') out+="&#93;";
      else if (ch==u'|') out+="&#124;";
      else if (ch==u'\\') out+="&#92;";
      else if (ch==u'<') out+="&#60;";
      else if (ch==u'>') out+="&#62;";
      else if (ch==u'"') out+="&#34;";
      else if (ch==u'*') out+="&#42;";
      else if (ch==u'_') out+="&#95;";
      else if (ch==u'~') out+="&#126;";
      else if (ch==u'`') out+="&#96;";
      else if (ch==u'$') out+="&#36;";
      else if (ch==u'\t') out+="&#9;";
      else if (ch==u'\u2028') out+="&#8232;";
      else out+=ch;
    }
    return out;
  }
};
} // namespace Markdown
