#pragma once
#include <QString>

namespace Markdown {
// Encode only the author's text. Delimiters, emphasis and link targets
// are emitted by their own writers, never scanned out of the label.
struct LinkText {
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
