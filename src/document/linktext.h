#pragma once
#include "document/linkkernel.h"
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
  static QString digits(unsigned value) {
    QString digits;
    do {
      digits.prepend(QChar(char16_t(48 + value % 10)));
      value /= 10;
    } while (value);
    return digits;
  }

  // Quote each source unit exactly once. Neither the marker for an
  // entity nor the decoded value re-enters the encoder.
  static QString attribute(QStringView value, bool title, bool metadata) {
    QString out;
    out.reserve(value.size());
    for (const auto ch : value) {
      const auto c = ch.unicode();
      if (LinkKernel::quoteAttribute(c,title,metadata))
        out += "&#" + digits(c) + ";";
      else
        out += ch;
    }
    return out;
  }

  static QString encode(QStringView value) {
    QString out;
    out.reserve(value.size());
    for (const QChar ch : value) {
      if (ch==u'&') out+="&#38;";
      else if (ch==u';') out+="&#59;";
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
      else if (ch==u'\n') out+="&#10;";
      else if (ch==u'\r') out+="&#13;";
      else if (ch==u'\u2029') out+="&#8233;";
      else if (ch==u'\u2028') out+="&#8232;";
      else out+=ch;
    }
    return out;
  }
};
} // namespace Markdown
