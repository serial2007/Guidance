#pragma once

#include "document/linktext.h"
#include "document/sourceformat.h"

namespace Markdown {
// A code span owns its backticks before its contents are decoded.
// Requiring three or more opening ticks would introduce a block fence
// at a line boundary. Quote that payload instead of widening into it.
struct InlineCode {
  static constexpr QStringView prefix=u":guidance-code-v1:";
  static bool protectedBody(QStringView value) {
    return value.size()>prefix.size() && value.startsWith(prefix) && value.endsWith(u':');
  }
  static bool needsProtection(QStringView text, bool cell, bool label) {
    return text.isEmpty() || text.startsWith(prefix) || text.contains(u"``") ||
           text.contains(u'\n') || text.contains(u'\r') || text.contains(u'\t') ||
           text.contains(QChar::LineSeparator) || text.contains(QChar::ParagraphSeparator) ||
           (cell && (text.contains(u'|') || text.contains(SourceFormat::cellBreak))) ||
           (label && (text.contains(u'[') || text.contains(u']') || text.contains(u'\\')));
  }
  // CommonMark discards one ASCII space at each end, unless the
  // whole span consists of ASCII spaces. Unicode trim() loses data.
  static bool padded(QStringView text) {
    return text.startsWith(u' ') && text.endsWith(u' ') && text.count(u' ')!=text.size();
  }
  static QString read(QStringView body) {
    if (protectedBody(body))
      return SourceFormat::decodeEntities(body.sliced(prefix.size()).chopped(1));
    return body.toString();
  }
  static QString write(QString text, bool cell, bool label) {
    if (needsProtection(text,cell,label))
      text=prefix.toString()+LinkText::attribute(text,false,false)+u':';
    const QString fence=text.contains(u'`') ? QStringLiteral("``") : QStringLiteral("`");
    if (text.startsWith(u'`') || text.endsWith(u'`') || padded(text))
      text=u' '+text+u' ';
    return fence+text+fence;
  }
  static bool joins(QStringView before, QStringView after) {
    return before.endsWith(u'`') && after.startsWith(u'`');
  }
};
} // namespace Markdown
