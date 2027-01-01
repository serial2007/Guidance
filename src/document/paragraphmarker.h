#pragma once
#include "document/paragraphkernel.h"
#include "document/linktext.h"
#include <QString>
#include <QStringView>

namespace Markdown {
// The extra list grammar is shared by the reader and the final assembled
// paragraph, so an inline run boundary cannot hide a marker from the writer.
struct ParagraphMarker final {
  static int extendedWidth(QStringView line) {
    if (line.size()<3) return 0;
    const auto first=line.front().unicode();
    int i=ParagraphKernel::opening(first) ? 1 : 0;
    const int start=i;
    if (ParagraphKernel::letter(first)) ++i;
    else while (i<line.size() && i-start<9 && ParagraphKernel::digit(line.at(i).unicode())) ++i;
    if (i+1>=line.size() || !ParagraphKernel::pad(line.at(i+1).unicode())) return 0;
    return ParagraphKernel::extended(first,line.at(i).unicode(),i-start) ? i+1 : 0;
  }
  static void protect(QString &text,bool cell) {
    if (text.isEmpty() || cell) return;
    // Escape as an entity. A backslash in front of '(' would open math.
    if (extendedWidth(text) || ParagraphKernel::protectEdge(cell,text.front().unicode()))
      text.replace(0,1,"&#"+LinkText::digits(text.front().unicode())+";");
    if (ParagraphKernel::protectEdge(cell,text.back().unicode()))
      text.replace(text.size()-1,1,"&#"+LinkText::digits(text.back().unicode())+";");
  }
  static bool escapedEnd(QStringView line) {
    auto i=line.size();
    while (i && line.at(i-1)==u'\\') --i;
    return (line.size()-i)%2 != 0;
  }
};
} // namespace Markdown
