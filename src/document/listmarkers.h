#pragma once
#include "document/rawcode.h"
#include "document/paragraphmarker.h"
#include "document/sourceformat.h"
#include <QRegularExpression>
#include <QTextDocument>
#include <QTextList>

namespace ListMarkers {
using Format = QTextListFormat;
// Nested lists interrupt block numbers, but each QTextList stores its own
// items in document order. Never scan from item zero to find the ordinal.
inline int rank(const QTextList *list, const QTextBlock &block) {
  if (!list || !block.isValid() || list != block.textList()) return -1;
  int first = 0, end = list->count();
  while (first < end) {
    const int middle = first + (end-first)/2;
    if (list->item(middle).position() < block.position()) first = middle+1;
    else end = middle;
  }
  return first < list->count() && list->item(first) == block ? first : -1;
}
inline QString orderedPattern() {
  return QStringLiteral(R"((?:[0-9]{1,9}[.)、．）]|\([0-9]{1,9}\)|（[0-9]{1,9}）|[a-zA-Z][.)]))");
}
inline Format format(QString marker, int depth = 1) {
  Format f;
  f.setIndent(depth);
  if (marker.size() == 1) {
    f.setStyle(QStringLiteral("*○◦").contains(marker) ? Format::ListCircle :
               QStringLiteral("+▪■").contains(marker) ? Format::ListSquare : Format::ListDisc);
    return f;
  }
  f.setNumberSuffix(marker.right(1));
  marker.chop(1);
  if (marker.startsWith('(') || marker.startsWith(QChar(0xff08))) {
    f.setNumberPrefix(marker.left(1));
    marker.remove(0, 1);
  }
  const bool letter = marker.at(0).isLetter();
  f.setStyle(!letter ? Format::ListDecimal : marker.at(0).isUpper() ?
             Format::ListUpperAlpha : Format::ListLowerAlpha);
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
  f.setStart(letter ? marker.at(0).toLower().unicode() - 'a' + 1 : marker.toInt());
#endif
  return f;
}
inline bool sameStyle(const Format &a, const Format &b) {
  return a.style() == b.style() && a.indent() == b.indent() &&
         a.numberPrefix() == b.numberPrefix() &&
         (a.numberSuffix().isEmpty() ? "." : a.numberSuffix()) ==
         (b.numberSuffix().isEmpty() ? "." : b.numberSuffix());
}
inline bool extended(const Format &f) {
  return f.style() == Format::ListLowerAlpha || f.style() == Format::ListUpperAlpha ||
         (f.style() == Format::ListDecimal &&
          (!f.numberPrefix().isEmpty() || QStringLiteral("．、）").contains(f.numberSuffix()) && !f.numberSuffix().isEmpty()));
}
inline int start(const Format &f) {
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
  return f.start();
#else
  Q_UNUSED(f);
  return 1;
#endif
}

// One prefix grammar for import, source ownership and later edits.
inline std::pair<int,int> candidate(QStringView line) {
  int at=0;
  while (at<line.size() && line.at(at)==u'\t') ++at;
  if (!at) while (at<3 && at<line.size() && line.at(at)==u' ') ++at;
  return std::pair{at,Markdown::ParagraphMarker::extendedWidth(line.sliced(at))};
}
// Retain the exact surface form if the parser did not create an item.
struct Prepared { Format format; QString marker; };
inline QList<Prepared> prepare(QString &source, const QString &token) {
  QList<Prepared> styles;
  // Reject marker-free documents without allocating a list of lines.
  bool found=false;
  for (auto line:QStringView(source).tokenize(u'\n'))
    if (candidate(line).second) { found=true; break; }
  if (!found) return styles;
  SourceFormat::InlineContext context;
  auto lines=source.split(u'\n');
  for (auto &line:lines) {
    if (!context.allowsMarkup(line)) continue;
    const auto [at,width]=candidate(line);
    if (!width) continue;
    int end=at+width;
    while (end<line.size() && ParagraphKernel::pad(line.at(end).unicode())) ++end;
    const auto style=format(line.mid(at,width));
    const auto spelling=line.mid(at,end-at);
    const auto replacement="1. " + token + QString::number(styles.size()) + token;
    line.replace(at,end-at,replacement);
    styles.append({style,spelling});
  }
  if (!styles.isEmpty()) source=lines.join(u'\n');
  return styles;
}
inline void restore(QTextDocument *doc, const QString &token, const QList<Prepared> &styles) {
  if (styles.isEmpty()) return;
  const QRegularExpression pattern(token + "(\\d+)" + token);
  QTextCursor c(doc);
  while (!(c = doc->find(pattern, c)).isNull()) {
    bool valid=false;
    const int index=c.selectedText().mid(token.size()).chopped(token.size()).toInt(&valid);
    if (!valid || index<0 || index>=styles.size()) continue;
    const auto &saved=styles.at(index);
    auto f=saved.format;
    auto *native = c.currentList();
    c.removeSelectedText();
    if (!native || !c.atBlockStart()) {
      // A literal "1. " preceding the token was not consumed as a list.
      const auto pos=c.positionInBlock();
      if (pos>=3 && QStringView(c.block().text()).sliced(pos-3,3)==u"1. ")
        c.setPosition(c.position()-3,QTextCursor::KeepAnchor);
      c.insertText(saved.marker);
      continue;
    }
    f.setIndent(native->format().indent());
    auto prev = c.block().previous();
    while (prev.isValid() && prev.textList() && prev.textList()->format().indent() > f.indent())
      prev = prev.previous();
    auto *list = prev.isValid() ? prev.textList() : nullptr;
    if (list && sameStyle(list->format(), f) &&
        start(f) == start(list->format()) + rank(list, prev) + 1)
      list->add(c.block());
    else
      c.createList(f);
  }
}
} // namespace ListMarkers
