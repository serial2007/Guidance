#pragma once
#include "document/rawcode.h"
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

// Feed Qt ordinary ordered lists. Temporary tokens identify only the extended
// markers that Qt's CommonMark reader cannot represent on its own.
inline QList<Format> prepare(QString &source, const QString &token) {
  static const QRegularExpression extendedLine("(?m)^(?:\\t*| {1,3})(?:[a-zA-Z][.)]|[（(]?[0-9]{1,9}[、．）]|\\([0-9]{1,9}\\))[ \\t]");
  if (!source.contains(extendedLine))
    return {};
  static const QRegularExpression prefix("^(\\t*| {1,3})(" + orderedPattern() + ")[ \\t]+");
  QList<Format> styles;
  QString fence;
  auto lines = source.split('\n');
  for (auto &line : lines) {
    if (RawCode::fencedLine(QStringView(line).trimmed(), fence))
      continue;
    const auto m = prefix.match(line);
    if (!m.hasMatch())
      continue;
    auto f = format(m.captured(2));
    if (!extended(f))
      continue;
    line.replace(m.capturedStart(2), m.capturedEnd() - m.capturedStart(2),
                 "1. " + token + QString::number(styles.size()) + token);
    styles.append(f);
  }
  source = lines.join('\n');
  return styles;
}
inline void restore(QTextDocument *doc, const QString &token, const QList<Format> &styles) {
  if (styles.isEmpty())
    return;
  const QRegularExpression pattern(token + "(\\d+)" + token);
  QTextCursor c(doc);
  while (!(c = doc->find(pattern, c)).isNull()) {
    auto f = styles.at(c.selectedText().mid(token.size()).chopped(token.size()).toInt());
    auto *native = c.currentList();
    c.removeSelectedText();
    if (!native || !c.atBlockStart()) {
      c.insertText("1. ");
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
