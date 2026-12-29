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

inline QString fenced(const QString &input, const QString &language) {
  QString code = normalized(input);
  // The newline preceding the closer terminates the last source line.
  // Any earlier line feeds are empty lines within the code block.
  if (code.endsWith('\n'))
    code.chop(1);
  int maxRun = 0, run = 0;
  for (const QChar ch : code) {
    if (ch == QLatin1Char('`')) {
      ++run;
      maxRun = qMax(maxRun, run);
    } else {
      run = 0;
    }
  }
  const QString fence(qMax(3, maxRun + 1), QLatin1Char('`'));
  return fence + language + QLatin1Char('\n') + code + QLatin1Char('\n') +
         fence + QLatin1Char('\n');
}

} // namespace RawCode
