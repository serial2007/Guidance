#pragma once

#include <QString>
#include <QStringView>

namespace RawCode {

inline bool fencedLine(QStringView line, QString &fence) {
  if (!fence.isEmpty()) {
    if (line.startsWith(fence) && line.count(fence.front()) == line.size())
      fence.clear();
    return true;
  }
  if (!line.startsWith(u"```") && !line.startsWith(u"~~~"))
    return false;
  int count = 3;
  while (count < line.size() && line[count] == line.front())
    ++count;
  fence = line.left(count).toString();
  return true;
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
