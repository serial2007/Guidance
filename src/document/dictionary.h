#pragma once
#include <QByteArray>
#include <QByteArrayView>
#include <QList>
#include <QString>
#include <QStringView>

struct DictionaryEntry {
  QString surface;
  QString headword;
  QString reading;
  QString pos;
  QString gloss;
  int start = -1;
  int length = 0;
  bool found = false;
  bool deinflected = false;
  bool hasGloss = false;
};

namespace Dictionary {
DictionaryEntry lookup(QStringView text, int position, int selectionStart = -1,
                       int selectionEnd = -1);
QString readingFor(QStringView word);
// Aligned fields: one per code point, with literal kana and grouped kanji
// marked separately. Views refer to the immutable offline tables.
int readingLimit(bool japanese);
QByteArrayView readingParts(QByteArrayView key, bool japanese);
struct NumberWord {
  int start, length;
  QByteArrayView headword; // Empty for productive readings, including bare numbers.
  QByteArray parts;
};
QList<NumberWord> numberedWords(QStringView text, bool productive = false);
void warmUp();
} // namespace Dictionary
