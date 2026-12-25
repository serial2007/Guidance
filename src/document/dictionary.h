#pragma once
#include "document/japanesereading.h"
#include <QByteArray>
#include <QByteArrayView>
#include <QList>
#include <QString>
#include <QStringView>

struct DictionaryEntry {
  QString surface;
  QString headword;
  QString reading;
  QString surfaceReading;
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
bool japaneseChar(char32_t ch);
// The returned fields refer to the lexicon and to the caller's number list.
QList<JapaneseReading::Token> japaneseTokens(const QList<uint> &points, int begin, int end,
                                            const QList<NumberWord> &numbers, int utf16Start);
void warmUp();
} // namespace Dictionary
