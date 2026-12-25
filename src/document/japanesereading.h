#pragma once
#include <QByteArrayView>
#include <QList>

namespace JapaneseReading {
enum class Role : unsigned char { Independent, Ending, Dependent, VerbalNoun };
// Indexed by code point. A nonzero length marks a recognised token start,
// including kana-only words. Views belong to the immutable dictionary.
struct Token {
  int length = 0;
  QByteArrayView parts;
  QByteArrayView lemma;
  Role role = Role::Independent;
};
QList<Token> segment(const QList<uint> &points, int begin, int end);
} // namespace JapaneseReading
