#pragma once
#include <QByteArrayView>
#include <QList>

namespace JapaneseReading {
// Maximum lookback for a previously introduced compound in this paragraph.
constexpr int HeadLookback = 128;
// Serialized in ja-morph.z by build_morphology.py.
enum class Role : unsigned char {
  Independent, Ending, Dependent, VerbalNoun, Numeral, Place, Noun, Suffix, Prefix
};
// Indexed by code point. A nonzero length marks a recognised token start,
// including kana-only words. Views belong to the immutable dictionary.
struct Token {
  int length = 0;
  QByteArrayView parts;
  QByteArrayView lemma;
  Role role = Role::Independent;
  QByteArrayView forms;
  int compoundPrefix = 0; // code points from the first member to the last
  QByteArrayView numberHeadword;
};
// Optional left context is a previously pronounced quantity. No token
// may straddle begin, and only tokens from begin onwards are returned.
QList<Token> segment(const QList<uint> &points, int begin, int end, int quantityStart = -1);
} // namespace JapaneseReading
