#pragma once
#include <QStringList>

namespace SourceFormat {
struct CursorMap {
  QString plain;
  QList<int> sourceStart;
};

inline constexpr int MaxEmphasisLength = 96;
struct EmphasisPair {
  int start, end, width;
  bool before, after;
};
QString repairEmphasis(const QString &source, bool display = false, QList<int> *spaces = nullptr,
                       QList<EmphasisPair> *pairs = nullptr, bool clipboard = false,
                       const QString &literalToken = {});
// Only surviving source ranges own cached formatting. Inserted text, even
// another copy of the same line, never acquires an old range by equality.
struct Origins {
  struct Run {
    int start, original, length;
  };
  QString text, rich;
  QList<Run> runs;
  void reset(const QString &source, const QString &html);
  void replace(int pos, int removed, int added);
  void reformat(const QString &before, const QString &after);
  int original(int pos) const;
  bool intact() const;
};

QList<int> tableStarts(const QString &text);
QString withoutProperty(const QString &css, const QString &property);
QString anchorId(const QString &tag);
// Punctuation at both ends keeps adjacent Markdown emphasis delimiters valid.
inline QString tabToken(const QString &marker) { return ":" + marker + "tab:"; }
QString splitStyles(const QString &text, const QString &marker = {}, QStringList *extra = nullptr,
                    QStringList *anchors = nullptr, const QString &tab = {});
// Empty marker = unspecified, L/C/R = explicit Markdown alignment.
struct TableLayout {
  QString alignment;
  int blankLines;
};
using Columns = QList<TableLayout>;
QString format(const QString &text, bool formulas = false,
               const Columns &alignments = {}, int first = 0, int last = -1);
QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak = {});
}
