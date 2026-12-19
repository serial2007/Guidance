#pragma once

#include <QTextBlock>
#include <QTextLayout>
#include <QTextCursor>
#include <QTimer>
#include <memory>

namespace CodeSyntax {
inline constexpr int LexerLimit = 65536;
inline constexpr int SyntaxInk = QTextFormat::UserProperty + 117;
// Fences beyond the lexer limit keep their native multiline state on each
// block. Only layout colors change, never the text or its undo history.
class LongFences {
  struct Run {
    QTextCursor first, last, next, through;
    QString language;
  };
  class Scanner;
  std::unique_ptr<Scanner> scanner;
  QList<Run> runs;
  QTimer timer;
  void paintSlice();
public:
  LongFences();
  ~LongFences();
  void reset();
  void add(const QTextBlock &first, const QTextBlock &last);
  bool changed(QTextDocument *doc, int pos, int added);
  static void clear(QTextBlock block);
};
QStringList languages();
// One color per UTF-16 unit, or an empty vector for the native fallback.
QVector<QColor> colors(const QString &language, const QString &code);
// Return -1 to let the original Markdown highlighter handle this line.
int highlight(QTextBlock block, const QString &text, const QTextCharFormat &base,
              QList<QTextLayout::FormatRange> &ranges);
}
