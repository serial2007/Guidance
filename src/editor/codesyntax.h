#pragma once

#include <QStringView>
#include <QTextBlock>
#include <QTextLayout>
#include <QTextCursor>
#include <QTimer>
#include <memory>
#include <functional>

namespace CodeSyntax {
inline constexpr int LexerLimit = 65536;
inline constexpr int SyntaxInk = QTextFormat::UserProperty + 117;
// A native language uses the low bit of its state for the continuation
// of a comment. Compose lines in reading order, including across edits.
struct NativeTransition {
  quint8 normal = 0, continued = 1;
  constexpr int apply(int state) const {
    return (state & ~1) | ((state & 1) ? continued : normal);
  }
  constexpr NativeTransition operator+(NativeTransition next) const {
    return {quint8(next.apply(normal)), quint8(next.apply(continued))};
  }
};
static_assert((NativeTransition{1,1}+NativeTransition{0,0}).apply(200) == 200);
static_assert((NativeTransition{0,0}+NativeTransition{1,1}).apply(501) == 501);

class NativeLexer {
  class Scanner;
  std::unique_ptr<Scanner> scanner;
  Scanner &instance();
public:
  NativeLexer();
  ~NativeLexer();
  int initial(const QString &language);
  NativeTransition transition(const QString &text, int base);
  QList<QTextLayout::FormatRange> ink(const QString &text, int &state);
};

// Windowed projections recover their input state from FenceIndex. Only
// the native, non-windowed layout needs a sequential background scanner.
class LongFences {
  struct Run {
    QTextCursor first, last, next, through;
    QString language;
  };
  NativeLexer lexer;
  QList<Run> runs;
  QTextCursor dirtyFirst, dirtyLast;
  QTimer timer;
  void paintSlice();
public:
  LongFences();
  ~LongFences();
  std::function<bool()> windowed;
  std::function<void(int, int)> refreshRows;
  void reset();
  void add(const QTextBlock &first, const QTextBlock &last);
  bool changed(QTextDocument *doc, int pos, int added);
  void discard(int first, int end);
  static void clear(QTextBlock block);
};
QStringList languages();
QString languageKey(QStringView name);
bool supportsFence(QStringView opener);
// One color per UTF-16 unit, or an empty vector for the native fallback.
QVector<QColor> colors(const QString &language, const QString &code);
// Return -1 to let the original Markdown highlighter handle this line.
// -3 stays in a native fence, -2 continues the previous block,
// -1 starts without predecessor state.
// A nonnegative restartFrom names the opener of the first projected row.
int highlight(QTextBlock block, const QString &text, const QTextCharFormat &base,
              QList<QTextLayout::FormatRange> &ranges, int restartFrom = -2);
}
