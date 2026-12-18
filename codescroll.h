#pragma once
#include <QScrollBar>
#include <QTextBlock>
#include <QTextEdit>
#include <memory>

// Scroll positions and clipping belong to the viewport, never the text.
class CodeScroll : public QObject {
  struct Line {
    QTextBlock block;
    std::shared_ptr<QTextLayout> full;
    int revision;
  };
  struct Run {
    QList<Line> lines;
    QScrollBar *bar;
    int width;
    qreal wheelRemainder = 0;
  };
  QTextEdit *page;
  QList<Run> runs;
  bool updating = false;
  bool pendingFollow = false;
  bool &automatic;
  void display(const Run &run);
  void place();
  void followCursor();

public:
  CodeScroll(QTextEdit *page, bool &automatic);
  void reset();
  bool scrollAt(const QWheelEvent &event);
  bool fitsWithoutScroll(const QTextBlock &block) const;
  void rebuild(bool enabled);
};
