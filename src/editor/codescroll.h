#pragma once
#include "editor/fenceindex.h"
#include "editor/cursorhost.h"
#include <QScrollBar>
#include <QTextBlock>
#include <QTextEdit>
#include <memory>
#include <functional>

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
    bool continues = false;
    int longest = 0;
  };
  Rendering::BodyEdit *page;
  QList<Run> runs;
  bool updating = false;
  bool windowed = false;
  bool windowScroll = false;
  QScrollBar *makeBar();
  void setBar(Run &run, int longest);
  bool pendingFollow = false;
  bool pendingRetire = false;
  bool &automatic;
  void display(const Run &run);
  void place();
  void followCursor();

public:
  CodeSyntax::FenceIndex fences;
  CodeScroll(Rendering::BodyEdit *page, bool &automatic);
  void reset();
  bool scrollAt(const QWheelEvent &event);
  bool fitsWithoutScroll(const QTextBlock &block) const;
  void rebuild(bool enabled);
  // The page owns the active Viewpoint. Reproject only its resident bands.
  std::function<void()> refreshWindow;
  void beginWindow(bool scroll);
  void project(QTextDocument &copy, int first, int end, int side, int gutter,
               bool overflow, bool shaded, int gap);
  void retainWindow(int first, int end);
  void finishWindow(int first, int end);
};
