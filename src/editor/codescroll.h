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
    // Projected lines keep only their rank. Qt can recycle a deleted
    // QTextBlock's internal slot before isValid() is observed.
    int row = -1;
    QTextBlock resolve(const QTextDocument *doc) const {
      return row < 0 ? block : doc->findBlockByNumber(row);
    }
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
  int projectedCount = 0;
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
  void changedWindow(int position, int added);
  void project(QTextDocument &copy, int first, int end, int side, int gutter,
               bool overflow, bool shaded, int gap);
  // Retain only complete visible fences. Restoring a shaped run also
  // restores its logical advances and scroll track, never a pixel image.
  std::function<bool()> reusable(int first, int end, double factor);
  void retainWindow(int first, int end);
  void finishWindow(int first, int end);
};
