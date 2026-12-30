#include "editor/codescroll.h"
#include "editor/codesyntax.h"
#include "document/markdown.h"
#include "editor/overlay.h"
#include "editor/viewpoint.h"
#include <QPointer>
#include <QWheelEvent>
#include <QScopedValueRollback>
#include <QTextTable>

namespace {
constexpr int BarHeight = 14;

using CodeScrollBar = Rendering::OverlayWidget<QScrollBar, Rendering::Overlay::Layer::Scroll>;

void setClip(QTextBlock block, const QList<QTextLayout::FormatRange> &ranges,
             const QList<QTextOption::Tab> &tabs = {}) {
  auto bf = block.blockFormat();
  if ((bf.boolProperty(LayoutMeta::ScrollTabs) || !tabs.isEmpty()) &&
      bf.tabPositions() != tabs) {
    if (tabs.isEmpty()) {
      bf.clearProperty(LayoutMeta::ScrollTabs);
      bf.clearProperty(QTextFormat::TabPositions);
    } else {
      bf.setProperty(LayoutMeta::ScrollTabs, true);
      bf.setTabPositions(tabs);
    }
    QTextCursor(block).setBlockFormat(bf);
  }
  auto *layout = block.isValid() ? block.layout() : nullptr;
  if (!layout)
    return;
  const auto original = layout->formats();
  auto formats = original;
  formats.removeIf([](const auto &range) {
    return range.format.boolProperty(LayoutMeta::CodeDecoration);
  });
  formats.append(ranges);
  if (original == formats)
    return;
  layout->setFormats(formats);
  const_cast<QTextDocument *>(block.document())->markContentsDirty(block.position(), block.length());
}

// QTextLine::cursorToX walks the shaped prefix. Asking twice per hidden
// cluster makes one view update quadratic. Read pen positions together
// from this exact unwrapped line instead. Missing, ambiguous or reordered
// stops still need the layout's caret affinity (ligatures, bidi, tabs).
class LineStops final {
  const QTextLine &line;
  QVector<qreal> positions;
public:
  LineStops(const QTextLine &line, int end) : line(line), positions(end+1, -1) {
    const auto runs = line.glyphRuns(0,end,QTextLayout::RetrieveGlyphPositions |
                                         QTextLayout::RetrieveStringIndexes);
    for (const auto &run : runs) {
      const auto ids = run.stringIndexes();
      const auto points = run.positions();
      if (run.isRightToLeft() || ids.size()!=points.size()) {
        positions.clear();
        return;
      }
      for (qsizetype j=0; j<ids.size(); ++j) {
        const auto i = ids[j];
        if (i<0 || i>=end) continue;
        auto &x = positions[i];
        x = x == -1 ? points.at(j).x() : -2;
      }
    }
  }
  qreal at(int i) const {
    if (!positions.isEmpty() && i>=0 && i<positions.size() && positions.at(i)>=0)
      return positions.at(i);
    return line.cursorToX(i);
  }
};

// Collapse the off-screen runs in the display layout only. Qt still owns
// the text, selection, IME, hit testing and syntax colors for visible glyphs.
void clipLine(const QTextBlock &block, const QTextLayout &full, int offset, int width) {
  const auto line = full.lineAt(0);
  const int end = block.length() - 1;
  int first = line.xToCursor(offset);
  if (line.cursorToX(first) < offset && first < end)
    first = full.nextCursorPosition(first);
  // All lines share the same pixel window. Rounding the origin separately
  // to the next tab, CJK glyph or Latin letter makes columns wobble.
  const qreal inset = first < end ? qMax(0.0, line.cursorToX(first) - offset) : 0;
  int last = line.xToCursor(offset + width);
  if (last > first && line.cursorToX(last) > offset + width)
    last = full.previousCursorPosition(last);
  last = qMax(first, last);
  if (!first && last == end) {
    setClip(block, {});
    return;
  }
  const LineStops stops(line,end);
  // Qt expands tabs independently of glyph spacing. Give offscreen tabs
  // minimal stops and translate visible stops from the uncut line.
  QList<QTextOption::Tab> tabs;
  const auto content = block.text();
  if ((first || last < end) && content.contains('\t')) {
    qreal x = 0;
    for (int i = 0; i < end; ++i) {
      if (content.at(i) != '\t')
        continue;
      if (i < first)
        x = qMax(x + 1.0 / 64, i + 1 == first ? inset : 0.0);
      else if (i >= last)
        x = qMax(x, stops.at(last) - offset) + 1.0 / 64;
      else
        x = stops.at(i + 1) - offset;
      tabs.append(QTextOption::Tab(x, QTextOption::LeftTab));
    }
  }
  QList<QTextLayout::FormatRange> ranges;
  int clusterEnd = 0;
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto fragment = it.fragment();
    const int start = fragment.position() - block.position();
    const int stop = start + fragment.length();
    if (start >= first && stop <= last)
      continue;
    const auto text = fragment.text();
    const auto format = fragment.charFormat();
    const qreal padding = format.fontLetterSpacingType() == QFont::AbsoluteSpacing
                              ? format.fontLetterSpacing() : 0;
    // Script runs may split a grapheme. Its inset belongs to the whole
    // cluster and must not be applied to a combining mark a second time.
    for (int i = qMax(start, clusterEnd); i < stop;) {
      if (i >= first && i < last) {
        i = last;
        continue;
      }
      clusterEnd = qMax(i + 1, full.nextCursorPosition(i));
      const int count = clusterEnd - i;
      // Fallback fonts (especially emoji) need the shaped cluster advance
      // without the extra cell padding.
      const auto ch = text.at(i - start);
      // Use the actual shaped advance even for ASCII. A generic fixed
      // face can resolve differently in QFontMetrics and the text layout.
      qreal advance = stops.at(clusterEnd) - stops.at(i) - padding;
      // Leave the visible tail of the clipped cluster as transparent space.
      // Tabs use their explicit stop above instead of font letter spacing.
      if (i + count == first && ch != '\t')
        advance -= inset;
      if (!ranges.isEmpty() && ranges.last().start + ranges.last().length == i &&
          ranges.last().format.fontLetterSpacing() == -advance) {
        ranges.last().length += count;
        i += count;
        continue;
      }
      QTextCharFormat hidden;
      hidden.setProperty(LayoutMeta::CodeDecoration, true);
      hidden.setForeground(Qt::transparent);
      hidden.setFontLetterSpacingType(QFont::AbsoluteSpacing);
      hidden.setFontLetterSpacing(-advance);
      ranges.append({i, count, hidden});
      i += count;
    }
  }
  setClip(block, ranges, tabs);
}
}

CodeScroll::CodeScroll(Rendering::BodyEdit *view, bool &automaticLayout) : page(view), automatic(automaticLayout) {
  connect(page->verticalScrollBar(), &QScrollBar::valueChanged, this, &CodeScroll::place);
  connect(page->horizontalScrollBar(), &QScrollBar::valueChanged, this, &CodeScroll::place);
  connect(page, &QTextEdit::cursorPositionChanged, this, &CodeScroll::followCursor);
}

void CodeScroll::reset() {
  for (auto &run : runs)
    delete run.bar;
  runs.clear();
  windowed = windowScroll = false;
  pendingFollow = false;
  pendingRetire = false;
}

bool CodeScroll::scrollAt(const QWheelEvent &event) {
  if (updating || runs.isEmpty() || event.modifiers().testFlag(Qt::ControlModifier))
    return false;
  const bool pixels = !event.pixelDelta().isNull();
  const auto delta = pixels ? event.pixelDelta() : event.angleDelta();
  const int dx = event.modifiers().testFlag(Qt::ShiftModifier) && !delta.x()
                     ? delta.y() : delta.x();
  if (!dx || qAbs(dx) < qAbs(delta.y()))
    return false;

  // The bar can be below the viewport. Use its horizontal extent and
  // the entire run's height, including the blank part of short lines.
  const auto pos = event.position().toPoint();
  for (auto &run : runs) {
    if (!run.bar) continue;
    const auto rect = run.bar->geometry();
    if (pos.x() < rect.left() || pos.x() > rect.right() || pos.y() > rect.bottom())
      continue;
    const auto first = run.lines.first().resolve(page->document());
    if (!first.isValid() || !run.lines.last().resolve(page->document()).isValid())
      continue;
    const auto box = page->document()->documentLayout()->blockBoundingRect(first);
    if (pos.y() + page->verticalScrollBar()->value() < box.top())
      continue;
    // Qt already applies the system's natural scrolling preference.
    if (pixels || event.phase() == Qt::ScrollBegin || run.wheelRemainder * dx < 0)
      run.wheelRemainder = 0;
    run.wheelRemainder += pixels ? qreal(dx)
        : dx / 120.0 * QApplication::wheelScrollLines() * run.bar->singleStep();
    const int step = int(run.wheelRemainder);
    run.wheelRemainder -= step;
    page->viewpoint().scrollCode(run.bar, run.bar->value() - step);
    return true;
  }
  return false;
}

void CodeScroll::place() {
  if (updating)
    return;
  const auto *layout = page->document()->documentLayout();
  for (const auto &run : runs) {
    const auto block = run.lines.last().resolve(page->document());
    if (!block.isValid() || !run.bar) continue;
    const auto box = layout->blockBoundingRect(block);
    if (box.isEmpty() || !block.layout()->lineCount()) {
      run.bar->hide();
      continue;
    }
    const int x = qRound(box.left() + block.layout()->lineAt(0).x()) -
                  page->horizontalScrollBar()->value();
    // The native block box stops at the last glyph. Place the track
    // below the same grid cell used by the caret and the background.
    const int pitch = page->viewpoint().rowStep(block);
    const qreal bottom = pitch > 0 ? box.top() + pitch * block.layout()->lineCount() : box.bottom();
    const int y = run.continues ? page->viewport()->height()
                                : qRound(bottom) - page->verticalScrollBar()->value();
    run.bar->setGeometry(x, y, run.width, BarHeight);
    run.bar->setVisible(run.bar->geometry().intersects(page->viewport()->rect()));
  }
}

void CodeScroll::display(const Run &run) {
  // Setting tab stops can synchronously change the cursor, viewport and
  // scrollbar. Do not replace the active run in the middle of clipping it.
  const bool rebuilding = updating;
  QScopedValueRollback<bool> rendering(updating, true);
  QScopedValueRollback<bool> guard(automatic, true);
  if (windowed) {
    if (!run.lines.isEmpty() && run.lines.first().row >= 0) {
      const auto span = fences.span(run.lines.first().row);
      if (span.valid()) fences.setOffset(span.first, run.bar->value());
    }
    if (refreshWindow) refreshWindow();
    return;
  }
  const int offset = run.bar->value();
  QTextCursor batch(page->document());
  batch.beginEditBlock();
  for (const auto &line : run.lines) {
    if (!line.block.isValid() || !line.full->lineCount())
      continue;
    const auto full = line.full->lineAt(0);
    if (full.textLength() != line.block.length() - 1)
      continue;
    clipLine(line.block, *line.full, offset, run.width);
  }
  batch.endEditBlock();
  // Changing the clipped spans discards Qt's line positions, including
  // our fixed baselines. A rebuild aligns them in stabilizeBodyLines.
  // A track movement has no later layout pass, so finish the visible
  // rows here before either the caret or the painter sees them.
  if (!rebuilding) {
    const auto visible = page->viewpoint().visibleBlocks();
    const auto *layout = page->document()->documentLayout();
    for (const auto &line : run.lines) {
      if (!line.block.isValid() || !visible.contains(line.block.blockNumber())) continue;
      layout->blockBoundingRect(line.block);
      Rendering::alignGrid(line.block);
    }
  }
  page->viewport()->update();
}

void CodeScroll::followCursor() {
  if (updating || runs.isEmpty())
    return;
  const auto c = page->textCursor();
  for (const auto &run : runs)
    for (const auto &line : run.lines) {
      if (!run.bar || c.block() != line.resolve(page->document()) || !line.full->lineCount())
        continue;
      const auto full = line.full->lineAt(0);
      if (c.positionInBlock() > full.textLength() || line.revision != c.block().revision()) {
        pendingFollow = true;
        return;
      }
      // clipLine hides partial clusters. Keep the whole character at the
      // insertion point visible, even when the caret was previously narrow.
      const int pos = c.positionInBlock();
      const int left = qFloor(full.cursorToX(pos));
      const int right = c.atBlockEnd() ? left + 1
          : qCeil(full.cursorToX(line.full->nextCursorPosition(pos)));
      if (left < run.bar->value())
        page->viewpoint().scrollCode(run.bar, left);
      else if (right > run.bar->value() + run.width)
        page->viewpoint().scrollCode(run.bar, qMin(left, right - run.width));
      return;
    }
}

namespace {
// Use Qt's existing layout when the complete line is already visible.
// Clipped/tab-adjusted lines must still be measured without decorations.
bool fitsLine(const QTextBlock &b, int width) {
  const auto *layout = b.layout();
  if (layout->lineCount() != 1 ||
      b.blockFormat().boolProperty(LayoutMeta::ScrollTabs))
    return false;
  for (const auto &r : layout->formats())
    if (!r.format.boolProperty(CodeSyntax::SyntaxInk))
      return false;
  const auto line = layout->lineAt(0);
  return line.textLength() == b.length() - 1 && line.horizontalAdvance() <= width;
}
}

bool CodeScroll::fitsWithoutScroll(const QTextBlock &block) const {
  if (!runs.isEmpty() || !block.isValid() || !Markdown::verbatim(block))
    return false;
  page->document()->documentLayout()->blockBoundingRect(block);
  return block.layout()->lineCount() == 1 &&
         fitsLine(block, qFloor(block.layout()->lineAt(0).width()) - 2);
}

QScrollBar *CodeScroll::makeBar() {
  auto *bar = new CodeScrollBar(Qt::Horizontal, page->viewport());
  bar->setObjectName("codeScrollBar");
  bar->setFocusPolicy(Qt::NoFocus);
  // A child of the text viewport otherwise inherits its I-beam cursor.
  bar->setCursor(Qt::ArrowCursor);
  bar->setAttribute(Qt::WA_Hover);
#ifdef Q_OS_WIN
  bar->setStyleSheet(
      "QScrollBar:horizontal { background: palette(alternate-base); margin: 0; }"
      "QScrollBar::handle:horizontal { background: palette(mid); min-width: 24px; border-radius: 4px; margin: 2px 0; }"
      "QScrollBar::handle:horizontal:hover { background: palette(highlight); }"
      "QScrollBar::handle:horizontal:pressed { background: palette(dark); }"
      "QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal { width: 0; }"
      "QScrollBar::add-page:horizontal, QScrollBar::sub-page:horizontal { background: transparent; }");
#endif
  bar->setSingleStep(24);
  connect(bar, &QScrollBar::valueChanged, this, [this, bar] {
    if (!updating)
      for (const auto &run : runs)
        if (run.bar == bar) {
          display(run);
          break;
        }
  });
  return bar;
}

void CodeScroll::setBar(Run &run, int longest) {
  if (!run.bar)
    run.bar = makeBar();
  page->viewpoint().sizeCodeTrack(run.bar, run.width, longest - run.width + 1);
}

void CodeScroll::rebuild(bool enabled) {
  if (windowed) reset();
  if (updating || (!enabled && runs.isEmpty()))
    return;
  updating = true;
  auto *doc = page->document();
  auto *layout = doc->documentLayout();
  auto previous = std::exchange(runs, {});
  QSet<int> ends;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (!Markdown::verbatim(b))
      continue;
    if (!enabled) {
      setClip(b, {});
      continue;
    }
    layout->blockBoundingRect(b);
    if (!b.layout()->lineCount())
      continue;
    const int width = qMax(1, qFloor(b.layout()->lineAt(0).width()) - 2);
    if (previous.isEmpty()) {
      auto last = b;
      bool fits = true;
      for (;;) {
        layout->blockBoundingRect(last);
        if (!fitsLine(last, width)) {
          fits = false;
          break;
        }
        if (!Markdown::sameVerbatim(last, last.next()))
          break;
        last = last.next();
      }
      if (fits) {
        b = last;
        continue;
      }
    }
    Run run{{}, nullptr, width};
    int longest = 0;
    do {
      auto full = std::make_shared<QTextLayout>(b);
      auto opt = doc->defaultTextOption();
      if (const auto step = b.blockFormat().doubleProperty(LayoutMeta::TabGrid); step > 0)
        opt.setTabStopDistance(step);
      opt.setWrapMode(QTextOption::NoWrap);
      opt.setAlignment(Qt::AlignLeft);
      full->setCacheEnabled(true);
      full->setTextOption(opt);
      full->beginLayout();
      auto line = full->createLine();
      if (line.isValid()) {
        line.setNumColumns(b.length());
        longest = qMax(longest, qCeil(line.horizontalAdvance()));
      }
      full->endLayout();
      run.lines.append({b, full, b.revision()});
      if (!Markdown::sameVerbatim(b, b.next()))
        break;
      b = b.next();
    } while (b.isValid());
    if (longest <= width) {
      for (auto &line : run.lines)
        setClip(line.block, {});
      continue;
    }
    for (auto &old : previous)
      if (old.bar && old.lines.first().block == run.lines.first().block) {
        run.bar = std::exchange(old.bar, nullptr);
        break;
      }
    setBar(run, longest);
    ends.insert(b.blockNumber());
    runs.append(run);
    display(run);
  }
  for (const auto &old : previous)
    delete old.bar;
  QTextCursor edit(doc);
  edit.beginEditBlock();
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    auto f = b.blockFormat();
    const bool reserve = ends.contains(b.blockNumber());
    if (reserve == f.hasProperty(LayoutMeta::ScrollGap))
      continue;
    // Reserve the scrollbar below the last code row, independently of
    // the percentage used to lay out the code itself.
    if (reserve) {
      f.setProperty(LayoutMeta::ScrollGap, BarHeight);
      f.setBottomMargin(f.bottomMargin() + BarHeight);
    } else {
      f.setBottomMargin(qMax(0.0, f.bottomMargin() - f.intProperty(LayoutMeta::ScrollGap)));
      f.clearProperty(LayoutMeta::ScrollGap);
    }
    edit.setPosition(b.position());
    edit.setBlockFormat(f);
  }
  edit.endEditBlock();
  updating = false;
  if (std::exchange(pendingFollow, false))
    followCursor();
  place();
}

void CodeScroll::beginWindow(bool scroll) {
  if (windowed && windowScroll == scroll)
    return;
  reset();
  windowed = true;
  windowScroll = scroll;
  projectedCount = page->document()->blockCount();
}

void CodeScroll::changedWindow(int position, int added) {
  if (!windowScroll) return;
  const auto *doc = page->document();
  const int count = doc->blockCount();
  const int delta = count-std::exchange(projectedCount, count);
  if (!delta || runs.isEmpty()) return;
  const auto first = doc->findBlock(position);
  const auto last = doc->findBlock(qMin(position+added, doc->characterCount()-1));
  const int a = first.blockNumber(), z = last.blockNumber()+1-delta;
  // Only window-resident shapes participate. Never resolve a pre-splice
  // block in the new document, even during a synchronous Qt callback.
  QScopedValueRollback<bool> guard(updating, true);
  for (auto &run : runs) {
    run.lines.removeIf([&](const Line &line) {
      return !first.isValid() || !last.isValid() || z <= a || (line.row >= a && line.row < z);
    });
    for (auto &line : run.lines)
      if (line.row >= z) line.row += delta;
  }
  runs.removeIf([](const Run &run) {
    if (!run.lines.isEmpty()) return false;
    if (run.bar) {
      run.bar->hide();
      run.bar->deleteLater();
    }
    return true;
  });
}

namespace {
// The source rank is a logical identifier. The uncut shape must not
// refer to a leaf's temporary QTextDocument after Viewpoint evicts that leaf.
std::shared_ptr<QTextLayout> shapeRow(const QTextBlock &b) {
  auto *doc = b.document();
  auto full = std::make_shared<QTextLayout>(b.text(), doc->defaultFont(), doc->documentLayout()->paintDevice());
  QList<QTextLayout::FormatRange> formats;
  for (auto it = b.begin(); !it.atEnd(); ++it) {
    const auto frag = it.fragment();
    formats.append({frag.position()-b.position(), frag.length(), frag.charFormat()});
  }
  full->setFormats(formats);
  auto opt = doc->defaultTextOption();
  if (const auto step = b.blockFormat().doubleProperty(LayoutMeta::TabGrid); step > 0)
    opt.setTabStopDistance(step);
  opt.setWrapMode(QTextOption::NoWrap);
  opt.setAlignment(Qt::AlignLeft);
  // Clipping reads advances, visual cursor positions and glyph runs
  // from this one uncut line. Retain its shaping until the row retires.
  full->setCacheEnabled(true);
  full->setTextOption(opt);
  full->beginLayout();
  auto line = full->createLine();
  if (line.isValid()) line.setNumColumns(b.length());
  full->endLayout();
  return full;
}
}

std::function<bool()> CodeScroll::reusable(int first, int end, double factor) {
  if (!windowed || !windowScroll || first >= end || !(factor > 0)) return {};
  const auto s = fences.span(first);
  if (s.first != first || s.end != end) return {};
  for (const auto &run : runs) {
    if (!run.bar || run.lines.size() != end - first || run.lines.first().row != first ||
        run.lines.last().row + 1 != end || run.continues)
      continue;
    const int offset = run.bar->value();
    const auto shapes = run.lines;
    const int width = run.width, longest = run.longest;
    if (offset != fences.offset(first)) continue;
    return [this, life = QPointer<CodeScroll>(this), first, end, offset, shapes, width, longest, factor]() {
      if (!life || !windowed || !windowScroll || updating || offset != fences.offset(first)) return false;
      const auto span = fences.span(first);
      if (span.first != first || span.end != end) return false;
      for (auto &run : runs) {
        if (!run.bar || run.bar->value() != offset || run.lines.size() != end - first ||
            run.lines.first().row != first || run.lines.last().row + 1 != end || run.continues)
          continue;
        QScopedValueRollback<bool> guard(updating, true);
        run.lines = shapes;
        run.width = width;
        run.longest = longest;
        for (const auto &line : shapes) {
          const int advance = line.full->lineCount() ? qCeil(line.full->lineAt(0).horizontalAdvance()) : 0;
          fences.measure(line.row, advance / factor);
        }
        setBar(run, longest);
        return true;
      }
      return false;
    };
  }
  return {};
}

void CodeScroll::project(QTextDocument &copy, int first, int end, int side, int gutter,
                         bool overflow, bool shaded, int gap) {
  if (!windowed || first >= end) return;
  QScopedValueRollback<bool> guard(updating, true);
  const auto fill = shaded ? QBrush(QColor("#edf1f6")) : QBrush();
  auto source = page->document()->findBlockByNumber(first);
  auto block = copy.begin();
  while (block.isValid() && source.isValid() && first+block.blockNumber() < end) {
    if (!Markdown::verbatim(block)) {
      source = source.next();
      block = block.next();
      continue;
    }
    const auto head = block;
    const auto start = source;
    const bool fromPrevious = Markdown::sameVerbatim(source.previous(), source);
    const auto initial = block.blockFormat();
    auto *table = QTextCursor(block).currentTable();
    const qreal available = table ? Rendering::TableGeometry::cellWidth(table, block.position(), copy.textWidth())
                                  : copy.textWidth();
    // A wide centered/right-aligned table can extend the page canvas
    // to the left. Outside cells this is an inset, not extra code width.
    const int inset = table ? 0 : qMax(0, qFloor(available-page->viewport()->width()));
    const auto [left, right] = Rendering::PageColumn{side, inset}.margins(initial, table, gutter);
    const int width = qMax(1, qFloor(available - left - right - initial.textIndent())-2);
    QList<Line> lines;
    int longest = 0;
    const qreal scale = qMax(0.01, ZoomMeta::factor(&copy));
    do {
      if (windowScroll || overflow) {
        auto full = shapeRow(block);
        const int advance = full->lineCount() ? qCeil(full->lineAt(0).horizontalAdvance()) : 0;
        longest = qMax(longest, advance);
        if (windowScroll) fences.measure(source.blockNumber(), advance/scale);
        lines.append({{}, std::move(full), source.revision(), source.blockNumber()});
      }
      source = source.next();
      block = block.next();
    } while (block.isValid() && first+block.blockNumber() < end &&
             Markdown::sameVerbatim(block.previous(), block));
    const bool continues = source.isValid() && Markdown::sameVerbatim(source.previous(), source);
    const auto span = fences.span(start.blockNumber());
    int syntaxState = fences.incomingState(span, start);
    int offset = 0;
    bool bar = false;
    if (windowScroll) {
      // Only resident runs are held. A fence crossing a band boundary shares
      // its offset and the widest measured line with both neighbouring bands.
      const int a = start.blockNumber(), z = a + lines.size();
      const int key = span.first;
      if (span.valid()) longest = qMax(longest, qRound(fences.width(span)*scale));
      auto it = std::find_if(runs.begin(), runs.end(), [&](const Run &run) {
        if (run.lines.isEmpty()) return false;
        const int lo = run.lines.first().row, hi = run.lines.last().row+1;
        if (key >= 0) return lo >= key && lo < span.end;
        return (lo < z && hi > a) || (fromPrevious && hi == a) || (continues && lo == z);
      });
      if (it == runs.end()) {
        runs.append({{}, nullptr, width});
        it = runs.end()-1;
      }
      auto &run = *it;
      run.width = width;
      run.lines.removeIf([&](const Line &line) {
        const int n = line.row;
        return (n >= a && n < z) || (!fromPrevious && n < a) || (!continues && n >= z);
      });
      auto at = std::lower_bound(run.lines.begin(), run.lines.end(), a,
              [](const Line &line, int n) { return line.row < n; });
      int index = int(at - run.lines.begin());
      for (const auto &line : std::as_const(lines)) run.lines.insert(index++, line);
      if (index == run.lines.size()) run.continues = continues;
      if (span.valid() || (!fromPrevious && !continues)) run.longest = 0;
      run.longest = qMax(longest, run.longest);
      bar = run.longest > width;
      if (bar) {
        const bool fresh = !run.bar;
        setBar(run, run.longest);
        if (fresh && span.valid()) page->viewpoint().scrollCode(run.bar, fences.offset(key));
        offset = run.bar->value();
      } else if (run.bar) {
        delete std::exchange(run.bar, nullptr);
      }
    }
    int index = 0;
    auto logical = start;
    for (auto b = head; b.isValid() && b != block; b = b.next(), logical = logical.next(), ++index) {
      auto f = b.blockFormat();
      f.setBackground(Markdown::sourceLine(b) ? QBrush(QColor("#edf1f6")) : fill);
      f.setNonBreakableLines(overflow);
      f.setLeftMargin(left);
      f.setRightMargin(overflow && longest > width && !table ? 0 : right);
      if (f.boolProperty(LayoutMeta::ScrollTabs)) {
        f.clearProperty(LayoutMeta::ScrollTabs);
        f.clearProperty(QTextFormat::TabPositions);
      }
      const bool reserve = bar && b.next() == block && !continues;
      const int extra = reserve ? BarHeight : 0;
      if (!table) {
        f.setTopMargin(b == head && !fromPrevious ? gap : 0);
        f.setBottomMargin((b.next() == block && !continues ? gap : 0) + extra);
      } else {
        f.setBottomMargin(qMax(0., f.bottomMargin()-f.intProperty(LayoutMeta::ScrollGap)) + extra);
      }
      if (reserve) f.setProperty(LayoutMeta::ScrollGap, BarHeight);
      else f.clearProperty(LayoutMeta::ScrollGap);
      if (f != b.blockFormat()) QTextCursor(b).setBlockFormat(f);
      // Syntax colors belong to this projection only. The rank prefix
      // supplies any multiline comment opened outside the resident band.
      auto ink = fences.ink(logical, syntaxState);
      if (!ink.isEmpty()) {
        ink.append(b.layout()->formats());
        b.layout()->setFormats(ink);
      }
      if (bar && lines[index].full->lineCount())
        clipLine(b, *lines[index].full, offset, width);
    }
  }
}

void CodeScroll::retainWindow(int first, int end) {
  if (!windowScroll) return;
  // A bar's own valueChanged can synchronously reproject the viewport.
  // Never destroy the sender in its callback. Paint will finish that pass.
  pendingRetire = updating;
  if (updating || runs.isEmpty()) return;
  QScopedValueRollback<bool> guard(updating, true);
  for (auto &run : runs) {
    run.lines.removeIf([&](const Line &line) {
      return line.row < first || line.row >= end || !Markdown::verbatim(line.resolve(page->document()));
    });
    if (!run.lines.isEmpty()) {
      const auto last = run.lines.last().resolve(page->document());
      run.continues = Markdown::sameVerbatim(last, last.next());
    }
  }
  runs.removeIf([](const Run &run) {
    if (!run.lines.isEmpty()) return false;
    delete run.bar;
    return true;
  });
}

void CodeScroll::finishWindow(int first, int end) {
  if (!windowed || updating) return;
  if (pendingRetire) retainWindow(first, end);
  if (std::exchange(pendingFollow, false)) followCursor();
  place();
}
