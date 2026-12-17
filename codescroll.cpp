#include "codescroll.h"
#include "markdown.h"

namespace {
constexpr int BarHeight = 14;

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

// Collapse the off-screen runs in the display layout only. Qt still owns
// the text, selection, IME, hit testing and syntax colors for visible glyphs.
void clipLine(const QTextBlock &block, const QTextLayout &full, int offset, int width) {
  const auto line = full.lineAt(0);
  const int end = block.length() - 1;
  int first = line.xToCursor(offset);
  if (line.cursorToX(first) < offset && first < end)
    first = full.nextCursorPosition(first);
  int last = line.xToCursor(line.cursorToX(first) + width);
  if (last > first && line.cursorToX(last) - line.cursorToX(first) > width)
    last = full.previousCursorPosition(last);
  // Qt expands tabs independently of glyph spacing. Give offscreen tabs
  // minimal stops and translate visible stops from the uncut line.
  QList<QTextOption::Tab> tabs;
  const auto content = block.text();
  if ((first || last < end) && content.contains('\t')) {
    const auto origin = line.cursorToX(first);
    qreal x = 0;
    for (int i = 0; i < end; ++i) {
      if (content.at(i) != '\t')
        continue;
      if (i < first)
        x += 1.0 / 64;
      else if (i >= last)
        x = qMax(x, line.cursorToX(last) - origin) + 1.0 / 64;
      else
        x = line.cursorToX(i + 1) - origin;
      tabs.append(QTextOption::Tab(x, QTextOption::LeftTab));
    }
  }
  QList<QTextLayout::FormatRange> ranges;
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto fragment = it.fragment();
    const int start = fragment.position() - block.position();
    const int stop = start + fragment.length();
    if (start >= first && stop <= last)
      continue;
    QFont font = fragment.charFormat().font().resolve(block.document()->defaultFont());
    font.setLetterSpacing(QFont::AbsoluteSpacing, 0);
    const QFontMetricsF metrics(font);
    const auto text = fragment.text();
    for (int i = start; i < stop;) {
      if (i >= first && i < last) {
        i = last;
        continue;
      }
      const int next = qMin(stop, full.nextCursorPosition(i));
      const int count = qMax(1, next - i);
      // Fallback fonts (especially emoji) need the shaped cluster advance
      // without the extra cell padding.
      const auto advance = count == 1 && text.at(i - start).unicode() < 128
          ? metrics.horizontalAdvance(text.at(i - start))
          : line.cursorToX(i + count) - line.cursorToX(i) -
                (fragment.charFormat().fontLetterSpacingType() == QFont::AbsoluteSpacing
                     ? fragment.charFormat().fontLetterSpacing() : 0.0);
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

CodeScroll::CodeScroll(QTextEdit *view, bool &automaticLayout) : page(view), automatic(automaticLayout) {
  connect(page->verticalScrollBar(), &QScrollBar::valueChanged, this, &CodeScroll::place);
  connect(page->horizontalScrollBar(), &QScrollBar::valueChanged, this, &CodeScroll::place);
  connect(page, &QTextEdit::cursorPositionChanged, this, &CodeScroll::followCursor);
}

void CodeScroll::reset() {
  for (auto &run : runs)
    delete run.bar;
  runs.clear();
  pendingFollow = false;
}

void CodeScroll::place() {
  if (updating)
    return;
  const auto *layout = page->document()->documentLayout();
  for (const auto &run : runs) {
    const auto block = run.lines.last().block;
    if (!block.isValid())
      continue;
    const auto box = layout->blockBoundingRect(block);
    if (!block.layout()->lineCount())
      continue;
    const int x = qRound(box.left() + block.layout()->lineAt(0).x()) -
                  page->horizontalScrollBar()->value();
    const int y = qRound(box.bottom()) - page->verticalScrollBar()->value();
    run.bar->setGeometry(x, y, run.width, BarHeight);
    run.bar->setVisible(run.bar->geometry().intersects(page->viewport()->rect()));
  }
}

void CodeScroll::display(const Run &run) {
  // Setting tab stops can synchronously change the cursor, viewport and
  // scrollbar. Do not replace the active run in the middle of clipping it.
  QScopedValueRollback<bool> rendering(updating, true);
  QScopedValueRollback<bool> guard(automatic, true);
  for (const auto &line : run.lines) {
    if (!line.block.isValid() || !line.full->lineCount())
      continue;
    const auto full = line.full->lineAt(0);
    if (full.textLength() != line.block.length() - 1)
      continue;
    clipLine(line.block, *line.full, run.bar->value(), run.width);
  }
  page->viewport()->update();
}

void CodeScroll::followCursor() {
  if (updating || runs.isEmpty())
    return;
  const auto c = page->textCursor();
  for (const auto &run : runs)
    for (const auto &line : run.lines) {
      if (c.block() != line.block || !line.full->lineCount())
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
        run.bar->setValue(left);
      else if (right > run.bar->value() + run.width)
        run.bar->setValue(qMin(left, right - run.width));
      return;
    }
}

namespace {
// Use Qt's existing layout when the complete line is already visible.
// Clipped/tab-adjusted lines must still be measured without decorations.
bool fitsLine(const QTextBlock &b, int width) {
  const auto *layout = b.layout();
  if (layout->lineCount() != 1 || !layout->formats().isEmpty() ||
      b.blockFormat().boolProperty(LayoutMeta::ScrollTabs))
    return false;
  const auto line = layout->lineAt(0);
  return line.textLength() == b.length() - 1 && line.horizontalAdvance() <= width;
}
}

bool CodeScroll::fitsWithoutScroll(const QTextBlock &block) const {
  if (!runs.isEmpty() || !block.isValid() || !Markdown::code(block))
    return false;
  page->document()->documentLayout()->blockBoundingRect(block);
  return block.layout()->lineCount() == 1 &&
         fitsLine(block, qFloor(block.layout()->lineAt(0).width()) - 2);
}

void CodeScroll::rebuild(bool enabled) {
  if (updating || (!enabled && runs.isEmpty()))
    return;
  updating = true;
  auto *doc = page->document();
  auto *layout = doc->documentLayout();
  auto previous = std::exchange(runs, {});
  QSet<int> ends;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (!Markdown::code(b))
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
        if (!Markdown::sameCodeBlock(last, last.next()))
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
      opt.setWrapMode(QTextOption::NoWrap);
      opt.setAlignment(Qt::AlignLeft);
      full->setTextOption(opt);
      full->beginLayout();
      auto line = full->createLine();
      if (line.isValid()) {
        line.setNumColumns(b.length());
        longest = qMax(longest, qCeil(line.horizontalAdvance()));
      }
      full->endLayout();
      run.lines.append({b, full, b.revision()});
      if (!Markdown::sameCodeBlock(b, b.next()))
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
    if (!run.bar) {
      auto *bar = new QScrollBar(Qt::Horizontal, page->viewport());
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
      run.bar = bar;
    }
    run.bar->setPageStep(width);
    run.bar->setRange(0, longest - width + 1);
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
    if (reserve == f.boolProperty(LayoutMeta::ScrollGap))
      continue;
    if (reserve) {
      f.setProperty(LayoutMeta::ScrollGap, true);
      f.setLineHeight(BarHeight, QTextBlockFormat::LineDistanceHeight);
    } else {
      f.clearProperty(LayoutMeta::ScrollGap);
      f.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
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
