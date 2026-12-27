#include "tests/probe.h"
#include <QtTest/QTest>

namespace link_underline_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  NotebookWindow window(root.path());
  if (!window.start()) return 1;
  window.resize(1260, 760);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!editor || !page) qFatal("editor controls");
  const QString text = QStringLiteral(
      "| 章节 | 课件 | 作业与解答 |\n|---|---|---|\n"
      "| [01　概述](one.md) | [PPT](a.pdf) · [PDF](b.pdf) | [习题](c.md) · [扫描](d.md) |\n"
      "| [07　网络层控制平面测试长链接](two.md) | [PPT](a.pdf) · [PDF](b.pdf) | [习题](c.md) |\n");
  editor->load(text, {});
  // Exercise explicitly underlined hyperlinks from rich Markdown. Some
  // platform importers supply only a foreground color for a bare URL.
  {
    QScopedValueRollback<bool> guard(page->history.automatic, true);
    QTextCharFormat underline;
    underline.setFontUnderline(true);
    for (const auto &text : {"01　概述", "07　网络层控制平面测试长链接", "PPT", "PDF", "习题", "扫描"}) {
      auto c = page->document()->find(QString::fromUtf8(text));
      if (!c.hasSelection()) qFatal("missing link text");
      c.mergeCharFormat(underline);
    }
  }
  editor->setReadOnly(true);
  app.processEvents();
  auto check = [&] {
    const auto shot = page->viewport()->grab().toImage();
    const auto dpr = shot.devicePixelRatioF();
    const auto c = page->document()->find("PPT");
    const auto block = c.block();
    const auto line = block.layout()->lineForTextPosition(c.selectionStart()-block.position());
    if (!line.isValid()) qFatal("no table link geometry");
    const auto origin = page->document()->documentLayout()->blockBoundingRect(block).topLeft()
                      - page->documentOffset();
    const auto left = origin.x() + line.cursorToX(c.selectionStart()-block.position());
    const auto right = origin.x() + line.cursorToX(c.selectionEnd()-block.position());
    const auto base = origin.y()+line.y()+line.ascent();
    const int x0 = qCeil(left*dpr)+1, x1 = qFloor(right*dpr)-1;
    if (x0 < 0 || x1 >= shot.width() || x1 <= x0) qFatal("link outside table");
    int partial = 0, solid = 0;
    for (int y = qFloor(base*dpr); y < qCeil((base+line.descent()+1)*dpr); ++y) {
      int colored = 0;
      for (int x = x0; x < x1; ++x) {
        const auto color = shot.pixelColor(x,y);
        if (color.blue()-color.red() > 5) ++colored;
      }
      if (colored < (x1-x0)*.85) continue;
      const auto ink = shot.pixelColor((x0+x1)/2,y);
      if (ink.red() > 3 && ink.red() < 252) ++partial;
      else ++solid;
    }
    qInfo()<<"link coverage"<<dpr<<x0<<x1<<base<<partial<<solid<<page->readWindowStatus();
    if (!qEnvironmentVariableIsEmpty("GUIDANCE_LINK_SHOT"))
      shot.save(qEnvironmentVariable("GUIDANCE_LINK_SHOT"));
    if (!partial || solid > qCeil(dpr)) qFatal("aliased or duplicated native underline");
    if (page->anchorAt(QPoint(qRound((left+right)/2),qRound(base-line.ascent()/2))) != "a.pdf")
      qFatal("underline changed the link target");
    if (editor->currentMarkdown()!=text || page->history.canUndo())
      qFatal("drawing changed link source or history");
  };
  check();
  window.resize(934, 690);
  app.processEvents();
  check();
  // One underline crosses font, justification and soft-wrap boundaries.
  // A contrasting pen lets us integrate stroke coverage independently of
  // glyphs and fractional device-pixel placement.
  const QString mixed = "<span style=\"font-size:32pt;font-weight:700;text-decoration:underline\">ABC" +
                        QStringLiteral("时间").repeated(32) + "</span>";
  editor->setReadOnly(false);
  editor->load(mixed, {});
  auto *doc = page->document();
  {
    QScopedValueRollback<bool> guard(page->history.automatic, true);
    QTextCursor all(doc);
    all.select(QTextCursor::Document);
    QTextCharFormat pen;
    // Isolate the stroke from Windows subpixel fringes on the glyphs.
    pen.setForeground(page->palette().base());
    pen.setUnderlineColor(Qt::red);
    all.mergeCharFormat(pen);
  }
  page->clearFocus();
  for (int width : {1150, 970}) {
    window.resize(width, 760);
    app.processEvents();
    const auto shot = page->viewport()->grab().toImage();
    const auto scale = shot.devicePixelRatioF();
    const auto b = doc->begin();
    const auto origin = doc->documentLayout()->blockBoundingRect(b).topLeft() - page->documentOffset();
    if (b.layout()->lineCount() < 2) qFatal("expected a mixed line and a wrapped line");
    qreal reference = 0;
    for (int i = 0; i < 2; ++i) {
      const auto line = b.layout()->lineAt(i);
      const int start = line.textStart();
      const int left = qCeil((origin.x()+line.cursorToX(start))*scale)+1;
      const int right = qFloor((origin.x()+line.cursorToX(start+line.textLength()))*scale)-1;
      const auto base = origin.y()+line.y()+line.ascent();
      const int top = qFloor(base*scale), bottom = qCeil((base+line.descent()+1)*scale);
      if (left < 0 || right <= left || right > shot.width() || top < 0 || bottom > shot.height())
        qFatal("wrapped underline outside viewport");
      for (int x = left; x < right; ++x) {
        qreal coverage = 0;
        for (int y = top; y < bottom; ++y) {
          const auto pixel = shot.pixel(x, y);
          coverage += (qRed(pixel)-qGreen(pixel))/255.;
        }
        if (x == left && i == 0) reference = coverage;
        if (coverage < .8 || qAbs(coverage-reference) > .2)
          qFatal("inconsistent underline at line %d x %d: %g vs %g", i, x, coverage, reference);
      }
    }
    if (editor->currentMarkdown() != mixed || page->history.canUndo() ||
        doc->find("时").charFormat().fontWeight() != QFont::Bold)
      qFatal("display changed authored weight, source or history");
  }
  // All three decorations on one run must be independent. No native
  // duplicate, and no change of weight when the fallback face changes.
  {
    QScopedValueRollback<bool> guard(page->history.automatic, true);
    QTextCursor all(doc);
    all.select(QTextCursor::Document);
    QTextCharFormat marks;
    marks.setFontOverline(true);
    marks.setFontStrikeOut(true);
    marks.setForeground(Qt::blue);
    all.mergeCharFormat(marks);
  }
  for (int width : {1150, 970}) {
    window.resize(width, 760);
    app.processEvents();
    Rendering::Viewpoint testView(*page);
    const auto view = testView.prepare();
    const auto *layout = doc->begin().layout();
    const auto weight = TextDecoration::thickness(QFontInfo(doc->find("ABC").charFormat().font()).pixelSize(),
                                                  page->viewport()->devicePixelRatioF());
    if (view.decorations.size() != 3*layout->lineCount())
      qFatal("expected three continuous decorations per wrapped row, got %d for %d rows",
             int(view.decorations.size()), layout->lineCount());
    int red = 0, blue = 0;
    for (const auto &rule : view.decorations) {
      if (qAbs(rule.weight-weight) > .01) qFatal("mixed-script decoration thickness");
      red += rule.ink == Qt::red;
      blue += rule.ink == Qt::blue;
    }
    if (red != layout->lineCount() || blue != 2*red) qFatal("decoration ink");
    for (const auto &r : layout->formats())
      if (r.format.hasProperty(TextDecoration::Ink) &&
          (!r.format.hasProperty(QTextFormat::FontStrikeOut) || r.format.fontStrikeOut() ||
           !r.format.hasProperty(QTextFormat::FontOverline) || r.format.fontOverline()))
        qFatal("native decorations still active");
  }
  // A single highlighter stroke crosses Latin, mixed and Han-only
  // lines. The paper band should follow the baseline, not the faces Qt
  // happened to shape on each side of a soft wrap.
  const QString shaded = "<span style=\"font-size:24pt;background-color:#ffe0b2\">Resource Allocation " +
      QStringLiteral("中文排版").repeated(16) + "ABC 时间</span>结束";
  editor->load(shaded, {});
  page->clearFocus();
  for (int width : {1030, 871}) {
    window.resize(width, 760);
    app.processEvents();
    const auto shot = page->viewport()->grab().toImage();
    const auto scale = shot.devicePixelRatioF();
    const auto block = page->document()->begin();
    const auto origin = page->document()->documentLayout()->blockBoundingRect(block).topLeft() -
                        page->documentOffset();
    const auto *layout = block.layout();
    const auto end = page->document()->find("结束").selectionStart()-block.position();
    const auto last = layout->lineForTextPosition(end-1).lineNumber();
    if (last < 2) qFatal("expected a wrapped highlight");
    const auto paper = QColor("#ffe0b2");
    int reference = 0;
    for (int i = 0; i <= last; ++i) {
      const auto line = layout->lineAt(i);
      const int start = line.textStart();
      const int stop = qMin(end, start + line.textLength());
      const int left = qCeil((origin.x()+line.cursorToX(start))*scale)+2;
      const int right = qFloor((origin.x()+line.cursorToX(stop))*scale)-2;
      const int mid = qRound((origin.y()+line.y()+line.height()/2)*scale);
      if (left < 0 || right <= left || right >= shot.width() || mid <= 0 || mid >= shot.height())
        qFatal("highlight outside viewport");
      auto filled = [&](int y) {
        int count = 0;
        for (int x = left; x < right; ++x)
          count += shot.pixelColor(x,y) == paper;
        return count > (right-left)/5;
      };
      int top = mid, bottom = mid;
      while (top > 0 && filled(top-1)) --top;
      while (bottom < shot.height() && filled(bottom)) ++bottom;
      if (!i) reference = bottom-top;
      if (bottom-top < line.height()*scale - 2 || qAbs(bottom-top-reference) > 1)
        qFatal("wrapped highlight line %d: %d pixels vs %d at %g", i, bottom-top, reference, scale);
      if (i == last && stop < start+line.textLength() &&
          shot.pixelColor(right+qCeil(5*scale), mid) == paper)
        qFatal("highlight extended into unmarked text");
    }
    if (editor->currentMarkdown() != shaded || page->history.canUndo())
      qFatal("highlight changed Markdown or undo history");
  }
  return 0;
}
} // namespace link_underline_probe
