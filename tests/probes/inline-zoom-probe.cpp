#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace inline_zoom_probe {
static void check(bool ok, const char *why) {
  if (!ok) {
    std::cerr << "FAIL " << why << '\n';
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  TestFonts().apply();
  preferences().setValue("fontSize", 11);
  preferences().setValue("zoom", 6);
  initializePreferences(preferences());
  check(!preferences().contains("codeWrap"), "leave legacy preferences unseeded");
  NotebookWindow d(temp.path());
  check(d.start(), "startup");
  d.setMinimumSize(1500, 800);
  d.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : d.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(d.findChild<QTextEdit *>());
  auto checkRun = [&](const char *stage) {
    app.processEvents();
    auto *doc = page->document();
    const auto c = doc->find("Ctrl+滚轮");
    check(!c.isNull(), "find shortcut");
    const auto b = c.block();
    page->setTextCursor(c);
    page->moveCursor(QTextCursor::StartOfBlock);
    page->ensureCursorVisible();
    app.processEvents();
    const int i = c.selectionStart() - b.position();
    const auto line = b.layout()->lineForTextPosition(i);
    const qreal cell = line.cursorToX(i+1) - line.cursorToX(i);
    const qreal wheel = line.cursorToX(i+7) - line.cursorToX(i+5);
    const auto f = page->viewpoint().displayFormat(doc->find("滚轮", c.selectionStart()));
    const double points = page->viewpoint().displayFont().pointSizeF();
    const auto metrics = MonoMetrics::get(codeFontFamily(), points);
    std::cerr << stage << " pt=" << points << " base=" << f.doubleProperty(MonoMeta::BasePointSize)
              << " cjk=" << f.fontPointSize() << " cell=" << cell << " wheel=" << wheel << '\n';
    const auto shots = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
    if (!shots.isEmpty())
      page->viewport()->grab(QRect(0,page->cursorRect().top(),page->viewport()->width(),
                                    qCeil(line.height())+2)).save(QDir(shots).filePath(QString(stage)+".png"));
    check(qAbs(wheel-4*cell)<0.15 && qAbs(f.fontPointSize()-metrics.cjkPointSize)<0.1 &&
          qAbs(f.doubleProperty(MonoMeta::BasePointSize)-11)<0.1,
          "same base size and two cells per Chinese character");
  };
  ed->load("正文 `Ctrl+0`\n\n```\nReferences\n```\n", "");
  for (const auto &sample : {"Ctrl+0", "References"}) {
    const auto *doc = page->document();
    const auto hit = doc->find(sample);
    const auto font = hit.charFormat().font().resolve(doc->defaultFont());
    check(!hit.isNull() && qAbs(font.pointSizeF() - 17.0) < 0.01,
          "Markdown code uses the body zoom exactly once");
  }
  QFile file("README.md");
  check(file.open(QIODevice::ReadOnly), "read README");
  const QString md = QString::fromUtf8(file.readAll());
  ed->load(md, "");
  checkRun("readme");
  const auto rich = RichDocument::write(page->document());
  ed->load(md, rich);
  checkRun("readme-rich");
  const QString longText = QString("段落\n").repeated(100) + "`滚轮`";
  ed->load("", "");
  ed->load(longText, "");
  check(qAbs(page->document()->find("滚轮").charFormat().doubleProperty(MonoMeta::BasePointSize)-11)<0.1,
        "first layout with scrollbar and only Chinese code");
  const QString shortText = "- 缩放：`Ctrl+滚轮` 或 `Ctrl++` / `Ctrl+-`；恢复缩放：`Ctrl+0`";
  ed->load(shortText, "");
  checkRun("shortcut");
  auto stale = page->document()->find("滚轮");
  QTextCharFormat old;
  old.setProperty(MonoMeta::BasePointSize, 17.0);
  stale.mergeCharFormat(old);
  ed->load(shortText, RichDocument::write(page->document()));
  checkRun("old-cache");
  auto wheel = [&](QWidget *viewport, int delta) {
    const auto pos = viewport->rect().center();
    QWheelEvent event(pos, viewport->mapToGlobal(pos), {}, QPoint(0, delta * 120),
                      Qt::NoButton, Qt::ControlModifier, Qt::NoScrollPhase, false);
    QApplication::sendEvent(viewport, &event);
    app.processEvents();
  };
  for (int delta : {-6, 1, 1, -1}) {
    const double oldSize = page->viewpoint().displayFont().pointSizeF();
    wheel(page->viewport(), delta);
    check(page->viewpoint().displayFont().pointSizeF() == oldSize+delta, "wheel changes size");
    const auto firstY = page->cursorRect(QTextCursor(page->document())).top() +
                        page->verticalScrollBar()->value();
    const int line = QFontMetrics(page->viewpoint().displayFont()).lineSpacing();
    check(qAbs(firstY - qBound(4, qRound(line * 0.5), 20)) <= 1, "top space follows zoom");
    checkRun("shortcut-zoom");
  }
  auto *src = dynamic_cast<MarkdownSourceEdit *>(ed->findChild<QMarkdownTextEdit *>());
  const auto initialSource = src->font().pointSizeF();
  const auto base = initialSource / preferences().value("sourceZoomFactor").toDouble();
  check(qAbs(initialSource/base-17./11)<0.001,"migrate previous shared zoom once");
  QToolButton *mode = nullptr;
  for (auto *button : d.findChildren<QToolButton *>())
    if (button->toolTip() == "源码")
      mode = button;
  check(mode && src, "source mode");
  QStringList lines;
  for (int i=0; i<200; ++i)
    lines << QString("Line %1").arg(i);
  ed->load(lines.join('\n'), "");
  page->setSideLayout(720, 16);
  app.processEvents();
  const auto viewport=page->viewport()->geometry();
  check(viewport.top()==page->contentsRect().top() &&
        viewport.bottom()==page->contentsRect().bottom(),"no fixed top or bottom clipping strip");
  auto *scroll=page->verticalScrollBar();
  page->viewpoint().scrollTo(0);
  const int padding=page->cursorRect(QTextCursor(page->document())).top();
  check(padding>=4 && padding<=20,"initial top space");
  page->viewpoint().scrollTo(padding);
  check(page->cursorRect(QTextCursor(page->document())).top()==0,"top space scrolls out");
  const auto ink=QFontMetrics(page->viewpoint().displayFont()).tightBoundingRect("Line");
  auto atEdge=[&](int edge) {
    const auto line=page->document()->findBlockByNumber(90);
    if (page->viewpoint().windowed())
      page->alignToViewportTop(QTextCursor(line), page->viewport()->height()/2);
    const auto center=page->cursorRect(QTextCursor(line)).top()+
                      qRound(line.layout()->lineAt(0).ascent())+ink.center().y();
    page->viewpoint().scrollTo(scroll->value()+center-edge);
    app.processEvents();
    const auto image=page->viewport()->grab().toImage();
    const int y=qRound(edge*image.devicePixelRatio());
    for(int x=0;x<image.width();++x)
      if(qGray(image.pixel(x,y))<140) return true;
    return false;
  };
  check(atEdge(0) && atEdge(page->viewport()->height()-1),"scroll paints through both viewport edges");
  auto verifyAnchor = [&](auto *view, int x) {
    auto *scroll = view->verticalScrollBar();
    view->viewpoint().scrollTo(scroll->maximum()/3);
    app.processEvents();
    const auto anchor = view->cursorForPosition(QPoint(x,0));
    const auto orig = view->cursorRect(anchor);
    check(anchor.blockNumber()>0 && anchor.atBlockStart(), "scrolled to content edge");
    for (int delta : {6,-6}) {
      wheel(view->viewport(), delta);
      const auto rect = view->cursorRect(anchor);
      check(qAbs(rect.left()-orig.left()) <= 1 &&
                qAbs(double(rect.top())/rect.height()-double(orig.top())/orig.height())<0.12,
            "keep top-left line at same viewport offset");
    }
  };
  verifyAnchor(page, page->contentOrigin().x());
  mode->click();
  app.processEvents();
  verifyAnchor(src, qRound(src->document()->documentMargin()));
  const auto bodySize = page->viewpoint().displayFont().pointSizeF();
  wheel(src->viewport(), 500);
  check(qAbs(src->font().pointSizeF()-base*40)<0.01 &&
        bodySize==page->viewpoint().displayFont().pointSizeF(),"source cap independent of body");
  auto *reset = d.findChild<QToolButton *>("zoomReset");
  reset->click();
  check(qAbs(src->font().pointSizeF()-base)<0.01,"reset source only");
  mode->click();
  ed->load("a $x^2$ b", "");
  const int formulaRevision = page->document()->revision();
  wheel(page->viewport(), 500);
  check(page->viewpoint().displayZoom() == 40 &&
            qAbs(src->font().pointSizeF()-base)<0.01, "4000 percent cap independent of source");
  page->viewport()->grab();
  for (auto it = page->document()->begin().begin(); !it.atEnd(); ++it) {
    const auto cf = it.fragment().charFormat();
    if (FormulaMeta::isFormula(cf)) {
      QTextCursor object(page->document());
      object.setPosition(it.fragment().position());
      object.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      const auto img = page->viewpoint().displayFormat(object).toImageFormat();
      check(img.name() == cf.toImageFormat().name() &&
            (!page->viewpoint().windowed() || formulaRevision == page->document()->revision()),
            "zoom uses the same resource without changing the projected document");
      auto res = page->document()->resource(QTextDocument::ImageResource, QUrl(img.name())).value<QImage>();
      check(img.width()>300 && res.size()==QSize(1,1), "large formula remains vector");
    }
  }
  wheel(page->viewport(), -1);
  check(page->viewpoint().displayFont().pointSizeF()==439, "reduce from cap");
  auto *percent = d.findChild<QLineEdit *>("zoomPercent");
  check(percent && reset && !reset->icon().isNull(), "zoom controls");
  auto enter = [&](QString value, Qt::Key key) {
    const auto old = page->viewpoint().displayZoom();
    QTest::mouseDClick(percent, Qt::LeftButton);
    check(percent->hasSelectedText() && page->viewpoint().displayZoom() == old,
          "double click selects without resetting");
    QTest::keyClicks(percent, value);
    QTest::keyClick(percent, key);
    app.processEvents();
  };
  enter("137%", Qt::Key_Return);
  check(percent->text()=="137%" && qAbs(page->viewpoint().displayZoom()-1.37)<0.001,
        "exact custom zoom");
  enter("350", Qt::Key_Escape);
  check(percent->text()=="137%", "cancel custom zoom");
  mode->click();
  check(percent->text()=="100%","restore source label");
  enter("189",Qt::Key_Return);
  check(percent->text()=="189%" && qAbs(src->font().pointSizeF()-1.89*base)<0.01,"custom source zoom");
  mode->click();
  check(percent->text()=="137%" && qAbs(page->viewpoint().displayZoom()-1.37)<0.001,"restore body zoom");
  {
    QTemporaryDir other;
    preferences().setValue("fontSize", 14);
    initializePreferences(preferences());
    NotebookWindow reopened(other.path());
    check(reopened.start(),"second window");
    auto *label=reopened.findChild<QLineEdit *>("zoomPercent");
    check(label && label->text()=="137%","persist body zoom");
    for (auto *b:reopened.findChildren<QToolButton *>())
      if (b->toolTip()=="源码") b->click();
    check(label->text()=="189%","persist source zoom");
    preferences().setValue("fontSize", 11);
  }
  enter("4700", Qt::Key_Return);
  check(percent->text()=="4000%", "limit typed percent");
  reset->click();
  check(percent->text()=="100%" && page->viewpoint().displayZoom()==1, "reset icon");
  // A small zoom step can change the heading height but leave body metrics
  // unchanged. The tail must still be laid out before jumping or painting.
  const auto paragraphs = QString("在通信子网中，中间节点常用哪些参数判断拥塞的产生？"
                                  " TCP/IP 体系结构的传输层包含哪两个协议？\n\n").repeated(80);
  ed->load("## 传输层\n\n" + paragraphs + "习题 ^exercise\n\n" + paragraphs, {});
  enter("181", Qt::Key_Return);
  check(ed->jumpToFragment("^exercise"), "jump into a long text document");
  for (int scale : {182, 185, 186, 190, 194}) {
    enter(QString::number(scale), Qt::Key_Return);
    const auto target = page->textCursor().block();
    check(target.layout()->lineCount() && target.next().layout()->lineCount() &&
              page->viewport()->rect().intersects(page->cursorRect(QTextCursor(target))),
          "zoom keeps the jump destination and following text visible");
    const auto frame = page->viewport()->grab().toImage();
    app.processEvents();
    check(frame == page->viewport()->grab().toImage(), "zoom settles without a second frame shift");
  }
  reset->click();
  mode->click();
  check(percent->text()=="189%","body reset keeps source zoom");
  ed->load("# Heading\n\n`code`", "");
  QTextDocument otherDoc;
  MarkdownHighlighter otherHighlighter(&otherDoc);
  src->highlighter()->rehighlight();
  for (auto word: {"Heading", "code"}) {
    const auto hit=src->document()->find(word);
    check(!hit.isNull(),"source text");
    const auto block=hit.block();
    const int offset=hit.selectionStart()-block.position();
    bool matched=false;
    for (const auto &r:block.layout()->formats())
      if (r.start<=offset && offset<r.start+r.length)
        matched=qAbs(r.format.fontPointSize()-src->font().pointSizeF())<0.01;
    check(matched,"another highlighter cannot reset source font size");
  }
  auto dragZoom = [&](auto *view) {
    auto *vp = view->viewport();
    const auto start = vp->rect().center();
    const auto cursor = vp->cursor().shape();
    const auto text = view->toPlainText();
    view->setTextCursor(view->document()->find("Heading"));
    const auto points = [&] { return view->viewpoint().displayFont().pointSizeF(); };
    const auto initial = points();
    // All phases must use the same floating-point screen origin. Mixing
    // QTest's integer press with a QPointF move adds a synthetic vertical
    // delta on fractional displays, even for a purely horizontal drag.
    const auto origin = vp->mapToGlobal(QPointF(start));
    auto send = [&](QEvent::Type type, QPoint delta, Qt::MouseButtons buttons) {
      const auto global = origin + QPointF(delta);
      const auto button = type == QEvent::MouseMove ? Qt::NoButton : Qt::MiddleButton;
      QMouseEvent event(type, vp->mapFromGlobal(global), global, button, buttons, Qt::NoModifier);
      QApplication::sendEvent(vp, &event);
      app.processEvents();
    };
    auto move = [&](QPoint delta, Qt::MouseButtons buttons) { send(QEvent::MouseMove, delta, buttons); };
    send(QEvent::MouseButtonPress, {}, Qt::MiddleButton);
    check(vp->cursor().shape() == Qt::SizeVerCursor, "middle drag cursor");
    move({30, 0}, Qt::MiddleButton);
    check(points() == initial, "horizontal motion does not zoom");
    move({30, -50}, Qt::MiddleButton);
    check(qAbs(points() - initial * 1.1) < 0.01, "drag up zooms in continuously");
    move({0, 0}, Qt::MiddleButton);
    check(qAbs(points() - initial * 1.1 * 0.9) < 0.01, "drag down uses previous global position");
    send(QEvent::MouseButtonRelease, {}, Qt::NoButton);
    check(vp->cursor().shape() == cursor, "release restores cursor");
    const auto finalSize = points();
    move({0, -80}, Qt::NoButton);
    QWheelEvent scroll(start, vp->mapToGlobal(start), {}, QPoint(0, 120), Qt::NoButton,
                       Qt::NoModifier, Qt::NoScrollPhase, false);
    QApplication::sendEvent(vp, &scroll);
    check(points() == finalSize && view->toPlainText() == text &&
          view->textCursor().selectedText() == "Heading", "release stops zoom; plain wheel and selection preserved");
  };
  dragZoom(src);
  const auto afterSource = src->font().pointSizeF();
  mode->click();
  check(percent->text() == "100%", "source drag does not zoom body");
  ed->setReadOnly(true);
  dragZoom(page);
  check(src->font().pointSizeF() == afterSource, "read-only body drag does not zoom source");
  return 0;
}
} // namespace inline_zoom_probe
