#include "tests/probe.h"
#include "tests/viewportpixels.h"
#include <QtTest/QTest>
#include <iostream>

namespace formula_dialog_zoom_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QTextCursor formulaCursor(QTextDocument*doc){for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){if(FormulaMeta::isFormula(it.fragment().charFormat())){QTextCursor c(doc);c.setPosition(it.fragment().position());c.setPosition(c.position()+1,QTextCursor::KeepAnchor);return c;}}return {};}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("$$\nx^2\n$$\n","");page->reflowLayout();app.processEvents();
 QTextCursor fc=formulaCursor(page->document());req(fc.hasSelection(),"formula exists");
 int pos=fc.selectionStart();QTextCursor a(page->document()),z(page->document());a.setPosition(pos);z.setPosition(pos+1);QRect ra=page->cursorRect(a),rz=page->cursorRect(z);QPoint click((ra.left()+rz.left())/2,ra.top()+qMax(ra.height(),rz.height())/2);
 constexpr double baseSize = 12.0;
 int call=0;double firstFont=0;QSize firstSize;
 for(int pass=0;pass<2;pass++){
  bool seen=false;double seenFont=0;QSize seenSize;QString zoomText;
  QTest::mouseDClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,click);app.processEvents();
  {
    auto*dlg=page->viewport()->findChild<QFrame*>("formulaPanel");
    req(dlg && dlg->isVisible() && !QApplication::activeModalWidget(),"non-modal panel");
    auto checkPlacement = [&] {
      const auto frame = page->formulaFrame(fc.selectionStart(), fc.charFormat().toImageFormat());
      req(dlg->y() >= qCeil(frame.bottom()) && page->viewport()->rect().contains(dlg->geometry()),
          "display editor below the rendered formula and inside the viewport");
    };
    checkPlacement();
    seen=true;
    auto*edit=dlg->findChild<QPlainTextEdit*>("formulaSource");req(edit,"source");
    auto *options=d.findChild<QWidget*>("formulaOptions");
    req(options && !dlg->isAncestorOf(options),"options in toolbar");
    auto *formulaBar=d.findChild<QToolBar*>("formulaToolGroup");
    auto *formatBar=d.findChild<QToolBar*>("formatToolbar");
    req(formulaBar && formulaBar->isAncestorOf(options) && options->isVisible() &&
        options->isEnabled(),"formula controls in active context toolbar");
    req(formulaBar->parentWidget()==formatBar && formatBar->rect().contains(formulaBar->geometry()),
        "formula controls flow inside format toolbar");
    seenFont=edit->font().pointSizeF();seenSize=dlg->size();
    auto *zoomLabel=dlg->findChild<QLineEdit*>("formulaZoomPercent");
    req(zoomLabel && zoomLabel->text().endsWith("%"),"zoom percent field");
    for (auto *b:dlg->findChildren<QPushButton*>()) {
      QTest::mouseMove(b,b->rect().center());
      req(b->cursor().shape()==Qt::PointingHandCursor,"hand cursor on formula controls");
    }
    QTest::mouseMove(edit->viewport(),edit->viewport()->rect().center());
    req(edit->viewport()->cursor().shape()==Qt::IBeamCursor,"text cursor back in formula");
    if(pass==0){
      zoomText=zoomLabel->text();
      req(zoomText=="100%" && qAbs(seenFont-baseSize)<0.01,"LaTeX starts at 12 pt");
      auto *vp = edit->viewport();
      const auto start = vp->rect().center();
      const auto bodyZoom = ZoomMeta::factor(page->document());
      const auto text = edit->toPlainText();
      QTest::mousePress(vp, Qt::MiddleButton, Qt::NoModifier, start);
      const QPointF up = start - QPoint(0, 50);
      QMouseEvent move(QEvent::MouseMove, up, vp->mapToGlobal(up),
                       Qt::NoButton, Qt::MiddleButton, Qt::NoModifier);
      QApplication::sendEvent(vp, &move);
      QTest::mouseRelease(vp, Qt::MiddleButton, Qt::NoModifier, start);
      req(zoomLabel->text()=="110%" && dlg->isVisible() && edit->toPlainText()==text &&
          ZoomMeta::factor(page->document())==bodyZoom, "middle drag only zooms formula input");
      auto enterPercent = [&](QString value, Qt::Key key) {
        QTest::mouseDClick(zoomLabel,Qt::LeftButton);
        req(zoomLabel->cursor().shape()==Qt::IBeamCursor,"text cursor while entering percentage");
        req(zoomLabel->hasSelectedText(),"double click selects percentage");
        QTest::keyClicks(zoomLabel,value);
        QTest::keyClick(zoomLabel,key);
        req(zoomLabel->cursor().shape()==Qt::PointingHandCursor,"hand after leaving percentage");
        req(dlg->isVisible() && zoomLabel->isReadOnly(),"return and escape keep formula dialog open");
      };
      enterPercent("164",Qt::Key_Return);
      checkPlacement();
      req(zoomLabel->text()=="164%" && qAbs(edit->font().pointSizeF()-baseSize*1.64)<0.01,"typed percent");
      enterPercent("75",Qt::Key_Escape);
      req(zoomLabel->text()=="164%","escape cancels");
      enterPercent("5000",Qt::Key_Return);
      req(zoomLabel->text()=="4000%" && qAbs(edit->font().pointSizeF()-baseSize*40)<0.01,"4000 percent cap");
      enterPercent("100%",Qt::Key_Return);
      req(qAbs(edit->font().pointSizeF()-baseSize)<0.01,"100 percent is 12 pt");
      // ctrl+wheel up twice
      for(int i=0;i<2;i++){
        QPointF vp(edit->viewport()->width()/2.0,edit->viewport()->height()/2.0);
        QWheelEvent ev(vp,edit->viewport()->mapToGlobal(vp.toPoint()),QPoint(),QPoint(0,120),Qt::NoButton,Qt::ControlModifier,Qt::NoScrollPhase,false);
        QApplication::sendEvent(edit->viewport(),&ev);app.processEvents();
      }
      // also click '+' once
      for(auto*b:dlg->findChildren<QPushButton*>())if(b->text()=="+"){b->click();break;}
      app.processEvents();
      req(zoomLabel->y()>=edit->geometry().bottom(),"zoom below input");
      firstFont=edit->font().pointSizeF();firstSize=dlg->size();
      seenFont=firstFont;seenSize=firstSize;
      QTest::keyClick(edit,Qt::Key_Return,Qt::ControlModifier);
    }else{
      QTest::mouseDClick(zoomLabel,Qt::LeftButton);
      QTest::keyClicks(zoomLabel,"164");
      QTest::keyClick(zoomLabel,Qt::Key_Return);
      d.resize(1900,850);
      app.processEvents();
      const QString sample=R"(X(s)=\int_{-\infty}^{0} e^{-at}e^{-st}\,dt
=\int_{-\infty}^{0} e^{-(s+a)t}\,dt
==\frac{1}{s+a},\qquad \mathrm{Re}\{s\}<-a)";
      auto setText=[&](const QString &text) {
        edit->setPlainText(text);
        app.processEvents();
        checkPlacement();
        const int limit=page->screen()->availableGeometry().height()/3;
        req(dlg->height()<=qMax(limit,dlg->minimumSizeHint().height()),"one third screen height");
        req(!page->horizontalScrollBar()->isVisible() && !edit->horizontalScrollBar()->isVisible(),
            "formula adds no horizontal scrollbar");
      };
      setText(sample);
      auto *horizontal=edit->horizontalScrollBar();
      auto *vertical=edit->verticalScrollBar();
      auto compact=[&] {
        const auto bottom=edit->cursorRect(QTextCursor(edit->document()->lastBlock())).bottom();
        const int gap=edit->viewport()->height()-1-bottom;
        std::cerr<<"3 lines: panel="<<dlg->width()<<"x"<<dlg->height()<<" bottom gap="<<gap
                 <<" scroll="<<horizontal->maximum()<<","<<vertical->maximum()<<"\n";
        req(gap>=0 && gap<=10 && !vertical->isVisible() && horizontal->maximum()==0,
            "three-line formula fits without stale wrapped space or clipping");
        const auto box=dlg->geometry();
        const auto img=fc.charFormat().toImageFormat();
        const auto center=page->cursorRect(a).left()+img.width()/2;
        req(qAbs(center-box.left()-box.width()/2.)<1,"centered formula uses geometric center");
      };
      compact();
      const auto compactSize=dlg->size();
      setText(QString(8000,'x'));
      req(edit->document()->begin().layout()->lineCount()>1 && vertical->isVisible(),
          "long single line wraps within viewport");
      setText(QString("a+b\n").repeated(40)+"x");
      req(vertical->isVisible() && vertical->maximum()>0 && !horizontal->isVisible(),
          "many lines scroll vertically");
      setText(QString("a+b\n").repeated(40)+QString(500,'x'));
      req(vertical->isVisible() && !horizontal->isVisible(),"oversized input scrolls vertically only");
      setText(sample);
      compact();
      req(dlg->size()==compactSize,"shrinks back after long input");
      edit->setPlainText("a+b");
      app.processEvents();
      req(!horizontal->isVisible() && !vertical->isVisible() && dlg->height()<compactSize.height(),
          "short input has no scrollbars");
      QTest::keyClick(edit,Qt::Key_0,Qt::ControlModifier);
      req(zoomLabel->text()=="100%" && qAbs(edit->font().pointSizeF()-baseSize)<0.01,
          "Ctrl+0 restores 12 pt");
      for (int i=0;i<3;++i)
        QTest::keyClick(edit,Qt::Key_Plus,Qt::ControlModifier);
      QTest::keyClick(edit,Qt::Key_Escape);
    }
    req(formulaBar->isHidden(),"hide options on finish or cancel");
  }
  req(seen,"dialog opened");
  std::cerr<<"pass="<<pass<<" font="<<seenFont<<" size="<<seenSize.width()<<"x"<<seenSize.height()<<" zoomText="<<zoomText.toStdString()<<"\n";
  if(pass==0){
    req(seenFont>baseSize+0.1,"formula editor font zoomed");
    req(qAbs(seenFont-(baseSize+3.0))<0.01,"wheel twice and + once adds 3pt");
    req(seenSize.width()<=page->viewport()->width(),"panel inside viewport");
  }else{
    req(qAbs(seenFont-firstFont)<0.01,"font size persisted");
  }
 }
 double savedFont=preferences().value("formulaEditorFontSize").toDouble();
 req(qAbs(savedFont-firstFont)<0.01,"font preference saved");
 const QString body = QString("paragraph\n\n").repeated(50) +
     R"($$
C=H\log_2\left(1+\frac{S}{N}\right)
$$)";
 d.resize(980, 560);
 ed->load(body, {});
 page->moveCursor(QTextCursor::End);
 page->ensureCursorVisible();
 app.processEvents();
 auto last = formulaCursor(page->document());
 req(last.hasSelection(), "last display formula");
 auto frame = [&] { return page->formulaFrame(last.selectionStart(), last.charFormat().toImageFormat()); };
 auto *scroll = page->verticalScrollBar();
 const auto size = page->document()->size();
 const auto originalCaret = page->cursorRect(last);
 const auto originalTrack = scroll->value();
 const auto layout = QPointer<QAbstractTextDocumentLayout>(page->document()->documentLayout());
 const int targetY = qBound(0, originalCaret.top(), page->viewport()->height()-originalCaret.height());
 QTest::mouseDClick(page->viewport(),Qt::LeftButton,{},frame().center().toPoint());
 auto *panel = page->findChild<QFrame *>("formulaPanel");
 auto *edit = panel->findChild<QPlainTextEdit *>("formulaSource");
 auto visible = [&] {
   app.processEvents();
   req(panel->isVisible() && page->viewport()->rect().contains(panel->geometry()) &&
       frame().top() >= 0 && panel->y() >= qCeil(frame().bottom()), "last display formula stays above editor");
 };
 visible();
 edit->setPlainText(QString("x=1\n").repeated(20));
 visible();
 d.resize(820, 490);
 visible();
 d.resize(980, 560);
 visible();
 QTest::keyClick(edit, Qt::Key_Escape);
 app.processEvents();
 req(!panel->isVisible() && ed->currentMarkdown() == body && !page->history.canUndo(),
     "cancel leaves formula source and history intact");
 req(page->document()->size() == size &&
     scroll->maximum() == qMax(0, size.toSize().height() - page->viewport()->height()),
     "cancel removes temporary scroll extent after the toolbar rewraps");
 req(layout && layout == page->document()->documentLayout() &&
     qAbs(page->cursorRect(last).top() - targetY) <= 1 &&
     qAbs(scroll->value() - (originalTrack + originalCaret.top() - targetY)) <= 1,
     "cancel keeps the original formula line and scroll track, revealing only a clipped caret");

 // The text control can move the cursor while closing a child editor. Check
 // both the immediate position and the next paint after accepting a change.
 page->alignToViewportTop(last, page->viewport()->height()/2);
 app.processEvents();
 const int middle = page->cursorRect(last).top();
 QTest::mouseDClick(page->viewport(),Qt::LeftButton,{},frame().center().toPoint());
 edit->setPlainText(QString("q=1\n").repeated(20));
 visible();
 edit->setPlainText("a+b");
 visible();
 QTest::keyClick(edit,Qt::Key_Return,Qt::ControlModifier);
 auto changed = formulaCursor(page->document());
 req(changed.hasSelection() && changed.charFormat().stringProperty(FormulaMeta::Source) == "a+b" &&
     qAbs(page->cursorRect(changed).top()-middle) <= 1, "accept restores the formula line immediately");
 app.processEvents();
 page->viewport()->grab();
 req(qAbs(page->cursorRect(changed).top()-middle) <= 1 && layout &&
     layout == page->document()->documentLayout(), "accepted formula stays pinned through the next paint");

 // Deliberately scroll away from a live draft. Neither direction, a
 // resize, nor a keystroke in the draft may pull the document back.
 ed->load(body + QString("\n\nparagraph").repeated(55), {});
 auto anchor = formulaCursor(page->document());
 page->setTextCursor(anchor);
 page->alignToViewportCenter(anchor);
 app.processEvents();
 auto image = [&] { return page->formulaFrame(anchor.selectionStart(), anchor.charFormat().toImageFormat()); };
 QTest::mouseDClick(page->viewport(), Qt::LeftButton, {}, image().center().toPoint());
 app.processEvents();
 req(panel->isVisible(), "open formula in the middle");
 for (bool end : {true, false, true}) {
   page->viewpoint().scrollTo(end ? scroll->maximum() : 0);
   app.processEvents();
   auto inside = [&] {
     req(panel->isVisible() && page->viewport()->rect().contains(panel->geometry()),
         "formula editor stays inside the viewport");
   };
   inside();
   req(end ? panel->y() == 0 : panel->geometry().bottom() == page->viewport()->height()-1,
       "formula follows the correct edge");
   const int track = scroll->value();
   QTest::keyClick(edit, Qt::Key_X);
   app.processEvents();
   inside();
   req(scroll->value() == track, "editing a parked draft does not seek to the formula");
   d.resize(end ? 890 : 1060, end ? 490 : 700);
   app.processEvents();
   app.processEvents();
   inside();
 }
 QTest::keyClick(edit, Qt::Key_Escape);
 // The toolbar may wrap; the rendered line above the equation must
 // retain both its layout position and its physical pixels in the page.
 d.resize(1300, 800);
 ed->load(QStringLiteral("开头\n\n主放大器的共模电压增益 Input 123\n\n$$\nA_1=\\frac{V_o}{V_i}\n$$\n\n") +
          QStringLiteral("next\n\n").repeated(80), {});
 page->setFocus();
 page->moveCursor(QTextCursor::Start);
 auto settle = [&] { for (int i = 0; i < 4; ++i) app.processEvents(); };
 settle();
 const auto ref = page->document()->find("主放大器");
 const auto eq = formulaCursor(page->document());
 auto *vp = page->viewport();
 const auto line = page->cursorRect(ref);
 const auto sample = [&] {
   settle();
   req(page->cursorRect(ref) == line, "opening the panel scrolled visible text");
   return viewportPixels(vp, {4., qreal(line.top()), vp->width()-8., qreal(line.height())});
 };
 const auto pixels = sample();
 const auto math = page->formulaFrame(eq.selectionStart(), eq.charFormat().toImageFormat());
 req(!pixels.isNull() && math.isValid() && !ref.isNull(), "visible reference above formula");
 QTest::mouseDClick(vp, Qt::LeftButton, {}, math.center().toPoint());
 req(sample() == pixels && panel->isVisible(), "opening formula shifted body ink");
 QTest::keyClick(edit, Qt::Key_Escape);
 req(sample() == pixels && !panel->isVisible(), "closing formula shifted body ink");

 // Exercise other transitions through the same canvas, including focus
 // moving to a child and a panel that changes the available height.
 auto *dictionary = d.findChild<QAction *>("dictionaryMode");
 auto *card = d.findChild<QWidget *>("dictionaryPanel");
 auto *scope = d.findChild<QComboBox *>("searchScope");
 req(dictionary && card && scope, "dictionary and search controls");
 dictionary->trigger();
 req(sample() == pixels && card->isVisible(), "dictionary shifted body ink");
 dictionary->trigger();
 req(sample() == pixels && !card->isVisible(), "closing dictionary shifted body ink");
 d.activateWindow();
 page->setFocus();
 settle();
 for (auto key : {Qt::Key_F, Qt::Key_H}) {
   QTest::keyClick(page, key, Qt::ControlModifier);
   req(sample() == pixels && scope->parentWidget()->isVisible(), "search panel shifted body ink");
   QTest::keyClick(QApplication::focusWidget(), key, Qt::ControlModifier);
   req(sample() == pixels && scope->parentWidget()->isHidden(), "closing search shifted body ink");
 }
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_dialog_zoom_probe
