#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace cjk_product_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void checkPlainInk(QPlainTextEdit *edit, const QTextBlock &b) {
  const int offset=b.text().indexOf("中");
  req(offset>=0,"Chinese glyph in plain editor");
  QTextCursor caret(b);
  caret.setPosition(b.position()+offset);
  const auto rect=edit->cursorRect(caret);
  caret.movePosition(QTextCursor::NextCharacter);
  const auto next=edit->cursorRect(caret);
  req(next.top()==rect.top() && edit->viewport()->rect().contains(rect.center()),"visible plain cell");
  const auto image=edit->viewport()->grab().toImage();
  const auto dpr=image.devicePixelRatio();
  const int start=qRound(rect.left()*dpr),end=qRound(next.left()*dpr);
  int lo=end,hi=start;
  for(int x=start;x<end;++x)
    for(int y=qRound(rect.top()*dpr);y<qRound((rect.bottom()+1)*dpr);++y)
      if(qGray(image.pixel(x,y))<150){lo=qMin(lo,x);hi=qMax(hi,x+1);}
  req(hi>lo && qAbs((lo+hi)-(start+end))<=4*dpr,"centered ink in source and formula editors");
}
static void sourceGlyphs(QMarkdownTextEdit *source) {
  auto *doc = source->document();
  req(doc->defaultFont().styleStrategy() == QFont::NoFontMerging, "no fallback on provisional source rows");
  const auto before = source->toPlainText();
  const auto first = doc->begin();
  auto *layout = first.layout();
  auto fallbackAt = [&](int i) {
    for (const auto &r : layout->formats())
      if (i >= r.start && i < r.start + r.length && r.format.hasProperty(QTextFormat::FontStyleStrategy))
        return !(r.format.fontStyleStrategy() & QFont::NoFontMerging);
    return false;
  };
  req(fallbackAt(0) && fallbackAt(first.text().indexOf('A')), "visible source keeps glyph fallback");
  QTextCharFormat mark;
  mark.setUnderlineStyle(QTextCharFormat::DashUnderline);
  mark.setForeground(QColor("#098765"));
  const QString text = QStringLiteral("中文ab");
  QInputMethodEvent compose(text, {{QInputMethodEvent::TextFormat, 1, 2, mark},
                                   {QInputMethodEvent::Cursor, 1, 1, {}}});
  QApplication::sendEvent(source, &compose);
  QApplication::processEvents();
  req(layout->preeditAreaText() == text && source->toPlainText() == before, "source preedit stays transient");
  bool marked = false;
  for (const auto &r : layout->formats())
    if (r.format.underlineStyle() == QTextCharFormat::DashUnderline && r.format.foreground() == mark.foreground())
      marked = true;
  req(marked, "source IME styling retained");
  const auto runs = layout->lineAt(0).glyphRuns(0, text.size());
  req(!runs.isEmpty(), "source IME glyphs");
  for (const auto &run : runs)
    req(!run.glyphIndexes().contains(0), "missing source IME glyph");
  QInputMethodEvent cancel;
  QApplication::sendEvent(source, &cancel);
  QApplication::processEvents();
  req(layout->preeditAreaText().isEmpty() && source->toPlainText() == before, "source IME cancellation");
}
static void dumpBlock(QTextDocument*doc,const QTextBlock&b,const char*tag){
 std::cerr<<"== "<<tag<<" text=["<<b.text().toStdString()<<"]\n";
 for(auto it=b.begin();!it.atEnd();++it){auto f=it.fragment().charFormat();std::cerr<<" frag["<<it.fragment().text().toStdString()<<"] fam="<<f.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<f.fontPointSize()<<" ls="<<f.fontLetterSpacing()<<" ltype="<<int(f.fontLetterSpacingType())<<" fixed="<<f.fontFixedPitch()<<" cjk="<<f.property(MonoMeta::Cjk).toBool()<<" base="<<f.property(MonoMeta::BasePointSize).toDouble()<<"\n";}
 if(auto*l=b.layout()){std::cerr<<" lines="<<l->lineCount();for(int i=0;i<l->lineCount();++i){auto ln=l->lineAt(i);std::cerr<<" line"<<i<<" h="<<ln.height()<<" asc="<<ln.ascent()<<" desc="<<ln.descent()<<" nat="<<ln.naturalTextWidth();}std::cerr<<"\n";QString xs;auto ln=l->lineAt(0);for(int i=0;i<=b.text().size();++i)xs+=QString::number(i)+":"+QString::number(ln.cursorToX(i))+" ";std::cerr<<" xs="<<xs.toStdString()<<"\n";}
}
static void checkStyledCells() {
  auto metrics = MonoMetrics::get(codeFontFamily(), 28);
  if (!metrics.valid)
    return;
  const QString text = "中文";
  QTextCharFormat first, second;
  first.setFontStrikeOut(true);
  first.setFontWeight(QFont::Bold);
  first.setForeground(Qt::red);
  first.setBackground(Qt::yellow);
  second.setFontOverline(true);
  second.setForeground(Qt::blue);
  second.setBackground(Qt::cyan);
  QList<QTextLayout::FormatRange> ranges;
  MonoMetrics::formatRuns(text, metrics, [&](int i) { return i ? second : first; },
      [&](int i, int n, const QTextCharFormat &f) { ranges.append({i, n, f}); });
  req(ranges.size() == 2 && ranges[0].format.fontWeight() == QFont::Bold &&
      ranges[1].format.fontOverline() && !ranges[1].format.fontStrikeOut(),
      "adjacent Chinese characters keep distinct styles");
  QTextLayout layout(text, codeFont());
  layout.setFormats(ranges);
  layout.beginLayout();
  auto line = layout.createLine();
  line.setLineWidth(1000);
  layout.endLayout();
  QImage image(qCeil(line.naturalTextWidth()), qCeil(line.height()), QImage::Format_RGB32);
  image.fill(Qt::white);
  QPainter p(&image);
  layout.draw(&p, {});
  for (const auto &r : ranges)
    MonoMetrics::centerRun(p, line, {}, r.start, r.start + r.length,
                           r.format.fontLetterSpacing(), r.format.background(),
                           r.format.foreground(), &layout);
  p.end();
  for (const auto &r : ranges) {
    const int left = qRound(line.cursorToX(r.start)), right = qRound(line.cursorToX(r.start + 1));
    int longest = 0, background = 0;
    for (int y = 0; y < image.height(); ++y) {
      int ink = 0;
      for (int x = left; x < right; ++x) {
        const auto pixel = image.pixelColor(x, y);
        ink += pixel == r.format.foreground().color();
        background += pixel == r.format.background().color();
      }
      longest = qMax(longest, ink);
    }
    req(longest >= right - left - 2 && background > (right - left) * image.height() / 4,
        "strikeout, overline and background survive centering");
  }
}
static void checkStyledGrid(const QString &family, int size) {
  const auto metrics = MonoMetrics::get(family, size);
  const auto font = MonoMetrics::makeFont(family, size);
  const QString text = metrics.valid ? "Aabc中文Z" : "AabcZ";
  auto measure = [&](bool bold, bool italic) {
    QTextLayout layout(text, font);
    QTextCharFormat style;
    style.setFontWeight(bold ? QFont::Bold : QFont::Normal);
    style.setFontItalic(italic);
    QList<QTextLayout::FormatRange> ranges;
    ranges.append({1, int(text.size()) - 2, style});
    MonoMetrics::formatRuns(text, metrics, [&](int i) {
      return i && i + 1 < text.size() ? style : QTextCharFormat();
    }, [&](int i, int n, const QTextCharFormat &f) { ranges.append({i,n,f}); });
    layout.setFormats(ranges);
    layout.beginLayout();
    auto line = layout.createLine();
    line.setLeadingIncluded(true);
    line.setLineWidth(1000);
    layout.endLayout();
    return QSizeF(line.cursorToX(text.size()), line.height());
  };
  const auto regular = measure(false, false);
  for (const auto style : {measure(true, false), measure(false, true), measure(true, true)}) {
    req(style.height() == regular.height(), "emphasis must not increase monospace leading");
    req(qAbs(style.width() - regular.width()) < 0.2, "emphasis must not change columns");
  }
}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts fonts;
 fonts.apply();preferences().setValue("fontSize",11);
 const auto requested=qEnvironmentVariable("GUIDANCE_TEST_FONTS").split(';');
 if(requested.size()==3 && QFontDatabase::families().contains(requested[0]) &&
    QFontDatabase::families().contains(requested[1]) && QFontDatabase::families().contains(requested[2])) {
   preferences().setValue("fontQueue",QStringList{requested[0]});
   preferences().setValue("englishFontOverride",requested[1]);
   preferences().setValue("codeFont",requested[2]);
 }
  checkStyledCells();
  for (const auto &family : QSet<QString>{fonts.mono, fonts.otherMono, "Courier New", "文泉驿等宽微米黑"})
    if (QFontDatabase::hasFamily(family))
      for (int size : {11, 14, 16, 20})
        checkStyledGrid(family, size);
  for (const auto &family : QSet<QString>{fonts.mono,fonts.otherMono,codeFontFamily()}) {
   const auto metrics=MonoMetrics::get(family,24);
   if(!metrics.valid) continue;
    QTextCharFormat fmt;
    fmt.setFontStretch(155);
    MonoMetrics::fitRun(fmt,metrics,true);
    req(!fmt.hasProperty(QTextFormat::FontStretch) && metrics.letterSpacing>=0,"padding without horizontal scaling");
   QTextLayout layout("（中）",fmt.font());
   layout.beginLayout();
   auto line=layout.createLine();
   line.setLineWidth(1000);
   layout.endLayout();
   const auto width=line.cursorToX(3)-line.cursorToX(0);
   req(qAbs(width-6*metrics.cell)<0.2,"punctuation occupies two cells each");
   QImage pixels(qCeil(width),qCeil(line.height()),QImage::Format_RGB32);
   pixels.fill(Qt::white);
   QPainter painter(&pixels);
    layout.draw(&painter,{});
    MonoMetrics::centerRun(painter,line,{},0,3,fmt.fontLetterSpacing(),Qt::white,Qt::black);
   painter.end();
   auto ink=[&](int i) {
     int begin=qRound(line.cursorToX(i)),end=qRound(line.cursorToX(i+1));
     int lo=end,hi=begin;
     for(int x=begin;x<end;++x)
       for(int y=0;y<pixels.height();++y)
         if(qGray(pixels.pixel(x,y))<160) {
           lo=qMin(lo,x);hi=qMax(hi,x+1);
         }
     req(hi>lo,"glyph coverage");
     return QRectF(lo,0,hi-lo,pixels.height());
   };
    const auto left=ink(0),middle=ink(1),right=ink(2);
    const QFontMetricsF native(MonoMetrics::makeFont(metrics.cjkFamily,metrics.cjkPointSize));
    req(qAbs(middle.width()-native.tightBoundingRect("中").width())<2.0,"preserve native ink width");
    fprintf(stderr,"font %s cjk %s cell %.2f spacing %.2f ink %.2f,%.2f,%.2f total %.2f\n",
            qPrintable(family),qPrintable(metrics.cjkFamily),metrics.cell,metrics.letterSpacing,
           left.left(),middle.center().x(),right.right(),width);
   req(qAbs((left.left()+right.right()-width)/2)<2.0 &&
       qAbs(middle.center().x()-width/2)<2.0,"paired brackets and glyph centered geometrically");
 }
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 {auto m0=MonoMetrics::get(codeFontFamily(),11);std::cerr<<"before load metrics valid="<<m0.valid<<" cjk="<<m0.cjkFamily.toStdString()<<" scale="<<m0.scale<<" cell="<<m0.cell<<" ls="<<m0.letterSpacing<<" codeFam="<<codeFontFamily().toStdString()<<"\n";}
 ed->load("正文 `A中中AB` 结束\n\n```cpp\nA中中AB\nAAB\n```\n\n⑴⑵⑶⑷⑸⑹⑺⒇A\n","");page->reflowLayout();app.processEvents();
 {auto m0=MonoMetrics::get(codeFontFamily(),11);std::cerr<<"after load metrics valid="<<m0.valid<<" cjk="<<m0.cjkFamily.toStdString()<<" scale="<<m0.scale<<" cell="<<m0.cell<<" ls="<<m0.letterSpacing<<" codeFam="<<codeFontFamily().toStdString()<<"\n";}
 QFont mono(codeFontFamily());mono.setPointSizeF(11);QFontMetricsF mm(mono);
 std::cerr<<"mono "<<codeFontFamily().toStdString()<<" cell="<<mm.horizontalAdvance('0')<<" h="<<mm.height()<<" sp="<<mm.lineSpacing()<<"\n";
 bool checkedCode=false,checkedInline=false;
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
   const bool code=Markdown::code(b);
   if(code || b.text().contains("A中中AB")){
     dumpBlock(page->document(),b,code?"code":"inline");
     auto*l=b.layout();req(l&&l->lineCount()>0,"layout");
     if(code){
       if(b.text()==QStringLiteral("AAB")) continue;
       checkedCode=true;
       auto ln=l->lineAt(0);
       QList<qreal> x;for(int i=0;i<=6;++i)x<<ln.cursorToX(i);
       qreal c=x[1]-x[0];
       std::cerr<<"code xs: ";for(auto v:x)std::cerr<<v<<" ";std::cerr<<" cell="<<c<<"\n";
       req(qAbs((x[2]-x[1])-2*c)<0.05,"code CJK width 2 cells");
       req(qAbs((x[3]-x[2])-2*c)<0.05,"code CJK2 width 2 cells");
       req(qAbs((x[4]-x[3])-c)<0.05,"code ascii width cell");
       if(b.next().isValid() && b.next().text()=="AAB"){qreal asciiH=b.next().layout()->lineAt(0).height();std::cerr<<" codeH="<<ln.height()<<" asciiH="<<asciiH<<"\n";req(qAbs(ln.height()-asciiH)<0.05,"code line height mono");}
     }else{
       checkedInline=true;
       req(b.text().contains(QStringLiteral("中中")),"inline text");
       // find fragment containing CJK and verify its advance via cursorToX positions
       int start=b.position();
       QTextCursor c1(page->document()),c2(page->document()),c3(page->document());
       int p=b.text().indexOf(QStringLiteral("中"));
       c1.setPosition(start+p); c2.setPosition(start+p+1); c3.setPosition(start+p+2);
       qreal x1=page->cursorRect(c1).left(),x2=page->cursorRect(c2).left(),x3=page->cursorRect(c3).left();
       std::cerr<<"inline x: "<<x1<<","<<x2<<","<<x3<<" diff="<<(x2-x1)<<","<<(x3-x2)<<" crh="<<page->cursorRect(c1).height()<<"\n";
       int pA=b.text().indexOf('A');QTextCursor ca(page->document()),cb(page->document());ca.setPosition(start+pA);cb.setPosition(start+pA+1);qreal cellInl=page->cursorRect(cb).left()-page->cursorRect(ca).left();
       req(qAbs((x2-x1)-2*cellInl)<1.1,"inline CJK width 2 cells");
       req(qAbs((x3-x2)-2*cellInl)<1.1,"inline CJK2 width 2 cells");
       if(page->cursorRect(c1).height()>36) req(false,"inline line height sane");
     }
   }
 }
 req(checkedCode&&checkedInline,"both contexts");
 // Source mode check
 auto*src=ed->findChild<QMarkdownTextEdit*>();req(src,"source");
 QToolButton*mode=nullptr;for(auto*b:d.findChildren<QToolButton*>())if(b->isCheckable()&&(b->toolTip()=="源码"||b->toolTip()=="返回排版"))mode=b;req(mode,"mode");
 mode->click();app.processEvents();
 QTextBlock sb;
 for(auto b=src->document()->begin();b.isValid();b=b.next())if(b.text()==QStringLiteral("A中中AB")){sb=b;break;}
 req(sb.isValid(),"source code line");
 std::cerr<<"source font="<<src->font().family().toStdString()<<" pt="<<src->font().pointSizeF()<<" text=["<<sb.text().toStdString()<<"]\n";
 for(QTextBlock b=src->document()->begin();b.isValid();b=b.next()){for(auto it=b.begin();!it.atEnd();++it){auto f=it.fragment().charFormat();(void)f;}}
 // additional formats live on layout, inspect them and cursor positions
 if(auto*l=sb.layout()){std::cerr<<"src fmt ranges="<<l->formats().size()<<"\n";for(auto&r:l->formats()){if(r.format.hasProperty(QTextFormat::FontLetterSpacing)||r.format.hasProperty(QTextFormat::FontFamilies))std::cerr<<"  range "<<r.start<<","<<r.length<<" fam="<<r.format.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<r.format.fontPointSize()<<" ls="<<r.format.fontLetterSpacing()<<"\n";}}
 auto srcLine=[&](const QTextBlock&b){auto*l=b.layout();req(l&&l->lineCount()>0,"source layout");return l->lineAt(0);};
 QTextBlock sa;for(auto b=src->document()->begin();b.isValid();b=b.next())if(b.text()==QStringLiteral("AAB")){sa=b;break;}
 req(sa.isValid(),"source ascii line");
 auto sl=srcLine(sb);auto sal=srcLine(sa);
 QList<qreal> sx;for(int i=0;i<=6;++i)sx<<sl.cursorToX(i);
 qreal sc=sx[1]-sx[0];
 std::cerr<<"source xs:";for(auto v:sx)std::cerr<<" "<<v;std::cerr<<" cell="<<sc<<" heights="<<sl.height()<<","<<sal.height()<<"\n";
 req(qAbs((sx[2]-sx[1])-2*sc)<0.1,"source CJK width 2 cells");
 req(qAbs((sx[3]-sx[2])-2*sc)<0.1,"source CJK2 width 2 cells");
 req(qAbs((sx[4]-sx[3])-sc)<0.1,"source ascii cell");
  req(qAbs(sl.height()-sal.height())<0.1,"source line height mono");
  src->moveCursor(QTextCursor::Start);
  checkPlainInk(src,sb);
  sourceGlyphs(src);
  const auto numbered = src->document()->find("⑴⑵").block();
  req(numbered.isValid(),"enclosed numerals present");
  const auto digits = srcLine(numbered);
  for (int i=0; i<8; ++i)
    req(qAbs(digits.cursorToX(i+1)-digits.cursorToX(i)-2*sc)<0.1,
        "parenthesized numbers must occupy two source columns");
  req(qAbs(digits.height()-sal.height())<0.1,"numbered rows share the ASCII grid");
 mode->click();app.processEvents();
 // Formula editor check
 ed->load("$$\n\\text{中文}\n$$\n","");page->reflowLayout();app.processEvents();
 QTextCursor fc;for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it)if(FormulaMeta::isFormula(it.fragment().charFormat())){fc=QTextCursor(page->document());fc.setPosition(it.fragment().position());fc.setPosition(fc.position()+1,QTextCursor::KeepAnchor);}
 req(fc.hasSelection(),"formula exists");
 int fp=fc.selectionStart();QTextCursor a(page->document()),z(page->document());a.setPosition(fp);z.setPosition(fp+1);QRect ra=page->cursorRect(a),rz=page->cursorRect(z);QPoint click((ra.left()+rz.left())/2,ra.top()+qMax(ra.height(),rz.height())/2);
 QTest::mouseDClick(page->viewport(),Qt::LeftButton,Qt::NoModifier,click);app.processEvents();
 {
  auto*edit=page->findChild<QPlainTextEdit*>("formulaSource");
  req(edit && edit->isVisible(),"floating formula editor opened");
  std::cerr<<"formula editor font="<<edit->font().family().toStdString()<<" pt="<<edit->font().pointSizeF()<<" text=["<<edit->toPlainText().toStdString()<<"]\n";
  auto b=edit->document()->begin();req(b.text().contains(QStringLiteral("中文")),"formula has cjk");
  if(auto*l=b.layout()){std::cerr<<"formula fmt ranges="<<l->formats().size()<<"\n";for(auto&r:l->formats()){if(r.format.hasProperty(QTextFormat::FontLetterSpacing)||r.format.hasProperty(QTextFormat::FontFamilies))std::cerr<<"  range "<<r.start<<","<<r.length<<" fam="<<r.format.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<r.format.fontPointSize()<<" ls="<<r.format.fontLetterSpacing()<<"\n";}}
  int p=b.text().indexOf(QStringLiteral("中"));
  auto*l=b.layout();req(l&&l->lineCount()>0,"formula layout");
  auto fl=l->lineAt(0);QList<qreal> fx;for(int i=0;i<=b.text().size();++i)fx<<fl.cursorToX(i);
  qreal cell=fx[1]-fx[0];
  std::cerr<<"formula lineH="<<fl.height()<<" cell="<<cell<<" cjkDiff="<<(fx[p+1]-fx[p])<<","<<(fx[p+2]-fx[p+1])<<"\n";
  QTextDocument tpure;tpure.setDefaultFont(edit->document()->defaultFont());QTextCursor tc(&tpure);tc.insertText("AAB");tpure.documentLayout()->documentSize();qreal pureH=tpure.begin().layout()->lineAt(0).height();
  req(qAbs((fx[p+1]-fx[p])-2*cell)<0.1,"formula CJK width 2 cells");
  req(qAbs((fx[p+2]-fx[p+1])-2*cell)<0.1,"formula CJK2 width 2 cells");
   req(qAbs(fl.height()-pureH)<0.1,"formula line height mono");
   edit->moveCursor(QTextCursor::Start);
   checkPlainInk(edit,b);
  QTest::keyClick(edit,Qt::Key_Escape);
 }
 // Check the widget's painted cells, including highlighting and clipping.
 ed->load("`A中中A`\n\n```text\nA中中A\n```\n","");
 QWheelEvent zoom({}, {}, {}, QPoint(0,120*18), Qt::NoButton, Qt::ControlModifier,
                  Qt::NoScrollPhase,false);
 app.sendEvent(page->viewport(),&zoom);
 page->clearFocus();
 app.processEvents();
 const auto pixels=page->viewport()->grab().toImage();
 const auto dpr=pixels.devicePixelRatio();
 int painted=0;
 for(auto b=page->document()->begin();b.isValid();b=b.next()) {
   if(!b.text().contains("A中中A"))continue;
   ++painted;
   QTextCursor c(b);
   c.movePosition(QTextCursor::NextCharacter);
   for(int i=0;i<2;++i) {
     const auto at=page->cursorRect(c);
     c.movePosition(QTextCursor::NextCharacter);
     const int start=qRound(at.left()*dpr),end=qRound(page->cursorRect(c).left()*dpr);
     int lo=end,hi=start;
     for(int x=start;x<end;++x)
       for(int y=qRound(at.top()*dpr);y<qRound((at.bottom()+1)*dpr);++y)
         if(qGray(pixels.pixel(x,y))<140){lo=qMin(lo,x);hi=qMax(hi,x+1);}
     req(hi>lo && qAbs((lo+hi)-(start+end))<=4*dpr,"centered Chinese ink on actual editing surface");
     const auto f=c.charFormat();
     req(!f.hasProperty(QTextFormat::FontStretch),"no stretched glyph in document");
   }
   c.movePosition(QTextCursor::PreviousCharacter,QTextCursor::KeepAnchor);
   page->setTextCursor(c);
   const auto selected=page->viewport()->grab().toImage();
   const auto start=page->cursorRect(c);
   c.setPosition(c.selectionEnd());
   const int end=page->cursorRect(c).left();
   int highlight=0;
   for(int x=qRound(start.left()*dpr);x<qRound(end*dpr);++x)
     for(int y=qRound(start.top()*dpr);y<qRound((start.bottom()+1)*dpr);++y)
       highlight+=selected.pixel(x,y)!=pixels.pixel(x,y);
   req(highlight>(end-start.left())*start.height()*dpr*dpr/3,"selection covers a whole Chinese cell");
   req(page->textCursor().selectedText()=="中" && page->cursorForPosition(start.center()).position()==c.position()-1,
       "cell boundary hit test and selection match");
 }
 req(painted==2,"tested both inline and block ink");
 auto caret=page->document()->find("中中");
 caret.setPosition(caret.selectionStart()+1);
 page->setTextCursor(caret);
 page->setFocus();
 const auto before=page->viewport()->grab().toImage();
 QInputMethodEvent composing("zhong",{});
 app.sendEvent(page,&composing);
 app.processEvents();
 const auto during=page->viewport()->grab().toImage();
 auto *layout=caret.block().layout();
 req(layout->preeditAreaText()=="zhong" && caret.block().text()=="A中中A","preedit stays transient");
 auto line=layout->lineAt(0);
 const auto cell=line.cursorToX(1)-line.cursorToX(0);
 qInfo()<<"composition cell, preedit width"<<cell<<line.cursorToX(7)-line.cursorToX(2);
 QInputMethodQueryEvent query(Qt::ImFont);
 app.sendEvent(page,&query);
 req(qAbs(QFontMetricsF(query.value(Qt::ImFont).value<QFont>()).horizontalAdvance('0')-cell)<0.1,
     "code IME candidate window uses the cell font");
 req(qAbs(line.cursorToX(7)-line.cursorToX(2)-5*cell)<0.2,"Latin preedit after Chinese occupies one cell per letter");
 const auto firstCell=page->cursorRect(QTextCursor(caret.block()));
 const auto previous=QRect(qRound((firstCell.left()+cell+1)*dpr),qRound(firstCell.top()*dpr),
                           qRound((2*cell-3)*dpr),qRound(firstCell.height()*dpr));
 req(before.copy(previous)==during.copy(previous),"preedit keeps previous glyph centered");
 QInputMethodEvent commit;
 commit.setCommitString("中");
 app.sendEvent(page,&commit);
 app.processEvents();
 req(caret.block().text()=="A中中中A" && caret.block().layout()->preeditAreaText().isEmpty(),"composition commit");
 std::cerr<<"ok\n";return 0;
}
} // namespace cjk_product_probe
