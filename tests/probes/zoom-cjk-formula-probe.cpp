#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>
#include <iostream>

namespace zoom_cjk_formula_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 TestFonts().apply();preferences().setValue("fontSize",11);preferences().setValue("zoom",2);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1200,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 QString md=QStringLiteral("输出满足 $V_{OH} \\ge V_{OH(\\min)}$ 的最大输入为 $V_{IL}$，输出满足 $V_{OL} \\le V_{OL(\\max)}$ 的最小输入为 $V_{IH}$。\n\n```verilog\ninput WE, RE, // 均为低有效\n```\n");
 ed->load(md,"");app.processEvents();page->reflowLayout();app.processEvents();
 double zoom=ZoomMeta::factor(page->document());double def=page->document()->defaultFont().pointSizeF();
 std::cerr<<"zoomPref="<<preferences().value("zoom").toInt()<<" factor="<<zoom<<" docDefaultDisplay="<<def<<" base="<<def/zoom<<"\n";
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
  std::cerr<<"block code="<<Markdown::code(b)<<" text=["<<b.text().left(25).toStdString()<<"]\n";
  if(auto*l=b.layout())std::cerr<<" line0 h="<<l->lineAt(0).height()<<" asc="<<l->lineAt(0).ascent()<<" desc="<<l->lineAt(0).descent()<<"\n";
  for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)){
    double fs=cf.property(FormulaMeta::FontSize).toDouble();auto im=cf.toImageFormat();
    std::cerr<<"  F base="<<fs<<" display="<<FormulaMeta::displayFontSize(cf,zoom)<<" img="<<im.width()<<"x"<<im.height()<<" padT="<<cf.property(FormulaMeta::InlinePadTop).toDouble()<<" desc="<<cf.property(FormulaMeta::DescentFraction).toDouble()<<" zoomMeta="<<cf.property(ZoomMeta::ImageWidth).toDouble()<<"\n";
  }else{auto t=it.fragment().text();if(!t.trimmed().isEmpty()){std::cerr<<"  T ["<<t.left(12).toStdString()<<"] fam="<<cf.fontFamilies().toStringList().join(",").toStdString()<<" pt="<<cf.fontPointSize()<<" base="<<cf.property(MonoMeta::BasePointSize).toDouble()<<" cjk="<<cf.property(MonoMeta::Cjk).toBool()<<" ls="<<cf.fontLetterSpacing()<<"\n";}}
  }
 }
 QImage img(page->viewport()->size(),QImage::Format_ARGB32);img.fill(Qt::white);QPainter p(&img);page->viewport()->render(&p);p.end();img.save("build/tmp/zoom-cjk-formula-probe.png");
 // Set selection font size to 11 at decimal zoom
 QComboBox*size=nullptr;for(auto*c:d.findChildren<QComboBox*>())if(c->isEditable()&&c->findText("24")>=0&&c->findText("11")>=0){size=c;break;}
 QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);app.processEvents();
 size->setCurrentText("11");QTest::keyClick(size->lineEdit(),Qt::Key_Return);app.processEvents();page->reflowLayout();app.processEvents();
 std::cerr<<"--- after set11 ---\n";
 for(auto b=page->document()->begin();b.isValid();b=b.next()){
  std::cerr<<"block code="<<Markdown::code(b)<<" lineH="<<(b.layout()?b.layout()->lineAt(0).height():-1)<<"\n";
  for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)){double fs=cf.property(FormulaMeta::FontSize).toDouble();auto im=cf.toImageFormat();std::cerr<<"  F base="<<fs<<" display="<<FormulaMeta::displayFontSize(cf,zoom)<<" img="<<im.width()<<"x"<<im.height()<<" padT="<<cf.property(FormulaMeta::InlinePadTop).toDouble()<<" desc="<<cf.property(FormulaMeta::DescentFraction).toDouble()<<"\n";}else{auto t=it.fragment().text();if(!t.trimmed().isEmpty())std::cerr<<"  T ["<<t.left(10).toStdString()<<"] pt="<<cf.fontPointSize()<<" base="<<cf.property(MonoMeta::BasePointSize).toDouble()<<" cjk="<<cf.property(MonoMeta::Cjk).toBool()<<" ls="<<cf.fontLetterSpacing()<<"\n";}}
 }
 QMetaObject::invokeMethod(ed,"refreshContext");
 {QTextCursor cc(page->document());int p=page->toPlainText().indexOf(QStringLiteral("均"));cc.setPosition(p);page->setTextCursor(cc);app.processEvents();QMetaObject::invokeMethod(ed,"refreshContext");std::cerr<<"cursor code cjk sizeCombo=["<<size->currentText().toStdString()<<"]\n";req(size->currentText()=="11","code cjk logical size 11");}
 {QTextCursor f(page->document());for(auto b=page->document()->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(FormulaMeta::isFormula(cf)){f.setPosition(it.fragment().position());break;}}page->setTextCursor(f);app.processEvents();QMetaObject::invokeMethod(ed,"refreshContext");std::cerr<<"cursor formula sizeCombo=["<<size->currentText().toStdString()<<"]\n";req(size->currentText()=="11","formula logical size 11");}
 QImage img2(page->viewport()->size(),QImage::Format_ARGB32);img2.fill(Qt::white);QPainter p2(&img2);page->viewport()->render(&p2);p2.end();img2.save("build/tmp/zoom-cjk-formula-probe-size11.png");
  ed->load("文字 Alpha 和 `waiting[i]`", {});
  auto *doc = page->document();
  page->setTextCursor(doc->find("Alpha"));
  size->setCurrentText("14");
  QTest::keyClick(size->lineEdit(), Qt::Key_Return);
  app.processEvents();
  const auto before = Markdown::write(doc);
  const auto initialZoom = page->viewpoint().displayZoom();
  const auto mirror = page->history.beforeEdit();
  req(qAbs(ZoomMeta::basePointSize(doc->find("Alpha").charFormat()) - 14) < .01, "typed logical size");
  QNativeGestureEvent pinch(Qt::ZoomNativeGesture, QPointingDevice::primaryPointingDevice(),
                            2, {}, {}, {}, .17, {});
  QApplication::sendEvent(page->viewport(), &pinch);
  app.processEvents();
  const auto after = page->viewpoint().displayZoom();
  req(after > initialZoom && Markdown::write(doc) == before, "pinch changes view only");
  req(qAbs(page->viewpoint().displayFormat(doc->find("Alpha")).fontPointSize() - 14 * after) < .01 &&
      size->currentText() == "14", "zoom independent size field");
  req(page->history.beforeEdit() == mirror, "formatted zoom must not clone the undo mirror");
  page->undoWithCursor();
  req(Markdown::authoredPointSize(doc->find("Alpha").charFormat()) == 0 &&
      page->viewpoint().displayZoom() == after, "undo crosses zoom without undoing zoom");
  page->redoWithCursor();
  req(Markdown::write(doc) == before &&
      qAbs(page->viewpoint().displayFormat(doc->find("Alpha")).fontPointSize() - 14 * after) < .01,
      "redo restores authored size at current zoom");
  page->setTextCursor(doc->find("waiting"));
  req(size->currentText() == "11", "inline code logical size after pinch");
  page->setTextCursor(doc->find("文字"));
  req(size->currentText() == "11", "inherited logical size after pinch");
  {
    WritingPage view;
    view.resize(680, 540);
    QFont font("宋体", 72);
    view.document()->setDefaultFont(font);
    view.setPlainText("これわ\ndsds");
    view.show();
    app.processEvents();
    QTextEdit::ExtraSelection issue;
    issue.cursor = view.document()->find("これわ");
    issue.format.setProperty(WritingPage::GrammarWave, QColor("#e53935"));
    auto second = issue;
    second.cursor = view.document()->find("dsds");
    view.setExtraSelections({issue, second});
    const auto shot = view.viewport()->grab().toImage();
    if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
      shot.save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + QString("/wave-%1.png").arg(shot.devicePixelRatio()));
    int bands = 0;
    bool last = false;
    for (int y = 0; y < shot.height(); ++y) {
      bool ink = false;
      for (int x = 0; x < shot.width(); ++x) {
        const auto pixel = shot.pixel(x, y);
        if (qRed(pixel) - qGreen(pixel) > 75) {
          ink = true;
          break;
        }
      }
      bands += ink && !last;
      last = ink;
    }
    req(bands == 2, "both grammar waves painted");
  }
  return 0;}
} // namespace zoom_cjk_formula_probe
