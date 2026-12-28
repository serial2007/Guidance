#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace formula_copy_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static QTextCursor formulaCursor(QTextDocument*doc){for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){if(FormulaMeta::isFormula(it.fragment().charFormat())){QTextCursor c(doc);c.setPosition(it.fragment().position());c.setPosition(c.position()+1,QTextCursor::KeepAnchor);return c;}}return {};}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 ed->load("输出为 $0.7V_{CC}$ 的阈值。\n","");page->reflowLayout();app.processEvents();
 auto fc=formulaCursor(page->document());req(fc.hasSelection(),"formula exists");
 page->setTextCursor(fc);page->copyRich();app.processEvents();
 auto*mime=QApplication::clipboard()->mimeData();req(mime,"mime");
 QString txt=mime->text();QString html=mime->html();bool hasImg=mime->hasImage();
 std::cerr<<"single formula text=["<<txt.toStdString()<<"] htmlLen="<<html.size()<<" hasImg="<<hasImg<<"\n";
 req(txt=="$0.7V_{CC}$","plain formula markdown");
  auto htmlText = [](const QString &markup) {
    return QTextDocumentFragment::fromHtml(markup).toPlainText();
  };
  req(!hasImg && !html.contains("<img") && htmlText(html).contains(txt),
      "HTML readers receive inline LaTeX text");
  req(!html.contains("assets/formula-svg"),"no relative asset url in external html");
  page->setFocus();
  for (bool readOnly : {true, false}) {
    page->setReadOnly(readOnly);
    app.clipboard()->setText("before copy");
    QTest::keySequence(page, QKeySequence(QKeySequence::Copy));
    mime=app.clipboard()->mimeData();
    req(!mime->hasImage() && mime->text() == txt && htmlText(mime->html()).contains(txt),
        "standard copy gives browsers LaTeX");
    req(mime->hasFormat("application/x-guidance-rich"),"editable formula payload");
  }
  QTimer::singleShot(0, [&] {
    auto *menu=qobject_cast<QMenu *>(app.activePopupWidget());
    req(menu,"formula context menu");
    for(auto *action:menu->actions())
      if(action->text()=="复制图片") { action->trigger(); menu->close(); return; }
    req(false,"copy picture action missing");
  });
  auto begin=fc;
  begin.setPosition(fc.selectionStart());
  const auto pos=(page->cursorRect(begin).center()+page->cursorRect(fc).center())/2;
  QContextMenuEvent event(QContextMenuEvent::Keyboard,pos,page->viewport()->mapToGlobal(pos));
  QApplication::sendEvent(page->viewport(),&event);
  mime=app.clipboard()->mimeData();
  req(mime->hasImage() && !mime->hasText() && !mime->hasHtml() &&
      QImage::fromData(mime->data("image/png")).width()>40,"explicit formula picture is PNG");
  page->copyPlain();
  mime=QApplication::clipboard()->mimeData();
  req(mime->text()==txt && !mime->hasImage() && !mime->hasHtml(),
      "single formula plain copy supplies only the LaTeX text");
 // Mixed selection copy
 QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);page->copyRich();app.processEvents();
 mime=QApplication::clipboard()->mimeData();txt=mime->text();html=mime->html();
 std::cerr<<"mixed text=["<<txt.toStdString()<<"] html has data="<<html.contains("data:image/png;base64,")<<" hasImg="<<mime->hasImage()<<"\n";
 req(txt.contains("输出为 $0.7V_{CC}$ 的阈值。"),"mixed plain includes formula source");
 req(!mime->hasImage() && htmlText(html).contains("输出为 $0.7V_{CC}$ 的阈值。"),"mixed HTML has inline LaTeX");
 // copyPlain
 page->copyPlain();app.processEvents();req(QApplication::clipboard()->text()=="输出为 $0.7V_{CC}$ 的阈值。\n","copyPlain preserves the formula and selected final paragraph");
 // Display formula copy
 ed->load("$$\n\\frac{1}{2}\n$$\n","");page->reflowLayout();app.processEvents();fc=formulaCursor(page->document());req(fc.hasSelection(),"display formula");
 page->setTextCursor(fc);page->copyRich();app.processEvents();mime=QApplication::clipboard()->mimeData();
 std::cerr<<"display text=["<<mime->text().toStdString()<<"] hasImg="<<mime->hasImage()<<"\n";
 req(mime->text().contains("$$")&&mime->text().contains("\\frac{1}{2}"),"display plain markdown");
 req(!mime->hasImage() && htmlText(mime->html()).contains(mime->text().trimmed()),
     "display HTML preserves LaTeX delimiters and line breaks");
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_copy_probe
