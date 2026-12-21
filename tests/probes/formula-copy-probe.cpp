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
 req(!html.isEmpty()&&html.contains("data:image/png;base64,"),"html embeds png data uri");
 req(!html.contains("assets/formula-svg"),"no relative asset url in external html");
 req(hasImg,"single formula provides image data");
 QImage clipImg=qvariant_cast<QImage>(mime->imageData());req(!clipImg.isNull()&&clipImg.width()>40,"clipboard image nonempty");
 QTextDocument external;external.setHtml(html);QImage embedded;for(auto b=external.begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto cf=it.fragment().charFormat();if(cf.isImageFormat())embedded=qvariant_cast<QImage>(external.resource(QTextDocument::ImageResource,QUrl(cf.toImageFormat().name())));}
  req(!embedded.isNull(),"external html image resolves");
  page->setFocus();
  for (bool readOnly : {true, false}) {
    page->setReadOnly(readOnly);
    app.clipboard()->setText("before copy");
    QTest::keySequence(page, QKeySequence(QKeySequence::Copy));
    mime=app.clipboard()->mimeData();
    req(mime->hasImage() && !mime->hasText() && !mime->hasHtml() &&
        QImage::fromData(mime->data("image/png")).size()==clipImg.size(),
        "standard copy gives browsers a formula image");
    req(mime->hasFormat("application/x-guidance-rich"),"editable formula payload");
  }
  page->copyPlain();
  mime=QApplication::clipboard()->mimeData();
  req(mime->text()==txt && !mime->hasImage() && !mime->hasHtml(),
      "single formula plain copy supplies only the LaTeX text");
 // Mixed selection copy
 QTextCursor all(page->document());all.select(QTextCursor::Document);page->setTextCursor(all);page->copyRich();app.processEvents();
 mime=QApplication::clipboard()->mimeData();txt=mime->text();html=mime->html();
 std::cerr<<"mixed text=["<<txt.toStdString()<<"] html has data="<<html.contains("data:image/png;base64,")<<" hasImg="<<mime->hasImage()<<"\n";
 req(txt.contains("输出为 $0.7V_{CC}$ 的阈值。"),"mixed plain includes formula source");
 req(html.contains("data:image/png;base64,"),"mixed html embeds formula png");
 // copyPlain
 page->copyPlain();app.processEvents();req(QApplication::clipboard()->text()=="输出为 $0.7V_{CC}$ 的阈值。","copyPlain formula source");
 // Display formula copy
 ed->load("$$\n\\frac{1}{2}\n$$\n","");page->reflowLayout();app.processEvents();fc=formulaCursor(page->document());req(fc.hasSelection(),"display formula");
 page->setTextCursor(fc);page->copyRich();app.processEvents();mime=QApplication::clipboard()->mimeData();
 std::cerr<<"display text=["<<mime->text().toStdString()<<"] hasImg="<<mime->hasImage()<<"\n";
 req(mime->text().contains("$$")&&mime->text().contains("\\frac{1}{2}"),"display plain markdown");
 req(mime->html().contains("data:image/png;base64,"),"display html embeds png");
 std::cerr<<"ok\n";return 0;
}
} // namespace formula_copy_probe
