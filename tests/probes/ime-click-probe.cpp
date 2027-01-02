#include "tests/probe.h"
#include <QtTest/QTest>

namespace ime_click_probe {
static void require(bool ok,const char *host,const char *what) {
  if (!ok) qFatal("IME click [%s]: %s",host,what);
}

template<class Edit>
static void exercise(const char *name) {
  QWidget window;
  QVBoxLayout layout(&window);
  Edit edit;
  QLineEdit other;
  layout.addWidget(&edit);
  layout.addWidget(&other);
  const QString text=QStringLiteral("ABCDEFGHIJK\nsecond line\nlast line");
  edit.setPlainText(text);
  window.resize(680,360);
  window.show();
  window.activateWindow();
  edit.setFocus();
  QApplication::processEvents();
  require(edit.hasFocus(),name,"initial focus");
  auto draft=[&](const QString &value) {
    QInputMethodEvent event(value,{{QInputMethodEvent::Cursor,int(value.size()),1,{}}});
    QApplication::sendEvent(&edit,&event);
    QApplication::processEvents();
    edit.viewport()->grab();
  };
  auto commit=[&] {
    QInputMethodEvent event;
    event.setCommitString(QStringLiteral("中"));
    QApplication::sendEvent(&edit,&event);
    QApplication::processEvents();
  };
  auto reset=[&](int a,int b) {
    edit.setFocus();
    edit.setPlainText(text);
    QTextCursor c(edit.document());
    c.setPosition(a);
    c.setPosition(b,QTextCursor::KeepAnchor);
    edit.setTextCursor(c);
    QApplication::processEvents();
    draft("pin");
    draft("pinyin");
    require(edit.document()->begin().layout()->preeditAreaText()=="pinyin",name,"no preview");
    require(edit.toPlainText()==text,name,"preview entered document");
  };
  auto clear=[&] {
    for (auto b=edit.document()->begin();b.isValid();b=b.next())
      require(b.layout()->preeditAreaText().isEmpty(),name,"orphaned preedit after moving focus");
  };
  reset(3,3);
  QTest::mouseClick(&other,Qt::LeftButton);
  QApplication::processEvents();
  require(other.hasFocus(),name,"focus did not move");
  clear();
  require(edit.toPlainText()==text,name,"uncommitted composition became text on focus loss");

  for (bool reverse:{false,true}) {
    const int a=reverse?7:3,b=reverse?3:7;
    reset(a,b);
    require(edit.inputCursor().anchor()==a && edit.inputCursor().position()==b,
            name,"preview invalidated the selection");
    QTest::mouseClick(&other,Qt::LeftButton);
    QApplication::processEvents();
    clear();
    require(edit.textCursor().anchor()==a && edit.textCursor().position()==b,
            name,"focus cancellation dropped the original selection");
    reset(a,b);
    commit();
    require(edit.toPlainText()==QString(text).replace(3,4,QStringLiteral("中")),
            name,"commit did not replace the selection once");

    reset(a,b);
    auto target=QTextCursor(edit.document()->findBlockByNumber(1));
    target.movePosition(QTextCursor::Right,QTextCursor::MoveAnchor,2);
    const int pos=target.position();
    QTest::mouseClick(edit.viewport(),Qt::LeftButton,{},edit.cursorRect(target).center());
    QApplication::processEvents();
    clear();
    require(edit.toPlainText()==text && edit.textCursor().position()==pos &&
            !edit.inputCursor().hasSelection(),name,"old composition captured the click");
    draft("zh");
    commit();
    require(edit.toPlainText()==QString(text).insert(pos,QStringLiteral("中")),
            name,"new composition committed at an old position");
  }
}

int run(int argc,char **argv) {
  QApplication app(argc,argv);
  QTemporaryDir root;
  require(root.isValid(),"setup","temporary directory");
  dataDirectory()=root.path();
  initializePreferences(preferences());
  exercise<WritingPage>("body");
  exercise<MarkdownSourceEdit>("source");
  exercise<FormulaSourceEdit>("formula");
  return 0;
}
} // namespace ime_click_probe
