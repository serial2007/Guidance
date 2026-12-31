#include "tests/probe.h"
#include "tests/testfonts.h"
#include "tests/viewportpixels.h"
#include <QtTest/QTest>

namespace list_composition_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir profile;
  dataDirectory() = profile.path();
  initializePreferences(preferences());
  TestFonts{}.apply();
  preferences().setValue("fontSize", 11);
  preferences().setValue("bodyZoomFactor", 1.35);
  preferences().setValue("paragraph/justify", false);
  applyCursorBlink(false);
  QWidget host;
  host.resize(1100, 680);
  Editor editor;
  editor.setParent(&host);
  editor.setGeometry(7, 7, 1050, 630);
  host.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  if (!page) return 1;
  const auto flush = [&] { app.processEvents(); app.processEvents(); };
  for (QString prefix : {"- ", "1. ", "- [ ] ", "  - [x] "}) {
    for (QString text : {"也就是", "Apple"}) {
      editor.loadFile("- above\n" + prefix + text + "\n- below", {});
      page->setFocus();
      const auto block = page->document()->find(text).block();
      if (!block.isValid() || !block.textList()) return 2;
      QTextCursor end(block);
      end.movePosition(QTextCursor::EndOfBlock);
      editor.setEditingCursor(end);
      flush();
      if (!page->hasFocus() || page->viewpoint().windowed() !=
          (qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1)) return 3;
      // Freeze the sample in viewport coordinates. The native caret box
      // follows the tallest run and is not a reference during composition.
      const auto first = page->cursorRect(QTextCursor(block));
      const QRect area(first.x()-40, first.y()-3, 38, first.height()+6);
      const auto marker = [&] { return viewportPixels(page->viewport(), area); };
      const auto prefixInk = [&] {
        return viewportPixels(page->viewport(), {qreal(first.x()), qreal(first.y()), 22, qreal(first.height())});
      };
      const auto initial = marker(), letters = prefixInk();
      bool ink = false;
      for (int y = 0; y < initial.height(); ++y)
        for (int x = 0; x < initial.width(); ++x)
          ink |= qGray(initial.pixel(x,y)) < 128;
      if (!ink) qFatal("Missing list marker for %s", qPrintable(prefix));
      const auto check = [&](const char *phase) {
        flush();
        if (initial != marker() || letters != prefixInk())
          qFatal("Existing ink moved during %s in %s%s", phase, qPrintable(prefix), qPrintable(text));
      };
      auto draft = [&](QString word, int pos, bool visible) {
        QInputMethodEvent e(word, {{QInputMethodEvent::Cursor, pos, int(visible), {}}});
        QApplication::sendEvent(page, &e);
        check("preedit");
        if (block.layout()->preeditAreaText() != word || block.text() != text)
          qFatal("Preedit must stay transient");
      };
      const QRect endRect = page->cursorRect(end);
      const auto composition = [&] {
        return viewportPixels(page->viewport(), {qreal(endRect.left()-3), qreal(first.y()-6),
                                                 120, qreal(first.height()+12)});
      };
      draft("pin", 1, true);
      const auto middle = composition();
      draft("pin", 1, false);
      const auto hidden = composition();
      draft("pin", 0, true);
      const auto start = composition();
      if (start == hidden || start == middle || hidden == middle)
        qFatal("IME caret position or hidden state lost");
      draft("pinyin", 0, false);
      draft("中文", 0, true);
      draft({}, 0, false);
      if (page->history.canUndo()) return 4;
      draft("ni", 2, true);
      QInputMethodEvent commit;
      commit.setCommitString("你");
      QApplication::sendEvent(page, &commit);
      check("commit");
      QTest::keyClick(page, Qt::Key_A);
      check("typing");
      QTest::keyClick(page, Qt::Key_Backspace);
      check("backspace");
      if (block.text() != text+"你") return 5;
    }
  }
  // Tall objects change the first line ascent, not the marker font.
  // Compare the entire marker band. Testing only its nominal location
  // can miss the half of a disc left behind by a second paint pass.
  for (bool full : {false,true}) {
    preferences().setValue("fullHeightInlineFormulas",full);
    for (const auto &prefix : QStringList{"- ","* ","+ ","- [ ] ","- [x] "}) {
      const QString formula=QStringLiteral("$\\frac{1}{\\frac{1}{x}}$");
      editor.loadFile(prefix+"height "+formula+" text\n\nfollowing paragraph",{});
      page->reflowLayout();
      flush();
      const auto first=page->document()->begin();
      const auto gutter=page->viewpoint().listGutter(first);
      if (gutter.native.isEmpty() || gutter.shift) qFatal("Geometric marker requires one native pass");
      const auto marker=gutter.aligned().translated(-page->viewpoint().offset());
      const auto text=page->cursorRect(QTextCursor(first));
      const auto frame=page->viewport()->grab().toImage();
      const auto scale=frame.devicePixelRatio();
      QRect ink;
      int bands=0;
      bool previous=false;
      for (int y=qMax(0,qFloor(text.top()*scale));y<qMin(frame.height(),qCeil((text.bottom()+1)*scale));++y) {
        bool occupied=false;
        for (int x=qMax(0,qFloor((marker.left()-3)*scale));x<qMin(frame.width(),qFloor((text.left()-2)*scale));++x) {
          if (qGray(frame.pixel(x,y))>=160) continue;
          ink |= QRect(x,y,1,1);
          occupied=true;
        }
        if (occupied && !previous) ++bands;
        previous=occupied;
      }
      if (bands!=1 || !marker.adjusted(-2,-2,2,2).contains(ink.center()/scale))
        qFatal("Split or missing geometric marker for %s",qPrintable(prefix));
    }
  }
  return 0;
}
} // namespace list_composition_probe
