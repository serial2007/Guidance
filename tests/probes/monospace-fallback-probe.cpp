#include "tests/probe.h"
#include <QtTest/QTest>

namespace monospace_fallback_probe {
static const QString sample=QStringLiteral("A →😗中⇨é👩‍💻B");
static void checkGrid(const QTextBlock &block, const char *context) {
  const auto composition=MonoMetrics::Preedit::of(block.layout());
  const int first=composition.count ? composition.at : block.text().indexOf(sample);
  if (first<0 || !block.layout()->lineCount()) qFatal("%s: missing grid",context);
  const auto line=block.layout()->lineForTextPosition(first);
  const auto cell=line.cursorToX(first+2)-line.cursorToX(first+1);
  if (cell<=0) qFatal("%s: missing space",context);
  int at=first;
  for (auto part:QStringList{"A"," ","→","😗","中","⇨","é","👩‍💻","B"}) {
    const int cells=part=="😗" || part=="中" || part=="👩‍💻" ? 2 : 1;
    const auto width=line.cursorToX(at+part.size())-line.cursorToX(at);
    if (qAbs(width-cells*cell)>.06)
      qFatal("%s: %s takes %.4f cells, expected %d",context,qPrintable(part),width/cell,cells);
    at+=part.size();
  }
}
static void checkPreedit(QPlainTextEdit *edit) {
  const auto original=edit->toPlainText();
  QInputMethodEvent event(sample,{});
  QApplication::sendEvent(edit,&event);
  QApplication::processEvents();
  edit->viewport()->grab();
  const auto row=edit->textCursor().block();
  if (row.layout()->preeditAreaText()!=sample) qFatal("missing candidate");
  checkGrid(row,"preedit");
  QInputMethodEvent cancel;
  QApplication::sendEvent(edit,&cancel);
  if (edit->toPlainText()!=original) qFatal("preedit changed document");
}
int run(int argc,char **argv) {
  QApplication app(argc,argv);
  QTemporaryDir root;
  dataDirectory()=root.path();
  initializePreferences(preferences());
  NotebookWindow window(root.path());
  if (!window.start()) return 2;
  window.setAttribute(Qt::WA_DontShowOnScreen);
  window.resize(1200,740);
  window.show();
  Editor *editor=nullptr;
  for (auto *widget:window.findChildren<QWidget *>())
    if ((editor=dynamic_cast<Editor *>(widget))) break;
  auto *page=dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!editor || !page) return 3;
  const QString text="before `"+sample+"` after\n\n~~~cpp\n"+sample+"\n~~~\n\n$"+sample+"\n\n|A|B|\n|---|---|\n|`"+sample+"`|test|";
  editor->load(text,{});
  page->reflowLayout();
  app.processEvents();
  page->viewport()->grab();
  int seen=0;
  for (auto b=page->document()->begin();b.isValid();b=b.next())
    if (b.text().contains(sample)) {
      checkGrid(b,Markdown::code(b)?"block":QTextCursor(b).currentTable()?"table":"inline");
      ++seen;
    }
  if (seen!=4) qFatal("missing rendered rows: %d",seen);
  editor->showSource(true);
  app.processEvents();
  auto *source=editor->findChild<QMarkdownTextEdit *>();
  source->viewport()->grab();
  checkGrid(source->document()->begin(),"source");
  checkPreedit(source);
  editor->showSource(false);
  if (editor->currentMarkdown()!=text) qFatal("grid changed Markdown");
  FormulaSourceEdit formula;
  formula.setAttribute(Qt::WA_DontShowOnScreen);
  formula.display=[] { return false; };
  formula.setFont(MarkdownSourceEdit::gridFont());
  formula.document()->setDefaultFont(formula.font());
  Formula::Highlighter highlighter(formula.document());
  formula.resize(900,150);
  formula.setPlainText(sample);
  formula.show();
  app.processEvents();
  formula.viewport()->grab();
  checkGrid(formula.document()->begin(),"formula");
  checkPreedit(&formula);
  return 0;
}
}
