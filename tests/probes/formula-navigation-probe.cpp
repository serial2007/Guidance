#include "tests/probe.h"
#include <QtTest/QTest>

namespace formula_navigation_probe {
int run(int argc, char **argv) {
  QTemporaryDir root;
  qputenv("XDG_CACHE_HOME", root.filePath("cache").toUtf8());
  QApplication app(argc, argv);
  app.setApplicationName("GuidanceTest-" + QUuid::createUuid().toString(QUuid::Id128));
  dataDirectory() = root.filePath("book");
  initializePreferences(preferences());
  preferences().setValue("pureMarkdown", false);
  const QDir book(dataDirectory());
  if (!book.mkpath("main/course"))
    qFatal("fixture directory");
  const QString home = "| chapter |\n|---|\n| [first](first.md) |\n| [second](second.md) |";
  QJsonArray entries;
  auto write = [&](QString id, QString body, bool atlas) {
    const auto file = "main/course/" + id + ".md";
    if (!MdStore::writeBytes(book.filePath(file), body.toUtf8()))
      qFatal("fixture write");
    entries.append(QJsonObject{{"sourcePath", id}, {"title", id}, {"file", file},
                               {"kind", atlas ? "first" : "second"}, {"owner", atlas ? "" : "README"}});
  };
  auto chapter = [](const QString &prefix) {
    QString text = prefix + " start";
    for (int i = 0; i < 64; ++i)
      text += QString("\n\nrow %1 \\(\\frac{%2_{%1}}{1+v}\\) and \\(x+1\\)").arg(i).arg(prefix);
    return text;
  };
  const auto first = chapter("a"), second = chapter("b");
  write("README", home, true);
  write("first", first, false);
  write("second", second, false);
  createTestIndex(book, entries);
  NotebookWindow window(book.path());
  if (!window.start("main/course/README.md"))
    qFatal("open index");
  window.resize(1320, 850);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  Branch *branch = nullptr;
  for (auto *widget : window.findChildren<QWidget *>()) {
    if (auto *e = dynamic_cast<Editor *>(widget)) editor = e;
    if (auto *b = dynamic_cast<Branch *>(widget)) branch = b;
  }
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  if (!editor || !branch || !page)
    qFatal("missing notebook controls");
  auto open = [&](const QString &name) {
    auto c = page->document()->find(name);
    if (c.isNull())
      qFatal("missing link");
    c.setPosition(c.selectionStart() + 2);
    QTest::mouseClick(page->viewport(), Qt::LeftButton, {}, page->cursorRect(c).center());
    if (!branch->current() || branch->current()->text(0) != name)
      qFatal("wrong navigation destination");
  };
  auto pending = [&] { return page->document()->property("guidancePendingFormulas").isValid(); };
  auto settle = [&] {
    if (!QTest::qWaitFor([&] { return !pending(); }, 20000))
      qFatal("formula rendering stalled");
    int count = 0;
    for (auto b = page->document()->begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto source = it.fragment().charFormat();
        if (!FormulaMeta::isFormula(source))
          continue;
        QTextCursor at(b);
        at.setPosition(it.fragment().position());
        at.setPosition(at.position()+1, QTextCursor::KeepAnchor);
        if (page->viewpoint().windowed() && !page->viewpoint().visibleBlocks().contains(b.blockNumber()))
          page->alignToViewportTop(at, 24);
        const auto f = page->viewpoint().displayFormat(at);
        if (!FormulaMeta::isFormula(f) ||
            f.stringProperty(FormulaMeta::Source) != source.stringProperty(FormulaMeta::Source))
          qFatal("formula projection lost its source");
        const auto rendered = Formula::renderAsset(source.stringProperty(FormulaMeta::Source), false);
        if (f.doubleProperty(FormulaMeta::WidthAt10) != rendered.widthAt10 ||
            f.doubleProperty(FormulaMeta::HeightAt10) != rendered.heightAt10)
          qFatal("stale formula geometry");
        ++count;
      }
    if (count != 128)
      qFatal("lost formulas");
  };
  open("first");
  if (!pending() || editor->currentMarkdown() != first)
    qFatal("cold navigation waited for all formulas");
  branch->setCurrentItem(nullptr);
  app.processEvents();
  open("second");
  if (!pending())
    qFatal("second cold navigation blocked");
  auto cursor = page->document()->find("start");
  cursor.clearSelection();
  page->setTextCursor(cursor);
  QTest::keyClick(page, Qt::Key_X);
  const auto after = page->textCursor().position();
  settle();
  if (page->textCursor().position() != after || !page->toPlainText().startsWith("b startx") ||
      !editor->stepHistory(false) || editor->currentMarkdown() != second || page->history.canUndo())
    qFatal("a late result changed the page, caret or undo history");
  branch->setCurrentItem(nullptr);
  app.processEvents();
  open("second");
  if (pending() || editor->currentMarkdown() != second)
    qFatal("warm navigation scheduled duplicate work");
  settle();
  if (!window.close())
    qFatal("close notebook");
  QByteArray bytes;
  if (!MdStore::readBytes(book.filePath("main/course/second.md"), bytes) || bytes != second.toUtf8())
    qFatal("background rendering rewrote the source");
  Formula::flushAssets();
  return 0;
}
} // namespace formula_navigation_probe
