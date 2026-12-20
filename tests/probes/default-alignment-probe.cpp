#include "tests/probe.h"

namespace default_alignment_probe {
static void check(bool ok, const char *reason) {
  if (!ok)
    qFatal("default alignment: %s", reason);
}

static QAction *action(NotebookWindow &window, const QString &name) {
  for (auto *a : window.findChildren<QAction *>())
    if (a->objectName() == name || a->text() == name)
      return a;
  qFatal("missing action: %s", qPrintable(name));
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir temp;
  const auto store = temp.filePath("library"), file = temp.filePath("日记.md");
  dataDirectory() = store;
  initializePreferences(preferences());
  const QByteArray body = QString("inherit " + QString("正文自动折行。").repeated(60) +
                                  "\n\nleft\n\nright\n\njustify\n\n`mono`\n\n```cpp\nexample();\n```").toUtf8();
  check(QDir().mkpath(store) && MdStore::writeBytes(file, body), "fixture");
  auto open = [&](NotebookWindow &window) {
    check(window.start(), "open");
    window.show();
    app.processEvents();
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    check(page, "body");
    return page;
  };
  {
    NotebookWindow window(store, file);
    auto *page = open(window);
    auto *doc = page->document();
    auto paragraph = doc->find("inherit");
    const auto code = doc->find("example");
    check(!paragraph.isNull() && paragraph.blockFormat().alignment() == Qt::AlignJustify &&
          doc->find("mono").blockFormat().alignment() == Qt::AlignLeft &&
          Markdown::code(code.block()) && code.blockFormat().alignment() == Qt::AlignLeft, "initial alignment");
    auto *justify = action(window, "defaultBodyJustify");
    auto *left = action(window, "defaultBodyLeft");
    check(justify->isChecked() && !left->isChecked(), "default setting");
    auto *defaults = qobject_cast<QMenu *>(left->parent());
    auto *view = action(window, "视图(&V)")->menu();
    check(defaults && view && view->actions().contains(defaults->menuAction()), "view menu defaults");
    page->setTextCursor(paragraph);
    const auto title = window.windowTitle();
    const auto unstyled = RichDocument::write(doc);
    check(action(window, "左对齐")->isEnabled() && action(window, "两端对齐")->isEnabled(),
          "Markdown toolbar controls default");
    action(window, "左对齐")->trigger();
    app.processEvents();
    check(paragraph.blockFormat().alignment() == Qt::AlignLeft && RichDocument::write(doc) == unstyled,
          "view-only alignment omitted from HTML");
    page->setReadOnly(true);
    action(window, "两端对齐")->trigger();
    app.processEvents();
    check(paragraph.blockFormat().alignment() == Qt::AlignJustify && page->isReadOnly() &&
          page->textCursor().selectedText() == "inherit" && !page->history.canUndo() &&
          window.windowTitle() == title, "read-only view, selection and history");
    page->setReadOnly(false);
    action(window, "源码")->trigger();
    app.processEvents();
    auto *source = window.findChild<QMarkdownTextEdit *>();
    check(source && source->isVisible() && source->toPlainText().toUtf8() == body &&
          source->document()->begin().blockFormat().alignment() == Qt::AlignLeft, "source remains left");
    action(window, "源码")->trigger();
    app.processEvents();
    left->trigger();
    action(window, "保存")->trigger();
    QByteArray saved;
    check(MdStore::readBytes(file, saved) && saved == body && !QFile::exists(MdStore::richFile(file)),
          "no rewrite or companion");
    check(window.close(), "close");
  }
  {
    NotebookWindow window(store, file);
    auto *page = open(window);
    check(page->document()->begin().blockFormat().alignment() == Qt::AlignLeft, "persisted preference");
    action(window, "defaultBodyJustify")->trigger();
    action(window, "Markdown")->trigger();
    page->setTextCursor(page->document()->find("inherit"));
    const auto unstyled = RichDocument::write(page->document());
    for (auto name : {"居中", "右对齐", "左对齐", "两端对齐"}) {
      auto *a = action(window, name);
      QToolButton *button = nullptr;
      for (auto *b : window.findChildren<QToolButton *>())
        if (b->defaultAction() == a)
          button = b;
      check(button, "alignment tool button");
      const bool eligible = a->data() == int(Qt::AlignLeft) || a->data() == int(Qt::AlignJustify);
      check((button->contextMenuPolicy() == Qt::CustomContextMenu) == eligible, "only body defaults");
      if (!eligible)
        continue;
      const auto pos = button->rect().center();
      QContextMenuEvent event(QContextMenuEvent::Mouse, pos, button->mapToGlobal(pos));
      QApplication::sendEvent(button, &event);
      auto *menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
      check(menu && menu->actions().size() == 1 && menu->actions().first()->text() == "设置为默认",
            "default popup");
      menu->actions().first()->trigger();
      menu->close();
      check(page->document()->begin().blockFormat().alignment() == Qt::Alignment(a->data().toInt()) &&
            RichDocument::write(page->document()) == unstyled && !page->history.canUndo(),
            "default applies without formatting selection");
    }
    for (auto pair : {qMakePair("left", "左对齐"), qMakePair("right", "右对齐"), qMakePair("justify", "两端对齐")}) {
      page->setTextCursor(page->document()->find(pair.first));
      action(window, pair.second)->trigger();
    }
    action(window, "defaultBodyLeft")->trigger();
    check(page->document()->find("justify").blockFormat().alignment() == Qt::AlignJustify,
          "explicit justification overrides left default");
    action(window, "保存")->trigger();
    check(!QFile::exists(MdStore::richFile(file)) && window.close(), "save explicit alignments");
  }
  {
    NotebookWindow window(store, file);
    auto *page = open(window);
    auto *doc = page->document();
    action(window, "defaultBodyJustify")->trigger();
    check(doc->begin().blockFormat().alignment() == Qt::AlignJustify &&
          doc->find("left").blockFormat().alignment() == Qt::AlignLeft &&
          doc->find("right").blockFormat().alignment().testFlag(Qt::AlignRight) &&
          doc->find("justify").blockFormat().alignment() == Qt::AlignJustify &&
          doc->find("example").blockFormat().alignment() == Qt::AlignLeft, "explicit alignments survive reopen");
    check(window.close(), "close styled file");
  }
  return 0;
}
} // namespace default_alignment_probe
