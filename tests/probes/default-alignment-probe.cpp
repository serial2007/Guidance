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
  Q_UNREACHABLE();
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
  {
    preferences().setValue("paragraph/global", QVariantList{0, 0, 0, 0, 18, 125});
    preferences().setValue("bodyZoomFactor", 1.6409772321269165);
    const QString items = QStringLiteral(R"md(数据链路层提供的基本功能包括：

- 数据链路管理（链路的建立、维护和释放）
- 帧定界（成帧和帧同步）
- 流量控制
- 差错控制
- 数据区分（区分业务数据与控制信息）
- 透明传输
- 寻址和介质访问控制。)md");
    const QString wrapped = QString("链路的建立、维护和释放，帧定界与流量控制。").repeated(6);
    const auto input = QString("# 标题\n\n" + items + "\n\n1. " + wrapped + "\n\n- [ ] " + wrapped +
                               "\n\n> " + wrapped + "\n\n`inline`\n\n```\ncode\n```").toUtf8();
    check(MdStore::writeBytes(file, input), "list fixture");
    NotebookWindow window(store, file);
    auto *page = open(window);
    page->setSideLayout(305, 24);
    auto *doc = page->document();
    const auto title = window.windowTitle();
    auto *justify = action(window, "两端对齐");
    check(page->pureMarkdown && justify->isChecked(), "heading must not misreport the default");
    auto verify = [&](bool on) {
      app.processEvents();
      int items = 0, quotes = 0, wrapped = 0;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        if (page->viewpoint().windowed() && !page->viewpoint().visibleBlocks().contains(b.blockNumber()))
          page->alignToViewportTop(QTextCursor(b), 20);
        const auto f = page->viewpoint().displayBlockFormat(b);
        const bool quote = f.intProperty(QTextFormat::BlockQuoteLevel);
        if (!b.textList() && !quote)
          continue;
        items += b.textList() != nullptr;
        quotes += quote;
        check(f.alignment() == (on ? Qt::AlignJustify : Qt::AlignLeft), "prose default");
        check(!LayoutMeta::logicalAlignment(f).hasProperty(QTextFormat::BlockAlignment),
              "display default became an explicit style");
        if (!on || b.layout()->lineCount() < 2)
          continue;
        ++wrapped;
        for (int i = 0; i + 1 < b.layout()->lineCount(); ++i) {
          const auto line = b.layout()->lineAt(i);
          if (qAbs(line.width() - line.horizontalAdvance()) > 1.1)
            qFatal("ragged list/quote: %s row %d, %g of %g", qPrintable(b.text().left(12)), i,
                   line.horizontalAdvance(), line.width());
        }
      }
      check(items == 9 && quotes == 1 && (!on || wrapped >= 4), "missing list/quote rows");
      check(doc->find("code").blockFormat().alignment() == Qt::AlignLeft &&
            doc->find("inline").blockFormat().alignment() == Qt::AlignLeft, "code follows its own alignment");
    };
    verify(true);
    page->setTextCursor(doc->find("流量控制"));
    check(justify->isChecked(), "Markdown list toolbar");
    action(window, "左对齐")->trigger();
    verify(false);
    page->setTextCursor(doc->find("code"));
    justify->trigger();
    verify(true);
    check(justify->isChecked(), "code caret does not override Markdown toolbar");
    check(window.windowTitle() == title && !page->history.canUndo(), "view preference created an edit");
    action(window, "保存")->trigger();
    QByteArray saved;
    check(MdStore::readBytes(file, saved) && saved == input, "implicit alignment rewrote list source");
    action(window, "Markdown")->trigger();
    page->setTextCursor(page->document()->find("流量控制"));
    action(window, "左对齐")->trigger();
    action(window, "保存")->trigger();
    check(window.close(), "save list alignment");
  }
  {
    NotebookWindow window(store, file);
    auto *page = open(window);
    auto *doc = page->document();
    check(!page->pureMarkdown && doc->find("流量控制").blockFormat().alignment() == Qt::AlignLeft &&
          doc->find("差错控制").blockFormat().alignment() == Qt::AlignJustify,
          "explicit list alignment must survive without leaking to the next item");
    action(window, "Markdown")->trigger();
    check(page->document()->find("流量控制").blockFormat().alignment() == Qt::AlignJustify,
          "Markdown must hide local list alignment");
    check(window.close(), "close list");
  }
  return 0;
}
} // namespace default_alignment_probe
