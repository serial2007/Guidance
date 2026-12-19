#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace link_format_probe {
static void check(bool ok, const char *why) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", why);
    std::exit(1);
  }
}

static void convert(QAbstractScrollArea *edit, bool enabled = true) {
  QTimer::singleShot(0, edit, [=] {
    auto *menu = qobject_cast<QMenu *>(QApplication::activePopupWidget());
    check(menu, "context menu");
    for (auto *a : menu->actions())
      if (a->text() == "格式化为 Markdown") {
        check(a->isEnabled() == enabled, "requires selection");
        if (enabled)
          a->trigger();
        menu->close();
        return;
      }
    check(false, "missing convert action");
  });
  const QPoint pos(8, 8);
  QContextMenuEvent event(QContextMenuEvent::Mouse, pos, edit->viewport()->mapToGlobal(pos));
  QApplication::sendEvent(edit->viewport(), &event);
  QApplication::processEvents();
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  const TestFonts fonts;
  fonts.apply();
  preferences().setValue("fontSize", 11);
  NotebookWindow window(data.path());
  check(window.start(), "start");
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  QComboBox *size = nullptr;
  for (auto *combo : window.findChildren<QComboBox *>())
    if (combo->isEditable() && combo->findText("24") >= 0 && combo->findText("字体选项…") < 0)
      size = combo;
  check(editor && page && size, "editor");
  auto trigger = [&](const QString &name) {
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == name) {
        check(action->isEnabled(), qPrintable(name));
        action->trigger();
        app.processEvents();
        return;
      }
    check(false, qPrintable(name));
  };
  auto select = [&](const QString &str) {
    auto hit = page->document()->find(str);
    check(!hit.isNull(), qPrintable(str));
    page->setTextCursor(hit);
    app.processEvents();
  };
  auto format = [&](const QString &str) { return page->document()->find(str).charFormat(); };
  const QString url = "https://zh.wikipedia.org/wiki/%E7%A4%BE%E4%BA%A4%E5%AD%A4%E7%AB%8B";
  const QString wiki = "<span style=\"font-size:11.6745pt;font-weight:700\">孤独</span>"
                       "<span style=\"font-size:11.6745pt\">是对</span> [社交孤立](" +
                       url + " \"社交孤立\") 的反应。";
  editor->load(wiki, {});
  const auto link = format("社交孤立");
  check(link.isAnchor() && link.toolTip() == "社交孤立", "original link");
  convert(page, false);
  page->selectAll();
  trigger("增大字号");
  check(format("社交孤立").fontPointSize() == 12 && format("孤独").fontPointSize() == 12,
        "grow includes link label");
  trigger("减小字号");
  check(format("社交孤立").fontPointSize() == 11, "shrink link");
  size->setCurrentText("24");
  QTest::keyClick(size->lineEdit(), Qt::Key_Return);
  app.processEvents();
  check(format("社交孤立").fontPointSize() == 24 && format("是对").fontPointSize() == 24,
        "size combo includes link label");
  trigger("文字颜色");
  check(format("社交孤立").foreground() == link.foreground() &&
        format("是对").foreground().color() == QColor(Qt::red), "preserve only link color");
  select("社交孤立");
  for (auto name : {"加粗", "斜体", "删除线", "上标", "下划线"})
    trigger(name);
  auto verify = [&] {
    auto f = format("社交孤立");
    check(f.isAnchor() && f.anchorHref() == url && f.toolTip() == "社交孤立", "URL and title");
    check(f.fontWeight() >= QFont::Bold && f.fontItalic() && f.fontStrikeOut() &&
          f.fontUnderline() && f.fontPointSize() == 24 &&
          f.verticalAlignment() == QTextCharFormat::AlignSuperScript, "styled link");
  };
  verify();
  const auto md = Markdown::write(page->document());
  const auto rich = RichDocument::write(page->document());
  editor->load(md, {});
  verify();
  editor->load(md, rich);
  verify();
  select("社交孤立");
  convert(page);
  const auto clean = Markdown::write(page->document());
  check(clean.contains("](" + url + " \"社交孤立\")") && !clean.contains("<a ") &&
        format("社交孤立").fontWeight() >= QFont::Bold && format("社交孤立").fontItalic() &&
        format("社交孤立").fontStrikeOut() && format("社交孤立").fontPointSize() <= 0 &&
        format("是对").fontPointSize() == 24 && !editor->isPureMarkdown(), "only selected CSS removed");
  page->undoWithCursor();
  verify();
  editor->load("<span style=\"font-size:18pt;color:#006600;font-weight:700\">甲乙丙</span>", {});
  select("乙");
  convert(page);
  check(format("甲").fontPointSize()==18 && format("丙").fontPointSize()==18 &&
        format("乙").fontPointSize()<=0 && format("乙").fontWeight()>=QFont::Bold &&
        format("乙").foreground().style()==Qt::NoBrush, "partial CSS run");
  editor->load("前 [双语 demo](note.md \"note\") 后", {});
  select("前");
  size->setCurrentText("24");
  QTest::keyClick(size->lineEdit(), Qt::Key_Return);
  trigger("文字颜色");
  trigger("复制格式");
  select("双语 demo");
  trigger("粘贴格式");
  check(format("双语").fontPointSize()==24 && format("demo").anchorHref()=="note.md" &&
        format("demo").foreground()==link.foreground(), "painter keeps destination and color");
  trigger("清除选中格式");
  check(format("demo").anchorHref()=="note.md" && format("demo").fontPointSize()<=0,
        "clear keeps anchor");
  editor->load(wiki, {});
  editor->showSource(true);
  app.processEvents();
  auto *source = window.findChild<QMarkdownTextEdit *>();
  const auto original = source->toPlainText();
  auto c = source->textCursor();
  c.setPosition(0);
  const int end = original.indexOf("</span>") + 7;
  c.setPosition(end, QTextCursor::KeepAnchor);
  source->setTextCursor(c);
  convert(source);
  check(source->toPlainText() == "**孤独**" + original.mid(end),
        "source selection preserves other CSS and links");
  QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
  check(source->toPlainText() == original, "undo conversion");
  return 0;
}
} // namespace link_format_probe
