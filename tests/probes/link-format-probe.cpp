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
      check(a->text() != "全文格式化为 Markdown", "whole document conversion stays out of context menu");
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
  auto *size = window.findChild<QComboBox *>("fontSize");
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
  const QString url = "https://example.org/wiki/Demo";
  const QString simple = "[链接](paper.md \"note\")";
  QTextDocument older;
  Markdown::read(&older, simple);
  QTextCharFormat oldInk;
  oldInk.setForeground(QColor("#1d99f3"));
  older.find("链接").mergeCharFormat(oldInk);
  editor->load(simple, RichDocument::write(&older));
  for (bool pure : {false, true, false}) {
    editor->setPureMarkdownMode(pure);
    auto f = format("链接");
    check(f.foreground() == page->palette().link() && f.anchorHref()=="paper.md" && f.toolTip()=="note",
          "consistent link brush and destination across views");
  }
  preferences().setValue("highlightColor", "#ffdd44");
  editor->load("前 [甲beta乙](paper.md \"note\") 后", {});
  auto checkLink = [&](bool marked) {
    for (const auto *label : {"甲", "beta", "乙"}) {
      const auto f = format(label);
      check(f.anchorHref() == "paper.md" && f.toolTip() == "note" &&
            f.foreground() == page->palette().link(), "partial edit preserves link identity and ink");
      check(marked && QString(label) == "beta" ? f.background().color() == QColor("#ffdd44") :
            f.background().style() == Qt::NoBrush, "highlight only the selected part of a link");
    }
  };
  select("beta");
  trigger("高亮");
  checkLink(true);
  page->undoWithCursor();
  checkLink(false);
  page->redoWithCursor();
  checkLink(true);
  select("beta");
  trigger("文字颜色");
  checkLink(true);
  const auto highlighted = editor->currentMarkdown();
  editor->load(highlighted, {});
  checkLink(true);
  select("beta");
  trigger("复制格式");
  select("后");
  trigger("粘贴格式");
  check(format("后").background().color()==QColor("#ffdd44") && !format("后").isAnchor(),
        "paint highlight without copying the link");
  select("beta");
  trigger("高亮");
  checkLink(false);
  select("后");
  trigger("复制格式");
  select("beta");
  trigger("粘贴格式");
  checkLink(true);
  trigger("清除选中格式");
  checkLink(false);
  const QString wiki = "<span style=\"font-size:11.6745pt;font-weight:700\">示例</span>"
                       "<span style=\"font-size:11.6745pt\">链接</span> [目标文档](" +
                       url + " \"目标文档\") 文本。";
  editor->load(wiki, {});
  const auto link = format("目标文档");
  check(link.isAnchor() && link.toolTip() == "目标文档", "original link");
  convert(page, false);
  page->selectAll();
  trigger("增大字号");
  check(format("目标文档").fontPointSize() == 12 && format("示例").fontPointSize() == 12,
        "grow includes link label");
  trigger("减小字号");
  check(format("目标文档").fontPointSize() == 11, "shrink link");
  size->setCurrentText("24");
  QTest::keyClick(size->lineEdit(), Qt::Key_Return);
  app.processEvents();
  check(format("目标文档").fontPointSize() == 24 && format("链接").fontPointSize() == 24,
        "size combo includes link label");
  trigger("文字颜色");
  check(format("目标文档").foreground() == link.foreground() &&
        format("链接").foreground().color() == QColor(Qt::red), "preserve only link color");
  select("目标文档");
  for (auto name : {"加粗", "斜体", "删除线", "上标", "下划线"})
    trigger(name);
  auto verify = [&] {
    auto f = format("目标文档");
    check(f.isAnchor() && f.anchorHref() == url && f.toolTip() == "目标文档", "URL and title");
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
  select("目标文档");
  convert(page);
  const auto clean = Markdown::write(page->document());
  check(clean.contains("](" + url + " \"目标文档\")") && !clean.contains("<a ") &&
        format("目标文档").fontWeight() >= QFont::Bold && format("目标文档").fontItalic() &&
        format("目标文档").fontStrikeOut() && format("目标文档").fontPointSize() <= 0 &&
        format("链接").fontPointSize() == 24 && !editor->isPureMarkdown(), "only selected CSS removed");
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
  auto linkCommand = [&](QString name) {
    QMenu menu;
    const auto hit = page->document()->find("demo");
    page->linkMenu(menu, hit.selectionStart(), hit.charFormat().anchorHref());
    for (auto *a : menu.actions())
      if (a->text() == name) {
        check(a->isEnabled(), qPrintable(name));
        a->trigger();
        return;
      }
    check(false, qPrintable(name));
  };
  linkCommand("复制超链接");
  check(app.clipboard()->text()=="note.md","copy link");
  QTimer::singleShot(0, &window, [] {
    auto *dialog = qobject_cast<QDialog *>(QApplication::activeModalWidget());
    check(dialog && dialog->windowTitle()=="编辑超链接", "edit link dialog");
    dialog->findChild<QLineEdit *>("linkAddress")->setText("other.md");
    dialog->accept();
  });
  linkCommand("编辑超链接…");
  check(format("双语").anchorHref().endsWith("other.md") && format("demo").toolTip()=="note","edit whole link");
  linkCommand("删除超链接");
  check(!format("双语").isAnchor() && !format("demo").isAnchor(),"unlink keeps text");
  page->undoWithCursor();
  check(format("demo").anchorHref().endsWith("other.md"),"undo unlink");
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
  check(source->toPlainText() == "**示例**" + original.mid(end),
        "source selection preserves other CSS and links");
  QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
  check(source->toPlainText() == original, "undo conversion");
  const auto keep = QStringLiteral("甲\u00a0乙\u2028丙\u2029丁\n\n");
  const auto styled = QStringLiteral("<span style=\"font-weight:700\">示例</span>");
  const auto tail = QStringLiteral(" 戊\u202f己");
  const auto input = keep + styled + tail;
  editor->load(input, {});
  QTextCursor range(source->document());
  range.setPosition(keep.size() + styled.size());
  range.setPosition(0, QTextCursor::KeepAnchor);
  editor->setEditingCursor(range);
  convert(source);
  const auto converted = keep + "**示例**" + tail;
  check(editor->currentMarkdown() == converted, "source conversion preserves selected literal whitespace");
  check(editor->stepHistory(false) && editor->currentMarkdown() == input, "undo retains source separators");
  check(editor->stepHistory(true) && editor->currentMarkdown() == converted, "redo retains source separators");
  return 0;
}
} // namespace link_format_probe
