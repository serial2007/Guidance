#include "tests/probe.h"
#include <QtTest/QTest>

namespace body_sequence_probe {
static void collect(QMenu *menu, QString path, QMap<QString, QAction *> &actions,
                    QStringList &manual) {
  for (auto *a : menu->actions()) {
    if (a->isSeparator()) continue;
    const auto name = a->text().section("(&", 0, 0).trimmed();
    const auto id = path + "/" + name;
    if (id.startsWith("编辑/编辑选项") || id.contains("在文件中搜索") ||
        id.contains("/默认复制方式") || id.contains("/默认粘贴方式")) continue;
    if (path == "视图" && !QStringList{"正文默认对齐","左右留白","独占一行的表格和图片居中",
          "缩小超大图片","缩小过宽表格","代码块换行","切换自动换行","行号与底纹","光标样式",
          "Markdown","源码"}.contains(name)) continue;
    if (a->menu()) {
      collect(a->menu(), id, actions, manual);
    } else if (name.isEmpty() || name.contains("…") || name.contains("...") ||
               name.contains("注音") || name.contains("查找") ||
               QStringList{"链接","图片","表格","尺寸","字体和字号","替换","源码",
                           "行内公式","行外公式","Markdown","段落"}.contains(name)) {
      manual << id;
    } else {
      actions.insert(id, a);
    }
  }
}

int run(int argc, char **argv) {
  QTemporaryDir root;
  if (!root.isValid()) return 2;
  QStandardPaths::setTestModeEnabled(true);
  QApplication app(argc, argv);
  if (app.platformName() != "offscreen") return 2;
  app.setOrganizationName(QFileInfo(root.path()).fileName());
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("autoSave", false);
  NotebookWindow window(root.path());
  if (!window.start()) return 2;
  window.resize(1100, 720);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = editor ? dynamic_cast<WritingPage *>(editor->findChild<QTextEdit *>()) : nullptr;
  auto *style = window.findChild<QComboBox *>("paragraphStyle");
  if (!page || !style) return 2;

  QMap<QString, QAction *> actions;
  QStringList manual;
  for (auto *bar : window.findChildren<QMenuBar *>())
    for (auto *a : bar->actions()) {
      auto name = a->text().section("(&", 0, 0);
      if (!a->menu()) continue;
      if (QStringList{"编辑","格式","插入","表格","视图"}.contains(name))
        collect(a->menu(), name, actions, manual);
      if (name == "工具")
        for (auto *sub : a->menu()->actions())
          if (sub->text() == "代码块操作" && sub->menu())
            collect(sub->menu(), sub->text(), actions, manual);
    }
  if (actions.isEmpty()) return 2;
  const QMap<QString, Qt::Key> keys{
      {"left",Qt::Key_Left},{"right",Qt::Key_Right},{"up",Qt::Key_Up},{"down",Qt::Key_Down},
      {"home",Qt::Key_Home},{"end",Qt::Key_End},{"pageUp",Qt::Key_PageUp},{"pageDown",Qt::Key_PageDown},
      {"enter",Qt::Key_Return},{"backspace",Qt::Key_Backspace},{"delete",Qt::Key_Delete},
      {"tab",Qt::Key_Tab},{"space",Qt::Key_Space},{"escape",Qt::Key_Escape}};
  QStringList ops{"h0","h1","h2","h3","h4","h5","h6","reflow","reload","undo","redo",
                  "text:中","paste:中","preedit:zh","commit:中","click","drag","narrow","wide",
                  "zoomIn","zoomOut","scrollUp","scrollDown"};
  for (auto k : keys.keys())
    for (auto prefix : {"","shift+","ctrl+","alt+","ctrl+shift+"})
      ops << prefix + k;
  ops << actions.keys();
  const auto file = qEnvironmentVariable("GUIDANCE_BODY_CASE");
  QJsonObject input{{"text","- # 段落"},{"ops",QJsonArray{"h0","reflow","reload"}}};
  if (!file.isEmpty()) {
    QFile f(file);
    if (!f.open(QIODevice::ReadOnly)) return 2;
    input = QJsonDocument::fromJson(f.readAll()).object();
    if (!input.value("ops").isArray()) return 2;
  }
  QJsonObject result;
  if (input.value("catalog").toBool())
    result = {{"ops",QJsonArray::fromStringList(ops)},{"manual",QJsonArray::fromStringList(manual)}};
  bool dialog = false;
  QString active;
  QTimer guard;
  QObject::connect(&guard, &QTimer::timeout, [&] {
    if (auto *d = qobject_cast<QDialog *>(app.activeModalWidget())) {
      if (active == "代码块操作/转为正文" && d->windowTitle() == "转为正文")
        if (auto *m = qobject_cast<QMessageBox *>(d))
          if (auto *yes = m->button(QMessageBox::Yes)) {
            yes->click();
            return;
          }
      if (active.startsWith("代码块操作/语言") && d->windowTitle() == "代码块")
        if (auto *input = qobject_cast<QInputDialog *>(d)) {
          input->setTextValue("cpp");
          input->accept();
          return;
        }
      dialog = true;
      d->reject();
    }
  });
  guard.start(10);
  editor->load(input.value("text").toString(), {});
  page->setFocus();
  app.processEvents();
  if (page->viewport()->grab().isNull()) return 2;
  QJsonArray skipped;
  int index = 0;
  for (const auto &value : input.value("ops").toArray()) {
    const auto op = value.toString();
    active = op;
    const auto arg = op.section(':',1);
    const auto before = page->toPlainText();
    const auto cursor = page->textCursor();
    QString skip;
    dialog = false;
    int level = -1;
    if (auto *a = actions.value(op)) {
      if (!a->isEnabled() || !a->isVisible()) skip = "disabled";
      else a->trigger();
    } else if (op.size()==2 && op[0]=='h' && ops.contains(op)) {
      if (!style->isEnabled()) skip = "disabled";
      else style->activated(level = op[1].digitValue());
    } else if (op=="undo" || op=="redo") {
      if (!editor->stepHistory(op=="redo")) skip = "no history";
    } else if (op=="reflow") page->reflowLayout();
    else if (op=="reload") editor->load(editor->currentMarkdown(), {});
    else if (op=="narrow" || op=="wide") window.resize(op=="wide"?1300:650,720);
    else if (op=="zoomIn" || op=="zoomOut" || op=="scrollUp" || op=="scrollDown") {
      auto *v = page->viewport();
      const auto p = v->rect().center();
      QWheelEvent wheel(p,v->mapToGlobal(p),{},QPoint(0,op=="zoomIn" || op=="scrollUp"?120:-120),
                        Qt::NoButton,op.startsWith("zoom")?Qt::ControlModifier:Qt::NoModifier,
                        Qt::NoScrollPhase,false);
      app.sendEvent(v,&wheel);
    } else if (op=="click" || op=="drag") {
      auto *v = page->viewport();
      QPoint p(12,12), end(v->width()/2, v->height()/2);
      QTest::mousePress(v,Qt::LeftButton,{},p);
      if (op=="drag") QTest::mouseMove(v,end);
      QTest::mouseRelease(v,Qt::LeftButton,{},op=="drag"?end:p);
    } else if (op.startsWith("text:")) page->insertPlainText(arg);
    else if (op.startsWith("paste:")) {
      app.clipboard()->setText(arg);
      page->paste();
    } else if (op.startsWith("preedit:") || op.startsWith("commit:")) {
      QInputMethodEvent e(op.startsWith("preedit:")?arg:QString(),{});
      if (op.startsWith("commit:")) e.setCommitString(arg);
      app.sendEvent(page,&e);
    } else if (op.startsWith("select:")) {
      bool ok1, ok2;
      int first = arg.section(':',0,0).toInt(&ok1), last = arg.section(':',1).toInt(&ok2);
      if (!ok1 || !ok2 || qMin(first,last)<0 || qMax(first,last)>=page->document()->characterCount())
        skip = "invalid range";
      else {
        auto c = cursor;
        c.setPosition(first);
        c.setPosition(last,QTextCursor::KeepAnchor);
        page->setTextCursor(c);
      }
    } else if (ops.contains(op) && keys.contains(op.section('+',-1))) {
      Qt::KeyboardModifiers mods;
      if (op.contains("ctrl+")) mods |= Qt::ControlModifier;
      if (op.contains("shift+")) mods |= Qt::ShiftModifier;
      if (op.contains("alt+")) mods |= Qt::AltModifier;
      QTest::keyClick(page,keys.value(op.section('+',-1)),mods);
    } else return 2;
    app.processEvents();
    if (dialog) skip = "dialog";
    if (!skip.isEmpty()) skipped.append(QJsonObject{{"index",index},{"reason",skip}});
    auto *doc = page->document();
    auto c = page->textCursor();
    auto b = c.block();
    QString error;
    if (!b.isValid() || c.position()<0 || c.position()>=doc->characterCount())
      error = "cursor";
    else if ((level>=0 || op=="reflow" || op=="wide" || op=="narrow") && before!=page->toPlainText())
      error = "unexpected text change";
    else if (skip.isEmpty() && op=="代码块操作/转为正文" && Markdown::code(b))
      error = "code block retained";
    else if (skip.isEmpty() && op.startsWith("代码块操作/语言") &&
             b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)!="cpp")
      error = "language unchanged";
    if (level>=0 && error.isEmpty()) {
      const int end = qMax(cursor.selectionStart(), cursor.selectionEnd()-1);
      for (auto block = doc->findBlock(cursor.selectionStart());
           block.isValid() && block.position()<=end; block=block.next()) {
        if (Markdown::code(block)) continue;
        if (block.blockFormat().headingLevel()!=level ||
            block.charFormat().hasProperty(QTextFormat::FontSizeAdjustment))
          error = "paragraph style";
      }
    }
    if (page->viewport()->grab().isNull()) error = "empty rendering";
    if (!error.isEmpty()) {
      result["error"] = error;
      result["index"] = index;
      break;
    }
    ++index;
  }
  result["skipped"] = skipped;
  if (!file.isEmpty()) {
    QFile output(file+".result");
    if (!output.open(QIODevice::WriteOnly) || output.write(QJsonDocument(result).toJson())<0) return 2;
  }
  return result.contains("error") ? 1 : 0;
}
}
