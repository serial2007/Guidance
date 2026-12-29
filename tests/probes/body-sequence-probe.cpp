#include "tests/probe.h"
#include <QtTest/QTest>

namespace body_sequence_probe {
static const QColor testColor("#297ac5");

// Ignore image cache URLs and font metrics, but preserve object kind, source,
// order and table ownership through serialization and layout changes.
static QStringList objects(QTextDocument *doc) {
  QStringList out;
  for (auto b=doc->begin(); b.isValid(); b=b.next()) {
    for (auto it=b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto f = frag.charFormat();
      if (!f.isImageFormat() && !FormulaMeta::isFormula(f)) continue;
      QString location;
      QTextCursor c(b);
      if (auto *table=c.currentTable()) {
        const auto cell = table->cellAt(c);
        location = QString("%1,%2/").arg(cell.row()).arg(cell.column());
      }
      const auto kind = FormulaMeta::isFormula(f)
          ? (f.boolProperty(FormulaMeta::Display) ? "display/" : "inline/") +
                f.stringProperty(FormulaMeta::Source)
          : QString("image");
      for (int n=0; n<frag.length(); ++n) out << location + kind;
    }
  }
  return out;
}

// Only answer the dialog owned by the current command. An unexpected
// confirmation must never be accepted by a later step.
static bool answer(QDialog *d, const QString &op, const QString &image) {
  const auto title = d->windowTitle();
  if (op == "插入/图片" && title == "选择图片") {
    auto *chooser = qobject_cast<QFileDialog *>(d);
    if (!chooser) return false;
    chooser->setDirectory(QFileInfo(image).absolutePath());
    chooser->selectFile(image);
  } else if (op == "插入/图片" && title == "插入图片") {
    // Keep original dimensions.
  } else if (op == "插入/链接" && (title == "插入链接" || title == "编辑超链接")) {
    auto *url = d->findChild<QLineEdit *>("linkAddress");
    if (!url) return false;
    url->setText("https://example.invalid/body");
  } else if ((op == "插入/表格" && title == "插入表格") ||
             (op == "表格/尺寸" && title == "编辑表格")) {
    const auto fields = d->findChildren<QSpinBox *>();
    if (fields.size() < 2) return false;
    if (op == "插入/表格") {
      fields[0]->setValue(2);
      fields[1]->setValue(2);
    } else fields[0]->stepUp();
  } else if (op == "编辑/定位到段落…" && title == "定位") {
    auto *row = d->findChild<QSpinBox *>("goToParagraph");
    auto *column = d->findChild<QSpinBox *>("goToColumn");
    if (!row || !column) return false;
    row->setValue(2);
    column->setValue(1);
  } else if (op == "视图/左右留白/自定义档位…" && title == "左右留白档位") {
    for (auto *field : d->findChildren<QSpinBox *>()) field->stepUp();
  } else if (op == "格式/段落和行距…" && title == "段落") {
    auto *spin = d->findChild<QDoubleSpinBox *>();
    if (!spin) return false;
    spin->setValue(165);
  } else if (op == "格式/字体和字号" && title == "字体选项") {
    auto *spin = d->findChild<QDoubleSpinBox *>();
    if (!spin) return false;
    spin->setValue(19);
    for (auto *button : d->findChildren<QPushButton *>())
      if (button->text()=="保存") {
        button->click();
        return true;
      }
    return false;
  } else if (op == "表格/单元格底色…" || op == "格式/颜色与高亮/高亮颜色…" ||
             op == "格式/颜色与高亮/字体颜色…") {
    auto *picker = qobject_cast<QColorDialog *>(d);
    if (!picker) return false;
    picker->setCurrentColor(testColor);
  } else return false;
  d->accept();
  return true;
}

static bool search(WritingPage *page, QWidget &window, const QString &op,
                   const QMap<QString, QAction *> &actions, QString &skip) {
  QLineEdit *query = nullptr, *replacement = nullptr;
  for (auto *field : window.findChildren<QLineEdit *>()) {
    if (field->placeholderText()=="查找") query = field;
    if (field->placeholderText()=="替换为") replacement = field;
  }
  if (!query || !replacement) return false;
  const auto text = page->toPlainText();
  const auto match = QRegularExpression("[\\p{L}\\p{N}]").match(text);
  if (!match.hasMatch()) {
    skip = "no searchable text";
    return true;
  }
  const bool replace = op=="编辑/替换";
  const auto needle = match.captured();
  if (query->isVisible()) QTest::keyClick(query,Qt::Key_Escape);
  actions.value(replace ? "编辑/替换" : "编辑/查找")->trigger();
  if (!query->isVisible()) return false;
  query->setText(needle);
  if (op=="编辑/查找上一个" || op=="编辑/查找下一个") actions.value(op)->trigger();
  else QTest::keyClick(query,Qt::Key_Return);
  const auto hit = page->textCursor();
  bool ok = hit.hasSelection() && hit.selectedText().compare(needle,Qt::CaseInsensitive)==0;
  if (ok && replace) {
    const auto value = needle=="甲" ? QString("乙") : QString("甲");
    // Live QTextCursor endpoints follow replacements. Snapshot the expected
    // document before clicking the button.
    const auto expected = QString(text).replace(hit.selectionStart(),
          hit.selectionEnd()-hit.selectionStart(),value);
    replacement->setText(value);
    for (auto *button : window.findChildren<QPushButton *>())
      if (button->isVisible() && button->text()=="替换") {
        button->click();
        break;
      }
    ok = page->toPlainText()==expected;
  }
  QTest::keyClick(query,Qt::Key_Escape);
  return ok;
}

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
    } else if (name.isEmpty() || actions.contains(id)) {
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
  QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc, argv);
  if (app.platformName() != "offscreen") return 2;
  app.setOrganizationName(QFileInfo(root.path()).fileName());
  dataDirectory() = root.path();
  initializePreferences(preferences());
  preferences().setValue("autoSave", false);
  preferences().setValue("search/crossFiles", false);
  const auto image = root.filePath("fixture.png");
  QImage fixture(32,24,QImage::Format_RGB32);
  fixture.fill(testColor);
  if (!fixture.save(image)) return 2;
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
  QJsonObject input{{"text","- 普通正文\n- 下一项"},
                    {"ops",QJsonArray{"插入/行外公式","enter","reflow","reload"}}};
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
      if (answer(d,active,image)) return;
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
    const bool preserve = op=="reload" || op=="视图/源码" || op=="reflow" ||
                          op=="wide" || op=="narrow" || op=="zoomIn" || op=="zoomOut";
    const auto previousObjects = preserve ? objects(page->document()) : QStringList{};
    const auto cursor = page->textCursor();
    const int rows = cursor.currentTable() ? cursor.currentTable()->rows() : 0;
    const int previousMargin = currentMarginPreset().savedMargin();
    const auto start = cursor.selectionStart();
    QString skip, error;
    dialog = false;
    int level = -1;
    if (auto *a = actions.value(op)) {
      if (!a->isEnabled() || !a->isVisible()) skip = "disabled";
      else if (op.startsWith("编辑/查找") || op=="编辑/替换") {
        if (!search(page,window,op,actions,skip)) error = "search or replacement";
      } else if (op=="视图/源码") {
        a->trigger();
        app.processEvents();
        if (!editor->inSource()) error = "source view";
        a->trigger();
        app.processEvents();
        if (editor->inSource()) error = "return to body";
      } else if (op=="插入/行内公式" || op=="插入/行外公式") {
        a->trigger();
        app.processEvents();
        auto *field = page->findChild<QPlainTextEdit *>("formulaSource");
        if (!field || !field->isVisible()) skip = "formula unavailable";
        else {
          field->setPlainText("x^2");
          QTest::keyClick(field,Qt::Key_Return,Qt::ControlModifier);
          bool found = false;
          for (auto b=page->document()->begin(); b.isValid(); b=b.next())
            for (auto it=b.begin(); !it.atEnd(); ++it) {
              const auto f = it.fragment().charFormat();
              if (FormulaMeta::isFormula(f) && f.stringProperty(FormulaMeta::Source)=="x^2" &&
                  f.boolProperty(FormulaMeta::Display)==(op=="插入/行外公式")) found = true;
            }
          if (!found || field->isVisible()) error = "formula insertion";
        }
      } else if (op=="格式/注音" && !cursor.hasSelection()) skip = "needs selection";
      else if (op=="插入/表格" && cursor.currentTable()) skip = "nested table";
      else if (op.startsWith("表格/") && !cursor.currentTable()) skip = "needs table";
      else a->trigger();
    } else if (op.size()==2 && op[0]=='h' && ops.contains(op)) {
      if (!style->isEnabled() || Formatting::protectedBlocks(cursor)) skip = "protected or disabled";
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
    auto *doc = page->document();
    auto c = page->textCursor();
    auto b = c.block();
    if (skip.isEmpty()) {
      if (preserve && previousObjects!=objects(doc)) error = "object kind, source or cell changed";
      if (op=="表格/尺寸" && (!c.currentTable() || c.currentTable()->rows()!=qMin(500,rows+1)))
        error = "table dimensions";
      if (op=="视图/左右留白/自定义档位…" &&
          currentMarginPreset().savedMargin()!=qMin(400,previousMargin+1)) error = "margin preset";
      if (op=="格式/段落和行距…" && !page->pureMarkdown && !Formatting::protectedBlocks(c) &&
          qAbs(LayoutMeta::logicalSpacing(b.blockFormat()).lineHeight()-165)>.01)
        error = "paragraph spacing";
      if (op=="插入/链接" || op=="格式/注音" || op=="格式/字体和字号" ||
          op.startsWith("格式/颜色与高亮/")) {
        QTextCursor probe(doc);
        probe.setPosition(qMin(start,doc->characterCount()-1));
        probe.movePosition(QTextCursor::NextCharacter,QTextCursor::KeepAnchor);
        auto f = cursor.hasSelection() || op=="插入/链接" ? probe.charFormat() : page->currentCharFormat();
        if (op=="插入/链接" && f.anchorHref()!="https://example.invalid/body") error = "link";
        if (op=="格式/注音" && f.stringProperty(Ruby::Reading).isEmpty()) skip = "no reading on first character";
        if (op=="格式/字体和字号" && cursor.hasSelection() && !page->pureMarkdown &&
            qAbs(ZoomMeta::basePointSize(f)-19)>.01) error = "selection font size";
        if (op=="格式/颜色与高亮/高亮颜色…" && f.background().color()!=testColor) error = "highlight";
        if (op=="格式/颜色与高亮/字体颜色…" && f.foreground().color()!=testColor) error = "foreground";
      }
      if (op=="视图/Markdown" && page->pureMarkdown!=actions.value(op)->isChecked())
        error = "Markdown mode";
      if (op=="编辑/定位到段落…" && (c.blockNumber()!=qMin(1,doc->blockCount()-1) || c.positionInBlock()))
        error = "paragraph location";
      if (op=="格式/自动注音" && page->automaticReading!=actions.value(op)->isChecked())
        error = "automatic reading";
      if (op=="插入/表格" && (!c.currentTable() || c.currentTable()->rows()!=2 || c.currentTable()->columns()!=2))
        error = "table insertion";
      if (op=="表格/单元格底色…" && (!c.currentTable() ||
          c.currentTable()->cellAt(c).format().background().color()!=testColor)) error = "cell color";
      if (op=="插入/图片" && !objects(doc).filter(QRegularExpression("(^|/)image$")).size())
        error = "image insertion";
    }
    if (!skip.isEmpty()) skipped.append(QJsonObject{{"index",index},{"reason",skip}});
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
  if (file.isEmpty()) {
    auto *doc = page->document();
    const auto item = doc->findBlockByNumber(2);
    if (!skipped.isEmpty() || objects(doc)!=QStringList{"display/x^2"} ||
        doc->blockCount()!=4 || !doc->begin().next().text().isEmpty() ||
        item.text()!="普通正文" || !item.textList() || item.next().textList()!=item.textList() ||
        item.next().text()!="下一项" || editor->currentMarkdown().contains(QChar::ObjectReplacementCharacter))
      qFatal("Display math, empty paragraph or following list lost after reopening");
  }
  if (!file.isEmpty()) {
    QFile output(file+".result");
    if (!output.open(QIODevice::WriteOnly) || output.write(QJsonDocument(result).toJson())<0) return 2;
  }
  return result.contains("error") ? 1 : 0;
}
}
