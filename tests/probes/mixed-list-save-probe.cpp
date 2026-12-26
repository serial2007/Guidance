#include "tests/probe.h"
#include <QtTest/QTest>

namespace mixed_list_save_probe {
static void check(bool ok, const char *why) {
  if (!ok) qFatal("Mixed list save: %s", why);
}

// Set GUIDANCE_MIXED_DIR to the output of tests/make_mixed_long.py to
// exercise the same operations at the end of the million-character file.
// The generator's output is read-only. Every save has its own file.
static QString sample(const QString &folder) {
  if (!folder.isEmpty()) {
    QByteArray bytes;
    check(MdStore::readBytes(QDir(folder).filePath("Mixed-1000k.md"), bytes), "read mixed fixture");
    const auto text = QString::fromUtf8(bytes);
    check(text.size() == 1000000 && text.toUtf8() == bytes, "wrong mixed fixture");
    return text;
  }
  const auto remote = QStringLiteral(
      "<span data-guidance-block style=\"text-align:justify\"></span>**未改动**和行内 $x^2$。\n\n"
      "- [ ] 比较提交前后的字节数和行尾\n- [x] 记录本轮起始位置和结束位置\n\n"
      "| 条件 | 内容 |\n|:---|---:|\n| $$P(A|B)$$ | 第一段&#x2029;第二段 |\n\n"
      "<ruby>今日<rt>きょう</rt></ruby>　记录\n\n"
      "~~~~text\n~~~\n- [ ] 代码里的清单\n~~~~\n\n");
  return remote.repeated(8) + QStringLiteral(
      "### 2215　文件写回 · FLUSH\n\n写回完成前。比较提交前后的字节数和行尾。\n\n"
      "**记录 2215**　保留中文与 English 之间的原始空格。当前记录号为 `flush_2215`。\n\n"
      "- [ ] 比较提交前后的字节数和行尾\n- [x] 记录本轮起始位置和结束位置\n\n"
      "~~~cpp\nunsigned count = 0;\n~~~\n\n") + remote;
}

enum class Gesture { Check, Type, Return, ReturnType, TypeCheck, CheckType, CommitCheck, Prose };

static void exercise(const QString &source, const QString &folder, Gesture gesture) {
  QTemporaryDir root;
  check(root.isValid(), "isolated directory");
  const QDir dir(root.path());
  if (!folder.isEmpty())
    check(dir.mkpath("media") && QFile::copy(QDir(folder).filePath("media/guidance.png"),
                                            dir.filePath("media/guidance.png")), "copy fixture image");
  const auto path = dir.filePath("copy.md");
  check(MdStore::writeBytes(path, source.toUtf8()), "create isolated fixture");
  NotebookWindow window(dir.path(), path);
  check(window.start(), "open mixed file");
  window.resize(1360, 850);
  window.show();
  QApplication::processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  check(editor && page && !editor->inSource() && !editor->isPureMarkdown() && !page->isReadOnly(),
        "editable styled body");
  auto *doc = page->document();
  const auto heading = QStringLiteral("2215　文件写回");
  const auto section = doc->find(heading);
  check(!section.isNull(), "missing heading");
  auto task = section.block().next();
  while (task.isValid() && !task.textList()) task = task.next();
  using Marker = QTextBlockFormat::MarkerType;
  check(task.isValid() && task.blockFormat().marker() == Marker::Unchecked, "missing unchecked item");
  const auto target = gesture == Gesture::Prose ? section.block().next() : task;
  QTextCursor cursor(target);
  cursor.movePosition(QTextCursor::EndOfBlock);
  editor->setEditingCursor(cursor);
  page->setFocus();
  page->alignToViewportTop(cursor, 100);
  QApplication::processEvents();

  const auto headingAt = source.indexOf(heading);
  const auto marker = source.indexOf("- [ ] " + task.text(), headingAt);
  const auto start = target == task ? marker + 6 : source.indexOf(target.text(), headingAt);
  check(headingAt >= 0 && marker > headingAt && start > headingAt, "wrong source owner");
  auto expected = source;
  int at = int(start + target.text().size());
  auto click = [&] {
    const auto point = page->cursorRect(QTextCursor(task)).center() - QPoint(10, 0);
    check(page->viewport()->rect().contains(point), "checkbox outside viewport");
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, point);
    check(task.blockFormat().marker() == Marker::Checked, "checkbox gesture");
    expected[marker+3] = u'x';
  };
  if (gesture == Gesture::CheckType || gesture == Gesture::Check) click();
  if (gesture == Gesture::Return || gesture == Gesture::ReturnType) {
    QTest::keyClick(page, Qt::Key_Return);
    check(page->textCursor().blockFormat().marker() == Marker::Unchecked, "sibling task");
    const auto prefix = QStringLiteral("\n- [ ] ");
    expected.insert(at, prefix);
    at += int(prefix.size());
  }
  if (gesture == Gesture::CommitCheck) {
    QInputMethodEvent event;
    event.setCommitString("补充");
    QApplication::sendEvent(page, &event);
    expected.insert(at, "补充");
  } else if (gesture != Gesture::Check && gesture != Gesture::Return) {
    QTest::keyClicks(page, "abc");
    expected.insert(at, "abc");
  }
  if (gesture == Gesture::TypeCheck || gesture == Gesture::CommitCheck) click();
  QApplication::processEvents();
  auto save = [&](const QString &value) {
    LayoutTrace::Sample trace;
    trace.event.start();
    {
      QScopedValueRollback<LayoutTrace::Sample *> observe(LayoutTrace::current, &trace);
      editor->fileActions().save->trigger();
    }
    qInfo() << "mixed list" << int(gesture) << trace.event.elapsed() << "ms"
            << trace.clones << trace.fullTexts << trace.fullFragments << trace.parse << trace.navigationBuilds;
    QByteArray bytes;
    check(!editor->hasPendingEdits() && MdStore::readBytes(path, bytes) && bytes == value.toUtf8(),
          "disk bytes changed outside the intended operation");
    check(!trace.clones && !trace.fullTexts && !trace.fullFragments && !trace.parse && !trace.navigationBuilds,
          "saving a local operation processed the entire mixed document");
  };
  check(editor->hasPendingEdits(), "gesture did not dirty the file");
  save(expected);
  int count = 0;
  while (editor->stepHistory(false)) check(++count <= 8, "unexpected undo depth");
  check(count > 0, "missing undo");
  save(source);
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir settings;
  dataDirectory() = settings.path();
  initializePreferences(preferences());
  preferences().setValue("autoSave", false);
  const auto folder = qEnvironmentVariable("GUIDANCE_MIXED_DIR");
  const auto source = sample(folder);
  for (const auto gesture : {Gesture::Check, Gesture::Type, Gesture::Return, Gesture::ReturnType,
                             Gesture::TypeCheck, Gesture::CheckType, Gesture::CommitCheck, Gesture::Prose})
    exercise(source, folder, gesture);
  return 0;
}
} // namespace mixed_list_save_probe
