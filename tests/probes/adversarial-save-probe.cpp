#include "tests/probe.h"
#include <QtTest/QTest>
#include <cstdio>
#include <cstdlib>

namespace adversarial_save_probe {
static void check(bool ok, const char *why) {
  if (!ok) {
    std::fprintf(stderr, "FAIL adversarial save: %s\n", why);
    std::exit(1);
  }
}

static QString readFile(const QString &path) {
  QFile file(path);
  check(file.open(QIODevice::ReadOnly), "open saved file");
  return QString::fromUtf8(file.readAll());
}

struct UnexpectedDialog {
  bool seen = false;
  QString text;
  QTimer timer;
  UnexpectedDialog() {
    timer.setInterval(15);
    QObject::connect(&timer, &QTimer::timeout, [this] {
      if (auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget())) {
        seen = true;
        text = box->text();
        if (auto *no = box->button(QMessageBox::No))
          no->click();
        else
          box->close();
      }
    });
    timer.start();
  }
  ~UnexpectedDialog() { timer.stop(); }
};

static void openFile(const QString &root, const QString &path, bool pure,
                     std::unique_ptr<NotebookWindow> &window, Editor *&editor,
                     WritingPage *&page) {
  preferences().setValue("pureMarkdown", pure);
  window = std::make_unique<NotebookWindow>(root, path);
  check(window->start(), "open fixture");
  window->resize(1100, 720);
  window->show();
  QApplication::processEvents();
  page = dynamic_cast<WritingPage *>(window->findChild<QTextEdit *>());
  editor = nullptr;
  for (auto *widget : window->findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  check(page && editor, "fixture editor");
  editor->setPureMarkdownMode(pure);
  QApplication::processEvents();
}

static void deliveredInputs(QApplication &app, const QString &root) {
  const auto original=QStringLiteral("left &#65;\n\n~~~cpp\nabc123xyz\n~~~\n\n__tail__");
  auto bytes=[](QString text) { return text.replace("\n","\r\n").toUtf8(); };
  for (bool raw : {false,true}) for (bool reverse : {false,true}) {
    const auto file=QDir(root).filePath(QString("input-%1-%2.md").arg(raw).arg(reverse));
    check(MdStore::writeBytes(file,bytes(original)),"notification fixture");
    std::unique_ptr<NotebookWindow> window;
    Editor *editor=nullptr;
    WritingPage *page=nullptr;
    openFile(root,file,false,window,editor,page);
    auto *source=dynamic_cast<MarkdownSourceEdit *>(window->findChild<QMarkdownTextEdit *>());
    check(source,"source input host");
    auto *doc=raw ? source->document() : page->document();
    editor->showSource(raw);
    app.processEvents();
    auto& range=raw ? source->inputRange : page->inputRange;
    auto input=[&](auto paint) {
      auto c=doc->find("123");
      check(!c.isNull(),"input selection");
      if (reverse) {
        const int end=c.selectionEnd();
        c.setPosition(c.selectionStart());
        c.setPosition(end,QTextCursor::KeepAnchor);
      } else {
        const int first=c.selectionStart();
        c.setPosition(c.selectionEnd());
        c.setPosition(first,QTextCursor::KeepAnchor);
      }
      editor->setEditingCursor(c);
      const auto token=range.bind(c);
      auto project=[&]{paint(c);};
      if (raw) source->applyText(c,"NEW",project);
      else page->history.applyText(c,"NEW",project);
    };
    auto onDisk=[&](const QString &text) {
      QFile f(file);
      return f.open(QFile::ReadOnly) && f.readAll()==bytes(text);
    };
    auto save=[&]{
      editor->fileActions().save->trigger();
      app.processEvents();
    };
    UnexpectedDialog dialog;
    input([](QTextCursor &){});
    check(!editor->hasPendingEdits(),"a rejected keystroke left a speculative root");
    for (const auto &actual : QStringList{"NEW","ACT","a🌱","longer","Z\nW",""}) {
      input([&](QTextCursor &c){
        if (actual.isEmpty()) c.removeSelectedText();
        else c.insertText(actual);
      });
      const auto expected=QString(original).replace("123",actual);
      save();
      check(!dialog.seen && onDisk(expected),"save used the plan instead of the Qt payload");
      check(editor->stepHistory(false),"undo observed projection");
      save();
      check(onDisk(original),"undo after saving actual input");
      check(editor->stepHistory(true),"redo observed projection");
      save();
      check(onDisk(expected),"redo after saving actual input");
      check(editor->stepHistory(false),"return to baseline");
      save();
      check(!dialog.seen && onDisk(original),"round trip did not recover the original bytes");
    }
    input([&](QTextCursor &c){
      auto outside=doc->find("ab");
      c.beginEditBlock();
      c.insertText("NEW");
      outside.insertText("AL");
      c.endEditBlock();
    });
    const auto combined=QString(original).replace("abc123","ALcNEW");
    save();
    check(!dialog.seen && onDisk(combined) && !editor->hasPendingEdits(),
          "independent changed interval missing after save");
    check(editor->stepHistory(false),"undo combined delivery");
    save();
    check(onDisk(original),"undo of the combined delivery changed the baseline");
    check(editor->stepHistory(true),"redo combined delivery");
    save();
    check(!dialog.seen && onDisk(combined),"redo of the combined delivery lost a changed interval");
    editor->showSource(!raw);
    app.processEvents();
    check(editor->inSource()!=raw && editor->editingCursor().document()->toPlainText().contains("ALcNEW"),
          "a combined input did not survive the projection");
    check(window->close(),"close combined input");
    window.reset();
    openFile(root,file,false,window,editor,page);
    check(page->toPlainText().contains("ALcNEW"),"combined input missing after reopen");
    save();
    check(!dialog.seen && onDisk(combined) && window->close(),"reopen changed combined input");
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  deliveredInputs(app,root.path());

  // A structural table break and an editable blank have different
  // spellings. Reopen the actual saved bytes, without the rich cache.
  for (bool pure : {false,true}) for (int feeds : {1,2,3,5}) {
    const auto frame=QStringLiteral("left &#65;\n\n|A|B|\n|---|---|\n|&#65;|**B**|");
    const auto suffix=QStringLiteral("next &#65;\n\n__right__");
    const auto path=root.filePath(QString("boundary-%1-%2.md").arg(pure).arg(feeds));
    const auto original=frame+QString(feeds,u'\n')+suffix;
    check(MdStore::writeBytes(path,original.toUtf8()),"frame boundary fixture");
    std::unique_ptr<NotebookWindow> window;
    Editor *editor=nullptr;
    WritingPage *page=nullptr;
    openFile(root.path(),path,pure,window,editor,page);
    UnexpectedDialog unexpected;
    auto stop=[&] {
      auto *t=Markdown::tables(page->document()).value(0);
      check(t,"blank deletion must not select a table");
      return page->document()->findBlock(t->lastPosition()+1);
    };
    page->setFocus();
    page->setTextCursor(QTextCursor(stop()));
    for (int k=0;k<feeds && stop().length()==1;++k) {
      QTest::keyClick(page,pure?Qt::Key_Delete:Qt::Key_Backspace,
                      feeds>2?Qt::ControlModifier:Qt::NoModifier);
      app.processEvents();
    }
    check(stop().text()=="next A","closing paragraph did not join the next block");
    const auto live=page->document()->toRawText();
    editor->fileActions().save->trigger();
    app.processEvents();
    const auto saved=readFile(path);
    check(saved.startsWith(frame) && saved.endsWith(suffix),"joining rewrote an adjacent owner");
    check(window->close(),"close joined frame");window.reset();
    openFile(root.path(),path,pure,window,editor,page);
    check(!unexpected.seen && page->document()->toRawText()==live && stop().text()=="next A",
          "reopening recreated the deleted frame break");
    editor->fileActions().save->trigger();
    app.processEvents();
    check(readFile(path)==saved,"second save changed the frame boundary");
    check(window->close(),"close reopened frame");
  }

  {
    const auto path=root.filePath("terminal.md");
    const auto raw=QByteArray("|A|B|\n|---|---|\n|&#65;|**B**|");
    check(MdStore::writeBytes(path,raw),"terminal table fixture");
    std::unique_ptr<NotebookWindow> window;
    Editor *editor=nullptr;
    WritingPage *page=nullptr;
    openFile(root.path(),path,false,window,editor,page);
    UnexpectedDialog unexpected;
    page->setFocus();
    page->setTextCursor(QTextCursor(page->document()->lastBlock()));
    for (auto modifier : {Qt::NoModifier,Qt::ControlModifier}) {
      QTest::keyClick(page,Qt::Key_Backspace,modifier);
      app.processEvents();
      check(Markdown::tables(page->document()).size()==1 && editor->currentMarkdown()==raw,
            "deleting a terminal sentinel removed a frame");
    }
    editor->fileActions().save->trigger();
    app.processEvents();
    check(!unexpected.seen && readFile(path)==raw,"terminal frame changed on disk");
    check(window->close(),"close terminal frame");
  }

  // Adversarial mixed separators, trailing blank lines, legacy placeholders
  // and mixed block types. Every save must succeed without a failure dialog.
  const QStringList fixtures{
      "left\nright",
      "a\n\nb",
      "a\nb\n\nc\n\n\nd\n\n\n\ne\n\n\n\n\nf",
      "a\n\n\n",
      "a\n\n\n\n",
      "a",
      "a\n",
      "a\n\n",
      "head\n<span data-guidance-block style=\"\"></span>\ntail",
      "head\n<span data-guidance-block style=\"\"></span>\n"
      "<span data-guidance-block style=\"\"></span>\ntail",
      "head\n\n<span data-guidance-block style=\"\"></span>\n\ntail",
      "<span style=\"font-weight:700\">bold</span>\n\n\n正文\n\n结尾",
      "**bold**\n\n\nmiddle\n\n`code`\n\n- item one\n- item two",
      "# heading\n\n\nbody\n\n\n\nend",
      "| A | B |\n|---|---|\n| 1 | 2 |\n\n\nafter table",
      "$$x^2$$\n\n\nafter formula",
      "> quote\n\n\nbody",
      "mixed\n\n\n<span data-guidance-block style=\"text-align:center\"></span>styled\n\nend",
  };
  int index = 0;
  for (bool pure : {true, false}) {
    for (const QString &fixture : fixtures) {
      const QString path = root.filePath(QString("case-%1.md").arg(index++));
      check(MdStore::writeBytes(path, fixture.toUtf8()), "write fixture");
      std::unique_ptr<NotebookWindow> window;
      Editor *editor = nullptr;
      WritingPage *page = nullptr;
      openFile(root.path(), path, pure, window, editor, page);
      UnexpectedDialog unexpected;
      auto *doc = page->document();
      QTextBlock target;
      for (auto b = doc->begin(); b.isValid(); b = b.next())
        if (Markdown::bodyLine(b) && b.length() > 1 && !b.text().trimmed().isEmpty()) {
          target = b;
          break;
        }
      check(target.isValid(), "fixture has editable prose");
      QTextCursor cursor(target);
      cursor.setPosition(target.position() + target.text().size());
      page->setTextCursor(cursor);
      QTest::keyClicks(page, "X");
      QApplication::processEvents();
      editor->flushContent();
      check(editor->currentMarkdown().contains("X"), "mixed fixture lost first input");
      check(!unexpected.seen, "mixed fixture save must not show failure dialog");
      QTest::keyClick(page, Qt::Key_Return);
      QTest::keyClick(page, Qt::Key_Return);
      QTest::keyClicks(page, "Y");
      QApplication::processEvents();
      editor->flushContent();
      check(editor->currentMarkdown().contains("Y"), "mixed fixture lost structural input");
      check(!unexpected.seen, "mixed structural save must not show failure dialog");
      editor->fileActions().save->trigger();
      QApplication::processEvents();
      const QString saved = readFile(path);
      const bool legacyFixture = fixture.contains("<span data-guidance-block style=\"\">");
      if (!saved.contains("Y") || legacyFixture != saved.contains("<span data-guidance-block style=\"\"></span>"))
        qWarning() << "mixed fixture" << index-1 << "pure" << pure << "layout" << page->readWindowStatus()
                   << "before" << fixture << "visible" << page->toPlainText() << "saved" << saved
                   << "dialog" << unexpected.text;
      check(saved.contains("Y") &&
                (legacyFixture == saved.contains("<span data-guidance-block style=\"\">")),
            "saved mixed fixture keeps text and legacy spelling rules");
      check(window->close(), "close mixed fixture");
      check(!unexpected.seen, "closing mixed fixture must not show failure dialog");
    }
  }

  // A formula edit inside a compact table must preserve the table's original
  // pipes and padding while changing only the authorized formula source.
  {
    const QString path = root.filePath("table-formula.md");
    const QString source = "|left|right|\n|---|---|\n|cell|$x$|\n";
    check(MdStore::writeBytes(path, source.toUtf8()), "write formula table fixture");
    std::unique_ptr<NotebookWindow> window;
    Editor *editor = nullptr;
    WritingPage *page = nullptr;
    openFile(root.path(), path, false, window, editor, page);
    UnexpectedDialog unexpected;
    QTextCursor formula = page->document()->find(QString(QChar::ObjectReplacementCharacter));
    check(!formula.isNull(), "locate formula object");
    auto format = formula.charFormat();
    check(FormulaMeta::isFormula(format), "formula fragment");
    format.setProperty(FormulaMeta::Source, QStringLiteral("x+1"));
    formula.setCharFormat(format);
    QApplication::processEvents();
    editor->flushContent();
    check(editor->currentMarkdown().contains("$x+1$"), "formula table edit missing from source");
    check(!unexpected.seen, "formula table edit never shows a failure dialog");
    editor->fileActions().save->trigger();
    QApplication::processEvents();
    const QString saved = readFile(path);
    check(saved.contains("$x+1$") && saved.contains("|left|right|") &&
              saved.contains("|cell|$x+1$|") &&
              !saved.contains("| left | right |"),
          "formula table edit preserves compact table source");
    check(window->close(), "close formula table fixture");
  }

  // Direct document mutations and inconsistent view states must still save.
  {
    const QString path = root.filePath("total.md");
    check(MdStore::writeBytes(path, "left\n\nright"), "write total fixture");
    std::unique_ptr<NotebookWindow> window;
    Editor *editor = nullptr;
    WritingPage *page = nullptr;
    openFile(root.path(), path, true, window, editor, page);
    UnexpectedDialog unexpected;
    QTextCursor bad(page->document());
    bad.setPosition(page->document()->find("left").selectionStart() + 4);
    bad.insertBlock();
    QApplication::processEvents();
    editor->flushContent();
    check(!unexpected.seen, "inconsistent view never asks a failure dialog");
    editor->fileActions().save->trigger();
    QApplication::processEvents();
    const QString saved = readFile(path);
    QTextDocument reparsed;
    Markdown::read(&reparsed, saved);
    check(reparsed.blockCount() == 3 && reparsed.begin().text() == "left" &&
              reparsed.begin().next().text().isEmpty() &&
              reparsed.lastBlock().text() == "right",
          "forced direct empty block round-trips through saved source");
    check(window->close(), "close after total save");
    check(!unexpected.seen, "close never asks a failure dialog");
  }
  return 0;
}
} // namespace adversarial_save_probe
