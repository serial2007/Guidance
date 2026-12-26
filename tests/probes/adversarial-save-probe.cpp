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

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());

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
