#include "tests/probe.h"
#include <QtTest/QTest>

namespace semantic_cycle_probe {
static void check(bool ok, const char *why) {
  if (!ok) qFatal("Semantic cycle: %s", why);
}

int run(int argc, char **argv) {
  qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  NotebookWindow window(temp.path());
  check(window.start(), "startup");
  window.resize(1010, 700);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w))) break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  check(editor && page && source, "views");

  auto position = [&](int anchor, int focus) {
    auto c = editor->editingCursor();
    c.setPosition(anchor);
    c.setPosition(focus, QTextCursor::KeepAnchor);
    editor->setEditingCursor(c);
  };
  auto ime = [](QWidget *host, const QString &text) {
    QInputMethodEvent event;
    event.setCommitString(text);
    QCoreApplication::sendEvent(host, &event);
  };
  auto measure = [&](auto operation) {
    LayoutTrace::Sample work;
    work.event.start();
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    operation();
    app.processEvents();
    (editor->inSource() ? source->viewport() : page->viewport())->grab();
    return work;
  };
  auto open = [&](const QString &md) {
    const auto work = measure([&] { editor->loadFile(md, {}); page->setFocus(); });
    check(!work.contextBuilds && !editor->hasPendingEdits() && page->viewpoint().windowed(),
          "cold load eagerly indexed caret contexts or changed content");
    if (work.summaryRows != page->document()->blockCount())
      qFatal("cold import summarized %d rows for %d blocks", work.summaryRows, page->document()->blockCount());
    return work;
  };
  // Read the final logical formats independently of the cached selection
  // tree. In particular code fonts can change after the Markdown import.
  const auto summaryCheck = [&](const QTextCursor &cursor) {
    const auto *index = page->selectionIndex;
    check(index && index->current(page->document()), "stale selection index after import or undo");
    Logical::Summary actual = index->selected(cursor), expected;
    Logical::Selection(cursor).visit([&](const QTextBlock &block, Logical::BlockSlice slice) {
      expected = expected + Logical::Summary::read(block, slice.text);
    });
    check(actual.any == expected.any && actual.every == expected.every && actual.family == expected.family &&
          actual.face == expected.face && actual.minSize == expected.minSize && actual.maxSize == expected.maxSize,
          "selection summary differs from the final body styles");
  };
  const QString shortParagraph = "短段 Alpha  中文\n\n";
  const QString marked = "中间 **强调** 和 `fixed 等宽`。\n\n~~~cpp\n中文\nhello\n~~~\n\n";
  const QString structured = "## 标题\n\n- [ ] 待办\n- [x] 已办\n\n1. 序号\n2. 第二\n\n"
                             "| 甲 | 乙 |\n|---|---|\n| **重点** | 词 |\n\n"
                             "<ruby>今日<rt>きょう</rt></ruby>の天気\n\n";
  const auto prose = shortParagraph.repeated(600);
  const auto sparse = prose + marked + prose;
  for (const auto &part : {shortParagraph, marked, structured, marked + structured, sparse}) {
    const auto fixture = shortParagraph + part + "末尾 保留";
    const auto imported = open(fixture);
    auto *doc = page->document();
    if (part == sparse) {
      check(doc->blockCount() > 1200 && imported.importMonoRows == 3,
            "sparse inline and fenced code should visit exactly three mono rows");
      for (const auto &word : {QStringLiteral("fixed"), QStringLiteral("hello")}) {
        auto c = doc->find(word);
        check(!c.isNull(), "lost sparse code on import");
        c.clearSelection();
        page->alignToViewportTop(c, 60);
        app.processEvents();
        const auto box = page->cursorRect(c);
        check(!box.isEmpty() && page->viewport()->rect().contains(box.center()) &&
              page->cursorForPosition(box.center()).block() == c.block(),
              "sparse code caret disagrees with the projected line");
      }
    }
    const auto raw = doc->toRawText();
    if (part.contains(marked))
      check(doc->find("强调").charFormat().fontWeight() >= QFont::Bold &&
            doc->find("fixed").charFormat().fontFixedPitch() && Markdown::code(doc->find("hello").block()),
            "lost bold, inline code or fence at import");
    if (part.contains(structured))
      check(doc->find("序号").block().textList() &&
            doc->find("已办").blockFormat().marker() == QTextBlockFormat::MarkerType::Checked &&
            doc->find("重点").currentTable() && doc->find("今日").charFormat().hasProperty(Ruby::Reading),
            "lost list, task, table or reading at import");
    page->selectAll();
    const auto all = page->textCursor();
    check(!all.selectionStart() && all.selectionEnd() == raw.size(), "cold select all missed the last block");
    summaryCheck(all);
    for (auto b = page->document()->begin(); b.isValid(); b = b.next()) {
      if (!Markdown::code(b)) continue;
      // Keep this block inside the range. The two endpoints are sampled
      // directly and would not detect a stale face in the tree itself.
      QTextCursor interior(page->document());
      interior.setPosition(b.position()-1);
      interior.setPosition(b.next().position()+1, QTextCursor::KeepAnchor);
      summaryCheck(interior);
    }
    position(0, 0);
    QTest::keyClick(page, Qt::Key_X);
    check(page->document()->toRawText() == "x" + raw, "first edit after import changed another block");
    check(editor->stepHistory(false) && page->document()->toRawText() == raw, "undo after cold import");
    summaryCheck(page->viewpoint().wholeSelection());
    const auto paper = Office::exportDocument(page->document(), Office::ExportTarget::Pdf);
    check(paper && paper->toRawText() == raw && editor->currentMarkdown() == fixture,
          "cold export or undo changed the source or visible text");
  }
  // A list pasted into an empty Qt fragment can acquire a phantom leading
  // paragraph. Check the actual first paint and hit tests across table cuts.
  const QString gridHead = "| 甲 | 乙 |\n|---|---|\n| **重点** | 词 |\n";
  const auto longGrid = gridHead + QStringLiteral("| 行 | 内容 |\n").repeated(96);
  const auto list = QStringLiteral("- 列表\n").repeated(80);
  const QStringList shapes{
      "首段\n\n1. 序号\n2. 第二\n\n" + gridHead + "\n末尾",
      "- [ ] 待办\n- [x] 已办\n\n" + longGrid + "\n> 引用",
      list + "\n" + gridHead + "\n- 末尾",
      "首段\n\n" + gridHead + "\n" + longGrid + "\n末尾",
      "首段\n\n" + longGrid + "\n" + longGrid + "\n末尾"};
  for (bool force : {false, true}) {
    if (force) qputenv("GUIDANCE_WINDOWED_EDIT", "1");
    else qunsetenv("GUIDANCE_WINDOWED_EDIT");
    for (const auto &md : shapes) {
      editor->loadFile(md, {});
      page->clearFocus();
      app.processEvents();
      auto *doc = page->document();
      if (force || md.size() >= WritingPage::windowThreshold)
        check(page->viewpoint().windowed(), "list/table import bypassed the viewport");
      auto painted = [&](const QTextCursor &cursor) {
        const auto box = page->cursorRect(cursor);
        auto *vp = page->viewport();
        check(!box.isEmpty() && vp->rect().contains(box.center()) &&
              page->cursorForPosition(box.center()).block() == cursor.block(), "unreachable list/table row");
        const auto sample = vp->grab(QRect(box.topLeft(), QSize(40, box.height()))).toImage();
        int ink = 0;
        for (int y = 0; y < sample.height(); ++y)
          for (int x = 0; x < sample.width(); ++x)
            ink += qGray(sample.pixel(x, y)) < 150;
        check(ink > 4, "blank list/table projection");
      };
      painted(QTextCursor(doc->begin()));
      auto visit = [&](const QTextCursor &cursor) {
        page->alignToViewportTop(cursor, 80);
        app.processEvents();
        painted(cursor);
      };
      if (md.startsWith(list))
        visit(QTextCursor(doc->findBlockByNumber(40)));
      const auto tables = Markdown::tables(doc);
      check(tables.size() == md.count(gridHead), "table was lost at a list boundary");
      for (auto *table : tables)
        for (const auto row : {0, table->rows()/2, table->rows()-1})
          visit(table->cellAt(row, 0).firstCursorPosition());
      visit(QTextCursor(doc->begin()));
      check(editor->currentMarkdown() == md && !editor->hasPendingEdits(), "list/table paint changed the source");
      if (md.startsWith("- [ ]") || md.contains("1. 序号")) {
        const QString item = md.contains("序号") ? "序号" : "已办";
        const QString cell = tables.first()->rows() > 2 ? "内容" : "词";
        auto save = [&](const QString &expected) {
          auto version = editor->fileVersion();
          check(!editor->hasPendingEdits(), "list/table edit still pending after save");
          auto bytes = version.encode(QStringConverter::Utf8, false);
          const auto path = temp.filePath("list-grid.md");
          MdStore::SaveBatch batch;
          QString error;
          QByteArray disk;
          check(bytes && batch.stage(path, *bytes, error) && batch.commit(error) &&
                MdStore::readBytes(path, disk) && disk == expected.toUtf8(), "list/table source bytes changed");
          return QString::fromUtf8(disk);
        };
        auto type = [&](QTextCursor target, Qt::Key key) {
          target.clearSelection();
          editor->setEditingCursor(target);
          page->setFocus();
          QTest::keyClick(page, key);
          app.processEvents();
        };
        type(doc->find(item), Qt::Key_X);
        const auto firstEdit = QString(md).replace(item, item + "x");
        save(firstEdit);
        auto *grid = tables.first();
        type(grid->cellAt(grid->rows()-1, 1).lastCursorPosition(), Qt::Key_Y);
        auto edited = firstEdit;
        edited.insert(edited.lastIndexOf(cell) + cell.size(), 'y');
        save(edited);
        check(editor->stepHistory(false), "undo table edit beside a list");
        save(firstEdit);
        check(editor->stepHistory(false), "undo list edit beside a table");
        save(md);
        check(editor->stepHistory(true), "redo list edit beside a table");
        save(firstEdit);
        check(editor->stepHistory(true), "redo table edit beside a list");
        const auto disk = save(edited);
        editor->loadFile(disk, {});
        app.processEvents();
        auto itemCursor = page->document()->find(item + "x");
        auto cellCursor = page->document()->find(cell + "y");
        check(itemCursor.block().textList() && cellCursor.currentTable(), "reopened list/table lost structure");
        visit(QTextCursor(itemCursor.block()));
        visit(QTextCursor(cellCursor.block()));
      }
    }
  }
  // The literal lines before and after the fence are identical. Matching
  // text alone cannot distinguish an edit near the end from one at the top.
  const auto para = QStringLiteral("原文  CPU I/O  保留空格，Alpha 重复文本 🌈。这是一行有中文和 English 的句子。\n\n");
  const auto repeated = para.repeated(3200);
  const auto codeHalf = QStringLiteral("const char* x = \"原文 CPU 🌈\";  // # not a heading\n").repeated(1600);
  const auto code = codeHalf + "  if (x[0] == 4142) { y = \"*abc*\"; } // 中文\n" + codeHalf;
  const QString fence = "```";
  const auto prefix = repeated + "起始 Anchor\n\n" + fence + "cpp\n" + code;
  const auto md = prefix + fence + "\n\n" + repeated +
      "## 尾部标题\n\n| A | B |\n| --- | --- |\n| 要保留 | **值** |\n\n末尾 Alpha 🌈";
  auto tail = [&](bool closed) {
    const auto heading = page->document()->find("尾部标题");
    const auto cell = page->document()->find("要保留");
    check(!heading.isNull() && !cell.isNull(), "offscreen tail disappeared");
    check(heading.blockFormat().headingLevel() == 2 && cell.currentTable(),
          "an unmatched fence must not swallow the heading or table");
    if (!closed) {
      const auto open = page->document()->find(fence+"cpp").block();
      check(Markdown::sourceLine(open) && !Markdown::code(open.next()),
            "only the unclosed delimiter belongs to the source-only row");
    }
  };
  open(md);
  const auto plain = page->toPlainText();
  tail(true);
  position(9, 9);
  const auto first = measure([&] { editor->showSource(true); });
  check(!first.contextBuilds && editor->inSource() && source->toPlainText() == md,
        "nearby first switch rebuilt caret contexts or changed the source");
  const int at = int(prefix.size());
  position(at + int(fence.size()), at);
  QTest::keyClick(source, Qt::Key_Backspace);
  const auto unclosed = QString(md).remove(at, fence.size());
  check(source->toPlainText() == unclosed, "removed more than the closing fence");
  const auto opening = measure([&] { editor->showSource(false); });
  check(!editor->inSource() && editor->currentMarkdown() == unclosed, "unclosed source save");
  tail(false);
  editor->showSource(true);
  position(at, at);
  source->insertPlainText(fence);
  const auto closing = measure([&] { editor->showSource(false); });
  // A long fence is registered by its edges. Allow for the visible source
  // lines being repainted while switching, never the thousands in between.
  check(opening.highlightRows + closing.highlightRows <= 128, "full fence syntax pass on a view change");
  check(page->toPlainText() == plain && editor->currentMarkdown() == md, "reclosed fence changed text");
  tail(true);

  editor->showSource(true);
  const int begin = int(para.size()) * 1600 + 4, end = int(md.indexOf("## 尾部标题"));
  position(end, begin);
  check(editor->editingCursor().anchor() == end && editor->editingCursor().position() == begin,
        "reverse selection direction");
  const auto edit = measure([&] { ime(source, "替换"); });
  const auto replaced = QString(md).replace(begin, end - begin, "替换");
  check(!edit.partitions && !edit.parse && !edit.clones && source->toPlainText() == replaced,
        "cross-screen source replacement lost text or rebuilt the body");
  check(editor->stepHistory(false) && source->toPlainText() == md &&
        editor->stepHistory(true) && source->toPlainText() == replaced &&
        editor->stepHistory(false) && editor->currentMarkdown() == md, "cross-screen IME undo/redo");
  editor->showSource(false);
  check(page->toPlainText() == plain, "undo changed the rendered body");

  // A physical code row contains literal Markdown punctuation. Qt's IME
  // can report the whole row plus the LF even for a four-character edit.
  for (bool replay : {false, true}) for (bool raw : {false, true}) {
    open(md);
    if (raw) editor->showSource(true);
    const int marker = int((raw ? md : plain).indexOf("4142"));
    position(marker + 4, marker);
    check(editor->editingCursor().selectedText() == "4142", "code input target");
    const auto input = measure([&] { ime(raw ? static_cast<QWidget *>(source) : page, "555550"); });
    check(!input.parse && !input.partitions && !input.clones, "code edit rebuilt the document");
    const auto edited = QString(md).replace("4142", "555550");
    const auto rendered = QString(plain).replace("4142", "555550");
    auto active = [&] { return raw ? source->toPlainText() : page->toPlainText(); };
    check(active() == (raw ? edited : rendered), "code edit changed another row");
    check(editor->stepHistory(false) && active() == (raw ? md : plain) &&
          editor->stepHistory(true) && active() == (raw ? edited : rendered), "code input history");
    const auto saved = measure([&] {
      check(editor->currentMarkdown() == edited && !editor->hasPendingEdits(), "code input save");
    });
    const auto switched = measure([&] { editor->showSource(!raw); });
    check(editor->inSource() != raw && page->toPlainText() == rendered && source->toPlainText() == edited,
          "code text or literal punctuation changed across views");
    tail(true);
    check(!saved.parse && !saved.clones && !saved.navigationBuilds,
          "one code-line save rebuilt the complete document");
    check(!switched.parse && !switched.partitions && !switched.clones, "code view switch reparsed the document");
    if (replay) {
      // The same serialized version must regain its line correspondence
      // after a history round trip, even with both views materialized.
      const auto history = measure([&] {
        editor->showSource(raw);
        check(editor->stepHistory(false) && editor->currentMarkdown() == md &&
              editor->stepHistory(true) && editor->currentMarkdown() == edited &&
              !editor->hasPendingEdits(), "saved code input undo/redo");
      });
      check(!history.parse && !history.clones && !history.navigationBuilds && !history.sourceResets,
            "replaying the saved code line rebuilt the document");
    }
    const int token = int((editor->inSource() ? edited : rendered).indexOf("x[0]"));
    position(token + 4, token);
    const auto disk = QString(edited).replace("555550", "6666");
    const auto refresh = measure([&] { editor->reloadView(disk, {}, {}, true); });
    check(!refresh.parse && !refresh.clones && !refresh.navigationBuilds && !refresh.sourceResets &&
          editor->editingCursor().anchor() == token + 4 && editor->editingCursor().position() == token &&
          source->toPlainText() == disk && page->toPlainText() == QString(rendered).replace("555550", "6666"),
          "external code-line edit disturbed the selection or rebuilt the document");
    if (editor->inSource()) editor->showSource(false);
  }

  open(md);
  // In an earlier paragraph, a pure append still moves all following
  // blocks. The caret at the old end of that one paragraph stays put.
  auto external = [](QString s) {
    return s.replace("起始 Anchor", "起始 Anchor 续").prepend("外部 ");
  };
  auto expected = external(md);
  const int word = int(plain.lastIndexOf("Alpha"));
  position(word + 5, word);
  const auto reload = measure([&] { editor->reloadView(expected, {}, {}, true); });
  check(!reload.partitions && !reload.parse && !reload.clones && !reload.navigationBuilds &&
        editor->editingCursor().selectedText() == "Alpha" && editor->currentMarkdown() == expected,
        "external one-line reload disturbed a distant selection");
  const auto change = measure([&] { ime(page, "日语テスト"); });
  check(!change.partitions && !change.parse && !change.clones, "IME rebuilt the document");
  expected.replace(expected.lastIndexOf("Alpha"), 5, "日语テスト");
  // The table and the large unmatched run exercise the save-time fallback
  // map. Its missing span must not be searched anew for each character.
  const auto version = editor->fileVersion();
  const auto bytes = version.encode(QStringConverter::Utf8, false);
  const auto path = temp.filePath("cycle.md");
  MdStore::SaveBatch save;
  QString error;
  QByteArray actual;
  check(bytes && save.stage(path, *bytes, error) && save.commit(error) &&
        MdStore::readBytes(path, actual) && actual == expected.toUtf8(), "file bytes after IME replacement");
  open(QString::fromUtf8(actual));
  tail(true);
  check(page->toPlainText() == external(plain)
            .replace("末尾 Alpha", "末尾 日语テスト"), "reopened body differs from the saved edit");

  // A line split inside a long fence must not parse the entire fence.
  // Compare both surfaces and the encoded source, including blank payload
  // rows and runs too short to close the outer delimiter.
  for (int kind = 0; kind < 4; ++kind) {
    const QString delimiter = kind % 2 ? "~~~~" : "````";
    const auto half = QStringLiteral("const int repeated = 1; // **literal**\n").repeated(kind == 0 ? 3300 : 1650);
    const QString line = "int uniqueTag = 4142; // 中\n";
    const auto before = "## Heading\n\n" + delimiter + "cpp\n" + half + line + half + delimiter +
                        "\n\n## 尾部标题\n\n| A | B |\n| --- | --- |\n| 要保留 | **值** |\n";
    open(before);
    const auto visible = page->toPlainText();
    const QPointer<QTextDocument> original = page->document();
    editor->showSource(true);
    const auto old = kind == 3 ? line : QStringLiteral("4142");
    const int start = int(before.indexOf(old));
    const int rich = int(visible.indexOf(old));
    check(start > 0 && rich > 0, "long fence target");
    position(start + old.size(), start);
    const QString inserted = kind == 0 ? "55555\n\n```\nendXYZ" : kind == 1 ? "\n" :
                             kind == 2 ? "588\nmethod" : "";
    const auto after = QString(before).replace(start, old.size(), inserted);
    const auto body = QString(visible).replace(rich, old.size(), inserted);
    if (kind == 0) ime(source, inserted);
    if (kind == 1) QTest::keyClick(source, Qt::Key_Return);
    if (kind == 2) {
      QApplication::clipboard()->setText(inserted);
      QTest::keyClick(source, Qt::Key_V, Qt::ControlModifier);
    }
    if (kind == 3) QTest::keyClick(source, Qt::Key_Backspace);
    check(source->toPlainText() == after, "multiline fence input changed unrelated source");
    const auto work = measure([&] { editor->showSource(false); });
    check(!editor->inSource() && original && original == page->document() && !work.parse &&
          !work.partitions && !work.navigationBuilds && !work.clones && !work.sourceResets,
          "multiline code edit rebuilt the document");
    check(page->toPlainText() == body && page->textCursor().position() == rich + inserted.size() &&
          Markdown::code(page->textCursor().block()), "multiline code caret or raw payload");
    tail(true);
    auto saveCode = [&](const QString &want) {
      const auto snapshot = editor->fileVersion();
      check(!editor->hasPendingEdits(), "multiline code edit not committed");
      const auto encoded = snapshot.encode(QStringConverter::Utf8, false);
      check(encoded && encoded->bytes() == want.toUtf8(), "multiline code save changed bytes");
    };
    saveCode(after);
    for (bool redo : {false, true}) {
      editor->showSource(true);
      check(editor->stepHistory(redo) && source->toPlainText() == (redo ? after : before),
            "multiline fence history changed the wrong rows");
      editor->showSource(false);
      check(page->toPlainText() == (redo ? body : visible), "multiline code history did not reach body");
      saveCode(redo ? after : before);
    }
  }

  // Keep the source view cold. Two cells on the same physical line need
  // separate offsets, even when one has invisible spelling around its text.
  const auto sides = QStringLiteral("__BOLD__ and &amp; &#65;\n\n") + para.repeated(450);
  const auto gridSource = sides + "| A | B |\n| --- | --- |\n| abc | **a&#32;** |\n"
                                  "| xy | &#x1f680; |\n\n" + sides;
  open(gridSource);
  auto *grid = page->document()->find("abc").currentTable();
  check(grid && grid->rows() == 3 && grid->columns() == 2, "cold table fixture");
  auto append = [&](int row, int column, Qt::Key key) {
    editor->setEditingCursor(grid->cellAt(row, column).lastCursorPosition());
    const auto input = measure([&] { QTest::keyClick(page, key); });
    check(!input.parse && !input.partitions && !input.clones && !input.navigationBuilds,
          "plain cell input rebuilt the document");
  };
  auto saveGrid = [&](const QString &want) {
    const auto work = measure([&] {
      const auto current = editor->fileVersion();
      check(!editor->hasPendingEdits(), "cell edit still pending after save");
      const auto encoded = current.encode(QStringConverter::Utf8, false);
      check(encoded && encoded->bytes() == want.toUtf8(), "local cell save changed unrelated bytes");
    });
    check(!work.partitions && !work.parse && !work.clones && !work.navigationBuilds &&
          !work.fullTexts && !work.sourceResets, "local cell save rebuilt the document");
  };
  append(1, 0, Qt::Key_X);
  append(1, 1, Qt::Key_M);
  const auto both = QString(gridSource).replace("abc", "abcx").replace("a&#32;", "a&#32;m");
  saveGrid(both);
  append(2, 1, Qt::Key_T);
  const auto three = QString(both).replace("&#x1f680;", "&#x1f680;t");
  saveGrid(three);
  check(editor->stepHistory(false), "undo a saved cell");
  saveGrid(both);
  check(editor->stepHistory(true), "redo a saved cell");
  saveGrid(three);
  append(2, 0, Qt::Key_Z);
  const auto four = QString(three).replace("xy", "xyz");
  saveGrid(four);
  editor->showSource(true);
  check(editor->inSource() && source->toPlainText() == four, "table source stale after local saves");
  editor->showSource(false);
  // Loading a short document does not prepare a new source index. Its
  // hidden editor must still release the previous document and history.
  const QString shortText = "短文 **new**";
  editor->loadFile(shortText, {});
  app.processEvents();
  check(!editor->inSource() && source->document()->isEmpty() && !editor->hasPendingEdits(),
        "short document retained the previous hidden source");
  editor->showSource(true);
  check(source->toPlainText() == shortText && !editor->stepHistory(false),
        "short document inherited another document's source text or undo");
  editor->showSource(false);
  open(four);
  grid = page->document()->find("abcx").currentTable();
  check(grid && grid->cellAt(1, 1).lastCursorPosition().block().text() == "a m" &&
        grid->cellAt(1, 1).lastCursorPosition().charFormat().fontWeight() >= QFont::Bold &&
        grid->cellAt(2, 1).lastCursorPosition().block().text() == "🚀t",
        "reopened table lost text, emoji or emphasis");
  // Scrolling with the mouse does not move the insertion cursor. Switching
  // views must map the top line separately, even with repeated paragraphs
  // and different numbers of Markdown lines and body blocks per section.
  QString repeatedSections;
  for (int i = 430; i < 490; ++i)
    repeatedSections += QStringLiteral(
        "### 0%1　缓存替换 · CACHE\n\n重复文字 **FCFS** 和公式 $x+y$。\n\n"
        "- [ ] 复核事件\n- [x] 保留时间\n\n"
        "| 编号 | 信号 | 结果 |\n|---|:---:|---:|\n"
        "| 0%1-A | $V_{OH}$ | 3.30 V |\n| 0%1-B | $V_{IL}$ | 0.80 V |\n\n"
        "<ruby>処理<rt>しょり</rt></ruby>と<ruby>速度<rt>そくど</rt></ruby>\n\n"
        "~~~cpp\nint x = 1;\n~~~\n\n").arg(i);
  repeatedSections += "\n## 跨屏长表\n\n| 行号 | 通道 | 样本 | 说明 |\n|---:|:---:|---:|---|\n";
  for (int n = 1; n <= 500; ++n)
    repeatedSections += QStringLiteral("| A-%1 | 12 | 3567 | 测量值已记录 |\n").arg(n, 4, 10, QChar('0'));
  open(repeatedSections);
  const QString title = QStringLiteral("0464　缓存替换");
  const auto target = page->document()->find(title);
  check(!target.isNull(), "mixed view anchor fixture");
  for (int scenario : {0, 1, 2}) {
    const auto caret = scenario ? target.block().next() : page->document()->begin();
    const auto edge = scenario == 2 ? target.block().next() : target.block();
    position(caret.position(), caret.position());
    page->alignToViewportTop(QTextCursor(edge), 0);
    auto top = [&](auto *view) {
      app.processEvents();
      view->viewport()->grab();
      const auto line = view->cursorForPosition({2, 2}).block();
      const auto expected = editor->inSource()
          ? source->document()->find(title).blockNumber() + (scenario == 2 ? 2 : 0)
          : edge.blockNumber();
      // An inline object can change the native caret ascent. The reading
      // anchor is the measured visual line, independently of that caret.
      const auto lineY = editor->inSource() ? std::optional<qreal>(view->cursorRect(QTextCursor(line)).top())
                                            : page->viewpoint().lineTop(QTextCursor(line));
      check(line.blockNumber() == expected && lineY && qAbs(*lineY) <= 1,
            "switch moved the first visible section or its first line");
    };
    top(page);
    for (int cycle = 0; cycle < 3; ++cycle) {
      editor->showSource(true);
      check(editor->inSource(), "mixed document did not open source");
      top(source);
      editor->showSource(false);
      check(!editor->inSource(), "mixed document did not return to body");
      top(page);
      check(page->textCursor().block() == caret && !editor->hasPendingEdits(),
            "view anchoring replaced the independent caret or edited the document");
    }
  }
  // All 500 payloads are identical. Both the row and the selected column
  // must survive independently of the leftmost visible cell.
  auto *large = page->document()->find("A-0257").currentTable();
  check(large && large->rows() == 501, "long table anchor fixture");
  const auto value = large->cellAt(257, 2);
  position(value.lastPosition(), value.firstPosition());
  page->alignToViewportTop(value.firstCursorPosition(), 0);
  for (int cycle = 0; cycle < 3; ++cycle) {
    editor->showSource(true);
    app.processEvents();
    const auto raw = source->textCursor();
    check(source->cursorForPosition({2, 2}).block().text().contains("A-0257") &&
          raw.block().text().contains("A-0257") && raw.selectedText() == "3567" &&
          raw.position() < raw.anchor(), "table selection or reading row drifted in source");
    editor->showSource(false);
    app.processEvents();
    const auto rich = page->textCursor();
    check(page->cursorForPosition({2, 2}).block().text() == "A-0257" &&
          rich.position() == value.firstPosition() && rich.anchor() == value.lastPosition() &&
          !editor->hasPendingEdits(), "table reading position or reversed selection lost");
  }
  // One unwrapped source row cannot express the exact clipped line in the
  // middle of a paragraph. A return without scrolling must be reversible.
  const auto wide = QStringLiteral("不要丢失这一段的阅读位置，尤其是部分露出的首行。").repeated(12);
  open(QStringLiteral("anchor\n\n").repeated(120) + wide + "\n\n" +
       QStringLiteral("after\n\n").repeated(120));
  auto middle = page->document()->find(wide);
  check(!middle.isNull(), "wrapped reading anchor fixture");
  middle.setPosition(middle.selectionStart()+155);
  page->alignToViewportTop(middle, -5);
  app.processEvents();
  const auto clipped = page->cursorRect(middle);
  check(clipped.top() == -5, "wrapped line not clipped");
  editor->showSource(true);
  app.processEvents();
  check(source->cursorForPosition({2,2}).block().text() == wide, "wrapped paragraph mapped to another row");
  editor->showSource(false);
  app.processEvents();
  check(page->cursorRect(middle) == clipped, "return from one source row lost the exact body line");
  return 0;
}
} // namespace semantic_cycle_probe
