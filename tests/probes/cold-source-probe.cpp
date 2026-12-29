#include "tests/probe.h"
#include <QtTest/QTest>

namespace cold_source_probe {
static void check(bool ok, const char *reason) {
  if (!ok) qFatal("cold source: %s", reason);
}

static int position(const QString &text, bool repeated) {
  if (!repeated) return 0;
  int at = -1;
  for (int i = 0; i < 801; ++i) {
    at = int(text.indexOf("Alpha", at+1));
    check(at >= 0, "missing duplicate occurrence");
  }
  return at+2;
}

static Editor *findEditor(NotebookWindow &window) {
  for (auto *widget : window.findChildren<QWidget *>())
    if (auto *editor = dynamic_cast<Editor *>(widget)) return editor;
  return nullptr;
}

static bool trailingParagraphs(const QTextDocument *doc, QStringView lastText, int count) {
  auto block = doc->lastBlock();
  for (int n = 0; n < count; ++n, block = block.previous())
    if (!block.isValid() || !Markdown::bodyLine(block) || block.length() != 1) return false;
  return block.isValid() && Markdown::bodyLine(block) && block.text() == lastText;
}

static void saveBeforeSource(QApplication &app, QTemporaryDir &root) {
  const auto file = root.filePath("cold-save.md");
  auto text = QStringLiteral("First 1 paragraph\r\n\r\n") +
      QStringLiteral("Repeated untouched paragraph.\r\n\r\n").repeated(2048) + "Last 2 paragraph\r\n";
  check(MdStore::writeBytes(file, text.toUtf8()), "write cold save fixture");
  NotebookWindow window(root.path(), file);
  check(window.start(), "open cold save fixture");
  window.resize(1050, 720);
  window.show();
  QApplication::setActiveWindow(&window);
  app.processEvents();
  auto *editor = findEditor(window);
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  check(editor && page && source && !editor->inSource(), "cold file views");
  page->setFocus();
  auto *doc = page->document();
  check(trailingParagraphs(doc, u"Last 2 paragraph", 1), "one terminal CRLF must create one empty paragraph");
  auto replace = [&](QChar digit, Qt::Key key, QChar replacement) {
    auto cursor = doc->find(QString(digit));
    check(!cursor.isNull(), "missing plain edit target");
    page->setTextCursor(cursor);
    QTest::keyClick(page, key);
    app.processEvents();
    text.replace(digit, replacement);
  };
  for (bool multiple : {false, true}) {
    if (!multiple) {
      replace('1', Qt::Key_X, 'x');
    } else {
      replace('x', Qt::Key_Y, 'y');
      replace('2', Qt::Key_Z, 'z');
    }
    check(editor->hasPendingEdits() && source->document()->isEmpty(), "draft unexpectedly opened source");
    LayoutTrace::Sample work;
    {
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      work.event.start();
      editor->fileActions().save->trigger();
      app.processEvents();
    }
    QByteArray bytes;
    check(MdStore::readBytes(file, bytes) && bytes == text.toUtf8() &&
          editor->currentMarkdown() == text && !editor->hasPendingEdits() &&
          !editor->inSource() && page->document() == doc && source->document()->isEmpty(),
          "cold save changed text, endings or views");
    check(!work.clones && !work.fullTexts && !work.sourceResets && !work.navigationBuilds &&
          work.outlineIndexed <= (multiple ? 2 : 1),
          "cold save did full-document work");
  }
  check(editor->stepHistory(false), "cold saved edit has no undo");
  app.processEvents();
  check(doc->begin().text() == "First y paragraph" && trailingParagraphs(doc, u"Last 2 paragraph", 1) &&
        source->document()->isEmpty(), "undo lost a preceding saved edit or populated source");
  check(editor->stepHistory(true), "cold saved edit has no redo");
  app.processEvents();
  check(trailingParagraphs(doc, u"Last z paragraph", 1) && editor->currentMarkdown() == text &&
        source->document()->isEmpty(), "redo did not restore the saved version");
  editor->showSource(true);
  app.processEvents();
  check(source->toPlainText() == RawCode::normalized(text), "cold saves did not reach source");
  check(window.close(), "close cold saves");
}

static void saveBeforeReturn(QApplication &app, QTemporaryDir &root) {
  const auto file = root.filePath("saved-styles.md");
  auto text = QStringLiteral("Start here.\n\n# Neighbour\n\n<ruby>台<rt>tái</rt></ruby>风。\n\n") +
      QStringLiteral("Record number keeps this passage.\n\n").repeated(180) + "# End\n\nLast line.";
  check(MdStore::writeBytes(file, text.toUtf8()), "write file with ruby");
  NotebookWindow window(root.path(), file);
  check(window.start(), "open styled file");
  window.resize(1050, 720);
  window.show();
  QApplication::setActiveWindow(&window);
  app.processEvents();
  auto *editor = findEditor(window);
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  auto *outline = window.findChild<QTreeWidget *>("headingOutline");
  check(editor && page && source && outline && outline->topLevelItemCount() == 2, "styled file views");
  auto *doc = page->document();
  const auto untouched = doc->find("台").block();
  auto verify = [&] {
    check(doc == page->document() && untouched == doc->find("台").block() &&
          doc->find("台").charFormat().stringProperty(Ruby::Reading) == "tái" &&
          !editor->hasPendingEdits() && editor->currentMarkdown() == text,
          "unrelated ruby changed or styled file out of sync");
  };
  verify();
  editor->showSource(true);
  app.processEvents();
  editor->showSource(false);
  app.processEvents();
  const QPersistentModelIndex neighbour = outline->model()->index(0, 0);
  auto localized = [&](auto operation, const char *reason) {
    LayoutTrace::Sample work;
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    work.event.start();
    operation();
    app.processEvents();
    check(!work.clones && !work.fullTexts && !work.partitions && !work.sourceResets && work.grids < 64 &&
          !work.outlineBuilds && !work.outlineVisited && work.outlineIndexed < 64 &&
          neighbour.isValid() && neighbour == outline->model()->index(0, 0), reason);
  };
  // Qt can include the paragraph separator in the undo notification.
  // The next heading and its cursor must remain paired across the switch.
  QTextCursor first(doc);
  first.setPosition(5);
  page->setTextCursor(first);
  QMimeData mime;
  mime.setText("pasted");
  page->insertFromMimeData(&mime);
  check(doc->begin().text() == "Startpasted here.", "paste before heading");
  localized([&] {
    check(editor->stepHistory(false), "undo before adjacent heading");
    editor->showSource(true);
  }, "undo in preceding paragraph rebuilt outline");
  check(source->toPlainText() == text, "undo changed adjacent heading");
  source->setFocus();
  QTextCursor cursor(source->document());
  cursor.setPosition(1);
  editor->setEditingCursor(cursor);
  QTest::keyClick(source, Qt::Key_Y);
  text.insert(1, 'y');
  check(source->toPlainText() == text, "source edit failed");
  localized([&] { editor->fileActions().save->trigger(); }, "source save rebuilt styled file");
  QByteArray bytes;
  check(MdStore::readBytes(file, bytes) && bytes == text.toUtf8(), "source save changed markup");
  localized([&] { editor->showSource(false); }, "return after source save rebuilt styled file");
  check(!editor->inSource() && page->document()->begin().text() == "Sytart here.", "saved source not projected");
  verify();
  text.replace("Sytart here.", "Updated here.").replace("Last line.", "End checks.");
  localized([&] {
    check(MdStore::writeBytes(file, text.toUtf8()), "external styled edit");
    check(QTest::qWaitFor([&] { return page->document()->lastBlock().text() == "End checks."; }, 5500),
          "external styled edit did not arrive");
  }, "external edits after source save rebuilt styled file");
  check(page->document()->begin().text() == "Updated here.", "first external edit missing");
  verify();
  // Actually deleting the separator and heading must still remove the item.
  page->setFocus();
  auto selection = doc->find("Neighbour");
  check(!selection.isNull(), "missing adjacent heading");
  selection.setPosition(selection.selectionEnd());
  selection.setPosition(doc->begin().length()-1, QTextCursor::KeepAnchor);
  page->setTextCursor(selection);
  QTest::keyClick(page, Qt::Key_Backspace);
  auto titles = [&](bool both) {
    return outline->topLevelItemCount() == (both ? 2 : 1) &&
           outline->topLevelItem(0)->text(0) == (both ? "Neighbour" : "End") &&
           outline->topLevelItem(both ? 1 : 0)->text(0) == "End";
  };
  check(QTest::qWaitFor([&] { return titles(false); }), "stale heading after cross-paragraph deletion");
  check(editor->stepHistory(false) && QTest::qWaitFor([&] { return titles(true); }),
        "missing adjacent heading after undo");
  verify();
  check(window.close(), "close styled file");
}

static void savedSourceStructure(QApplication &app, QTemporaryDir &root) {
  const auto file = root.filePath("saved-structure.md");
  const auto original = QStringLiteral("Start here.\n\nPlain paragraph.\n\n# Fixed\n\n") +
      QStringLiteral("Repeated text with **unchanged emphasis**.\n\n").repeated(240) + "Last line.";
  check(MdStore::writeBytes(file, original.toUtf8()), "write source structure fixture");
  NotebookWindow window(root.path(), file);
  check(window.start(), "open source structure fixture");
  window.resize(1050, 720);
  window.show();
  QApplication::setActiveWindow(&window);
  app.processEvents();
  auto *editor = findEditor(window);
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  check(editor && page && source && !editor->inSource(), "source structure views");
  editor->showSource(true);
  app.processEvents();
  source->setFocus();
  const auto target = source->document()->find("Plain paragraph.");
  check(!target.isNull(), "missing source paragraph");
  editor->setEditingCursor(target);
  const auto fence = QStringLiteral("```cpp\nint x = 1;\n```");
  const auto saved = QString(original).replace("Plain paragraph.", fence);
  source->insertPlainText(fence);
  app.processEvents();
  editor->fileActions().save->trigger();
  app.processEvents();
  QByteArray bytes;
  check(MdStore::readBytes(file, bytes) && bytes == saved.toUtf8() && !editor->hasPendingEdits(),
        "source fence was not saved");
  const auto cleanTitle = window.windowTitle();
  check(!cleanTitle.contains('*'), "dirty title after saving source fence");

  // The saved source has never been projected into the hidden body.
  // Redo restores the saved source without making that old body current.
  QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
  app.processEvents();
  check(window.windowTitle().contains('*') && source->toPlainText() == original &&
        editor->currentMarkdown() == original &&
        MdStore::readBytes(file, bytes) && bytes == saved.toUtf8(), "undo saved source fence");
  QTest::keyClick(source, Qt::Key_Y, Qt::ControlModifier);
  app.processEvents();
  check(source->toPlainText() == saved && editor->currentMarkdown() == saved &&
        !editor->hasPendingEdits(), "redo saved source fence");
  check(window.windowTitle() == cleanTitle, "redo to saved source left the file marked dirty");
  editor->fileActions().save->trigger();
  app.processEvents();
  editor->showSource(false);
  app.processEvents();
  auto *doc = page->document();
  const auto code = doc->find("int x = 1;");
  check(!editor->inSource() && !code.isNull() && Markdown::code(code.block()) &&
        code.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == "cpp" &&
        doc->find("Plain paragraph.").isNull() && doc->find("Fixed").blockFormat().headingLevel() == 1 &&
        doc->lastBlock().text() == "Last line.", "stale body after redo to saved source");
  editor->showSource(true);
  app.processEvents();
  check(source->toPlainText() == saved && !editor->hasPendingEdits() &&
        MdStore::readBytes(file, bytes) && bytes == saved.toUtf8(), "source fence changed on return");
  check(window.close(), "close source structure fixture");
}

static void sourceFenceSwitch(QApplication &app, QTemporaryDir &root) {
  const auto wrap = preferences().value("codeWrap");
  preferences().setValue("codeWrap", "scroll");
  const auto head = QStringLiteral("Start here.\n\n");
  const auto tail = QStringLiteral("\n\n# Fixed\n\n") +
      QStringLiteral("Repeated **untouched** paragraph.\n\n").repeated(320) + "Last line.";
  const auto plain = QStringLiteral("Plain paragraph.");
  const auto fence = QStringLiteral("```cpp\nint x = 1;\nint y = 2;\nreturn x+y;\n```");
  enum class Change { Insert, Remove, ReplayInsert, ReplayRemove, Empty, Unclosed };
  for (const auto change : {Change::Insert, Change::Remove, Change::ReplayInsert,
                            Change::ReplayRemove, Change::Empty, Change::Unclosed}) {
    const bool remove = change == Change::Remove || change == Change::ReplayRemove;
    const bool replay = change == Change::ReplayInsert || change == Change::ReplayRemove;
    const bool empty = change == Change::Empty;
    const bool open = change == Change::Unclosed;
    const auto before = remove ? fence : plain;
    const auto after = empty ? QStringLiteral("```\n\n```") : remove ? plain : open ? fence.chopped(4) : fence;
    const auto file = root.filePath(QString("fence-switch-%1.md").arg(int(change)));
    check(MdStore::writeBytes(file, (head+before+tail).toUtf8()), "write fence switch fixture");
    NotebookWindow window(root.path(), file);
    check(window.start(), "open fence switch fixture");
    window.resize(empty ? 2040 : 1100, 740);
    window.show();
    QApplication::setActiveWindow(&window);
    app.processEvents();
    auto *editor = findEditor(window);
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    auto *source = window.findChild<QMarkdownTextEdit *>();
    check(editor && page && source && !editor->inSource(), "fence switch views");
    if (empty) page->setSideLayout(0, 400);
    auto *original = page->document();
    const bool windowed = page->viewpoint().windowed();
    editor->showSource(true);
    app.processEvents();
    source->setFocus();
    QTextCursor cursor(source->document());
    cursor.setPosition(head.size());
    cursor.setPosition(head.size()+before.size(), QTextCursor::KeepAnchor);
    editor->setEditingCursor(cursor);
    source->insertPlainText(after);
    const int position = int(head.size()+((remove || empty) ? 0 : after.indexOf("int x"))+4);
    cursor.setPosition(position);
    editor->setEditingCursor(cursor);
    app.processEvents();
    auto localized = [&](auto operation, const char *reason) {
      LayoutTrace::Sample work;
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      work.event.start();
      operation();
      app.processEvents();
      if (windowed && !open)
        check(page->document() == original && !work.parse && !work.clones && !work.navigationBuilds &&
              !work.fullTexts && !work.fullFragments && !work.partitions && !work.sourceResets &&
              work.grids < 64, reason);
    };
    auto checkColumn = [&](const QString &text) {
      const auto caret = page->textCursor();
      const auto rect = page->cursorRect(caret);
      const auto image = page->viewport()->grab().toImage();
      const auto scale = image.devicePixelRatio();
      const int y = qRound(rect.center().y()*scale);
      auto shaded = [&](int x) { return image.pixelColor(qRound(x*scale), y) == QColor("#edf1f6"); };
      const int width = page->viewport()->width();
      check(Markdown::code(caret.block()) && caret.block().text() == text &&
            rect.x() >= 398 && rect.x() < 500 && y >= 0 && y < image.height() &&
            !shaded(200) && shaded(width/2) && !shaded(width-200),
            "empty code block escaped the body margins");
    };
    localized([&] {
      editor->showSource(false);
      if (empty) checkColumn({});
    }, "closed fence rebuilt the document");
    check(!editor->inSource(), "fence switch refused");
    if (empty) {
      checkColumn({});
      page->setFocus();
      QTest::keyClick(page, Qt::Key_X);
      app.processEvents();
      checkColumn("x");
      QTest::keyClick(page, Qt::Key_Backspace);
      app.processEvents();
      checkColumn({});
      editor->showSource(true);
      app.processEvents();
      check(source->toPlainText() == head+after+tail, "editing an empty code block changed the source");
      editor->fileActions().save->trigger();
      check(window.close(), "close empty code block fixture");
      continue;
    }
    auto verify = [&](bool code, bool incomplete) {
      auto *doc = page->document();
      const auto first = doc->find("int x = 1;"), last = doc->find("return x+y;"), fixed = doc->find("Fixed");
      check(!fixed.isNull() && fixed.blockFormat().headingLevel() == 1,
            "fence boundary did not match the following heading");
      if (incomplete) {
        check(!first.isNull() && !last.isNull() && Markdown::sourceLine(first.block().previous()) &&
              !Markdown::verbatim(first.block()) && !Markdown::verbatim(last.block()),
              "only the unmatched fence is source-only");
        return;
      }
      check(doc->find(plain).isNull() == code && (code
            ? !first.isNull() && !last.isNull() && Markdown::sameCodeBlock(first.block(), last.block()) &&
              first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == "cpp"
            : first.isNull() && last.isNull()), "incorrect projected code block");
    };
    verify(!remove, open);
    check(page->textCursor().positionInBlock() == 4 &&
          page->textCursor().block().text() == (remove ? plain : QStringLiteral("int x = 1;")),
          "fence switch moved the caret");
    auto expected = head+after+tail;
    if (replay) {
      page->setFocus();
      localized([&] { QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier); },
                "undoing a fence conversion rebuilt the document");
      verify(remove, false);
      localized([&] { QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier); },
                "redoing a fence conversion rebuilt the document");
      verify(!remove, false);
      auto caret = page->document()->find(remove ? plain : QStringLiteral("int x"));
      caret.setPosition(caret.selectionStart()+4);
      editor->setEditingCursor(caret);
      app.processEvents();
    }
    if (!open) {
      localized([&] { editor->showSource(true); }, "return to fence source rebuilt the document");
      check(source->toPlainText() == expected && source->textCursor().position() == position,
            "fence source round trip moved the caret");
      localized([&] { editor->showSource(false); }, "second fence switch rebuilt the document");
      page->setFocus();
      const auto insertion = QStringLiteral("测试");
      expected.insert(position, insertion);
      localized([&] {
        QInputMethodEvent preedit("ce", {});
        QApplication::sendEvent(page, &preedit);
        QInputMethodEvent commit;
        commit.setCommitString(insertion);
        QApplication::sendEvent(page, &commit);
      }, "IME after fence switch rebuilt the document");
      auto committed = [&] {
        const auto caret = page->textCursor();
        check(caret.positionInBlock() == 6 && caret.block().text().mid(4, 2) == insertion &&
              Markdown::code(caret.block()) == !remove, "fence IME lost text, code style or caret");
      };
      committed();
      localized([&] { QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier); },
                "fence IME undo rebuilt the document");
      verify(!remove, false);
      localized([&] { QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier); },
                "fence IME redo rebuilt the document");
      committed();
      localized([&] { editor->showSource(true); }, "fence IME history rebuilt the source");
    } else {
      editor->showSource(true);
      app.processEvents();
    }
    check(source->toPlainText() == expected, "fence history changed the source");
    localized([&] { editor->fileActions().save->trigger(); }, "saving a fence edit rebuilt the document");
    QByteArray bytes;
    check(MdStore::readBytes(file, bytes) && bytes == expected.toUtf8(), "fence switch changed bytes");
    check(window.close(), "close fence switch fixture");
  }
  if (wrap.isValid()) preferences().setValue("codeWrap", wrap);
  else preferences().remove("codeWrap");
}

static void adjacentFences(QApplication &app, QTemporaryDir &root) {
  const auto file = root.filePath("adjacent-fences.md");
  const auto head = QStringLiteral("```cpp\na\n```\n\n");
  const auto tail = QStringLiteral("\n```js\nb\n```\n\n") +
      QStringLiteral("Untouched paragraph.\n\n").repeated(480) + "Last line.";
  const auto plain = QStringLiteral("Plain paragraph.");
  const auto literal = QStringLiteral("<ruby>a<rt>b</rt></ruby>");
  auto middle = plain;
  check(MdStore::writeBytes(file, (head+middle+tail).toUtf8()), "write adjacent fences");
  NotebookWindow window(root.path(), file);
  check(window.start(), "open adjacent fences");
  window.resize(1050, 720);
  window.show();
  QApplication::setActiveWindow(&window);
  app.processEvents();
  auto *editor = findEditor(window);
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  check(editor && page && source, "adjacent fence views");
  auto replace = [&](const QString &raw, const QString &display, const QString &language = {}) {
    editor->showSource(true);
    app.processEvents();
    source->setFocus();
    QTextCursor cursor(source->document());
    cursor.setPosition(head.size());
    cursor.setPosition(head.size()+middle.size(), QTextCursor::KeepAnchor);
    editor->setEditingCursor(cursor);
    source->insertPlainText(raw);
    middle = raw;
    app.processEvents();
    editor->showSource(false);
    app.processEvents();
    auto verify = [&](QTextDocument *doc) {
      const auto first = doc->begin(), block = first.next(), last = block.next();
      check(first.text() == "a" && first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == "cpp" &&
            block.isValid() && block.text() == display && Markdown::code(block) == (raw != plain) &&
            block.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == language &&
            last.isValid() && last.text() == "b" &&
            last.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == "js",
            "adjacent fence added a separator or changed code language");
    };
    verify(page->document());
    const auto expected = head+middle+tail;
    QTextDocument fresh;
    Markdown::read(&fresh, expected);
    verify(&fresh);
    editor->fileActions().save->trigger();
    app.processEvents();
    QByteArray bytes;
    check(MdStore::readBytes(file, bytes) && bytes == expected.toUtf8(), "adjacent fence save changed bytes");
  };
  // A preceding closer and the following bare opener are separate tokens.
  replace("```\nx\n```", "x");
  replace("```\n```", "");
  replace("```cpp\n\n```", "", "cpp");
  replace(plain, plain);
  replace("```cpp\n"+literal+"\n```", literal, "cpp");
  replace(plain, plain);
  check(window.close(), "close adjacent fences");
}

static void sourceGapSwitch(QApplication &app, QTemporaryDir &root) {
  const auto plain = QStringLiteral("Plain paragraph.");
  const auto code = QStringLiteral("```cpp\nint x = 1;\n```");
  const auto padding = QStringLiteral("Untouched paragraph.\n\n").repeated(480);
  enum class Boundary { Prose, End, Html, Ruby, SingleLf };
  for (const auto kind : {Boundary::Prose, Boundary::End, Boundary::Html, Boundary::Ruby, Boundary::SingleLf}) {
    const auto file = root.filePath(QString("source-gap-%1.md").arg(int(kind)));
    const auto neighbour = kind == Boundary::Ruby ? QStringLiteral("<ruby>台<rt>tái</rt></ruby>") :
        kind == Boundary::Html ? QStringLiteral("<em>abc</em>") : QStringLiteral("Border.");
    const int endings = kind == Boundary::SingleLf ? 1 : kind == Boundary::End ? 2 : 0;
    const auto head = endings ? padding+"# Before\n\n" : neighbour+"\n\n\n";
    const auto tail = endings ? QString(endings, '\n') : "\n\n\n"+neighbour+"\n\n"+padding+"Last.";
    auto current = plain;
    check(MdStore::writeBytes(file, (head+current+tail).toUtf8()), "write source gap fixture");
    NotebookWindow window(root.path(), file);
    check(window.start(), "open source gap fixture");
    window.resize(1050, 720);
    window.show();
    QApplication::setActiveWindow(&window);
    app.processEvents();
    auto *editor = findEditor(window);
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    auto *source = window.findChild<QMarkdownTextEdit *>();
    check(editor && page && source, "source gap views");
    auto *body = page->document();
    if (endings) check(trailingParagraphs(body, plain, endings), "wrong number of trailing paragraphs at open");
    // At EOF each LF after prose owns one empty paragraph. A structural
    // replacement must retire those rows and restore them on the reverse edit.
    for (const auto &next : {code, plain, QStringLiteral("# Section"), plain}) {
      editor->showSource(true);
      app.processEvents();
      source->setFocus();
      QTextCursor cursor(source->document());
      cursor.setPosition(head.size());
      cursor.setPosition(head.size()+current.size(), QTextCursor::KeepAnchor);
      editor->setEditingCursor(cursor);
      source->insertPlainText(next);
      app.processEvents();
      LayoutTrace::Sample work;
      {
        QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
        work.event.start();
        editor->showSource(false);
        app.processEvents();
      }
      if (kind == Boundary::SingleLf)
        check(page->document() == body && !work.parse && !work.clones && !work.navigationBuilds &&
              !work.fullTexts && !work.fullFragments && !work.partitions && !work.sourceResets &&
              work.grids < 64, "single terminal LF forced a full projection");
      if (endings && next == plain)
        check(trailingParagraphs(page->document(), plain, endings), "local edit lost trailing empty paragraphs");
      const auto expected = head+next+tail;
      QTextDocument fresh;
      Markdown::read(&fresh, expected);
      auto actual = page->document()->begin(), wanted = fresh.begin();
      for (; actual.isValid() && wanted.isValid(); actual = actual.next(), wanted = wanted.next())
        check(actual.text() == wanted.text() && Markdown::code(actual) == Markdown::code(wanted) &&
              actual.blockFormat().headingLevel() == wanted.blockFormat().headingLevel() &&
              actual.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) ==
                  wanted.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage), "wrong paragraph at source gap");
      check(!editor->inSource() && !actual.isValid() && !wanted.isValid(), "wrong number of blank body rows");
      editor->showSource(true);
      app.processEvents();
      check(source->toPlainText() == expected, "source gap changed on round trip");
      editor->fileActions().save->trigger();
      app.processEvents();
      QByteArray bytes;
      check(MdStore::readBytes(file, bytes) && bytes == expected.toUtf8(), "source gap save changed bytes");
      current = next;
    }
    check(window.close(), "close source gap fixture");
  }
}

static void savedHistory(QApplication &app, QTemporaryDir &root, bool code, bool visited = false) {
  const auto file = root.filePath(code ? "saved-source.md" : visited ? "visited-body.md" : "saved-body.md");
  const auto original = QStringLiteral("Alpha first\r\n\r\n") +
      QStringLiteral("重复段落 **保留格式** 与空格。\r\n\r\n").repeated(1024) + "Omega\r\n";
  check(MdStore::writeBytes(file, original.toUtf8()), "write saved history");
  NotebookWindow window(root.path(), file);
  check(window.start(), "open saved history");
  window.resize(1050, 720);
  window.show();
  app.processEvents();
  auto *editor = findEditor(window);
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  auto *source = window.findChild<QMarkdownTextEdit *>();
  check(editor && page && source, "history views");
  if (code || visited) editor->showSource(true);
  if (visited) {
    app.processEvents();
    editor->showSource(false);
  }
  app.processEvents();
  auto *view = code ? static_cast<QWidget *>(source) : static_cast<QWidget *>(page);
  auto *doc = code ? source->document() : page->document();
  QApplication::setActiveWindow(&window);
  view->setFocus();
  app.processEvents();
  check(editor->inSource() == code && editor->editingCursor().document() == doc, "active history view");
  const auto initial = doc->toPlainText();
  auto at = [&](int pos) {
    QTextCursor cursor(doc);
    cursor.setPosition(pos);
    editor->setEditingCursor(cursor);
  };
  auto backToSaved = [&] {
    LayoutTrace::Sample work;
    {
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      work.event.start();
      check(editor->stepHistory(false), "missing first undo");
      app.processEvents();
    }
    check(!work.fullTexts && !work.fullFragments && !work.clones && !work.partitions &&
          !work.sourceResets, "undo to current saved version scanned or rebuilt the file");
    check(!editor->hasPendingEdits() && editor->currentMarkdown() == original &&
          doc->toPlainText() == initial && (code || visited || source->document()->isEmpty()),
          "incorrect saved version after undo");
  };
  at(2);
  QTest::keyClick(view, code ? Qt::Key_Return : Qt::Key_X);
  check(doc->toPlainText() != initial, "first edit did not happen");
  backToSaved();
  if (!code) {
    at(3);
    QMimeData mime;
    mime.setText("inserted");
    page->insertFromMimeData(&mime);
    check(doc->toPlainText().startsWith("Alpinsertedha"), "paste missing");
    backToSaved();
  }

  auto save = [&](const QString &expected) {
    editor->fileActions().save->trigger();
    app.processEvents();
    QByteArray bytes;
    check(MdStore::readBytes(file, bytes) && bytes == expected.toUtf8() &&
          !editor->hasPendingEdits(), "saved checkpoint changed bytes");
  };
  const auto first = QString("x") + original;
  at(0);
  QTest::keyClick(view, Qt::Key_X);
  // A return to the identical saved version must preserve the row pairing,
  // both before the first source visit and after editing either of the views.
  LayoutTrace::Sample work;
  {
    QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
    work.event.start();
    save(first);
  }
  check(!work.clones && !work.fullTexts && !work.sourceResets && !work.partitions &&
        !work.navigationBuilds && work.outlineIndexed < 64 && work.grids < 64,
        "save after undo rebuilt the file");
  check((code || visited) ? source->toPlainText() == RawCode::normalized(first)
                          : source->document()->isEmpty(), "save after undo lost the source state");
  auto second = first;
  second.insert(5, code ? "\r\n" : "y");
  at(5);
  QTest::keyClick(view, code ? Qt::Key_Return : Qt::Key_Y);
  save(second);
  auto restored = [&](bool redo, const QString &expected) {
    check(editor->stepHistory(redo), "missing version in file history");
    app.processEvents();
    check(editor->currentMarkdown() == expected &&
          (code ? doc->toPlainText() == RawCode::normalized(expected)
                : doc->begin().text() == expected.section('\r', 0, 0)),
          "undo/redo used a different saved version");
  };
  restored(false, first);
  restored(false, original);
  restored(true, first);
  restored(true, second);
  save(second);
  check(window.close(), "close saved history");
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  saveBeforeSource(app, root);
  saveBeforeReturn(app, root);
  savedSourceStructure(app, root);
  sourceFenceSwitch(app, root);
  adjacentFences(app, root);
  sourceGapSwitch(app, root);
  savedHistory(app, root, false);
  savedHistory(app, root, false, true);
  savedHistory(app, root, true);
  const auto repeated = QStringLiteral("相同段落 🌱 Alpha  **保留加粗** 和空格。\n\n").repeated(512);
  const auto original = "First paragraph\r\n\r\n" + repeated + "\n" + repeated + "Last paragraph\r\n";
  for (bool reload : {false, true}) {
    const auto file = root.filePath(reload ? "reload.md" : "first.md");
    auto disk = original;
    check(MdStore::writeBytes(file, disk.toUtf8()), "write fixture");
    NotebookWindow window(root.path(), file);
    check(window.start(), "open Markdown file");
    window.resize(1050, 720);
    window.show();
    app.processEvents();
    auto *editor = findEditor(window);
    auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
    auto *source = window.findChild<QMarkdownTextEdit *>();
    check(editor && page && source && !editor->inSource() && !page->isReadOnly(), "editable body");
    auto cold = [&] {
      return !editor->inSource() && source->document()->isEmpty() && source->document()->blockCount() == 1;
    };
    check(cold() && !editor->hasPendingEdits() && editor->currentMarkdown() == disk &&
          trailingParagraphs(page->document(), u"Last paragraph", 1),
          "opening the body built a hidden source document or changed the original");
    const auto *body = page->document();
    if (reload) {
      disk.replace("First paragraph", "Updated first paragraph").replace("Last paragraph", "Updated last paragraph");
      LayoutTrace::Sample work;
      work.event.start();
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      check(MdStore::writeBytes(file, disk.toUtf8()), "replace the file on disk");
      check(QTest::qWaitFor([&] { return page->document()->begin().text() == "Updated first paragraph"; }, 5500),
            "automatic reload did not reach the body");
      check(cold() && !editor->hasPendingEdits() && editor->currentMarkdown() == disk &&
            page->document() == body && !work.parse && !work.clones && !work.partitions &&
            !page->document()->find("Updated last paragraph").isNull() &&
            trailingParagraphs(page->document(), u"Updated last paragraph", 1),
            "external edits rebuilt the body, populated hidden source or lost line endings");
    }
    const auto untouched = disk.toUtf8();
    auto visible = page->toPlainText();
    const int at = position(visible, reload), rawAt = position(RawCode::normalized(disk), reload);
    QTextCursor cursor(page->document());
    cursor.setPosition(at);
    page->setTextCursor(cursor);
    page->setFocus();
    QTest::keyClick(page, Qt::Key_X);
    app.processEvents();
    visible.insert(at, 'x');
    disk.insert(position(disk, reload), 'x');
    check(cold() && editor->hasPendingEdits() && page->toPlainText() == visible, "typing warmed hidden source");
    editor->showSource(true);
    app.processEvents();
    check(editor->inSource() && editor->hasPendingEdits() && source->toPlainText() == RawCode::normalized(disk) &&
          source->textCursor().position() == rawAt+1 && !editor->stepHistory(false),
          "first source visit lost the draft or caret, or created a phantom undo");
    editor->showSource(false);
    app.processEvents();
    check(!editor->inSource() && page->document() == body && page->toPlainText() == visible &&
          page->textCursor().position() == at+1 && editor->hasPendingEdits(),
          "returning to the body rebuilt or changed the live draft");
    QByteArray saved;
    check(MdStore::readBytes(file, saved) && saved == untouched, "view switching modified the file before save");
    editor->fileActions().save->trigger();
    check(!editor->hasPendingEdits() && editor->currentMarkdown() == disk &&
          MdStore::readBytes(file, saved) && saved == disk.toUtf8(), "save changed untouched bytes or line endings");
    check(window.close(), "close clean file");
  }
  return 0;
}
} // namespace cold_source_probe
