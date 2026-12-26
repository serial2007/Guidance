#include "tests/probe.h"
#include <QtTest/QTest>

namespace line_stability_probe {
// Check actual baselines as well as the underlying paragraph separators.
// An edit must already be correct before deferred layout and serialization.
int run(int argc, char **argv) {
  qInstallMessageHandler([](QtMsgType type, const QMessageLogContext &, const QString &message) {
    if (type == QtFatalMsg || type == QtInfoMsg) {
      fprintf(stderr, "%s\n", qPrintable(message));
      fflush(stderr);
    }
  });
  QApplication app(argc, argv);
  QTemporaryDir temp;
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  const auto fonts = qEnvironmentVariable("GUIDANCE_TEST_FONTS").split(';');
  if (fonts.size() == 3) {
    preferences().setValue("fontQueue", QStringList{fonts[0]});
    preferences().setValue("englishFontOverride", fonts[1]);
    preferences().setValue("codeFont", fonts[2]);
  }
  NotebookWindow window(temp.path());
  if (!window.start())
    return 1;
  window.resize(1320, 820);
  window.show();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());

  if (!editor || !page)
    return 2;
  auto action = [&](const QString &name) -> QAction * {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == name)
        return a;
    qFatal("missing action: %s", qPrintable(name));
    Q_UNREACHABLE();
  };
  auto checkWrapped = [&](const char *stage, qreal expected = 0) {
    auto *doc = page->document();
    doc->documentLayout()->documentSize();
    qreal last = 0;
    int count = 0;
    for (auto block = doc->begin(); block.isValid(); block = block.next()) {
      const auto *layout = block.layout();
      for (int i = 0; i < layout->lineCount(); ++i) {
        const auto line = layout->lineAt(i);
        const auto runs = line.glyphRuns(line.textStart(), 1);
        if (runs.isEmpty() || runs.first().positions().isEmpty())
          qFatal("%s: no glyph on line %d", stage, count);
        const qreal baseline = layout->position().y() + runs.first().positions().first().y();
        const int gap = i == 0 ? Markdown::paragraphGap(doc) : 0;
        if (count == 1 && !expected)
          expected = baseline - last - gap;
        if (count && (expected <= 0 || qAbs(baseline - last - expected - gap) > 0.1))
          qFatal("%s: line %d baseline gap %.3f expected %.3f", stage, count, baseline - last, expected + gap);
        last = baseline;
        ++count;
      }
    }
    if (count < 2)
      qFatal("%s: expected wrapped text", stage);
    return expected;
  };
  page->setFocus();
  {
    const bool pure = page->pureMarkdown;
    editor->setPureMarkdownMode(false);
    editor->load("上段文字\n高亮测试 alpha\n中文和 English 混排\n**加粗的文字**\n下段文字", {});
    app.processEvents();
    auto *doc = page->document();
    auto baselines = [&] {
      QList<qreal> rows;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        doc->documentLayout()->blockBoundingRect(b);
        auto *layout = b.layout();
        for (int i = 0; i < layout->lineCount(); ++i) {
          const auto line = layout->lineAt(i);
          rows.append(layout->position().y() + line.y() + line.ascent() - page->verticalScrollBar()->value());
        }
      }
      return rows;
    };
    auto initial = baselines();
    auto checkGrid = [&](const char *stage) {
      const auto current = baselines();
      if (initial != current)
        qFatal("%s: shifted baselines %s -> %s", stage,
               qPrintable(QDebug::toString(initial)), qPrintable(QDebug::toString(current)));
    };
    auto checkPaint = [&](const char *stage) {
      checkGrid(stage);
      const QRect sample(0, 0, page->viewport()->width(), qCeil(initial.last()) + 15);
      const auto firstFrame = page->viewport()->grab(sample).toImage();
      app.processEvents();
      checkGrid(stage);
      if (firstFrame != page->viewport()->grab(sample).toImage())
        qFatal("%s: flicker between first and deferred paint", stage);
    };
    const int start = doc->findBlockByNumber(1).position() + 1;
    for (int end : {start + 3, doc->findBlockByNumber(3).position() + 3, doc->findBlockByNumber(4).position()}) {
      for (bool reverse : {false, true}) {
        QTextCursor c(doc);
        c.setPosition(reverse ? end : start);
        c.setPosition(reverse ? start : end, QTextCursor::KeepAnchor);
        page->setTextCursor(c);
        checkGrid("selected");
        for (const auto *name : {"高亮", "文字颜色", "加粗", "斜体", "下划线", "删除线"}) {
          auto *tool = action(name);
          const auto original = doc->find("亮").charFormat();
          tool->trigger();
          if (doc->find("亮").charFormat() == original)
            qFatal("%s: selection was not formatted", name);
          checkPaint(name);
          auto caret = c;
          caret.clearSelection();
          page->setTextCursor(caret);
          checkGrid("deselected");
          page->setTextCursor(c);
          checkGrid("reselected");
          tool->trigger();
          checkPaint(name);
        }
        action("高亮")->trigger();
        action("清除选中格式")->trigger();
        checkPaint("clear formatting");
        page->undoWithCursor();
        checkPaint("undo");
        page->redoWithCursor();
        checkPaint("redo");
      }
    }
    // A batch edit can cross a protected block with the caret elsewhere.
    // Cover the full-reflow path as well as local, selection-based updates.
    editor->load("光标在这里\n\n第一段\n\n`code`\n\n末段文字\n\n下段", {});
    app.processEvents();
    doc = page->document();
    page->moveCursor(QTextCursor::Start);
    initial = baselines();
    auto first = doc->find("第一段"), last = doc->find("末段文字");
    QTextCharFormat tint;
    tint.setForeground(Qt::red);
    first.beginEditBlock();
    first.mergeCharFormat(tint);
    last.mergeCharFormat(tint);
    first.endEditBlock();
    checkPaint("non-cursor batch");
    editor->setPureMarkdownMode(pure);
  }
  for (const auto &sample : {QStringLiteral("中文同字号删除测试"), QStringLiteral("**中文同字号删除测试**")}) {
    editor->load("上段\n" + sample + "\n下段", {});
    auto *doc = page->document();
    const auto row = doc->findBlockByNumber(1);
    QTextCursor cursor(row);
    cursor.setPosition(row.position() + 4);
    page->setTextCursor(cursor);
    app.processEvents();
    auto baseline = [&] {
      doc->documentLayout()->blockBoundingRect(row);
      const auto line = row.layout()->lineAt(0);
      return row.layout()->position().y() + line.y() + line.ascent() - page->verticalScrollBar()->value();
    };
    const auto before = baseline();
    for (auto key : {Qt::Key_Backspace, Qt::Key_Delete}) {
      const int length = row.length();
      QTest::keyClick(page, key);
      const auto immediate = baseline();
      app.processEvents();
      const auto settled = baseline();
      if (row.length() != length - 1 || qAbs(immediate - before) > 0.1 || qAbs(settled - before) > 0.1)
        qFatal("delete: edited row moved from %.2f to %.2f then %.2f", before, immediate, settled);
    }
  }
  editor->load("編輯示例句\n**【示例】**\n在本地運行。", {});
  auto *imeDoc = page->document();
  QTextCharFormat size;
  size.setFontPointSize(22);
  imeDoc->find("編").mergeCharFormat(size);
  size.setFontPointSize(10);
  imeDoc->find("示例句").mergeCharFormat(size);
  size.setFontPointSize(24);
  imeDoc->find("【示例】").mergeCharFormat(size);
  page->reflowLayout();
  page->moveCursor(QTextCursor::EndOfBlock);
  app.processEvents();
  auto nextBaseline = [&] {
    const auto b = imeDoc->begin().next();
    imeDoc->documentLayout()->blockBoundingRect(b);
    const auto line = b.layout()->lineAt(0);
    return b.layout()->position().y() + line.y() + line.ascent() - page->verticalScrollBar()->value();
  };
  const auto originalY = nextBaseline();
  auto checkIme = [&](const char *stage) {
    const auto immediate = nextBaseline();
    app.processEvents();
    const auto settled = nextBaseline();
    if (qAbs(originalY - immediate) > 0.1 || qAbs(originalY - settled) > 0.1)
      qFatal("%s: following bold line moved from %.2f to %.2f then %.2f", stage, originalY, immediate, settled);
  };
  for (const auto &pinyin : {"z", "zhong", "", "w", "wen", ""}) {
    QInputMethodEvent event(pinyin, {});
    QApplication::sendEvent(page, &event);
    checkIme("preedit/cancel");
  }
  QInputMethodEvent insert;
  insert.setCommitString("中文");
  QApplication::sendEvent(page, &insert);
  checkIme("commit");
  if (!imeDoc->begin().text().endsWith("中文"))
    qFatal("commit missed mixed-size line");
  QTest::keyClick(page, Qt::Key_Backspace);
  checkIme("backspace");
  const QString profile = "**【标题】**\n第一行示例正文内容。\n\n**【标题二】**\n第二行示例正文内容 。";
  const QStringList original{"【标题】", "第一行示例正文内容。", "【标题二】", "第二行示例正文内容 。"};
  editor->load(profile, {});
  // Check layout stability and demand that every structural edit can save.
  // The previous version only inspected paragraph flags and could never
  // catch Edit rejecting the export with "无法保留未编辑的源码".
  auto checkProfile = [&](const QStringList &rows, const char *stage) {
    app.processEvents();
    auto *doc = page->document();
    if (doc->toPlainText() != rows.join('\n'))
      qFatal("%s: unexpected profile text: %s", stage, qPrintable(doc->toPlainText()));
    for (auto label : {"【标题】", "【标题二】"})
      if (doc->find(label).charFormat().fontWeight() < QFont::Bold)
        qFatal("%s: lost bold label %s", stage, qPrintable(label));
    const int profileStep = LayoutMeta::bodyStep(doc->begin());
    const int gap = Markdown::paragraphGap(doc);
    for (int pass = 0; pass < 2; ++pass) {
      if (pass)
        app.processEvents();
      doc->documentLayout()->documentSize();
      qreal last = 0;
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        const int n = b.blockNumber();
        const auto *layout = b.layout();
        for (int i = 0; i < layout->lineCount(); ++i) {
          const auto l = layout->lineAt(i);
          const qreal baseline = layout->position().y() + l.y() + l.ascent();
          const int expected = profileStep + (i == 0 ? gap : 0);
          if (profileStep <= 0 || ((n || i) && qAbs(baseline - last - expected) > 0.1))
            qFatal("%s pass %d row %d gap %.2f expected %d", stage, pass, n,
                   baseline - last, expected);
          last = baseline;
        }
      }
    }
    if (!editor->flushContent())
      qFatal("%s: flushContent rejected the edit (save blocked)", stage);
    const auto saved = editor->currentMarkdown();
    if (saved.isEmpty() || saved.contains("data-guidance-block style=\"\""))
      qFatal("%s: saved source missing or contains an empty-paragraph placeholder", stage);
  };
  checkProfile(original, "open");
  const auto profileRich = RichDocument::write(page->document());
  for (auto key : {Qt::Key_Backspace, Qt::Key_Delete}) {
    for (int i = 1; i < original.size(); ++i) {
      editor->load(profile, key == Qt::Key_Delete ? profileRich : QString());
      checkProfile(original, "reload");
      QTextCursor cursor(page->document()->findBlockByNumber(i));
      if (key == Qt::Key_Delete)
        cursor.movePosition(QTextCursor::PreviousCharacter);
      page->setTextCursor(cursor);
      const int pos = cursor.position();
      auto merged = original;
      merged[i - 1] += original[i];
      merged.removeAt(i);
      QTest::keyClick(page, key);
      checkProfile(merged, "join");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      checkProfile(original, "undo join");
      if (page->textCursor().hasSelection() || page->textCursor().position() != pos)
        qFatal("undo join selected surrounding text");
      auto expanded = original;
      for (int n = 1; n <= 2; ++n) {
        QTest::keyClick(page, Qt::Key_Return);
        expanded.insert(i, QString());
        checkProfile(expanded, "return");
      }
      auto oneBlank = expanded;
      oneBlank.removeAt(i);
      QTest::keyClick(page, Qt::Key_Backspace);
      checkProfile(oneBlank, "backspace");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      checkProfile(expanded, "undo backspace");
      QTest::keyClick(page, Qt::Key_Y, Qt::ControlModifier);
      checkProfile(oneBlank, "redo backspace");
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      QTest::keyClick(page, Qt::Key_Z, Qt::ControlModifier);
      checkProfile(original, "undo all");
    }
  }
  editor->load("", {});
  const auto plain = QStringLiteral("操作系统原理学习笔记").repeated(14);
  const auto special = QStringLiteral("【进程】（调度）《同步》“中文”……——，。、！？；：").repeated(5);
  const auto symbols = QStringLiteral("【测试】①②③→↑★✓∞∑±ABC123").repeated(6);
  qreal step = 0;
  for (const QString &chunk : {plain, special, plain, symbols, plain}) {
    QInputMethodEvent commit;
    commit.setCommitString(chunk);
    QApplication::sendEvent(page, &commit);
    app.processEvents();
    step = checkWrapped("IME commit", step);
  }
  page->selectAll();
  auto *bold = action("加粗");
  bold->trigger();
  app.processEvents();
  if (page->document()->find("【进程】").charFormat().fontWeight() < QFont::Bold)
    qFatal("wrapped Chinese was not bolded");
  checkWrapped("bold", step);
  page->setTextCursor(page->document()->find(special));
  bold->trigger();
  app.processEvents();
  if (page->document()->find("【进程】").charFormat().fontWeight() >= QFont::Bold ||
      page->document()->find("【测试】").charFormat().fontWeight() < QFont::Bold)
    qFatal("expected both regular and bold symbol runs");
  checkWrapped("mixed weight", step);
  auto *in = action("放大"), *out = action("缩小");
  for (int i = 0; i < 12; ++i)
    in->trigger();
  app.processEvents();
  const auto enlarged = checkWrapped("zoom");
  if (enlarged <= step)
    qFatal("line spacing did not scale");
  page->moveCursor(QTextCursor::End);
  QInputMethodEvent composing("zhongwen", {});
  QApplication::sendEvent(page, &composing);
  app.processEvents();
  checkWrapped("preedit", enlarged);
  QInputMethodEvent done;
  done.setCommitString("【中文】");
  QApplication::sendEvent(page, &done);
  for (int i = 0; i < 12; ++i)
    out->trigger();
  app.processEvents();
  checkWrapped("zoom restored", step);
  editor->load(plain + "\n【】\n" + symbols + "\n" + special, {});
  app.processEvents();
  checkWrapped("wrapped and hard breaks", step);
  const QString sample = "confer     授予\ndespite\nclause     条款\nconsult     查阅Z\nenforce     执行\nfacility     设施";
  editor->load(sample, "");
  page->setFocus();
  auto verify = [&] {
    for (int i = 0; i < 3; ++i)
      app.processEvents();
    auto *doc = page->document();
    qreal last = 0, expected = 0;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      doc->documentLayout()->blockBoundingRect(b);
      auto line = b.layout()->lineAt(0);
      auto baseline = b.layout()->position().y() + line.y() + line.ascent();
      if (b.blockNumber() == 1)
        expected = baseline - last;
      if (b.blockNumber() && (expected <= 0 || qAbs(baseline - last - expected) > 0.9))
        qFatal("ROW %d baseline gap %f expected %f", b.blockNumber(), baseline-last, expected);
      last = baseline;
    }
    if (doc->blockCount() != 6)
      qFatal("unexpected row count");
  };
  verify();

  // Same line only. Never press Return or select a paragraph separator.
  for (bool pure : {false, true}) {
    editor->setPureMarkdownMode(pure);
    editor->load(sample, "");
    verify();
    auto *doc = page->document();
    const auto row = doc->findBlockByNumber(1);
    const auto initial = LayoutMeta::logicalSpacing(row.blockFormat());
    auto baseline = [&](QTextBlock b) {
      doc->documentLayout()->blockBoundingRect(b);
      const auto line = b.layout()->lineAt(0);
      return b.layout()->position().y() + line.y() + line.ascent();
    };
    const qreal original = baseline(row.next()) - baseline(row);
    const qreal originalTop = baseline(row);
    int steps = 0;
    auto checkEdit = [&](const QString &expected) {
      ++steps;
      auto checkFormat = [&] {
        const auto f = LayoutMeta::logicalSpacing(row.blockFormat());
        if (row.text() != expected || doc->blockCount() != 6 || page->textCursor().block() != row ||
            f.lineHeightType() != initial.lineHeightType() || f.lineHeight() != 125 ||
            f.topMargin() != initial.topMargin() || f.bottomMargin() != initial.bottomMargin() ||
            !f.boolProperty(BlockMeta::HardBreak))
          qFatal("same-line format or text changed at step %d, expected %s got %s", steps,
                 qPrintable(expected), qPrintable(row.text()));
      };
      checkFormat();
      if (qAbs(baseline(row) - originalTop) > 0.1)
        qFatal("transient baseline drift at step %d: %.2f to %.2f", steps, originalTop, baseline(row));
      verify();
      checkFormat();
      if (qAbs(baseline(row) - baseline(row.previous()) - original) > 0.9 ||
          qAbs(baseline(row.next()) - baseline(row) - original) > 0.9)
        qFatal("same-line baseline drift at step %d", steps);
    };
    auto select = [&](int from, int to) {
      if (qMin(from, to) < 0 || qMax(from, to) > row.text().size())
        qFatal("selection left the edited row");
      QTextCursor cursor(row);
      cursor.setPosition(row.position() + from);
      cursor.setPosition(row.position() + to, QTextCursor::KeepAnchor);
      page->setTextCursor(cursor);
    };
    auto commit = [&](const QString &text) {
      QInputMethodEvent event;
      event.setCommitString(text);
      QApplication::sendEvent(page, &event);
    };
    const QString word = "despite";
    for (int round = 0; round < 30; ++round) {
      const int pos = round % 3 == 0 ? 0 : round % 3 == 1 ? 3 : word.size();
      const auto left = word.left(pos), right = word.mid(pos);
      select(pos, pos);
      QTest::keyClick(page, Qt::Key_X);
      checkEdit(left + "x" + right);
      QInputMethodEvent preedit("jinguan", {});
      QApplication::sendEvent(page, &preedit);
      app.processEvents();
      commit("尽管");
      checkEdit(left + "x尽管" + right);
      QTest::keyClick(page, Qt::Key_Backspace);
      checkEdit(left + "x尽" + right);
      select(pos, pos);
      QTest::keyClick(page, Qt::Key_Delete);
      checkEdit(left + "尽" + right);
      select(pos + 1, pos);
      QTest::keyClick(page, Qt::Key_Z);
      checkEdit(left + "z" + right);
      QTest::keyClick(page, Qt::Key_Backspace);
      checkEdit(word);
      select(0, word.size());
      commit("虽然");
      checkEdit("虽然");
      select(2, 0);
      QTest::keyClick(page, Qt::Key_Delete);
      checkEdit("");
      QTest::keyClicks(page, word);
      checkEdit(word);
    }
    if (Markdown::write(doc, true) != sample)
      qFatal("same-line edits rewrote other lines");
    const auto saved = RichDocument::write(doc);
    editor->load(sample, saved);
    verify();
    if (Markdown::write(page->document(), true) != sample)
      qFatal("same-line round trip changed text");
    qInfo() << "SAME_LINE" << pure << steps << "checks" << original << "px";
  }
  editor->setPureMarkdownMode(false);
  editor->load(sample, "");
  for (int i = 0; i < 6; ++i) {
    auto c = page->document()->find("despite");
    c.clearSelection();
    page->setTextCursor(c);
    QInputMethodEvent event;
    event.setCommitString("尽管");
    QApplication::sendEvent(page, &event);
    verify();
    QTest::keyClick(page, Qt::Key_Backspace);
    QTest::keyClick(page, Qt::Key_Backspace);
    verify();
    QTest::keyClick(page, Qt::Key_Return);
    app.processEvents();
    QTest::keyClick(page, Qt::Key_Backspace);
    verify();
    if (Markdown::write(page->document(), true) != sample)
      qFatal("unexpected text or hard breaks");
  }
  const auto rich = RichDocument::write(page->document());
  editor->load(sample, rich);
  verify();
  QTextCursor c(page->document()->findBlockByNumber(1));
  QTextBlockFormat custom;
  LayoutMeta::setLineSpacing(custom, 150);
  c.mergeBlockFormat(custom);
  page->reflowLayout();
  if (LayoutMeta::logicalSpacing(c.blockFormat()).lineHeight() != 150)
    qFatal("explicit line spacing lost");
  // Save before the deferred screen layout has had a chance to run.
  editor->load("first\nmiddle\n\nlast", "");
  auto *doc = page->document();
  auto bad = doc->begin().blockFormat();
  bad.setLineHeight(0, QTextBlockFormat::ProportionalHeight);
  QTextCursor(doc->begin()).setBlockFormat(bad);
  const auto clean = RichDocument::write(doc);
  if (clean.contains("line-height:0%") || !clean.contains("line-height:100%"))
    qFatal("saved a collapsed paragraph");
  auto old = clean;
  old.replace("line-height:100%", "line-height:0%");
  QTextDocument restored;
  if (!RichDocument::read(&restored, old))
    qFatal("old data unreadable");
  for (auto b = restored.begin(); b.isValid(); b = b.next())
    if (b.blockFormat().lineHeight() <= 0)
      qFatal("old zero spacing not repaired");
  editor->load("first\nmiddle\n\nlast", old);
  for (int i = 0; i < 7; ++i) {
    QTextCursor selection(page->document());
    selection.setPosition(3);
    selection.setPosition(8, QTextCursor::KeepAnchor);
    page->setTextCursor(selection);
    if (i == 0) {
      QTest::keyClick(page, Qt::Key_Return);
    } else if (i == 3) {
      QInputMethodEvent commit;
      commit.setCommitString("修改");
      QApplication::sendEvent(page, &commit);
    } else if (i == 4) {
      QTest::keyClick(page, Qt::Key_A);
    } else {
      QMimeData mime;
      mime.setText(i > 4 ? "word\ntranslation" : "paste");
      if (i == 6)
        mime.setHtml("<p>word</p><p>translation</p>");
      if (i == 1)
        mime.setHtml("<b>paste</b>");
      page->pasteMime(&mime, i == 1 || i == 6 ? WritingPage::Paste::Rich : WritingPage::Paste::Markdown);
    }
    auto checkGap = [&] {
      auto beforeLast = page->document()->lastBlock().previous().blockFormat();
      if (beforeLast.bottomMargin() <= 0 || beforeLast.lineHeight() <= 0 ||
          beforeLast.boolProperty(BlockMeta::HardBreak))
        qFatal("FAIL case %d lost paragraph gap during replacement", i);
    };
    checkGap();
    app.processEvents();
    checkGap();
    page->undoWithCursor();
    if (page->document()->toPlainText() != "first\nmiddle\nlast")
      qFatal("FAIL case %d replacement undo failed", i);
    page->redoWithCursor();
    checkGap();
    page->undoWithCursor();
  }
  editor->load("first\nmiddle\nlast", "");
  auto selected = page->textCursor();
  selected.setPosition(8);
  selected.setPosition(3, QTextCursor::KeepAnchor);
  page->setTextCursor(selected);
  QMimeData multi;
  multi.setText("word\ntranslation");
  page->pasteMime(&multi, WritingPage::Paste::Markdown);
  if (Markdown::write(page->document(), true) != "firword\ntranslationddle\nlast")
    qFatal("multiline paste changed separators");
  editor->load("first\nmiddle\n\nlast", "");
  selected = page->textCursor();
  selected.setPosition(8);
  selected.setPosition(3, QTextCursor::KeepAnchor);
  page->setTextCursor(selected);
  QInputMethodEvent preedit("xiu", {});
  QApplication::sendEvent(page, &preedit);
  QInputMethodEvent commit;
  commit.setCommitString("修改");
  QApplication::sendEvent(page, &commit);
  if (Markdown::write(page->document(), true) != "fir修改ddle\n\nlast" ||
      page->document()->begin().blockFormat().bottomMargin() <= 0)
    qFatal("preedit changed paragraph separator");

  // Choose two installed faces by metrics, not by platform-specific names.
  int shortest = INT_MAX, tallest = 0;
  QString smallFamily, large;
  for (const auto &family : QFontDatabase::families()) {
    if (!QFontDatabase::isScalable(family))
      continue;
    // Use the same device and inherited hinting as the rendered paragraph.
    QFont font = page->document()->defaultFont();
    font.setFamilies({family});
    font.setPointSize(18);
    font.setWeight(QFont::Normal);
    font.setItalic(false);
    const QFontMetricsF metrics(font, page->viewport());
    if (!metrics.inFont('a') || metrics.height() > 48)
      continue;
    const int h = qCeil(qMax(metrics.lineSpacing(), metrics.height()));
    if (h < shortest) {
      shortest = h;
      smallFamily = family;
    }
    if (h > tallest) {
      tallest = h;
      large = family;
    }
    if (tallest - shortest >= 5)
      break;
  }
  if (tallest > shortest) {
    // A Latin space must not enlarge a CJK-only row. Compare the position
    // of the following row too, including the next row in the same table.
    for (const auto *md : {"物理层\n数据链路层\n网络层", "- 物理层\n- 数据链路层\n- 网络层",
                           "1. 物理层\n2. 数据链路层\n3. 网络层", "- [ ] 数据链路层\n- [x] 网络层",
                           "> 数据链路层\n\n网络层", "## 数据链路层\n\n网络层",
                           "- 数据链路层 `link`\n- 网络层", "[数据链路层](https://example.org)\n\n网络层",
                           "| 物理层 | 甲 |\n|---|---|\n| 数据链路层 | 乙 |\n| 网络层 | 丙 |"}) {
      editor->load(md, {});
      auto *document = page->document();
      auto c = document->find("数据链路层");
      if (auto *table = c.currentTable())
        Markdown::layoutTable(table, {320, 100}, 4);
      auto format = c.charFormat();
      format.setFontFamilies({smallFamily});
      ZoomMeta::setDisplayPointSize(format, 18, ZoomMeta::factor(document));
      format.setProperty(FontMeta::Queue, QStringList{smallFamily, large});
      format.setProperty(FontMeta::English, large);
      c.setCharFormat(format);
      c.setPosition(c.selectionStart() + 2);
      page->setTextCursor(c);
      page->reflowLayout();
      app.processEvents();
      auto geometry = [&] {
        const auto row = document->find("数据").block();
        const auto next = document->find("网络层").block();
        auto baseline = [&](QTextBlock b) {
          const auto box = document->documentLayout()->blockBoundingRect(b);
          const auto line = b.layout()->lineAt(0);
          return box.y() + line.y() + line.ascent();
        };
        if (LayoutMeta::bodyStep(row) < tallest)
          qFatal("font queue height missing: %s", md);
        return QPointF(baseline(row), baseline(next));
      };
      const auto initial = geometry();
      QTest::keyClick(page, Qt::Key_Space);
      if (document->find("数据 链路层").isNull() || geometry() != initial)
        qFatal("space changed immediate row geometry: %s, (%g,%g) -> (%g,%g), %d lines", md,
               initial.x(), initial.y(), geometry().x(), geometry().y(), c.block().layout()->lineCount());
      app.processEvents();
      if (geometry() != initial)
        qFatal("space changed settled row geometry: %s", md);
      page->undoWithCursor();
      app.processEvents();
      if (!document->find("数据链路层").hasSelection() || geometry() != initial)
        qFatal("space undo changed row geometry: %s", md);
    }
    for (bool overrideEnglish : {true, false}) {
      editor->load(QString("a ").repeated(160) + "\n\nend", {});
      auto *document = page->document();
      QTextCursor range(document->begin());
      range.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
      QTextCharFormat format;
      format.setFontFamilies({smallFamily});
      format.setFontPointSize(18);
      format.setProperty(FontMeta::Queue, overrideEnglish ? QStringList{large} : QStringList{smallFamily, large});
      format.setProperty(FontMeta::English, overrideEnglish ? smallFamily : QString());
      range.setCharFormat(format);
      page->reflowLayout();
      document->documentLayout()->documentSize();
      const auto *layout = document->begin().layout();
      if (layout->lineCount() < 2)
        qFatal("expected wrapped composite paragraph");
      for (int i = 1; i < layout->lineCount(); ++i)
        if (qAbs(layout->lineAt(i).y() - layout->lineAt(i - 1).y() - qCeil(tallest * 1.25)) > 0.1)
          qFatal("unused taller font missing from visual line height");
      if (document->begin().blockFormat().bottomMargin() <=
          qRound(QFontMetricsF(document->defaultFont()).height() * 0.45))
        qFatal("paragraph spacing did not increase");
    }
  }
  return 0;
}
} // namespace line_stability_probe
