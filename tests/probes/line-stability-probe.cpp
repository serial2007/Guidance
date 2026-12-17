#define main appMain
#include "main.cpp"
#undef main
#include <QtTest/QTest>

// Check actual baselines as well as the underlying paragraph separators.
// An edit must already be correct before deferred layout and serialization.
int main(int argc, char **argv) {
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
  Diary window(temp.path());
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
    int steps = 0;
    auto checkEdit = [&](const QString &expected) {
      ++steps;
      auto checkFormat = [&] {
        const auto f = LayoutMeta::logicalSpacing(row.blockFormat());
        if (row.text() != expected || doc->blockCount() != 6 || page->textCursor().block() != row ||
            f.lineHeightType() != initial.lineHeightType() || f.lineHeight() != 100 ||
            f.topMargin() != initial.topMargin() || f.bottomMargin() != initial.bottomMargin() ||
            !f.boolProperty(BlockMeta::HardBreak))
          qFatal("same-line format or text changed at step %d, expected %s got %s", steps,
                 qPrintable(expected), qPrintable(row.text()));
      };
      checkFormat();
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
  custom.setLineHeight(150, QTextBlockFormat::ProportionalHeight);
  c.mergeBlockFormat(custom);
  page->reflowLayout();
  if (c.blockFormat().lineHeight() != 150 || c.blockFormat().hasProperty(LayoutMeta::BodyLeading))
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
  QString small, large;
  for (const auto &family : QFontDatabase::families()) {
    if (!QFontDatabase::isScalable(family))
      continue;
    QFont font(family, 18);
    const QFontMetricsF metrics(font, page->viewport());
    if (!metrics.inFont('a') || metrics.height() > 48)
      continue;
    const int h = qCeil(qMax(metrics.lineSpacing(), metrics.height()));
    if (h < shortest) {
      shortest = h;
      small = family;
    }
    if (h > tallest) {
      tallest = h;
      large = family;
    }
    if (tallest - shortest >= 5)
      break;
  }
  if (tallest > shortest) {
    for (bool overrideEnglish : {true, false}) {
      editor->load(QString("a ").repeated(160) + "\n\nend", {});
      auto *document = page->document();
      QTextCursor range(document->begin());
      range.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
      QTextCharFormat format;
      format.setFontFamilies({small});
      format.setFontPointSize(18);
      format.setProperty(FontMeta::Queue, overrideEnglish ? QStringList{large} : QStringList{small, large});
      format.setProperty(FontMeta::English, overrideEnglish ? small : QString());
      range.setCharFormat(format);
      page->reflowLayout();
      document->documentLayout()->documentSize();
      const auto *layout = document->begin().layout();
      if (layout->lineCount() < 2)
        qFatal("expected wrapped composite paragraph");
      for (int i = 1; i < layout->lineCount(); ++i)
        if (qAbs(layout->lineAt(i).y() - layout->lineAt(i - 1).y() - tallest) > 0.1)
          qFatal("unused taller font missing from visual line height");
      if (document->begin().blockFormat().bottomMargin() <=
          qRound(QFontMetricsF(document->defaultFont()).height() * 0.45))
        qFatal("paragraph spacing did not increase");
    }
  }
  return 0;
}
