#include "tests/probe.h"
#include "tests/testfonts.h"
#include "storage/languagedata.h"
#include <QFile>
#include <QFileInfo>
#include <QFontDatabase>
#include <QtTest/QTest>

namespace dictionary_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("dictionary: %s", message);
}
static void checkGlossIndex(const QString &name) {
  QFile file(LanguageData::path("readings", name));
  check(file.open(QIODevice::ReadOnly), "open gloss table");
  const auto data = qUncompress(file.readAll());
  QByteArrayView rows(data), previous;
  check(!rows.isEmpty(), "empty gloss table");
  while (!rows.isEmpty()) {
    const auto end = rows.indexOf('\n');
    const auto tab = rows.indexOf('\t');
    check(tab > 0 && end > tab + 1, "incomplete gloss record");
    const auto key = rows.first(tab);
    check(previous < key, "gloss keys must be unique and sorted by UTF-8 bytes");
    previous = key;
    rows = rows.sliced(end + 1);
  }
}
static void contextualNouns() {
  auto verify = [](const QString &text, const QString &base, const QString &expected,
                   const QString &whole = {}, const QString &reading = {}) {
    const int at = text.lastIndexOf(base);
    check(at > 0, "contextual noun fixture");
    const auto hit = Dictionary::lookup(text, at + 1);
    const auto exact = Dictionary::lookup(text, at, at, at + base.size());
    check(exact.found && exact.surface == base && exact.surfaceReading == expected,
          "selected noun reading");
    check(hit.found && hit.start <= at && hit.start + hit.length > at &&
              hit.surface == (whole.isEmpty() ? base : whole) &&
              hit.surfaceReading == (reading.isEmpty() ? expected : reading), "caret noun reading");
    for (const auto action : {Readings::Action::Add, Readings::Action::Typed}) {
      QTextDocument doc(text);
      QTextCursor selected(&doc);
      selected.setPosition(at);
      selected.setPosition(at + base.size(), QTextCursor::KeepAnchor);
      check(Readings::annotate(selected, Readings::Language::Japanese, action) &&
                selected.charFormat().stringProperty(Ruby::Reading) == expected &&
                doc.toPlainText() == text && !doc.find(text.first(1)).charFormat().hasProperty(Ruby::Reading),
            "context changed the selection or disagreed with lookup");
    }
  };
  const QString story = QStringLiteral("舞台で見た奇術は、") +
                        QStringLiteral("ゆっくりと目の前で起こった。").repeated(3) +
                        QStringLiteral("観客を驚かせる術である。");
  verify(story, "術", "じゅつ");
  verify("舞台の魔術には、なす術もない。", "術", "すべ", "なす術もない", "なすすべもない");
  verify("他に為す術がない。", "術", "すべ");
  verify("門の呼び出し音に気付く。", "音", "おん");
  verify("テレビの電子音と、海辺の波の音。", "音", "おと");
  verify("昨年は特別な年だった。", "年", "とし");
  verify("日本の米", "米", "こめ");
  verify("日本の米を買う。", "米", "こめ");
  verify("初めて米国を訪ねる。", "米", "べい", "米国", "べいこく");
  verify("この日米の関係", "米", "べい", "日米", "にちべい");

  QTextDocument doc(story);
  auto manual = doc.find("術", story.lastIndexOf("術"));
  Ruby::apply(manual, {"すべ", {}});
  const auto original = manual.charFormat();
  QTextCursor all(&doc);
  all.select(QTextCursor::Document);
  Readings::annotate(all, Readings::Language::Japanese, Readings::Action::Add);
  Readings::annotate(manual, Readings::Language::Japanese, Readings::Action::Typed);
  check(manual.charFormat() == original && doc.toPlainText() == story,
        "an automatic reading replaced a manual annotation");
}
static void moveTo(Editor *ed, WritingPage *page, const QString &word, int offset) {
  const auto range = page->document()->find(word);
  check(!range.isNull(), "word missing");
  Q_UNUSED(ed);
  QTextCursor c(page->document());
  c.setPosition(range.selectionStart() + offset);
  page->setTextCursor(c);
  page->setFocus();
  QTest::qWait(200);
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir tmp;
  dataDirectory() = tmp.path();
  initializePreferences(preferences());
  TestFonts fonts;
  fonts.apply();
  preferences().setValue("pureMarkdown", false);
  preferences().setValue("blockCursor", true);

  // Language tables are external data, never embedded in qrc.
  check(!QFile::exists(QStringLiteral(":/readings/ja.z")) &&
            !QFile::exists(QStringLiteral(":/readings/ja-zh-extra.z")) &&
            !QFile::exists(QStringLiteral(":/syntax/grammars.json")),
        "language tables are not embedded in qrc");
  check(QFileInfo(LanguageData::path(QStringLiteral("readings"),
                                     QStringLiteral("ja-zh-extra.z"))).isFile() &&
            QFileInfo(LanguageData::path(QStringLiteral("readings"),
                                         QStringLiteral("ja-zh-alias.z"))).isFile() &&
            QFileInfo(LanguageData::path(QStringLiteral("readings"),
                                         QStringLiteral("ja-zh-reading.z"))).isFile() &&
            QFileInfo(LanguageData::path(QStringLiteral("readings"),
                                         QStringLiteral("en-zh.z"))).isFile() &&
            QFileInfo(LanguageData::path(QStringLiteral("readings"),
                                         QStringLiteral("en-forms.z"))).isFile() &&
            QFileInfo(LanguageData::path(QStringLiteral("syntax"),
                                         QStringLiteral("grammars.json"))).isFile(),
        "language tables resolve from external data");
  checkGlossIndex("ja-zh.z");
  checkGlossIndex("ja-zh-extra.z");
  contextualNouns();

  // Pure lookup: exact entries, conjugation back to dictionary form, and
  // words that only have a reading in the offline reading table.
  auto lookup = [](const QString &text, int pos) {
    return Dictionary::lookup(text, pos);
  };
  for (const QString &word : {QStringLiteral("外勤"), QStringLiteral("躊躇う"),
                              QStringLiteral("杞憂"), QStringLiteral("顕著"),
                              QStringLiteral("仄暗い"), QStringLiteral("燻る")}) {
    const auto entry = lookup(word, 0);
    check(entry.found && entry.hasGloss && entry.headword == word &&
              !entry.gloss.isEmpty(),
          "expanded Jitendex Chinese headwords resolve");
  }
  {
    const auto greet = lookup(QStringLiteral("あいさつ"), 0);
    check(greet.found && greet.headword == QStringLiteral("挨拶") &&
              greet.gloss.contains(QStringLiteral("寒暄")),
          "kana reading maps to kanji headword");
    const auto country = lookup(QStringLiteral("くに"), 0);
    check(country.found && country.headword == QStringLiteral("国"),
          "two-kana word maps to kanji headword");
    const auto ate = lookup(QStringLiteral("たべました"), 0);
    check(ate.found && ate.headword == QStringLiteral("食べる"),
          "kana conjugated phrase reaches dictionary form");
    const auto treated = lookup(QStringLiteral("配う"), 0);
    check(treated.found && treated.headword == QStringLiteral("あしらう") &&
              !treated.gloss.isEmpty(),
          "variant kanji redirect resolves to glossed headword");
    const auto deadline = lookup(QStringLiteral("〆切"), 0);
    check(deadline.found && deadline.headword == QStringLiteral("締め切り") &&
              deadline.gloss.contains(QStringLiteral("截止")),
          "〆切 variant resolves through alias");
    // The caret is an insertion point. At a boundary lookup tries the left side first.
    const auto phrase = QStringLiteral("近くに居る");
    const auto before = lookup(phrase, 2);
    check(before.headword == QStringLiteral("近く") && before.start == 0 && before.length == 2,
          "before the particle the preceding word wins");
    const auto particle = lookup(phrase, 3);
    check(particle.found && particle.headword == QStringLiteral("に") &&
              particle.start == 2 && particle.length == 1,
          "particle is not replaced by a kana reading mapping");
    const auto escape = lookup(QStringLiteral("逃げるか、妖精"), 3);
    check(escape.found && escape.headword == QStringLiteral("逃げる"),
          "sentence-final particle still reaches the preceding verb");
  }
  {
    auto compound = [&](const QString &text, const QString &surface, const QString &base,
                        const QString &reading) {
      const int start = text.indexOf(surface);
      check(start >= 0, "compound fixture");
      const auto exact = Dictionary::lookup(text, start, start, start + surface.size());
      check(exact.hasGloss && exact.headword == base && exact.surfaceReading == reading,
            "selected compound and its contextual reading");
      for (int pos = start + 1; pos <= start + surface.size(); ++pos) {
        const auto hit = lookup(text, pos);
        check(hit.headword == base && hit.surface == surface && hit.start == start &&
                  hit.length == surface.size() && hit.surfaceReading == reading &&
                  hit.gloss == exact.gloss, "every member resolves the same compound");
      }
    };
    const auto sentence = QStringLiteral("水道水と自動車に");
    compound(sentence, "水道水", "水道水", "すいどうすい");
    compound(sentence, "自動車", "自動車", "じどうしゃ");
    compound("電気自動車で", "電気自動車", "電気自動車", "でんきじどうしゃ");
    compound("電話番号を", "電話番号", "電話番号", "でんわばんごう");
    compound("研究開発で", "研究開発", "研究開発", "けんきゅうかいはつ");
    compound("研究開発します", "研究開発します", "研究開発", "けんきゅうかいはつします");
    check(lookup("研究開発で", 5).headword == "で", "verbal noun does not absorb a particle");
    check(lookup(sentence, 4).headword == "と", "intervening particle stays independent");
    for (const auto &text : {QStringLiteral("水道水"), sentence}) {
      const auto member = Dictionary::lookup(text, 3, 2, 3);
      check(member.start == 2 && member.length == 1 && member.headword == "水" &&
                member.reading == "みず" && member.surfaceReading == "すい",
            "explicit member selection keeps its gloss and contextual pronunciation");
    }
  }
  {
    const auto hello = lookup(QStringLiteral("Hello, world!"), 7);
    check(hello.found && hello.headword == QStringLiteral("world") &&
              hello.gloss.contains(QStringLiteral("世界")),
          "English word resolves case-insensitively");
    const auto went = lookup(QStringLiteral("went"), 0);
    check(went.found && went.headword == QStringLiteral("go") && went.deinflected,
          "irregular English form redirects to lemma");
    const auto boxes = lookup(QStringLiteral("boxes"), 0);
    check(boxes.found && boxes.headword == QStringLiteral("box"),
          "regular English plural redirects to lemma");
    const auto unknown = lookup(QStringLiteral("xyzzy"), 0);
    check(!unknown.found && unknown.surface == QStringLiteral("xyzzy"),
          "unknown English word is reported, not guessed");
    const QString sentence =
        QStringLiteral("か、妖精の姿を探せば良い。妖精は相手が気づいたと判ると、何も仕掛けてこないのが普通");
    const auto longSelection =
        Dictionary::lookup(sentence, 0, 0, sentence.size());
    check(!longSelection.found && longSelection.surface.isEmpty(),
          "long selection does not guess a word at its edge");
  }
  {
    const QString text = QStringLiteral("急激に冷えてきたら 愛します 削除します 食べました 妖精の姿");
    const auto de = lookup(text, text.indexOf(QStringLiteral("愛します")) + 1);
    check(de.found && de.deinflected && de.headword == QStringLiteral("愛する"),
          "愛します restores 愛する");
    check(de.gloss.contains(QStringLiteral("喜爱")), "Chinese gloss for 愛する");
    const auto onMasu = lookup(text, text.indexOf(QStringLiteral("愛します")) + 3);
    check(onMasu.found && onMasu.headword == QStringLiteral("愛する"),
          "cursor on ます uses the whole word");
    const auto erase = lookup(text, text.indexOf(QStringLiteral("削除します")) + 1);
    check(erase.found && erase.headword == QStringLiteral("削除") &&
              erase.gloss.contains(QStringLiteral("删除")),
          "削除します reaches 削除");
    const auto eat = lookup(text, text.indexOf(QStringLiteral("食べました")) + 1);
    check(eat.found && eat.headword == QStringLiteral("食べる"), "食べました restores 食べる");
    const auto cold = lookup(text, text.indexOf(QStringLiteral("冷えて")) + 1);
    check(cold.found && cold.headword == QStringLiteral("冷える"), "冷えて restores 冷える");
    const auto fairy = lookup(text, text.indexOf(QStringLiteral("妖精")) + 1);
    check(fairy.found && fairy.headword == QStringLiteral("妖精") &&
              fairy.reading == QStringLiteral("ようせい") && fairy.hasGloss &&
              fairy.gloss.contains(QStringLiteral("精灵")),
          "supplemented gloss and reading both resolve");
    const auto figure = lookup(text, text.indexOf(QStringLiteral("姿")) + 1);
    check(figure.found && figure.gloss.contains(QStringLiteral("姿态")), "exact kanji word");
    check(!lookup(QStringLiteral("  "), 1).found, "isolated whitespace has no word");
    check(!lookup(QStringLiteral("。"), 0).found, "isolated punctuation has no word");
    const auto ongoing = lookup(QStringLiteral("愛しています"), 1);
    check(ongoing.found && ongoing.headword == QStringLiteral("愛する"),
          "愛しています restores 愛する");
    const auto trailing = lookup(QStringLiteral("通である。なにもしかけて"), 12);
    check(trailing.headword != QStringLiteral("かい") &&
              trailing.gloss != QStringLiteral("价值，意义"),
          "trailing kana is not mapped to an unrelated word");
    const auto kanaVerb = lookup(QStringLiteral("なにもしかけて"), 4);
    check(kanaVerb.found && kanaVerb.headword == QStringLiteral("仕掛ける") &&
              kanaVerb.gloss.contains(QStringLiteral("布置")),
          "kana-only input reaches 仕掛ける");
    const auto searched = lookup(QStringLiteral("妖精の姿を探せば良い。"), 7);
    check(searched.found && searched.headword == QStringLiteral("探す"),
          "探せば restores 探す rather than 探");
    check(lookup(QStringLiteral("手が"), 0).headword == QStringLiteral("手"),
          "glossed 手 beats a longer reading-only phrase");
    check(lookup(QStringLiteral("氷の"), 0).headword == QStringLiteral("氷"),
          "glossed 氷 beats 氷の");
  }

  NotebookWindow w(tmp.path());
  check(w.start(), "open");
  w.resize(1280, 820);
  w.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *widget : w.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(widget))) break;
  auto *page = dynamic_cast<WritingPage *>(w.findChild<QTextEdit *>());
  auto *action = w.findChild<QAction *>("dictionaryMode");
  auto *panel = dynamic_cast<DictionaryPanel *>(
      w.findChild<QWidget *>("dictionaryPanel"));
  auto *closeButton = w.findChild<QPushButton *>("dictionaryCloseButton");
  auto *headword = w.findChild<QLabel *>("dictionaryHeadword");
  auto *gloss = w.findChild<QTextBrowser *>("dictionaryGloss");
  auto *indicator = w.findChild<QToolButton *>("dictionaryModeIndicator");
  check(ed && page && action && panel && closeButton && headword && gloss && indicator &&
            !w.findChild<QPushButton *>("dictionaryFloatButton") &&
            !w.findChild<QPushButton *>("dictionaryDockButton"),
        "dictionary controls exist without floating buttons");
  ed->load(QStringLiteral("急激に冷えてきたら、愛します。水道水と\n妖精の姿。"), {});
  app.processEvents();
  check(!panel->isVisible() && !indicator->isVisible(), "mode starts off");

  action->setChecked(true);
  app.processEvents();
  check(panel->isVisible() && indicator->isVisible(), "mode shows panel and indicator");
  check(panel->parentWidget() == page->viewport(), "panel lives in page viewport");
  auto checkDockedGeometry = [&] {
    const QRect bounds = page->viewport()->rect();
    const QRect area = page->textColumn().intersected(bounds);
    check(panel->geometry().left() >= bounds.left(), "panel left bounded");
    check(panel->geometry().right() <= bounds.right(), "panel right bounded");
    check(panel->geometry().bottom() <= bounds.bottom(), "panel bottom bounded");
    check(panel->height() == qMin(150, bounds.height() - 8), "panel height is fixed");
    check(panel->width() == qMin(560, qMin(area.width(), bounds.width() - 8)),
          "panel width is fixed");
    check(panel->geometry().left() >= area.left() - 1 &&
              panel->geometry().left() <= area.left() + 1,
          "panel left aligns with the text column");
    const QTextBlock block = page->textCursor().block();
    QTextCursor last(block);
    last.setPosition(block.position() + qMax(0, block.length() - 2));
    // Line spacing and ruby ascent are outside the native insertion caret.
    const QRect lastLine = page->bodyRowRect(last, page->viewpoint().caret(last));
    const int maxY = bounds.bottom() + 1 - panel->height() - 4;
    if (lastLine.bottom() + 4 + panel->height() <= bounds.bottom() + 1) {
      check(panel->geometry().top() >= lastLine.bottom() + 1, "panel below paragraph last line");
      check(panel->geometry().top() <= lastLine.bottom() + 5, "panel next to paragraph");
    } else {
      check(qAbs(panel->geometry().top() - maxY) <= 8, "panel clamped at bottom");
    }
  };
  const QString uiFont = headword->font().families().value(0);
  check(QFontDatabase::families(QFontDatabase::Japanese).contains(uiFont) ||
            uiFont == QStringLiteral("Noto Sans CJK JP"),
        "dictionary uses a standard Japanese font");
  checkDockedGeometry();

  moveTo(ed, page, QStringLiteral("愛します"), 1);
  check(headword->text().contains(QStringLiteral("愛する")), "panel shows 愛する");
  check(gloss->toPlainText().contains(QStringLiteral("喜爱")), "panel shows gloss");
  moveTo(ed, page, QStringLiteral("水道水"), 1);
  check(headword->text() == QStringLiteral("水道水"), "panel updates to 水道水");
  check(headword->isVisible() && headword->width() > 0, "headword is visibly rendered");
  check(gloss->toPlainText().contains(QStringLiteral("自来水")), "panel updates gloss");
  checkDockedGeometry();
  {
    const auto range = page->document()->find(QStringLiteral("水道水"));
    check(!range.isNull(), "water word present");
  }
  const QString beforeArrows = page->toPlainText();
  for (int i = 0; i < 4; ++i)
    QTest::keyClick(page, Qt::Key_Left);
  QTest::qWait(50);
  check(headword->text().contains(QStringLiteral("愛する")),
        "arrow keys refresh the dictionary with block cursor enabled");
  check(page->toPlainText() == beforeArrows, "arrow navigation leaves text untouched");
  moveTo(ed, page, QStringLiteral("水道水"), 1);
  checkDockedGeometry();
  moveTo(ed, page, QStringLiteral("妖精"), 1);
  check(headword->text() == QStringLiteral("妖精"), "panel follows to another word");
  check(gloss->toPlainText().contains(QStringLiteral("精灵")), "supplemented gloss renders");
  checkDockedGeometry();

  // Reading mode and dictionary mode coexist. Esc ends the reading editor
  // first, then dictionary mode, leaving manual read-only mode last.
  auto *autoReading = w.findChild<QAction *>("automaticReading");
  auto *readOnly = ed->fileActions().readOnly;
  check(autoReading && readOnly, "existing mode actions exist");
  readOnly->trigger();
  app.processEvents();
  check(page->isReadOnly(), "manual read-only enabled");
  // Exit read-only around the reading test to keep editing available.
  readOnly->trigger();
  app.processEvents();
  check(!page->isReadOnly(), "editing restored");
  autoReading->setChecked(true);
  app.processEvents();
  check(page->automaticReading, "automatic reading on");
  moveTo(ed, page, QStringLiteral("姿"), 1);
  check(panel->isVisible() && headword->text() == QStringLiteral("姿"), "modes coexist");
  QTest::keyClick(page, Qt::Key_Escape);
  app.processEvents();
  check(!page->automaticReading, "Esc exits automatic reading first");
  check(action->isChecked() && panel->isVisible(), "dictionary survives first Esc");
  QTest::keyClick(page, Qt::Key_Escape);
  app.processEvents();
  check(!action->isChecked() && !panel->isVisible() && !indicator->isVisible(),
        "Esc exits dictionary next");

  // Close button exits the mode; read-only is only exited by a later Esc.
  action->setChecked(true);
  app.processEvents();
  moveTo(ed, page, QStringLiteral("愛します"), 1);
  readOnly->trigger();
  app.processEvents();
  check(page->isReadOnly() && action->isChecked(), "read-only and dictionary coexist");
  QTest::keyClick(page, Qt::Key_Escape);
  app.processEvents();
  check(!action->isChecked() && page->isReadOnly(), "Esc exits dictionary before read-only");
  QTest::keyClick(page, Qt::Key_Escape);
  app.processEvents();
  check(!page->isReadOnly(), "next Esc exits read-only");
  action->setChecked(true);
  app.processEvents();
  moveTo(ed, page, QStringLiteral("姿"), 1);
  closeButton->click();
  app.processEvents();
  check(!action->isChecked() && !panel->isVisible(), "close button exits dictionary mode");

  // Moving with the block cursor must not leave old caret or overlay
  // rectangles erasing ruby-bearing characters.
  ed->load(QStringLiteral("<ruby>時<rt>とき</rt></ruby>は<ruby>直<rt>なお</rt></ruby>に<ruby>逃<rt>に</rt></ruby>げる。"), {});
  app.processEvents();
  action->setChecked(true);
  app.processEvents();
  auto hasInk = [&](const QString &word) {
    const auto found = page->document()->find(word);
    QTextCursor a(page->document()), b(page->document());
    a.setPosition(found.selectionStart());
    b.setPosition(found.selectionStart() + 1);
    const QRect left = page->cursorRect(a), right = page->cursorRect(b);
    QRect area(qMin(left.left(), right.left()) - 2, left.top() - 2,
               qAbs(right.left() - left.left()) + 4, left.height() + 4);
    if (panel->isVisible() && panel->geometry().intersects(area))
      return true;
    const QImage image = page->viewport()->grab(area).toImage();
    int dark = 0;
    for (int y = 0; y < image.height(); ++y)
      for (int x = 0; x < image.width(); ++x)
        if (qGray(image.pixel(x, y)) < 120)
          ++dark;
    return dark > 12;
  };
  QTextCursor walk(page->document());
  walk.setPosition(0);
  page->setTextCursor(walk);
  page->setFocus();
  QTest::qWait(50);
  const int end = page->document()->toPlainText().size();
  for (int i = 0; i < end; ++i) {
    check(hasInk(QStringLiteral("時")) && hasInk(QStringLiteral("直")),
          "glyphs stay visible while moving the block cursor");
    QTest::keyClick(page, Qt::Key_Right);
    QTest::qWait(10);
  }
  check(hasInk(QStringLiteral("時")) && hasInk(QStringLiteral("直")),
        "glyphs stay visible at end of cursor walk");

  // The panel under an upper line temporarily covers the next line. Moving
  // away must restore both the base glyphs and their ruby reading.
  ed->load(QStringLiteral("<ruby>時<rt>とき</rt></ruby>は<ruby>直<rt>なお</rt></ruby>に\n<ruby>仕<rt>し</rt></ruby><ruby>掛<rt>か</rt></ruby>けてこない。"), {});
  app.processEvents();
  action->setChecked(true);
  auto hasRubyInk = [&](const QString &word) {
    const auto found = page->document()->find(word);
    const QRectF bounds = Ruby::bounds(found);
    QRect area = bounds.translated(-page->documentOffset()).toAlignedRect();
    area.adjust(-2, -2, 2, 2);
    if (panel->isVisible() && panel->geometry().intersects(area))
      return true;
    const QImage image = page->viewport()->grab(area).toImage();
    int dark = 0;
    for (int y = 0; y < image.height(); ++y)
      for (int x = 0; x < image.width(); ++x)
        if (qGray(image.pixel(x, y)) < 120)
          ++dark;
    return dark > 6;
  };
  auto rubyInkArea = [&](const QString &word) {
    const auto found = page->document()->find(word);
    return Ruby::bounds(found).translated(-page->documentOffset()).toAlignedRect();
  };
  QTextCursor first(page->document());
  first.setPosition(0);
  page->setTextCursor(first);
  page->setFocus();
  QTest::qWait(60);
  check(hasRubyInk(QStringLiteral("仕")) && hasRubyInk(QStringLiteral("掛")),
        "ruby visible before moving the panel away");
  auto lower = page->document()->find(QStringLiteral("掛"));
  lower.setPosition(lower.selectionEnd());
  page->setTextCursor(lower);
  page->setFocus();
  QTest::qWait(60);
  check(hasInk(QStringLiteral("仕")) && hasInk(QStringLiteral("掛")),
        "base glyphs restored after the panel moves away");
  check(hasRubyInk(QStringLiteral("仕")) && hasRubyInk(QStringLiteral("掛")),
        "ruby readings restored after the panel moves away");

  // Selecting a whole sentence leaves the body untouched and places the
  // panel under the active caret line instead of guessing a word at its edge.
  ed->load(QStringLiteral("急激に冷えてきたら、妖精の姿を探せば良い。妖精は相手が気づいたと判ると、何も仕掛けてこないのが普通である。"), {});
  app.processEvents();
  action->setChecked(true);
  QTextCursor longSelection(page->document());
  longSelection.setPosition(0);
  longSelection.setPosition(30, QTextCursor::KeepAnchor);
  page->setTextCursor(longSelection);
  page->setFocus();
  QTest::qWait(80);
  check(gloss->toPlainText().contains(QStringLiteral("将光标")),
        "long selection shows placeholder instead of guessing a word");
  checkDockedGeometry();

  // Long justified paragraph with ruby: sweeping the block cursor right and
  // back left must leave every base glyph and reading intact.
  const QString rubyLine = QStringLiteral(
      "<ruby>急<rt>きゅう</rt></ruby><ruby>激<rt>げき</rt></ruby>に"
      "<ruby>冷<rt>ひ</rt></ruby>えてきたら、<ruby>氷<rt>ひょう</rt></ruby>の"
      "<ruby>妖<rt>よう</rt></ruby><ruby>精<rt>せい</rt></ruby>が"
      "<ruby>近<rt>ちか</rt></ruby>くに<ruby>居<rt>い</rt></ruby>る"
      "<ruby>可<rt>か</rt></ruby><ruby>能<rt>のう</rt></ruby><ruby>性<rt>せい</rt></ruby>がある。"
      "その<ruby>時<rt>とき</rt></ruby>は<ruby>素<rt>す</rt></ruby>"
      "<ruby>直<rt>なお</rt></ruby>に<ruby>逃<rt>に</rt></ruby>げるか、"
      "<ruby>妖<rt>よう</rt></ruby><ruby>精<rt>せい</rt></ruby>の"
      "<ruby>姿<rt>すがた</rt></ruby>を<ruby>探<rt>たん</rt></ruby>せば"
      "<ruby>良<rt>よ</rt></ruby>い。");
  ed->load(rubyLine + rubyLine + rubyLine, {});
  app.processEvents();
  action->setChecked(true);
  app.processEvents();
  int sweep = page->document()->toPlainText().size();
  check(page->textCursor().block().layout()->lineCount() > 1, "test paragraph wraps");
  QTextCursor startWalk(page->document());
  startWalk.setPosition(0);
  page->setTextCursor(startWalk);
  page->setFocus();
  QTest::qWait(40);
  // Rapid key repeat: multiple caret moves queue before a single repaint.
  for (int i = 0; i < sweep; ++i) {
    QTest::keyClick(page, Qt::Key_Right);
    if (i % 3 == 0) {
      app.processEvents();
      check(hasInk(QStringLiteral("時")) && hasInk(QStringLiteral("直")) &&
                hasInk(QStringLiteral("逃")),
            "long paragraph glyphs survive right sweep");
    }
  }
  app.processEvents();
  check(hasInk(QStringLiteral("時")) && hasInk(QStringLiteral("直")) &&
            hasInk(QStringLiteral("逃")),
        "long paragraph glyphs survive right sweep end");
  for (int i = 0; i < sweep; ++i) {
    QTest::keyClick(page, Qt::Key_Left);
    if (i % 3 == 0) {
      app.processEvents();
      check(hasInk(QStringLiteral("時")) && hasInk(QStringLiteral("直")) &&
                hasInk(QStringLiteral("逃")),
            "long paragraph glyphs survive left sweep");
    }
  }
  app.processEvents();
  check(hasInk(QStringLiteral("時")) && hasInk(QStringLiteral("直")) &&
            hasInk(QStringLiteral("逃")),
        "long paragraph glyphs survive left sweep end");
  check(gloss->textInteractionFlags().testFlag(Qt::TextSelectableByMouse) &&
            gloss->textInteractionFlags().testFlag(Qt::TextSelectableByKeyboard) &&
            headword->textInteractionFlags().testFlag(Qt::TextSelectableByMouse),
        "dictionary text is selectable");
  gloss->setFocus();
  gloss->selectAll();
  check(gloss->textCursor().hasSelection(), "dictionary body can select all");
  page->setFocus();

  // Keep both the glyph and its pronunciation clear of the old card on
  // the very first frame of a new lookup, including reverse selections.
  const auto sentence = QStringLiteral("この<ruby>術<rt>じゅつ</rt></ruby>である。"
                                       "視界の左に消えたと思ったら右から<ruby>水<rt>みず</rt></ruby>が流れた。");
  w.resize(1390, 880);
  ed->loadFile((sentence + "\n\n").repeated(100), {});
  auto settle = [&] { app.processEvents(); app.processEvents(); };
  settle();
  page->setSideLayout(880, 60);
  for (auto *a : w.findChildren<QAction *>())
    if (a->text() == "放大" && a->isEnabled() && !a->menu()) {
      for (int i = 0; i < 10 && page->viewpoint().displayZoom() < 1.8; ++i)
        a->trigger();
      break;
    }
  settle();
  check(page->viewpoint().displayZoom() > 1.5, "large ruby text");
  auto bounded = [&] {
    const auto viewport = page->viewport()->rect();
    const auto column = page->textColumn().intersected(viewport);
    check(panel->isVisible() && viewport.contains(panel->geometry()), "keep dictionary inside viewport");
    check(qAbs(panel->x() - qMax(4, column.left())) <= 1, "keep left frame aligned");
  };
  for (int i : {0, 1, 50}) {
    auto hit = page->document()->find(i == 1 ? "水" : "術", page->document()->findBlockByNumber(i).position());
    check(!hit.isNull(), "annotated target");
    if (i == 1) {
      hit.setPosition(hit.selectionEnd());
      hit.movePosition(QTextCursor::PreviousCharacter, QTextCursor::KeepAnchor);
    }
    if (i == 50) page->alignToViewportCenter(hit);
    page->setTextCursor(hit);
    auto exposed = [&] {
      bounded();
      auto ruby = page->viewpoint().readingBounds(hit).translated(-page->documentOffset()).toAlignedRect();
      check(!ruby.isEmpty() && !panel->geometry().intersects(ruby), "lookup leaves pronunciation visible");
      QTextCursor first(hit.block()), last(first);
      last.movePosition(QTextCursor::EndOfBlock);
      const auto top = page->bodyRowRect(first, page->viewpoint().caret(first)).top();
      const auto bottom = page->bodyRowRect(last, page->viewpoint().caret(last)).bottom();
      check(panel->y() > bottom || panel->geometry().bottom() < top, "clear entire selected paragraph");
      if (bottom + panel->height() + 8 <= page->viewport()->height())
        check(panel->y() > bottom && panel->y() <= bottom + 10, "follow final annotated line");
    };
    exposed();
    settle();
    exposed();
  }
  auto *track = page->verticalScrollBar();
  for (bool end : {true, false, true}) {
    page->viewpoint().scrollTo(end ? track->maximum() : 0);
    settle();
    bounded();
    check(end ? panel->y() == 4 : panel->geometry().bottom() == page->viewport()->height() - 5,
          "pin nonresident target at its viewport edge");
    check(end ? track->value() == track->maximum() : track->value() == 0, "lookup did not reverse scroll");
    w.resize(end ? 990 : 1280, end ? 540 : 760);
    settle();
    bounded();
  }
  return 0;
}
} // namespace dictionary_probe
