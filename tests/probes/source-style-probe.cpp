#include "tests/probe.h"
#include <QtTest/QTest>

namespace source_style_probe {
static void check(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  {
    using namespace SourceEdit;
    SourceFormat::Origins origin;
    origin.reset("old","prior");
    origin.replace(0,3,3);
    auto d=std::make_unique<Document>();
    Edit::load(*d,"old","prior");
    auto pending=Edit::begin(*d,origin,3,nullptr);
    check(pending.stage("one"),"prepare an independent source version");
    Edit::load(*d,"new","owner");
    check(!std::move(pending).commit("obsolete") && d->text()=="new" && d->rich()=="owner" &&
          d->pieces().text(0,3)==QString("new"),"reload keeps source, companion and tree paired");
    Edit::load(*d,"old","prior");
    auto retired=Edit::begin(*d,origin,3,nullptr);
    check(retired.stage("two"),"stage before document retirement");
    d.reset();
    check(!std::move(retired).commit("retired"),"a dead document cannot receive a late edit");
  }
  {
    using namespace SourceEdit;
    Document doc;
    Edit::load(doc,"left MID right","prior");
    auto invalid = [&](const SourceFormat::Origins &origins, int size, const QString &proposal) {
      auto edit = Edit::begin(doc,origins,size,nullptr);
      check(!edit.stage(proposal) && !std::move(edit).commit("wrong") &&
            doc.text()=="left MID right" && doc.rich()=="prior" &&
            doc.pieces().text(0,doc.text().size())==doc.text(), "invalid raw coordinates changed source");
    };
    invalid({},1,"x");
    SourceFormat::Origins raw;
    raw.reset("left OLD right","prior");
    raw.replace(5,3,1);
    invalid(raw,12,"left x right");
    raw.reset(doc.text(),doc.rich());
    raw.replace(5,3,1);
    invalid(raw,12,"left large right");
    auto edit = Edit::begin(doc,raw,12,nullptr);
    check(edit.stage("left x right") && std::move(edit).commit("next") &&
          doc.text()=="left x right", "invalid predecessor affected a legal replacement");
  }
  // Repeated wrappers must never authorize changes to the intervening
  // characters or either outside boundary, even with identical labels.
  {
    SourceEdit::Document doc;
    const QString raw = "preXXsameXXpost";
    SourceEdit::Edit::load(doc, raw, "cache");
    SourceFormat::Origins origins;
    origins.reset(raw, "cache");
    origins.replace(9, 2, 2);
    origins.replace(3, 2, 2);
    SourceFormat::CursorMap map;
    map.plain = raw;
    for (int i = 0; i < raw.size(); ++i)
      map.sourceStart.append(i);
    for (auto bad : {"PreYYsameYYpost", "preYYsamEYYpost", "preYYsameYYposT"}) {
      auto rejected = SourceEdit::Edit::begin(doc, origins, raw.size(), &map);
      check(!rejected.stage(bad) && !std::move(rejected).commit({}) &&
            doc.text() == raw && doc.rich() == "cache", "reject changes outside disjoint selections");
    }
    auto allowed = SourceEdit::Edit::begin(doc, origins, raw.size(), &map);
    check(allowed.stage("preYYsameYYpost") && std::move(allowed).commit({}) &&
          doc.text() == "preYYsameYYpost", "preserve exact middle of disjoint selections");
  }
  {
    using namespace SourceEdit;
    Document doc;
    const auto raw = QStringLiteral("原文 \U0001f600\r\n").repeated(4096) +
                     QStringLiteral("$x$\n<!--guidance-formulas:[17]-->");
    Edit::load(doc, raw, "original cache");
    const auto saved = Edit::version(doc);
    Edit::load(doc, "$y$\n<!--guidance-formulas:[23]-->", "later cache");
    const auto later = Edit::version(doc);
    auto restored = [&](const Version &v) {
      check(Edit::restore(doc, v) && doc.text() == v.text() && doc.rich() == v.rich() &&
            doc.text().constData() == v.text().constData(), "restore shares the exact owned version");
    };
    restored(saved);
    restored(later);
    restored(saved);
    auto equal = raw;
    equal.detach();
    Edit::load(doc, equal, "different cache");
    SourceFormat::Origins unchanged;
    unchanged.reset(equal, doc.rich());
    auto stale = Edit::begin(doc, unchanged, equal.size(), nullptr);
    check(stale.stage(equal), "stage before equal-text restore");
    restored(saved);
    check(!std::move(stale).commit("stale") && doc.rich() == "original cache",
          "equal-text restore still advances the document revision");
    const QChar buffer[] = {u'a', u'b', u'c'};
    Edit::load(doc, QString::fromRawData(buffer, 3), {});
    const auto borrowed = Edit::version(doc);
    Edit::load(doc, "next", {});
    check(Edit::restore(doc, borrowed) && doc.text() == "abc" && doc.text().constData() != buffer,
          "restored text cannot borrow an external buffer");
  }
  {
    using namespace SourceEdit;
    // Surviving legacy records retain their own lexical spelling.
    const QString a = QStringLiteral(" [1.30e1, \"#ff0000\", \"\"] ");
    const QString b = QStringLiteral(R"json(  [26.00,"#0000ff","",{"a":["x,\"y", "\u03bb"]}] )json");
    const QString c = QStringLiteral("\t17.00 ");
    const auto footer = [](const QString &items) {
      return QStringLiteral("<!--guidance-formulas:[") + items + QStringLiteral("]-->");
    };
    const auto suffix = QStringLiteral(" \t\r\n");
    auto edited = [](const QString &original, int start, int removed, const QString &value,
                     const QString &expected) {
      Document doc;
      Edit::load(doc, original, {});
      const auto prior = Edit::version(doc);
      SourceFormat::Origins origins;
      origins.reset(original, {});
      origins.replace(start,removed,value.size());
      auto proposal = original;
      proposal.replace(start,removed,value);
      auto edit = Edit::begin(doc,origins,proposal.size(),nullptr);
      check(edit.stage(proposal) && std::move(edit).commit({}), "stage positional style change");
      check(doc.text()==expected && doc.pieces().text(0,doc.text().size())==expected,
            "keep surviving style lexemes and exact suffix in both source and pieces");
      const auto saved = Edit::version(doc);
      check(Edit::restore(doc,prior) && doc.text()==original && Edit::restore(doc,saved) &&
            doc.text()==expected, "style edit history keeps both original spellings");
    };
    const QString body = "$x$ $x$ $x$\n";
    const auto original = body+footer(a+","+b+","+c)+suffix;
    edited(original,0,4,{}, "$x$ $x$\n"+footer(b+","+c)+suffix);
    edited(original,4,4,{}, "$x$ $x$\n"+footer(a+","+c)+suffix);
    edited(original,7,4,{}, "$x$ $x$\n"+footer(a+","+b)+suffix);
    edited(original,4,0,"$y$ ", "$x$ $y$ $x$ $x$\n"+footer(a+",null,"+b+","+c)+suffix);
    edited(original,4,3,"$z$",body.left(4)+"$z$"+body.mid(7)+footer(a+",null,"+c)+suffix);
    edited(original,0,11,{}, "\n"+suffix);
  }
  QTemporaryDir data;
  dataDirectory() = data.path();
  initializePreferences(preferences());
  NotebookWindow window(data.path());
  check(window.start(), "start");
  window.show();
  window.activateWindow();
  app.processEvents();
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget)))
      break;
  auto *page = window.findChild<QTextEdit *>();
  auto *src = window.findChild<QMarkdownTextEdit *>();
  check(editor && src && page, "views");
  editor->setPureMarkdownMode(false);
  const QString initial = "前言\n相同\n相同\n结束";
  QTextDocument original;
  Markdown::read(&original, initial);
  auto first = original.find("相同");
  auto second = original.find("相同", first);
  auto paint = [](QTextCursor c, QColor ink, Qt::Alignment align) {
    QTextCharFormat format;
    format.setForeground(ink);
    format.setProperty(WebMeta::LocalColors, true);
    c.mergeCharFormat(format);
    QTextBlockFormat block;
    block.setAlignment(align);
    c.mergeBlockFormat(block);
  };
  paint(first, Qt::red, Qt::AlignRight);
  paint(second, Qt::blue, Qt::AlignHCenter);
  const auto cache = RichDocument::write(&original);
  auto load = [&] {
    editor->load(initial, cache);
    editor->showSource(true);
    src->setFocus();
    check(src->toPlainText() == initial, "source contains no cached CSS");
  };
  auto verify = [](QTextDocument *doc, int n, QColor color, Qt::AlignmentFlag align) {
    const auto block = doc->findBlockByNumber(n);
    check(block.text() == "相同", "unchanged text");
    const auto cf = block.begin().fragment().charFormat();
    check(color.isValid() ? cf.foreground().color() == color && WebMeta::localColors(cf)
                          : cf.foreground().style() == Qt::NoBrush, "character color follows original text");
    check(LayoutMeta::logicalAlignment(block.blockFormat()).alignment().testFlag(align), "paragraph alignment");
  };
  load();
  src->setTextCursor(src->document()->find("相同"));
  src->copy();
  check(!app.clipboard()->mimeData()->hasHtml() && app.clipboard()->text() == "相同", "copy source only");
  src->moveCursor(QTextCursor::Start);
  src->paste();
  src->insertPlainText("\n");
  editor->flushContent();
  const auto saved = editor->currentMarkdown();
  QTextDocument reopened;
  check(saved.contains("前言"), "save source");
  editor->showSource(false);
  check(RichDocument::read(&reopened, RichDocument::write(page->document())), "restore cached legacy styles");
  editor->showSource(true);
  verify(&reopened, 0, {}, Qt::AlignLeft);
  verify(&reopened, 2, Qt::red, Qt::AlignRight);
  verify(&reopened, 3, Qt::blue, Qt::AlignHCenter);
  auto remove = src->document()->find("相同", src->document()->find("前言"));
  remove.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
  src->setTextCursor(remove);
  QTest::keyClick(src, Qt::Key_Delete);
  editor->showSource(false);
  verify(page->document(), 0, {}, Qt::AlignLeft);
  verify(page->document(), 2, Qt::blue, Qt::AlignHCenter);
  check(!RichDocument::write(page->document()).contains("#ff0000"), "removed style is gone");
  load();
  src->setTextCursor(src->document()->find("相同"));
  src->paste();
  check(editor->currentMarkdown() == initial, "replacement has identical source");
  editor->showSource(false);
  verify(page->document(), 1, {}, Qt::AlignLeft);
  verify(page->document(), 2, Qt::blue, Qt::AlignHCenter);
  editor->showSource(true);
  QTest::keyClick(src, Qt::Key_Z, Qt::ControlModifier);
  editor->showSource(false);
  verify(page->document(), 1, Qt::red, Qt::AlignRight);
  editor->showSource(true);
  QTest::keyClick(src, Qt::Key_Y, Qt::ControlModifier);
  editor->showSource(false);
  verify(page->document(), 1, {}, Qt::AlignLeft);
  load();
  auto mid = src->document()->find("相同");
  mid.setPosition(mid.selectionStart() + 1);
  src->setTextCursor(mid);
  src->insertPlainText("插入");
  editor->showSource(false);
  check(page->document()->find("插入").charFormat().foreground().style() == Qt::NoBrush &&
        page->document()->find("相").charFormat().foreground().color() == Qt::red &&
        page->document()->find("同").charFormat().foreground().color() == Qt::red,
        "new characters do not inherit hidden brushes");
  load();
  src->selectAll();
  QTest::keyClick(src, Qt::Key_Tab);
  editor->showSource(false);
  const auto indented = page->document()->find("相同");
  check(indented.block().text() == "\t相同" && indented.charFormat().foreground().color() == Qt::red &&
        page->document()->find("相同", indented).charFormat().foreground().color() == Qt::blue,
        "multi-line indentation retains both styles");
  load();
  src->selectAll();
  src->insertPlainText("plain");
  editor->flushContent();
  check(editor->currentMarkdown() == "plain",
        "deleting all styled text removes the companion");

  const QString span = "<span style=\"color:#ff0000\">甲乙</span>";
  editor->load(span + "\n后文", {});
  editor->showSource(true);
  auto split = src->document()->find("甲");
  split.clearSelection();
  src->setTextCursor(split);
  QTest::keyClick(src, Qt::Key_Return);
  editor->showSource(false);
  check(page->toPlainText() == "甲\n乙\n后文" &&
        page->document()->find("甲").charFormat().foreground().color() == Qt::red &&
        page->document()->find("乙").charFormat().foreground().color() == Qt::red &&
        page->document()->find("后文").charFormat().foreground().style() == Qt::NoBrush,
        "break inside inline CSS stays in place");
  editor->showSource(true);
  src->selectAll();
  app.clipboard()->setText(span + "\n后文");
  src->paste();
  editor->showSource(false);
  check(page->document()->find("甲乙").charFormat().foreground().color() == Qt::red,
        "explicit CSS pasted as source is honored");
  editor->showSource(true);
  src->setTextCursor(src->document()->find("甲乙"));
  QTest::keyClick(src, Qt::Key_X, Qt::ControlModifier);
  check(src->toPlainText() == "\n后文" && app.clipboard()->text() == "甲乙", "cut also removes empty span");
  QTest::keyClick(src, Qt::Key_Z, Qt::ControlModifier);
  check(src->toPlainText() == span + "\n后文", "undo restores text and style together");
  src->setTextCursor(src->document()->find("</span>"));
  QTest::keyClick(src, Qt::Key_Delete);
  editor->showSource(false);
  auto literalFirst = [&](const QString &line) {
    const auto first = page->document()->begin();
    check(Markdown::sourceLine(first) && !Markdown::verbatim(first.next()) &&
          page->toPlainText() == line + "\n后文" && editor->currentMarkdown() == line + "\n后文",
          "orphan tag must remain visible only on its source line");
  };
  literalFirst(span.chopped(7));
  editor->load("甲乙</span>\n后文", {});
  literalFirst("甲乙</span>");
  const QString sample = "```html\n" + span + "\n```\n`" + span + "`";
  check(SourceFormat::splitStyles(sample) == sample, "literal HTML code");
  const QString css = "letter-spacing:3px;word-spacing:5px;text-decoration:overline;--custom:var(--accent)";
  const QString styled = "<span style=\"" + css + "\">原文</span>\n末尾";
  editor->load(styled, {});
  auto checkCss = [&](QTextDocument *doc) {
    const auto f = doc->find("原文").charFormat();
    check(f.fontLetterSpacing() == 3 && f.fontWordSpacing() == 5 && f.fontOverline(),
          "non-toolbar CSS survives");
    const auto source = Markdown::write(doc);
    check(source.contains("--custom:var(--accent)") && source.contains("letter-spacing:3px") &&
          !Markdown::write(doc, true).contains("--custom"), "unsupported CSS stays in styled source only");
  };
  checkCss(page->document());
  editor->load(styled, RichDocument::write(page->document()));
  editor->showSource(true);
  src->moveCursor(QTextCursor::Start);
  src->insertPlainText("上方新增\n");
  editor->showSource(false);
  checkCss(page->document());
  check(page->document()->find("上方新增").charFormat().fontLetterSpacing() == 0,
        "new line has no custom spacing");
  editor->showSource(true);
  src->setTextCursor(src->document()->find("letter-spacing:3px;"));
  QTest::keyClick(src, Qt::Key_Delete);
  editor->showSource(false);
  const auto reduced = page->document()->find("原文").charFormat();
  check(reduced.fontLetterSpacing() == 0 && reduced.fontOverline() &&
        !Markdown::write(page->document()).contains("letter-spacing:"), "source removal overrides old CSS");
  QTextDocument hidden;
  Markdown::read(&hidden, initial);
  QTextCharFormat custom;
  custom.setFontOverline(true);
  custom.setFontStrikeOut(true);
  custom.setFontLetterSpacingType(QFont::AbsoluteSpacing);
  custom.setFontLetterSpacing(4);
  hidden.find("相同").mergeCharFormat(custom);
  editor->load(initial, RichDocument::write(&hidden));
  editor->showSource(true);
  src->moveCursor(QTextCursor::Start);
  src->insertPlainText("增加\n");
  editor->showSource(false);
  const auto kept = page->document()->find("相同").charFormat();
  check(kept.fontOverline() && kept.fontStrikeOut() && kept.fontLetterSpacing() == 4,
        "unlisted cached formats survive source edits");
  const QString raw = initial + "\n\n|a|b|\n|---|---|\n|1|2|";
  QTextDocument withTable;
  Markdown::read(&withTable, raw);
  paint(withTable.find("相同"), Qt::red, Qt::AlignRight);
  auto cell = Markdown::tables(&withTable).first()->cellAt(1, 1);
  auto cellStyle = cell.format();
  cellStyle.setBackground(Qt::yellow);
  cell.setFormat(cellStyle);
  editor->load(raw, RichDocument::write(&withTable));
  editor->showSource(true);
  src->moveCursor(QTextCursor::End);
  src->insertPlainText("\n\n$$x$$");
  for (auto *a : editor->findChildren<QAction *>())
    if (a->text() == "格式化全部")
      a->trigger();
  check(src->toPlainText().endsWith("$$\nx\n$$"), "source reformatted");
  editor->showSource(false);
  verify(page->document(), 1, Qt::red, Qt::AlignRight);
  check(Markdown::tables(page->document()).first()->cellAt(1, 1).format().background().color() == Qt::yellow,
        "table cell background survives formatting");
  const QString formulas = "$a$ $b$\n<!--guidance-formulas:[[13,\"#ff0000\",\"\"],[26,\"#0000ff\",\"\"]]-->\n";
  editor->load(formulas, {});
  editor->showSource(true);
  src->setTextCursor(src->document()->find("$a$"));
  QTest::keyClick(src, Qt::Key_Delete);
  const auto result = editor->currentMarkdown();
  // Deletion changes the positional style list, not the spelling of
  // the surviving formula. Opening/saving is not a CSS migration.
  check(result == " $b$\n<!--guidance-formulas:[[26,\"#0000ff\",\"\"]]-->\n",
        "delete only the removed formula and its style record");
  editor->showSource(false);
  const auto formula = page->document()->find(QString(QChar::ObjectReplacementCharacter)).charFormat();
  check(formula.foreground().color() == Qt::blue, "remaining formula retained color");
  const QString table = "| a | b |\n|---|---|\n| x | y |\n\n";
  editor->load(table + table + "<!--guidance-tables:[[4,80,120],[6,130,170]]-->\n", {});
  editor->showSource(true);
  auto range = src->textCursor();
  range.setPosition(0);
  range.setPosition(src->toPlainText().indexOf("\n\n") + 2, QTextCursor::KeepAnchor);
  src->setTextCursor(range);
  QTest::keyClick(src, Qt::Key_Delete);
  check(editor->currentMarkdown().contains("tables:[[6,130,170]]"), "table layout follows surviving table");
  return 0;
}
} // namespace source_style_probe
