#include "tests/probe.h"
#include <QtTest/QTest>

namespace code_layout_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    qCritical() << "FAIL" << reason;
    std::exit(1);
  }
}

// Reference definitions have no glyphs. A local E projection still has to
// resolve them in the current document, including definitions after the
// repaired row. An earlier code example must not define the same label.
static void referenceRepair(QApplication &app, Editor *ed, WritingPage *page,
                            const std::function<void(const QString &)> &load) {
  QTemporaryDir files;
  const auto base=page->document()->baseUrl();
  QImage image(7,5,QImage::Format_RGB32);
  image.fill(Qt::green);
  check(files.isValid() && image.save(files.filePath("image.png")),"reference fixture");
  ed->setAssetDirectory(files.path());
  enum class Input { Key, Commit, Paste };
  const auto host=[](bool grid,const QString &text) {
    return grid ? "| A | B |\n|---|---|\n| "+text+" | **right** |\n|after|end|" : text;
  };
  const auto complete=[&](const QTextBlock &row,Input input,const QString &suffix) {
    QTextCursor c(row);
    c.movePosition(QTextCursor::EndOfBlock);
    page->setTextCursor(c);
    if (input==Input::Key) QTest::keyClicks(page,suffix);
    else if (input==Input::Commit) {
      QInputMethodEvent event;
      event.setCommitString(suffix);
      QApplication::sendEvent(page,&event);
    } else {
      QMimeData mime;
      mime.setText(suffix);
      page->pasteMime(&mime,PasteMode::Plain);
    }
    app.processEvents();
  };
  const auto leave=[&] {
    auto outside=page->document()->find("SENTINEL");
    outside.clearSelection();
    page->setTextCursor(outside);
    app.processEvents();
  };
  for (bool grid : {false,true}) for (bool before : {false,true})
    for (const auto &form : QStringList{"[text][id]","![alt][id]","[id][]","[id]","[**text**][id]"})
      for (auto input : {Input::Key,Input::Commit,Input::Paste}) {
        const bool picture=form.startsWith('!');
        const QString target=picture ? "image.png" : "target.md";
        const QString label=picture ? QString(QChar::ObjectReplacementCharacter) :
                            form.contains("text") ? "text" : "id";
        const bool multi=input==Input::Paste;
        const auto definition=multi ? "[id]:\n  "+target+"\n  \"Title\"" : "[id]: "+target+" \"Title\"";
        const auto fixture=[&](const QString &text) {
          const QString example=multi ? "```md\n[id]: wrong.md \"Trap\"\n```\n\n" : "";
          return example+"BEGIN\n\n"+(before ? definition+"\n\n" : "")+host(grid,text)+
                 "\n\nSENTINEL"+(before ? "" : "\n\n"+definition);
        };
        const auto incomplete=form.chopped(1);
        const auto original=fixture(incomplete), expected=fixture(form);
        auto verify=[&](bool ok,const char *stage) {
          if (!ok) qWarning()<<"reference"<<form<<"grid"<<grid<<"before"<<before<<"input"<<int(input);
          check(ok,stage);
        };
        auto row=[&] {
          auto *doc=page->document();
          if (!grid) return doc->find("SENTINEL").block().previous();
          const auto tables=Markdown::tables(doc);
          verify(tables.size()==1 && tables.first()->columns()==2 && tables.first()->rows()==3,
                 "reference repair damaged its table");
          return tables.first()->cellAt(1,0).firstCursorPosition().block();
        };
        auto repaired=[&] {
          const auto b=row();
          verify(b.isValid() && !Markdown::sourceLine(b),"a complete reference remained in E");
          verify(b.text()==label,"reference syntax leaked into the rendered text");
          const auto f=QTextCursor(b).charFormat();
          if (picture) {
            verify(f.isImageFormat() && f.toImageFormat().name()==target &&
                   f.stringProperty(QTextFormat::ImageAltText)=="alt" &&
                   f.stringProperty(QTextFormat::ImageTitle)=="Title","reference image lost its object or metadata");
          } else {
            verify(f.isAnchor() && f.anchorHref()==target && f.toolTip()=="Title" &&
                   (f.fontWeight()>=QFont::Bold)==form.contains("**"),"reference target or inline style changed");
          }
        };
        load(original);
        verify(Markdown::sourceLine(row()) && row().text()==incomplete,"unfinished reference must start in E");
        complete(row(),input,"]");
        verify(Markdown::sourceLine(row()) && row().text()==form,"reference converted before leaving E");
        leave();
        repaired();
        const auto visible=page->document()->toRawText();
        verify(ed->currentMarkdown()==expected,"repair edited outside the reference");
        verify(ed->stepHistory(false) && ed->currentMarkdown()==original &&
               Markdown::sourceLine(row()) && row().text()==incomplete,"undo failed to restore reference E");
        verify(ed->stepHistory(true) && ed->currentMarkdown()==expected,"redo changed reference spelling");
        repaired();
        load(expected);
        repaired();
        verify(page->document()->toRawText()==visible,"reference projection changed on reopen");
      }
  // Conversely, repairing a definition removes its own visible row and
  // changes the reference at a different offset, possibly inside a table.
  for (bool grid : {false,true}) for (bool before : {false,true})
    for (const auto &neighbours : QStringList{"","\n[other]: other.md","\n\n![alt][id]\n\n**[bold][id]**"})
    for (auto input : {Input::Key,Input::Commit,Input::Paste}) {
      const auto fixture=[&](const QString &definition) {
        const auto declarations=definition+neighbours+"\n\n";
        const auto field=grid && neighbours.contains("other")
            ? "**peer**&#x2029;[text][id]&#x2029;**peer**" : "[text][id]";
        return QString("BEGIN\n\n")+(before ? declarations : "")+host(grid,field)+
               "\n\n"+(before ? "" : declarations)+"SENTINEL";
      };
      const auto original=fixture("[id]:"), expected=fixture("[id]: image.png");
      auto definition=[&] {
        const auto found=page->document()->find("[id]:");
        return found.isNull() ? QTextBlock{} : found.block();
      };
      auto resolved=[&] {
        auto *doc=page->document();
        const auto link=doc->find("text");
        check(!link.isNull() && link.block().text()=="text" && !Markdown::sourceLine(link.block()) &&
              bool(link.currentTable())==grid && link.charFormat().isAnchor() &&
              link.charFormat().anchorHref()=="image.png" && !definition().isValid(),
              "definition repair failed to resolve a dependent reference");
        if (neighbours.contains("![alt]")) {
          auto object=doc->find(QString(QChar::ObjectReplacementCharacter));
          const auto bold=doc->find("bold").charFormat();
          check(!object.isNull() && object.charFormat().toImageFormat().name()=="image.png" &&
                bold.anchorHref()=="image.png" && bold.fontWeight()>=QFont::Bold,
                "dependent image or emphasized link remained stale");
        }
        return doc->toRawText();
      };
      load(original);
      const auto initial=page->document()->toRawText();
      check(Markdown::sourceLine(definition()),"missing destination must start in E");
      complete(definition(),input," image.png");
      check(Markdown::sourceLine(definition()) && definition().text()=="[id]: image.png",
            "active definition left E before the caret moved");
      leave();
      const auto visible=resolved();
      check(ed->currentMarkdown()==expected,"definition repair edited another source interval");
      check(ed->stepHistory(false) && ed->currentMarkdown()==original &&
            page->document()->toRawText()==initial && Markdown::sourceLine(definition()),
            "undo did not restore the definition and unresolved reference together");
      check(ed->stepHistory(true) && ed->currentMarkdown()==expected && resolved()==visible,
            "redo changed the definition or dependent reference");
      load(expected);
      check(resolved()==visible,"definition left a phantom paragraph or moved a dependent reference");
    }
  // An E paragraph can be shorter or longer than the source immediately
  // before it. The other paragraphs and the next cell can even have the
  // same text. An edited delimiter cannot land in the entity or a peer.
  const QList<QPair<QString,QString>> examples={
    {"**BAD","**"},{"$BAD","$"},{"[BAD](url",")"},{"<span style='color:red'>BAD","</span>"},
    {"`BAD","`"},{"[BAD][id","]"},{"~~BAD","~~"}
  };
  for (const auto &[broken,close] : examples) for (int n=0;n<3;++n) {
    const QString peer=broken.startsWith(u'`') ? "`tick|inside`" : "**good**";
    const auto wrap=[&](const QString &text) {
      QStringList rows={peer,peer};
      rows.insert(n,text);
      return "START\n\n| A | B |\n|:---|---:|\n| "+rows.join("&#x2029;")+
             " | **good** |\n|after|end|\n\nSENTINEL\n\n[id]: target.md";
    };
    const auto original=wrap(broken),expected=wrap(broken+close);
    load(original);
    const auto c=page->document()->find("BAD");
    check(c.currentTable() && Markdown::sourceLine(c.block()),"E paragraph lost its table or rank");
    complete(c.block(),n==0 ? Input::Key : n==1 ? Input::Commit : Input::Paste,close);
    leave();
    const auto display=page->document()->toRawText();
    check(ed->currentMarkdown()==expected && !Markdown::sourceLine(page->document()->find("BAD").block()),
          "repair escaped the original paragraph");
    check(ed->stepHistory(false) && ed->currentMarkdown()==original,"multi-paragraph E undo");
    check(ed->stepHistory(true) && ed->currentMarkdown()==expected,"multi-paragraph E redo");
    load(expected);
    check(page->document()->toRawText()==display,"multi-paragraph repair changed on reopen");
  }
  // A previously resolved label consumes one displayed row. The broken
  // client still occupies all its source rows, until its definition is
  // committed and the caret leaves. Do not zip the two coordinate spaces.
  for (bool before : {false,true}) for (int width : {2,3,9,36}) {
    QStringList parts;
    for (int i=0;i<width;++i) parts.append("word");
    const auto group="["+parts.join("\n")+"][id]";
    const auto clients="[prior\nref][old]\n\n"+group+
            "\n\n[old]: old.md\n\n| A | B |\n|---|---|\n| [text][id] | **peer** |";
    const auto fixture=[&](const QString &def) {
      return QString("BEGIN\n\n")+(before ? def+"\n\n" : "")+clients+"\n\n"+
             (before ? "" : def+"\n\n")+"SENTINEL";
    };
    const QString suffix=width==2 ? "\n  target.md" : " target.md";
    const auto original=fixture("[id]:"), expected=fixture("[id]:"+suffix);
    auto resolved=[&] {
      auto *doc=page->document();
      const auto link=doc->find(parts.join(' ')), cell=doc->find("text");
      check(!link.isNull() && link.charFormat().anchorHref()=="target.md" &&
            doc->find("prior ref").charFormat().anchorHref()=="old.md" &&
            !cell.isNull() && cell.currentTable() && cell.charFormat().anchorHref()=="target.md",
            "reproject a whole label and its table peer using the same declaration");
      return doc->toRawText();
    };
    load(original);
    const auto initial=page->document()->toRawText();
    const auto def=page->document()->find("[id]:");
    check(!def.isNull() && Markdown::sourceLine(def.block()),"missing multiline definition E");
    complete(def.block(),width==2 ? Input::Paste : width==3 ? Input::Commit : Input::Key,suffix);
    leave();
    const auto visible=resolved();
    check(ed->currentMarkdown()==expected,"source drift around a multiline reference");
    check(ed->stepHistory(false) && ed->currentMarkdown()==original && page->document()->toRawText()==initial,
          "undo a collapsed label, dependent cell and definition in one operation");
    check(ed->stepHistory(true) && ed->currentMarkdown()==expected && resolved()==visible,
          "redo did not restore the complete multiline group");
    load(expected);
    check(resolved()==visible,"multiline group changed on reopen");
  }
  // Definition updates must not depend on the number of source rows a
  // neighbour happens to occupy. Keep the exact list ownership as well
  // as text, links and E status across undo and a separate import.
  const QStringList containers={
    "> [word][id]\n> next", "> first\n>\n> [word][id]",
    "- parent\n  [word][id]\n  tail", "1. before\n\n   [word][id]\n\n2. after",
    "- first\n  - [word][id]\n  - two\n- third",
    "<div>\n\n[word][id]\n\n</div>", "[word][id]\n\n<!--hidden-->\n\n---",
    "[word][id]\n\n<style>\nbody {color:red}\n</style>", "[word][id]\n\nTitle\n=====",
    "> | A | B |\n> |---|---|\n> | [word][id] | peer |",
    "- top\n\n\t| A | B |\n\t|---|---|\n\t| [word][id] | peer |",
    "    A | B\n    ---|---\n    [word][id] | peer\n    end | tail"
  };
  auto structure=[&] {
    QStringList result;
    for (auto b=page->document()->begin(); b.isValid(); b=b.next()) {
      const auto *l=b.textList();
      const auto f=b.blockFormat();
      result<<b.text()<<QString::number(Markdown::sourceLine(b))<<QString::number(f.indent())
            <<QString::number(f.intProperty(QTextFormat::BlockQuoteLevel))
            <<QString::number(l ? l->item(0).blockNumber() : -1)
            <<QString::number(l ? l->count() : 0)<<QString::number(l ? l->itemNumber(b) : -1);
    }
    return result;
  };
  for (const auto &client : containers) for (bool before : {false,true}) {
    const auto source=QString("BEGIN\n\n")+(before ? "[id]:\n\n" : "")+client+
                      (before ? "" : "\n\n[id]:")+"\n\nSENTINEL";
    const auto target=QString(source).replace("[id]:","[id]: target.md");
    load(source);
    const auto prior=structure();
    const auto def=page->document()->find("[id]:");
    check(!def.isNull() && Markdown::sourceLine(def.block()),"missing container definition");
    complete(def.block(),Input::Commit," target.md");
    leave();
    const auto ready=structure();
    auto correct=[&] {
      return page->document()->find("word").charFormat().anchorHref()=="target.md" &&
             ed->currentMarkdown()==target && structure()==ready;
    };
    check(correct(),"container definition escaped its owner or missed its client");
    check(ed->stepHistory(false) && ed->currentMarkdown()==source && structure()==prior,
          "container definition undo lost a list or E row");
    check(ed->stepHistory(true) && correct(),"container definition redo moved a list");
    load(target);
    check(correct(),"container identity changed on reopen");
  }
  page->document()->setBaseUrl(base);
}

int run(int argc, char **argv) {
  qputenv("QT_FORCE_STDERR_LOGGING", "1");
  qputenv("QT_LOGGING_RULES", "qt.qml.*=false;qt.qpa.*=false");
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  const auto fonts = qEnvironmentVariable("GUIDANCE_TEST_FONTS").split(';');
  if (fonts.size() == 3) {
    preferences().setValue("fontQueue", QStringList{fonts[0]});
    preferences().setValue("englishFontOverride", fonts[1]);
    preferences().setValue("codeFont", fonts[2]);
  }
  preferences().setValue("codeLineNumbers", true);
  preferences().setValue("codeBlockShading", true);
  NotebookWindow notebook(root.path());
  check(notebook.start(), "startup");
  notebook.resize(1180, 740);
  notebook.show();
  app.processEvents();
  Editor *ed = nullptr;
  for (auto *w : notebook.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  auto *page = dynamic_cast<WritingPage *>(notebook.findChild<QTextEdit *>());
  check(page && ed, "editor");
  auto trigger = [&](const QString &name) {
    for (auto *a : notebook.findChildren<QAction *>())
      if (a->text() == name && a->isEnabled() && !a->menu()) {
        a->trigger();
        app.processEvents();
        return;
      }
    qCritical() << "missing action" << name;
    std::exit(1);
  };
  auto bars = [&] { return page->viewport()->findChildren<QScrollBar *>("codeScrollBar"); };
  auto load = [&](const QString &md) {
    ed->load(md, "");
    page->setSideLayout(380, 45);
    app.processEvents();
  };
  referenceRepair(app,ed,page,load);
  // A stray stylesheet opener cannot capture a later table's closing
  // tag. Check nonempty owners as well as equality across projections.
  const auto sheet=QStringLiteral("<style id=\"table-1\">\n#table-1 + table :is(th, td) { padding: 5px; }\n");
  const auto gridText=QStringLiteral("|     |     |     |\n|-----|-----|-----|\n|     |     |     |\n|     |     |     |");
  const auto styled=sheet+"</style>\n\n"+gridText;
  const auto second=QString(styled).replace("table-1","table-2");
  for (const auto &middle : QStringList{"","~~~html\n</style>\n~~~\n\n",
                                        "` ``\n\n","$x$\n\n","> quoted\n\n- item\n\n"}) {
    const auto raw=sheet+middle+styled+"\n\n\n"+second+
        "\n<!--guidance-table-continues-->\n\nsdsds\n|      |    |     |";
    auto snapshot=[&] {
      auto *doc=page->document();
      const auto grids=Markdown::tables(doc);
      check(grids.size()==2 && doc->toPlainText().contains("sdsds"),"dangling CSS hid later content");
      for (auto *grid : grids)
        check(grid->columns()==3 && grid->rows()==3 && Markdown::basePadding(grid)==5,"stylesheet changed owners");
      check(Markdown::sourceLine(doc->begin()),"incomplete stylesheet is not editable source");
      if (middle.startsWith("~~~"))
        check(Markdown::code(doc->find("</style>").block()),"stylesheet stole a code sample");
      QString roles;
      for (auto b=doc->begin();b.isValid();b=b.next())
        roles+=Markdown::sourceLine(b) ? 'E' : Markdown::code(b) ? 'C' : QTextCursor(b).currentTable() ? 'T' : '.';
      return qMakePair(doc->toRawText(),roles);
    };
    load(raw);
    const auto expected=snapshot();
    ed->showSource(true);
    app.processEvents();
    ed->showSource(false);
    app.processEvents();
    check(snapshot()==expected && ed->currentMarkdown()==raw,"view switch changed a damaged document");
    load(ed->currentMarkdown());
    check(snapshot()==expected,"reopen changed CSS, E or fence ownership");
  }
  // Checking equality alone would accept two blank views. Start from
  // incomplete HTML and require independent witnesses after the fault.
  for (const auto &opening : QStringList{"<!--","<!--open","<![CDATA[","<?xml","<script>","<textarea>","<style>"}) {
    const auto raw=opening+"\n\n"+gridText+"\n\n~~~html\n-->\n</style>\n~~~\n\nEND";
    load(raw);
    const auto *doc=page->document();
    check(Markdown::sourceLine(doc->begin()) && Markdown::tables(page->document()).size()==1 &&
          Markdown::code(doc->find("-->").block()) && doc->lastBlock().text()=="END",
          "incomplete raw HTML consumed an independent owner");
    check(ed->currentMarkdown()==raw,"recovering a raw block rewrote the source");
  }
  // A logical tag may contain a physical LF. Only the parser spelling
  // may be folded. A literal owner must keep the original LF as well.
  {
    const auto raw=QStringLiteral("<span\nstyle='font-weight:700'>word</span> "
                                  "<a\nhref='path'>target</a>\n\n~~~html\n"
                                  "<a\nhref='path'>literal</a>\n~~~");
    load(raw);
    auto verify=[&] {
      auto *doc=page->document();
      check(doc->find("word").charFormat().fontWeight()>=QFont::Bold &&
            doc->find("target").charFormat().anchorHref()=="path","multiline attributes lost");
      const auto literal=doc->find("literal").block();
      check(Markdown::code(literal) && Markdown::sameCodeBlock(literal.previous(),literal) &&
            literal.previous().text()=="<a","a raw tag folded the code payload");
      check(ed->currentMarkdown()==raw,"folding HTML changed the source");
    };
    verify();
    ed->showSource(true);
    app.processEvents();
    ed->showSource(false);
    app.processEvents();
    verify();
    load(raw);
    verify();
  }
  // Removing the E placeholder can also remove a soft paragraph
  // boundary. A quote continuation must return to its original owner.
  {
    load("> a\n> **b\n\nEND");
    auto at=page->document()->find("**b");
    check(!at.isNull() && Markdown::sourceLine(at.block()),"quote continuation not editable");
    at.clearSelection();
    page->setTextCursor(at);
    QTest::keyClicks(page,"**");
    page->moveCursor(QTextCursor::End);
    app.processEvents();
    const auto saved=ed->currentMarkdown();
    const auto actual=page->document()->toRawText();
    check(saved=="> a\n> **b**\n\nEND" && page->document()->begin().text()=="a b",
          "restored continuation did not join its context");
    load(saved);
    check(actual==page->document()->toRawText(),"quote repair differs on reopen");
  }
  // A malformed GFM row can split a table, including at the first or
  // separator row. The live E spellings are editable until the caret leaves.
  for (const auto &style : {QString(),QStringLiteral(
          "<style id=\"table-1\">\n#table-1 + table :is(th, td) { padding: 5px; }\n</style>\n\n")})
    for (const int damaged : {0,1,2,3})
      for (const bool saveWhileEditing : {false,true}) {
        const QString row="|     |     |     |";
        QStringList rows{row,"|-----|-----|-----|",row,row};
        const auto expected=style+rows.join(u'\n');
        rows[damaged]+=u'*';
        const auto broken=style+rows.join(u'\n');
        load(broken);
        auto *doc=page->document();
        const auto initial=doc->toRawText();
        auto c=doc->find(rows[damaged]);
        check(!c.isNull() && Markdown::sourceLine(c.block()),"expected malformed pipe row in E");
        c.clearSelection();
        page->setTextCursor(c);
        QTest::keyClick(page,Qt::Key_Backspace);
        app.processEvents();
        check(Markdown::sourceLine(page->textCursor().block()),"repaired the active E pipe row too early");
        if (saveWhileEditing)
          check(ed->currentMarkdown()==expected,"saving an E row changed other rows or CSS");
        page->setTextCursor(QTextCursor(page->textCursor().block()==doc->begin()?doc->lastBlock():doc->begin()));
        app.processEvents();
        auto view=[&] {
          auto *d=page->document();
          const auto tables=Markdown::tables(d);
          check(tables.size()==1 && tables.first()->rows()==3 && tables.first()->columns()==3,
                "repaired pipe rows did not rejoin one full table");
          check(style.isEmpty() || Markdown::basePadding(tables.first())==5,"lost attached table CSS");
          for(auto b=d->begin();b.isValid();b=b.next())
            check(!Markdown::sourceLine(b),"table repair left stale E rows");
          return d->toRawText();
        };
        const auto settled=view();
        check(ed->currentMarkdown()==expected,"repair changed bytes outside the star");
        check(ed->stepHistory(false),"missing table repair undo");
        app.processEvents();
        check(page->document()->toRawText()==initial && ed->currentMarkdown()==broken,
              "undo did not restore split table and E text");
        check(ed->stepHistory(true),"missing table repair redo");
        app.processEvents();
        check(view()==settled && ed->currentMarkdown()==expected,"table repair redo differs");
        load(expected);
        check(view()==settled,"table repair differs from reopen");
      }
  const auto ticks = QStringLiteral("```");
  for (const auto &edges : QList<QPair<QString,QString>>{{"**start","end**"},
         {"<span style='color:red'>start","end</span>"},{"[start","end](link.md)"}}) {
    const auto raw=edges.first+"\nmid $x\n"+edges.second+"\n\nTail";
    load(raw);
    auto c=page->document()->find("mid $x");
    check(!c.isNull() && Markdown::sourceLine(c.block()),"mixed scope not in E");
    c.clearSelection();
    page->setTextCursor(c);
    QTest::keyClicks(page,"$");
    app.processEvents();
    check(Markdown::sourceLine(c.block()),"reparsed the active repair line");
    page->moveCursor(QTextCursor::End);
    app.processEvents();
    const auto saved=ed->currentMarkdown();
    const auto visible=page->document()->toRawText();
    check(saved==QString(raw).replace("mid $x","mid $x$"),"repair changed unrelated spelling");
    check(!Markdown::sourceLine(page->document()->begin()),"repair left an unmatched peer");
    load(saved);
    check(page->document()->toRawText()==visible,"stable repair differs after reopening");
  }
  // A standalone clipboard fragment cannot decide the role of a row.
  // Exercise actual copy -> paste (including an E source) in both directions.
  auto pasteCycle = [&](const QString &raw, const QString &next) {
    const auto body=page->toPlainText();
    auto roles=[&] {
      QString result;
      for (auto b=page->document()->begin(); b.isValid(); b=b.next())
        result+=Markdown::sourceLine(b) ? 'E' : Markdown::code(b) ? 'C' : '.';
      return result;
    };
    const auto display=roles();
    const auto actual=ed->currentMarkdown();
    if (actual!=next) qWarning()<<"paste source"<<raw<<actual<<next;
    check(actual==next,"paste changed source outside the granted span");
    check(ed->stepHistory(false) && ed->currentMarkdown()==raw,"paste undo did not restore exact spelling");
    check(ed->stepHistory(true) && ed->currentMarkdown()==next,"paste redo did not restore exact spelling");
    check(roles()==display && page->toPlainText()==body,"paste redo changed the live projection");
    load(next);
    if (roles()!=display || body!=page->toPlainText())
      qWarning()<<"paste projection"<<raw<<display<<body<<roles()<<page->toPlainText();
    check(roles()==display && body==page->toPlainText(),"paste and reopen have different row roles");
  };
  for (const auto &f : QStringList{ticks, "~~~~", "`````"}) {
    // Compare all physical delimiter roles before and after an arbitrary
    // source paste. A closer is allowed to be invisible in the old view.
    for (const auto &inside : QStringList{
             "x", "```x\n字\n```", "|a|b|\n|--|--|\n|1|2|",
             "x\n"+f+"\n\n"+f+"info\nz"}) {
      const QString raw="replace\n\n"+f+"\n"+inside+"\n"+f;
      load(raw);
      page->setTextCursor(page->document()->find("replace"));
      app.clipboard()->setText(f);
      page->pasteRich();
      app.processEvents();
      pasteCycle(raw,f+raw.mid(7));
    }
    {
      const auto raw=f+"cpp\nx\nreplace";
      load(raw);
      page->setTextCursor(page->document()->find("replace"));
      const auto fragment=f+"\ny\n"+f;
      app.clipboard()->setText(fragment);
      page->pasteRich();
      app.processEvents();
      pasteCycle(raw,raw.chopped(7)+fragment);
    }
    for (bool reversed : {false,true}) {
      const auto raw=reversed ? "replace\n\nx\n\n"+f : f+"\n\nx\n\nreplace";
      load(raw);
      page->setTextCursor(page->document()->find(f));
      QTest::keyClick(page,Qt::Key_C,Qt::ControlModifier);
      page->setTextCursor(page->document()->find("replace"));
      QTest::keyClick(page,Qt::Key_V,Qt::ControlModifier);
      app.processEvents();
      pasteCycle(raw,f+"\n\nx\n\n"+f);
    }
    const auto raw=f+"cpp\nx\n"+f;
    load(raw);
    page->moveCursor(QTextCursor::End);
    app.clipboard()->setText("\n"+f+"\nabc");
    page->pasteRich();
    app.processEvents();
    const auto wider=f+f.front();
    pasteCycle(raw,wider+"cpp\nx\n"+f+"\nabc\n"+wider);
  }
  for (const auto &raw : QStringList{"ABC","**ABC**"}) {
    for (const auto &part : QStringList{ticks,"$bad","[foo](","**unfinished"}) {
      load(raw);
      auto at=page->document()->find("A");
      at.clearSelection();
      page->setTextCursor(at);
      app.clipboard()->setText(part);
      page->pasteRich();
      app.processEvents();
      pasteCycle(raw,QString(raw).insert(raw.indexOf('A')+1,part));
    }
  }
  // The lookahead of an earlier orphan can extend into an already
  // rendered code owner. Compare a one-unit input and its raw replay.
  for (const QString &marker : QStringList{ticks,"~~~"}) {
    const auto wider=marker+marker.front();
    const QString other=marker==ticks ? "~~~" : ticks;
    for (const bool same : {true,false}) {
      const QString block=same ? marker : other;
      for (const auto &middle : QStringList{"**inside**", "|a|b|\n|--|--|\n|1|2|", "- left\n- right"}) {
        for (const auto &language : QStringList{"cpp",""}) {
          const QString head="head\n\n"+(same ? wider : marker)+"earlier\n"+middle+"\n";
          const QString end="\n\n# After";
          const auto input=head+block+language+"\n"+marker.chopped(1)+"\n"+block+end;
          load(input);
          auto b=page->document()->begin();
          while (b.isValid() && !Markdown::code(b)) b=b.next();
          if (!b.isValid() || b.text()!=marker.chopped(1))
            qWarning()<<"orphan input"<<input<<page->toPlainText()<<b.text();
          check(b.isValid() && b.text()==marker.chopped(1),"independent fence after an orphan");
          QTextCursor at(b);
          at.movePosition(QTextCursor::EndOfBlock);
          page->setTextCursor(at);
          if (language.isEmpty()) {
            app.clipboard()->setText(QString(marker.front()));
            page->pasteRich();
          } else QTest::keyClicks(page,QString(marker.front()));
          app.processEvents();
          const auto grown=same ? wider : block;
          pasteCycle(input,head+grown+language+"\n"+marker+"\n"+grown+end);
        }
      }
    }
  }
  // History or a reload may run before Qt delivers a queued projection.
  // Never transfer that work to another document at the same address.
  {
    const auto input=QStringLiteral("````earlier\n**literal**\n```cpp\n``\n```");
    const auto after=QStringLiteral("````earlier\n**literal**\n````cpp\n```\n````");
    auto finish=[&] {
      load(input);
      page->moveCursor(QTextCursor::End);
      QTest::keyClicks(page,"`");
    };
    finish();
    check(ed->stepHistory(false),"early undo");
    app.processEvents();
    check(Markdown::sourceLine(page->document()->begin()) && ed->currentMarkdown()==input,
          "a superseded projection changed undo");
    check(ed->stepHistory(true),"early redo");
    app.processEvents();
    check(Markdown::code(page->document()->begin()) && ed->currentMarkdown()==after,
          "redo did not restore the dependent projection");
    finish();
    ed->load("unrelated\n\n```cpp\n``\n```",{});
    app.processEvents();
    check(ed->currentMarkdown()=="unrelated\n\n```cpp\n``\n```" &&
          page->document()->begin().text()=="unrelated","a queued projection crossed a reload");
    finish();
    QTest::keyClicks(page,"x");
    app.processEvents();
    check(ed->currentMarkdown()==QString(input).replace("\n``\n","\n```x\n") &&
          Markdown::sourceLine(page->document()->begin()),"cancelled delimiter remained active");
    finish();
    auto cursor=page->textCursor();
    cursor.setPosition(cursor.position()-2,QTextCursor::KeepAnchor);
    page->setTextCursor(cursor);
    app.processEvents();
    const auto projected=page->textCursor();
    check(projected.block()==page->document()->lastBlock() && projected.selectedText()=="``" &&
          projected.anchor()>projected.position(),"queued projection discarded or reversed a later selection");
  }
  // All intervals of the same physical source must have the same clipboard
  // spelling, whether selected forward or backward, partial or multiline.
  {
    // Different widths cannot form a valid multiline inline code span.
    const QString raw = QStringLiteral("a`你\t \nb``\n$");
    load(raw);
    for (int i=0; i<raw.size(); ++i) for (int j=i+1; j<=raw.size(); ++j) {
      for (bool reverse : {false,true}) {
        QTextCursor range(page->document());
        range.setPosition(reverse ? j : i);
        range.setPosition(reverse ? i : j, QTextCursor::KeepAnchor);
        page->setTextCursor(range);
        page->copyRich();
        const auto *mime = app.clipboard()->mimeData();
        const auto part = raw.mid(i,j-i);
        check(mime->text()==part && mime->data("text/markdown")==part.toUtf8() &&
              !mime->hasHtml() && !mime->hasFormat("application/x-guidance-rich"),
              "source selection exported display formatting or changed spelling");
      }
    }
    check(!page->history.canUndo() && ed->currentMarkdown()==raw,"copy must not edit source");
    load("a`bc\n**ok**");
    QTextCursor part(page->document());
    part.setPosition(1);
    part.movePosition(QTextCursor::End,QTextCursor::KeepAnchor);
    page->setTextCursor(part);
    QTest::keyClick(page, Qt::Key_C, Qt::ControlModifier);
    const auto *mixed = app.clipboard()->mimeData();
    check(mixed->text()=="`bc\nok" && mixed->data("text/markdown")=="`bc\n**ok**" &&
          mixed->hasHtml(),"mixed clipboard lost the first partial source row or following styles");
  }
  load("");
  QTest::keyClicks(page,ticks);
  const auto emptySource=ed->currentMarkdown();
  check(emptySource.trimmed()==ticks+"\n\n"+ticks, "an empty document can own an empty code block");
  check(ed->stepHistory(false) && ed->currentMarkdown().isEmpty() && !Markdown::code(page->document()->begin()),
        "undo the source endpoint, even when both versions have zero glyphs");
  check(ed->stepHistory(true) && ed->currentMarkdown()==emptySource && Markdown::code(page->document()->begin()),
        "redo retains the structure of a zero-glyph edit");
  load(emptySource);
  check(Markdown::code(page->document()->begin()), "empty code block disappeared on reopen");
  // End-of-paragraph conversion inserts a new body separator before the
  // old right neighbour. Check the source *before* any payload can help
  // the serializer, even if autosave has already seen a partial marker.
  for (const auto &tail : QStringList{"B","**B**","---\n\nB","- next","[title](link)",
                                       "```cpp\nQ\n```","|A|B|\n|---|---|\n|a|b|"}) {
    const auto raw="A\n\n"+tail;
    for (int save=0;save<4;++save) {
      load(raw);
      page->moveCursor(QTextCursor::Start);
      page->moveCursor(QTextCursor::EndOfBlock);
      if (save==3) trigger("代码块");
      else for (int key=1;key<=3;++key) {
        QTest::keyClicks(page,"`");
        if (key==save) ed->currentMarkdown();
      }
      const auto empty="A\n\n"+ticks+"\n\n"+ticks+"\n\n"+tail;
      check(Markdown::code(page->textCursor().block()) && ed->currentMarkdown()==empty,
            "new owner missed its first publication or overwrote the right neighbour");
      if (!save) {
        check(ed->stepHistory(false) && ed->currentMarkdown()==raw,"undo inserted code structure");
        check(ed->stepHistory(true) && ed->currentMarkdown()==empty,"redo inserted code structure");
      }
      load(empty);
      const auto row=page->document()->begin().next();
      check(Markdown::code(row) && row.text().isEmpty(),"new empty owner lost on reopening");
      page->setTextCursor(QTextCursor(row));
      QInputMethodEvent literal;
      literal.setCommitString("**text** $x");
      QApplication::sendEvent(page,&literal);
      const auto typed="A\n\n"+ticks+"\n**text** $x\n"+ticks+"\n\n"+tail;
      check(ed->currentMarkdown()==typed,"source markup escaped the new code owner");
      load(typed);
      const auto live=page->document()->begin().next();
      check(Markdown::code(live) && !Markdown::sourceLine(live) && live.text()=="**text** $x",
            "literal payload was reinterpreted");
    }
  }
  // Both entry points must create a source owner before the first glyph.
  // The old and new visible strings have exactly the same length.
  for (const auto &raw : QStringList{"A\n\n\nB","\n\nB","A\n\n\n  ~~~cpp\nx\n  ~~~",
                                     "|A|B|\n|---|---|\n|a|b|\n\n\nB"}) {
    load(raw);
    const auto count=page->document()->blockCount();
    for (int i=0;i<count;++i) for (bool button : {false,true}) {
      load(raw);
      auto *doc=page->document();
      const auto row=doc->findBlockByNumber(i);
      if (!Markdown::bodyLine(row) || row.length()!=1 || QTextCursor(row).currentTable()) continue;
      page->setTextCursor(QTextCursor(row));
      if (button) trigger("代码块"); else QTest::keyClicks(page,ticks);
      const auto immediate=ed->currentMarkdown();
      check(immediate.contains(ticks+"\n\n"+ticks) && Markdown::code(page->textCursor().block()),
            "missing source owner for empty block");
      const auto visible=doc->toRawText();
      QInputMethodEvent commit;
      commit.setCommitString("abc");
      QApplication::sendEvent(page,&commit);
      QTest::keyClick(page,Qt::Key_Return);
      QTest::keyClicks(page,"def");
      const auto authored=ed->currentMarkdown();
      check(authored==QString(immediate).replace(ticks+"\n\n"+ticks,ticks+"\nabc\ndef\n"+ticks),
            "payload edited outside the new fence");
      QTest::keyClick(page,Qt::Key_Return,Qt::ControlModifier);
      app.processEvents();
      check(!Markdown::code(page->textCursor().block()) && ed->currentMarkdown()==authored,
            "navigation must not author the temporary exit row");
      load(immediate);
      check(page->document()->toRawText()==visible && Markdown::code(page->document()->findBlockByNumber(i)),
            "empty block changed position on reopen");
      load(authored);
      check(Markdown::code(page->document()->find("def").block()) && ed->currentMarkdown()==authored,
            "committed code lost its owner on reopen");
    }
  }
  for (const auto &outer : QStringList{"~~~", "~~~~", "````", "`````"}) {
    for (bool ime : {false,true}) {
      for (const auto &inside : QStringList{"","body","header\n"}) {
        const auto header = outer+"cpp\n";
        const auto closer = "\n"+outer;
        load(header+inside+closer);
        page->moveCursor(QTextCursor::End);
        if (ime) {
          QInputMethodEvent event;
          event.setCommitString(ticks);
          QApplication::sendEvent(page,&event);
        } else QTest::keyClicks(page,ticks);
        app.processEvents();
        check(Markdown::code(page->textCursor().block()) && page->toPlainText()==inside+ticks,
              "a shorter or foreign run triggered a fence exit");
        const auto saved = ed->currentMarkdown();
        const QString minimal(outer.startsWith('`') && inside!="body" ? 4 : 3,outer.front());
        check(saved==minimal+"cpp\n"+inside+ticks+"\n"+minimal,"nonminimal or unsafe saved delimiter");
        if (outer.startsWith('`')) {
          QTest::keyClicks(page,"`");
          check(!Markdown::code(page->textCursor().block()),"matching the full opening width did not exit");
        }
        load(saved);
        check(page->toPlainText()==inside+ticks && Markdown::code(page->document()->lastBlock()),
              "literal ticks escaped after reopening");
      }
    }
  }
  // Runs longer than the command never bounce between code and prose.
  for (const auto &prefix : QStringList{"", "~~~txt\nX\n~~~", "```txt\nX\n```"}) {
    load(prefix);
    page->moveCursor(QTextCursor::End);
    const QString sequence(96, u'`');
    QInputMethodEvent input;
    input.setCommitString(sequence);
    QApplication::sendEvent(page,&input);
    app.processEvents();
    const auto live = page->toPlainText();
    const auto at = page->textCursor().block();
    const bool code = Markdown::code(at);
    check(prefix.isEmpty() ? code && live==sequence.mid(3)
          : prefix.front()==u'~' ? code && live=="X"+sequence
          : !code && live=="X\n"+sequence.mid(3), "one run must issue at most one command");
    const auto saved = ed->currentMarkdown();
    load(saved);
    check(page->toPlainText()==live && Markdown::code(page->document()->lastBlock())==code,
          "repeating the delimiter changed the payload on reopen");
  }
  for (const auto &marker : QStringList{ticks,"~~~~","`````"}) {
    // Commit the widening and leaving the block before saving either.
    // Both writes can own the very same insertion point at EOF.
    {
      const auto input=marker+"cpp\n"+marker.chopped(1)+"\n"+marker;
      load(input);
      page->moveCursor(QTextCursor::End);
      QTest::keyClicks(page,QString(marker.front()));
      page->leaveCode(page->textCursor().block(),false);
      app.processEvents();
      const auto saved=ed->currentMarkdown();
      const auto wider=marker+marker.front();
      const auto expected=wider+"cpp\n"+marker+"\n"+wider+"\n\n\n";
      if (saved!=expected) qWarning()<<"terminal join"<<input<<saved<<expected;
      check(saved==expected,"marker growth must precede a paragraph at the same source boundary");
      const auto display=page->toPlainText();
      const bool undone=ed->stepHistory(false);
      const auto intermediate=ed->currentMarkdown();
      if (intermediate!=expected.chopped(3))
        qWarning()<<"undo exit"<<undone<<intermediate<<expected.chopped(3)<<page->toPlainText();
      check(undone && intermediate==expected.chopped(3),
            "undo exit must keep the previously widened delimiter");
      check(ed->stepHistory(false) && ed->currentMarkdown()==input,
            "undo typing must restore both original delimiters");
      check(ed->stepHistory(true) && ed->currentMarkdown()==expected.chopped(3) &&
            ed->stepHistory(true) && ed->currentMarkdown()==expected,
            "redo must replay the two writes in owner order");
      load(saved);
      check(page->toPlainText()==display && Markdown::code(page->document()->begin()) &&
            Markdown::bodyLine(page->document()->lastBlock()),"terminal fence changed when reloaded");
    }
    // A one-unit operation becomes a structural delimiter only together
    // with the untouched neighbours. Grow each raw edge only as needed.
    for (int extra : {0,2}) {
      const auto outer=marker+QString(extra,marker.front());
      const auto before="Before.  \n\n"+marker+"cpp\n  "+marker.chopped(1)+" \t\n"+outer+" \t\n\nAfter.";
      load(before);
      auto c=page->document()->find(marker.chopped(1));
      check(!c.isNull() && Markdown::code(c.block()),"literal payload before typing");
      c.setPosition(c.selectionStart()+1);
      page->setTextCursor(c);
      QTest::keyClicks(page,QString(marker.front()));
      app.processEvents();
      const auto wider=marker+marker.front();
      const auto expected="Before.  \n\n"+wider+"cpp\n  "+marker+" \t\n"+
                          wider+" \t\n\nAfter.";
      pasteCycle(before,expected);
    }
    for (int count : {0,1,3}) {
      const auto prefix = "before  \n\n"+marker+"cpp\n";
      const auto suffix = marker+"  \n\n**after**";
      const auto raw = prefix+QString(count,u'\n')+suffix;
      load(raw);
      auto at=page->document()->begin().next();
      check(Markdown::code(at) && at.text().isEmpty(),"empty code fixture");
      page->setTextCursor(QTextCursor(at));
      QTest::keyClicks(page,"abc");
      const auto saved=ed->currentMarkdown();
      const auto shortest=marker.first(3);
      check(saved=="before  \n\n"+shortest+"cpp\nabc"+QString(qMax(count,1),u'\n')+shortest+"  \n\n**after**",
            "an empty payload must retain its own opener, closer, and neighbouring source");
      check(ed->stepHistory(false) && ed->currentMarkdown()==raw,"undo empty payload");
      check(ed->stepHistory(true) && ed->currentMarkdown()==saved,"redo empty payload");
      load(saved);
      check(page->document()->blockCount()==qMax(count,1)+2 &&
            page->document()->begin().next().text()=="abc","reopen introduced another fence");
    }
  }
  for (const auto ch : {u'`',u'~'}) {
    const QString old(7,ch), payload(4,ch), target(5,ch);
    const auto tail = "\n\n"+old+"txt\nuntouched\n"+old;
    const auto raw = old+"cpp\nx\n  "+payload+" \t\n"+old+ch+"  "+tail;
    load(raw);
    ed->showSource(true);
    check(ed->editingCursor().document()->toPlainText()==raw,"a view switch rewrote untouched fences");
    ed->showSource(false);
    auto c=page->document()->find("x");
    c.clearSelection();
    page->setTextCursor(c);
    QTest::keyClicks(page,"y");
    ed->showSource(true);
    const auto expected=target+"cpp\nxy\n  "+payload+" \t\n"+target+"  "+tail;
    check(ed->editingCursor().document()->toPlainText()==expected,
          "switching views must minimize only the edited pair, accounting for untouched payload");
    ed->showSource(false);
  }
  for (const auto &payload : QStringList{"a", "$broken", "`", "**pending", "[open",
                                        "|a|b|\n|--|--|\n|1|2|", "**bold**\n$x$\n$bad"}) {
    load(ticks+"cpp\n"+payload+"\n``");
    page->moveCursor(QTextCursor::End);
    QTest::keyClicks(page,"`");
    QTest::keyClick(page,Qt::Key_Return);
    app.processEvents();
    const auto row=page->document()->begin();
    check(Markdown::code(row) && page->toPlainText()==payload+"\n" && !Markdown::sourceLine(row),
          "a completed fence must own even malformed payload on departure");
    const auto entered=ed->currentMarkdown();
    const auto emptyTail=page->toPlainText();
    QTextDocument fresh;
    Markdown::read(&fresh,entered);
    check(fresh.toPlainText()==emptyTail && fresh.blockCount()==page->document()->blockCount() &&
          entered.startsWith(ticks+"cpp\n"+payload+"\n"+ticks),
          "the newly inserted paragraph after a repaired fence disappeared on reopen");
    check(ed->stepHistory(false),"undo completion plus return");
    app.processEvents();
    check(ed->currentMarkdown()==ticks+"cpp\n"+payload+"\n"+ticks,
          "undo must retain the marker and remove the entered paragraph");
    check(ed->stepHistory(true),"redo completion plus return");
    app.processEvents();
    check(ed->currentMarkdown()==entered && Markdown::code(page->document()->begin()),
          "queued repair must not erase the redo branch");
    QTest::keyClicks(page,"tail");
    const auto stable=ed->currentMarkdown();
    const auto visible=page->toPlainText();
    load(stable);
    check(page->toPlainText()==visible && Markdown::code(page->document()->begin()) &&
          page->document()->lastBlock().text()=="tail","stable fence differs after reopening");
  }
  // Replacing the actual payload by a synthetic 'x' loses its ancestors.
  // The same bare marker must stop matching once either ancestor ends.
  for (const auto &prefix : QStringList{"> ","- ","> - "}) {
    const auto indent=QString(prefix).replace(u'-',u' ');
    for (const auto &marker : QStringList{ticks,"~~~"}) {
      for (const auto &middle : QStringList{indent+"x",indent+"x\n"+indent+"$broken\n"+indent+"y",
                                           indent+"x\n"+indent+"$broken", "x"}) {
        const bool belongs=middle!="x";
        const auto opening=prefix+marker+"cpp\n"+middle+"\n"+indent;
        const auto old=opening+marker.chopped(1)+"\n\nend";
        const auto fresh=opening+marker+"\n\nend";
        load(old);
        auto closing=page->document()->lastBlock().previous();
        check(Markdown::sourceLine(closing),"container repair fixture");
        auto here=QTextCursor(closing);
        here.movePosition(QTextCursor::EndOfBlock);
        page->setTextCursor(here);
        QTest::keyClicks(page,QString(marker.front()));
        page->moveCursor(QTextCursor::End);
        app.processEvents();
        const auto view=page->toPlainText();
        check(Markdown::code(page->document()->begin())==belongs &&
              Markdown::sourceLine(page->document()->begin())!=belongs &&
              ed->currentMarkdown()==fresh,"container peer used the wrong source interval");
        check(ed->stepHistory(false) && ed->currentMarkdown()==old &&
              Markdown::sourceLine(page->document()->begin()),"undo did not restore the orphan");
        check(ed->stepHistory(true) && ed->currentMarkdown()==fresh &&
              page->toPlainText()==view,"redo changed the container");
        load(fresh);
        check(Markdown::code(page->document()->begin())==belongs &&
              page->toPlainText()==view,"container recovery differed after reopening");
      }
    }
  }
  load("$start");
  page->moveCursor(QTextCursor::End);
  app.clipboard()->setText(" text\n**next**\nlast");
  page->pasteRich();
  app.processEvents();
  const auto rawPaste=ed->currentMarkdown();
  const auto verifyPaste = [&] {
    auto first=page->document()->begin();
    check(Markdown::sourceLine(first) && !Markdown::sourceLine(first.next()) &&
          !Markdown::sourceLine(first.next().next()) && first.text()=="$start text" &&
          first.next().text()=="next" && first.next().begin().fragment().charFormat().fontWeight()>=QFont::Bold &&
          first.next().next().text()=="last","a source paste changed the roles of later rows");
  };
  check(rawPaste=="$start text\n**next**\nlast","source-only paste must preserve physical LF");
  verifyPaste();
  check(ed->stepHistory(false) && ed->currentMarkdown()=="$start","undo multiline literal paste");
  check(ed->stepHistory(true) && ed->currentMarkdown()==rawPaste,"redo multiline literal paste");
  verifyPaste();
  load(rawPaste);
  verifyPaste();
  // Baselines and row pitch belong to the regular monospace face, even
  // when the whole line consists of fitted CJK glyphs or no glyphs at all.
  for (const auto &sample : QStringList{ticks+"\n其\n其d\n\nWW\n"+ticks, "其`\n其d`\nWW`"}) {
    load(sample);
    auto *doc=page->document();
    auto *layout=doc->documentLayout();
    auto b=doc->begin();
    const auto row=[&](const QTextBlock &block) {
      const auto measured=page->viewpoint().lineBox(QTextCursor(block));
      const auto origin=layout->blockBoundingRect(block).top();
      if (Markdown::sameVerbatim(block,block.next()))
        check(qAbs(layout->blockBoundingRect(block.next()).top()-origin-measured.bounds.height())<.1,
              "actual row advance disagrees with the code grid");
      return QPointF(measured.bounds.height(),measured.bounds.top()+measured.ascent-page->viewpoint().blockOrigin(block).y());
    };
    const auto expected=row(b);
    for (; b.isValid() && Markdown::verbatim(b); b=b.next()) {
      const auto actual=row(b);
      if (qAbs(actual.x()-expected.x())>.1 || qAbs(actual.y()-expected.y())>.1)
        qFatal("unequal code rows at %d: height/baseline %g/%g vs %g/%g",b.blockNumber(),actual.x(),actual.y(),expected.x(),expected.y());
    }
  }
  int band = -1;
  for (const auto &text : QStringList{"其","其d","", "d"}) {
    load(ticks+"\n"+text+"\n"+ticks);
    const auto box=page->viewpoint().lineBox(QTextCursor(page->document())).bounds;
    const auto pixels=page->viewport()->grab().toImage();
    const auto ratio=pixels.devicePixelRatio();
    const int x=qRound((box.left()+100)*ratio);
    int count=0;
    for (int y=0;y<pixels.height();++y)
      if (pixels.pixelColor(x,y)==QColor("#edf1f6")) ++count;
    check(count>0 && (band<0 || qAbs(count-band)<=1),"standalone code background changed with glyph mix");
    band=count;
  }
  // A document consisting only of literal source has no inline-code or
  // fenced siblings to turn on centering for it. Selecting another cell
  // must not change the ink placement of the wide character.
  load("dsds`但");
  page->setFocus();
  auto *vp = page->viewport();
  auto start = page->document()->find("但");
  start.setPosition(start.selectionStart());
  const auto wideCell = page->viewpoint().lineBox(start,1).bounds;
  check(Markdown::sourceLine(start.block()) && wideCell.isValid(),"source-only row has a wide cell");
  auto wideInk = [&] {
    app.processEvents();
    return vp->grab(wideCell.toAlignedRect()).toImage();
  };
  const auto unselected = wideInk();
  page->setTextCursor(page->document()->find("ds"));
  const bool stable = unselected == wideInk();
  auto saveRow = [&](const QString &name) {
    const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
    if (!dir.isEmpty()) vp->grab(page->cursorRect(start).adjusted(-180,-8,100,8)).save(QDir(dir).filePath(name+".png"));
  };
  page->moveCursor(QTextCursor::End);
  const auto initialHeight = page->viewpoint().lineBox(start).bounds.height();
  saveRow("source-line");
  QTest::mouseClick(vp,Qt::LeftButton,{},page->cursorRect().center()+QPoint(28,0));
  QTest::keyClicks(page,"Wi");
  auto checkGrid = [&](const char *stage) {
    app.processEvents();
    auto w = page->document()->find("Wi");
    check(w.hasSelection(), stage);
    w.setPosition(w.selectionStart());
    const auto first = page->viewpoint().lineBox(w,1).bounds;
    w.movePosition(QTextCursor::NextCharacter);
    const auto second = page->viewpoint().lineBox(w,1).bounds;
    if (qAbs(first.width()-second.width())>.1 || qAbs(first.height()-initialHeight)>.1 ||
        qAbs(2*first.width()-wideCell.width())>.25 || !w.charFormat().fontFixedPitch())
      qFatal("%s: W %g i %g wide %g height %g -> %g fixed %d",stage,first.width(),second.width(),
             wideCell.width(),initialHeight,first.height(),int(w.charFormat().fontFixedPitch()));
  };
  saveRow("source-line-typed");
  checkGrid("click beyond end then type");
  check(stable,"selection changed the position of the unselected wide glyph");
  // Keep the unmatched tick while repairing the row. Erasing its whole
  // spelling retires the E owner and is covered by replacement-format.
  auto repair = page->textCursor();
  repair.setPosition(5);
  repair.movePosition(QTextCursor::End,QTextCursor::KeepAnchor);
  page->setTextCursor(repair);
  QTest::keyClick(page,Qt::Key_Backspace);
  QTest::keyClicks(page,"Wi");
  QInputMethodEvent han;
  han.setCommitString("但");
  QApplication::sendEvent(page,&han);
  checkGrid("partial source repair then type and commit");
  check(ed->currentMarkdown()=="dsds`Wi但","source-only replacement retains literal spelling");
  const auto damaged = QStringLiteral("dsds`sdsds`dssdd`\n\n---");
  load(damaged);
  ed->load(damaged, RichDocument::write(page->document()));
  app.processEvents();
  const auto literal = page->document()->begin();
  check(Markdown::sourceLine(literal) && page->codeScroll.fences.span(0).valid() &&
        literal.text()==damaged.section('\n',0,0) && ed->currentMarkdown()==damaged,
        "view cache lost E or changed the source row before a rule");
  for (const auto &suffix : QStringList{"|A|B|\n|---|---|\n|a|b|", "<!--comment-->\n\nb"}) {
    load("a\n\n\n"+suffix);
    page->setTextCursor(QTextCursor(page->document()->begin().next()));
    page->setFocus();
    for (int i=0; i<3; ++i) {
      QTest::keyClicks(page,"`");
      app.processEvents();
      if (suffix.startsWith("<")) ed->currentMarkdown();
    }
    QTest::keyClicks(page,"X");
    QTest::keyClick(page,Qt::Key_Return);
    QTest::keyClicks(page,ticks);
    app.processEvents();
    const auto saved=ed->currentMarkdown();
    QTextDocument cold;
    Markdown::read(&cold,saved);
    check(saved.endsWith(suffix) && Markdown::code(cold.find("X").block()),
          "an explicit close must keep its payload inside the fence before another owner");
  }
  const auto payload = QStringLiteral("#include <iostream>\nint main() {\n    \n}\n\nrerre");
  for (const auto &start : QStringList{"", ticks+"\n"+ticks, ticks+"\n\n"+ticks}) {
    load(start);
    if (start.isEmpty()) QTest::keyClicks(page, ticks);
    page->moveCursor(QTextCursor::Start);
    QApplication::clipboard()->setText(payload);
    page->pastePlain();
    app.processEvents();
    const auto saved = ed->currentMarkdown();
    check(saved.trimmed() == ticks+"\n"+payload+"\n"+ticks, "payload must not become the fence language");
    ed->showSource(true);
    check(ed->editingCursor().document()->toPlainText()==saved,"source toggle moved code into language");
    ed->showSource(false);
    load(saved);
    check(page->document()->begin().text()=="#include <iostream>" &&
          page->document()->begin().blockFormat().stringProperty(QTextFormat::BlockCodeLanguage).isEmpty(),
          "first line remains payload after reopening");
  }
  for (bool button : {false,true}) {
    load("");
    if (button) trigger("代码块");
    else QTest::keyClicks(page,ticks);
    QString entered;
    for (const auto &line : payload.split('\n')) {
      if (!entered.isEmpty()) {
        QTest::keyClick(page,Qt::Key_Return);
        // Replace autoindent with the intended literal payload for this row.
        page->moveCursor(QTextCursor::StartOfBlock, QTextCursor::KeepAnchor);
        if (page->textCursor().hasSelection()) QTest::keyClick(page,Qt::Key_Backspace);
        entered += '\n';
      }
      QInputMethodEvent commit;
      commit.setCommitString(line);
      QApplication::sendEvent(page, &commit);
      app.processEvents();
      entered += line;
      check(page->toPlainText()==entered,"committed input differs from the requested code");
      const auto current = ed->currentMarkdown();
      if (current.trimmed()!=ticks+"\n"+entered+"\n"+ticks) {
        qWarning() << button << line << current;
        check(false, "saving a partially typed fence broke its structural edges");
      }
    }
    ed->showSource(true);
    check(ed->editingCursor().document()->toPlainText().trimmed()==ticks+"\n"+payload+"\n"+ticks,
          "typing in a new code block must not consume the header newline");
    ed->showSource(false);
  }
  load(ticks + "cpp\nfirst\nmiddle\nlast\n" + ticks);
  page->setTextCursor(page->document()->find("middle"));
  page->moveCursor(QTextCursor::EndOfBlock);
  QTest::keyClick(page, Qt::Key_Return);
  app.processEvents();
  auto newRun = page->codeScroll.fences.span(3);
  check(newRun.first==0 && newRun.end==4,"inserted code row must be numbered before another reflow");
  page->undoWithCursor();
  app.processEvents();
  check(page->codeScroll.fences.span(2).end==3 && !page->codeScroll.fences.span(3).valid(),
        "undo removes the new code number");
  load("");
  auto *vertical = page->verticalScrollBar();
  const int viewportWidth = page->viewport()->width();
  auto singleLineRange = [&] {
    // Even a one-line page can scroll its top padding away. The last
    // line should reach the top edge without disappearing above it.
    page->viewpoint().scrollTo(vertical->maximum());
    const auto line = page->cursorRect(QTextCursor(page->document()));
    page->viewpoint().scrollTo(0);
    return vertical->isVisible() && line.top() <= 1 && line.bottom() >= 0;
  };
  check(singleLineRange(), "empty page reserves scrollbar");
  load(QString("line\n").repeated(100));
  check(vertical->maximum() > 0 && page->viewport()->width() == viewportWidth,
        "overflow keeps body width");
  load("short");
  check(singleLineRange() && page->viewport()->width() == viewportWidth, "short page keeps body width");
  // A matched empty fence needs a real insertion point, including when
  // the closer is longer or the opening marker is indented.
  for (const auto &fence : {QStringLiteral("```cpp\n```"),
                            QStringLiteral("~~~cpp\n~~~~  "),
                            QStringLiteral(" ````cpp\n ````  "),
                            QStringLiteral(" ````cpp\n ````\t"),
                            QStringLiteral("   ~~~~\n   ~~~~~")}) {
    const auto text = "Before.\n\n" + fence + "\n\nAfter.";
    load(text);
    const auto before = page->document()->find("Before.").block();
    const auto after = page->document()->find("After.").block();
    const auto empty = before.next();
    check(before.isValid() && after.isValid() && !Markdown::code(before) && !Markdown::code(after) &&
              empty.isValid() && empty.next() == after && Markdown::code(empty) && empty.text().isEmpty() &&
              ed->currentMarkdown() == text,
          "empty fence lost its code row or changed its neighbours");
    page->setTextCursor(QTextCursor(empty));
    QTest::keyClick(page, Qt::Key_X);
    check(page->textCursor().block().text() == "x" && Markdown::code(page->textCursor().block()),
          "empty fence rejected input");
    page->undoWithCursor();
    check(before.next().text().isEmpty() && Markdown::code(before.next()) && ed->currentMarkdown() == text,
          "undo changed empty fence spelling");
  }
  for (const auto &marker : {QStringLiteral("```"), QStringLiteral("~~~~")}) {
    const auto text = "Before.\n\n" + marker + "cpp\nint alpha;\n" + marker + "\t\n\nAfter.";
    load(text);
    const auto code = page->document()->find("int alpha;").block();
    check(code.isValid() && Markdown::code(code) && code.next().text() == "After." &&
              !Markdown::code(code.next()) && ed->currentMarkdown() == text,
          "a tab after the closing fence leaked into the rendered code");
  }
  const QString longLine = "start " + QString("abc中文123 ").repeated(40) + "end";
  const QString md = "```cpp\n" + longLine + "\nshort\n```\n";
  const QString overflow = "不换行（允许超出留白）";
  const QString scroll = "不换行（块内横向滚动）";
  const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
  auto normal = [&] {
    const auto c = page->textCursor();
    const int side = qMax(45, (page->viewport()->width() - 380) / 2);
    const auto f = c.blockFormat();
    check(!Markdown::code(c.block()) && !f.nonBreakableLines() && !f.headingLevel() &&
              !c.charFormat().fontFixedPitch() && !f.hasProperty(LayoutMeta::ScrollGap) &&
              !f.hasProperty(QTextFormat::BackgroundBrush), "no inherited formatting");
    check(f.leftMargin() == side && f.rightMargin() == side &&
              page->cursorRect(QTextCursor(c.block())).left() == side &&
              page->horizontalScrollBar()->value() == 0 && bars().isEmpty(),
          "normal text inside both margins");
  };
  for (const QString &mode : {QString("自动换行"), scroll, overflow}) {
    trigger(mode);
    load("");
    trigger("代码块");
    for (int i = 0; i < 3; ++i) {
      QTest::keyClick(page, Qt::Key_Return);
      const auto current = page->textCursor().block();
      check(current.blockFormat().topMargin() == 0 &&
                current.previous().blockFormat().bottomMargin() == 0,
            "empty lines join immediately");
      app.processEvents();
    }
    const auto first = page->document()->begin();
    check(page->document()->blockCount() == 4, "four empty code lines");
    const auto shot = page->viewport()->grab().toImage();
    if (!dir.isEmpty())
      shot.save(QDir(dir).filePath("empty-code-" + QString::number(int(codeWrapMode())) + ".png"));
    const int x = page->cursorRect(QTextCursor(first)).x() + 20;
    for (int y = page->cursorRect(QTextCursor(first)).center().y();
         y <= page->cursorRect().center().y(); ++y)
      check(shot.pixelColor(qRound(x * shot.devicePixelRatio()), qRound(y * shot.devicePixelRatio())) ==
                QColor("#edf1f6"), "solid fill across empty lines");
    page->setTextCursor(QTextCursor(first.next()));
    QTest::keyClicks(page, "abc");
    const auto r = page->cursorRect();
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, r.center() + QPoint(12, 0));
    check(page->textCursor().block() == first.next(), "inside code stays in code");
    const int side = qMax(45, (page->viewport()->width() - 380) / 2);
    QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier,
                      QPoint(page->viewport()->width() - side + 6, r.center().y()));
    check(!Markdown::code(page->textCursor().block()) &&
              page->textCursor().blockNumber() == 4, "right margin exits from middle line");
  }
  trigger("自动换行");
  // Mixed fallback fonts have different ascent, descent and leading.
  // Inspect every device row across the joins, including the narrow dirty
  // region exposed by a small scroll, not just the centre of a blank row.
  ed->load(QStringLiteral("## 2. 数据与权限\n\n~~~text\n"
                          "      Document 私有原文、逻辑格式、修订号\n"
                          "         │ 只读快照             ▲\n"
                          "         ▼                      │ 唯一写入口\n"
                          "  Style 解析各属性来源       Edit 提交授权修改\n"
                          "         │                      ▲\n"
                          "         ▼                      │ 文档坐标\n"
                          "  Render 的区块索引 ⟶ 当前帧几何 ⟶ 命中测试、IME、选区\n"
                          "                    │\n"
                          "                    └─→ 文字、图片、公式、注音绘制\n~~~\n\n结束"), "");
  page->setSideLayout(0, 45);
  const auto codeStart = page->document()->begin().next();
  const auto codeEnd = page->document()->findBlockByNumber(codeStart.blockNumber()+8);
  check(Markdown::sameCodeBlock(codeStart, codeEnd), "mixed diagram parsed");
  auto solidDiagram = [&] {
    app.processEvents();
    const auto shot = page->viewport()->grab().toImage();
    const auto scale = shot.devicePixelRatio();
    const int x = qRound((page->cursorRect(QTextCursor(codeStart)).x()+3)*scale);
    const int first = qMax(0, qRound(page->cursorRect(QTextCursor(codeStart)).center().y()*scale));
    const int last = qMin(shot.height()-1, qRound(page->cursorRect(QTextCursor(codeEnd)).center().y()*scale));
    check(last > first && x > 0 && x < shot.width(), "diagram intersects viewport");
    for (int y = first; y <= last; ++y) {
      if (shot.pixelColor(x,y) != QColor("#edf1f6"))
        qCritical() << "shading gap" << x << y << shot.pixelColor(x,y) << scale;
      check(shot.pixelColor(x,y) == QColor("#edf1f6"), "mixed code background is continuous");
    }
  };
  solidDiagram();
  for (int i = 0; i < 5; ++i) {
    trigger("放大");
    page->viewpoint().scrollTo(13+i);
    solidDiagram();
  }
  for (int i = 0; i < 5; ++i) {
    trigger("缩小");
    solidDiagram();
  }
  page->viewpoint().scrollTo(0);
  for (bool block : {true, false}) {
    for (int step = 0; step < 4; ++step) {
      load(block ? "```cpp\nabc\n```\n" : "`abc`");
      page->moveCursor(step == 0 ? QTextCursor::Start : QTextCursor::End);
      if (step < 2) {
        QTest::keyClick(page, step == 0 ? Qt::Key_Left : Qt::Key_Right);
      } else {
        const auto r = page->cursorRect();
        const auto p = step == 2 ? QPoint(page->viewport()->width() - 15, r.center().y())
                                 : QPoint(r.left(), r.bottom() + 20);
        QTest::mouseClick(page->viewport(), Qt::LeftButton, Qt::NoModifier, p);
      }
      QTest::keyClicks(page, "X");
      app.processEvents();
      const auto result = Markdown::write(page->document(), true);
      qInfo() << block << step << result;
      check(!Markdown::code(page->textCursor().block()) &&
                !page->currentCharFormat().fontFixedPitch() &&
                result.contains(block ? "\nabc\n" : "`abc`") &&
                ((result.indexOf("X") < result.indexOf("abc")) == (step == 0)),
            "boundary leaves existing code intact");
    }
  }
  load("```\nabc\ndef\n```\n");
  page->moveCursor(QTextCursor::Start);
  page->moveCursor(QTextCursor::EndOfBlock);
  QTest::keyClick(page, Qt::Key_Right);
  check(page->textCursor().block().text() == "def" && Markdown::code(page->textCursor().block()),
        "move within block");
  QTest::keyClick(page, Qt::Key_Left, Qt::ShiftModifier);
  check(page->textCursor().hasSelection(), "shift extends selection");
  trigger(overflow);
  load("代码涵盖\n\n```sh\nexperimental/math/ntt/op_host\n"
       "experimental/math/ntt/op_kernel\nexperimental/math/ntt/examples\n"
       "experimental/math/ntt/scripts\n\n"
       "experimental/math/ntt/tests/ut/op_kernel/test_ntt.cpp  # CPU\n"
       "experimental/math/ntt/examples/test_aclnn_ntt.cpp      # NPU\n```\n\n测试入口");
  const auto blank = page->document()->findBlockByNumber(5);
  check(blank.text().isEmpty() && Markdown::sameCodeBlock(blank, blank.previous()) &&
        Markdown::sameCodeBlock(blank, blank.next()), "blank inside overflowing code");
  auto checkBlank = [&] {
    const auto row = page->cursorRect(QTextCursor(blank));
    const auto shot = page->viewport()->grab().toImage();
    const auto dpr = shot.devicePixelRatio();
    const int x = page->viewport()->width() - 10;
    if (!dir.isEmpty())
      shot.save(QDir(dir).filePath("overflow-blank.png"));
    check(shot.pixelColor(qRound(x * dpr), qRound(row.center().y() * dpr)) == QColor("#edf1f6"),
          "blank line background reaches right edge like surrounding code");
  };
  checkBlank();
  for (const auto &alignment : {"左对齐", "右对齐", "居中"}) {
    load(md);
    page->moveCursor(QTextCursor::Start);
    trigger(alignment);
    page->moveCursor(QTextCursor::EndOfBlock);
    app.processEvents();
    check(page->horizontalScrollBar()->maximum() > 0, "overflow allowed");
    trigger("删除代码块");
    normal();
    page->undoWithCursor();
    app.processEvents();
    check(page->toPlainText().contains(longLine) && Markdown::code(page->document()->begin()),
          "single undo restores code");
    page->redoWithCursor();
    app.processEvents();
    normal();
    QTest::keyClicks(page, "body");
    app.processEvents();
    normal();
  }
  for (auto key : {Qt::Key_Delete, Qt::Key_Backspace, Qt::Key_X}) {
    load(md);
    page->selectAll();
    QTest::keyClick(page, key, key == Qt::Key_X ? Qt::ControlModifier : Qt::NoModifier);
    app.processEvents();
    normal();
  }
  for (const auto &after : {"# title", "> quote", "- list", "**bold**", "`inline`",
                            "$$x$$", "![image](assets/example.png)", "| a |\n|---|\n| b |"}) {
    load(md + "\n" + after);
    page->moveCursor(QTextCursor::Start);
    const auto next = page->document()->begin().next().next();
    const auto text = next.text();
    const auto heading = next.blockFormat().headingLevel();
    const auto tables = Markdown::tables(page->document()).size();
    trigger("删除代码块");
    QTest::keyClicks(page, "body");
    app.processEvents();
    normal();
    const auto remaining = page->document()->begin().next();
    check(remaining.isValid() && remaining.text() == text &&
              remaining.blockFormat().headingLevel() == heading &&
              Markdown::tables(page->document()).size() == tables, "preserve neighbor");
  }
  load(md);
  const auto original = Markdown::write(page->document(), true);
  trigger(scroll);
  auto first = page->document()->begin();
  auto singleLine = [&] {
    page->document()->documentLayout()->documentSize();
    qInfo() << "viewport" << page->viewport()->width() << "bars" << bars().size()
            << "lines" << first.layout()->lineCount() << "width"
            << first.layout()->lineAt(0).naturalTextWidth() << first.layout()->lineAt(0).width();
    check(!bars().isEmpty() && bars().first()->pageStep()<=first.layout()->lineAt(0).width(),
          "local bar fits the available width");
    check(first.layout()->lineCount() == 1 && page->horizontalScrollBar()->maximum() == 0,
          "one line, no page overflow");
  };
  singleLine();
  check(bars().size() == 1 && bars().first()->isVisible() &&
            bars().first()->width() <= 380 && bars().first()->maximum() > 0, "local bar");
  auto *bar = bars().first();
  check(bar->cursor().shape() == Qt::ArrowCursor && bar->testAttribute(Qt::WA_Hover),
        "scrollbar has its own cursor and accepts hover");
#ifdef Q_OS_WIN
  auto hover = [&](QPoint pos) {
    QEnterEvent enter(pos, bar->mapTo(bar->window(), pos), bar->mapToGlobal(pos));
    app.sendEvent(bar, &enter);
    QHoverEvent move(QEvent::HoverMove, pos, bar->mapToGlobal(pos), QPoint(-1, -1));
    app.sendEvent(bar, &move);
    return bar->grab().toImage();
  };
  const auto track = hover({bar->width() - 3, bar->height() / 2});
  check(track != hover({10, bar->height() / 2}), "code scrollbar handle highlights on hover");
#endif
  const auto y = page->cursorRect(QTextCursor(first.next())).bottom();
  qInfo() << "short line bottom" << y << "bar" << bar->geometry();
  check(y < bar->y() + 2, "scrollbar below text");
  auto wheel = [&](QPoint pos, QPoint pixels, QPoint angle, Qt::KeyboardModifiers mods = Qt::NoModifier) {
    QWheelEvent event(pos, page->viewport()->mapToGlobal(pos), pixels, angle, Qt::NoButton,
                      mods, Qt::ScrollUpdate, false);
    app.sendEvent(page->viewport(), &event);
    app.processEvents();
  };
  const QPoint shortLine(bar->geometry().center().x(), page->cursorRect(QTextCursor(first.next())).center().y());
  const int oldVertical = vertical->value();
  wheel(shortLine, {-43, 2}, {-120, 0});
  check(bar->value() == 43 && vertical->value() == oldVertical, "touchpad uses pixel delta over short line");
  wheel(shortLine, {17, 0}, {});
  check(bar->value() == 26, "reverse horizontal swipe");
  wheel(shortLine, {}, {-120, 0});
  check(bar->value() > 26, "horizontal angle delta");
  const int previous = bar->value();
  wheel({shortLine.x(), bar->geometry().bottom() + 15}, {-30, 0}, {});
  check(bar->value() == previous && !page->history.canUndo(), "outside gesture leaves code intact");
  bar->setValue(bar->maximum());
  app.processEvents();
  singleLine();
  const auto line = first.layout()->lineAt(0);
  const auto x = line.cursorToX(first.length() - 1) - line.x();
  qInfo() << "last" << x << bar->value() << bar->maximum() << line.cursorToX(0) << line.x();
  check(x > bar->width() / 2 && x <= bar->width() + 2 &&
            line.cursorToX(first.length() - 2) < line.cursorToX(first.length() - 1),
        "last character in view");
  check(Markdown::write(page->document(), true) == original, "scroll does not change text");
  if (!dir.isEmpty())
    page->viewport()->grab().save(QDir(dir).filePath("code-scroll.png"));
  trigger("自动换行");
  check(bars().isEmpty() && first.layout()->lineCount() > 1 &&
            first.layout()->formats().isEmpty(), "wrap restores every glyph");
  trigger(scroll);
  trigger(overflow);
  check(bars().isEmpty() && page->horizontalScrollBar()->maximum() > 0, "restore overflow");
  page->setFocus();
  for (const auto unwrapped : {CodeWrap::Overflow, CodeWrap::Scroll}) {
    if (unwrapped == CodeWrap::Scroll)
      trigger(scroll);
    QTest::keyClick(page, Qt::Key_Z, Qt::AltModifier);
    app.processEvents();
    check(codeWrapMode()==CodeWrap::Wrap && first.layout()->lineCount()>1 && bars().isEmpty(),
          "Alt+Z wraps code");
    QTest::keyClick(page, Qt::Key_Z, Qt::AltModifier);
    app.processEvents();
    check(codeWrapMode()==unwrapped && first.layout()->lineCount()==1 &&
          (unwrapped==CodeWrap::Scroll ? !bars().isEmpty() : page->horizontalScrollBar()->maximum()>0)
          && !page->history.canUndo(), "Alt+Z restores previous non-wrapping mode without editing");
  }
  trigger(scroll);
  const auto complex = QString("a\te\u0301📁中").repeated(25) + "tail";
  load("```text\n" + complex + "\n```");
  first = page->document()->begin();
  check(bars().size() == 1, "tabbed line scrolls");
  const auto beforeScroll = RichDocument::write(page->document());
  page->moveCursor(QTextCursor::End);
  app.processEvents();
  singleLine();
  check(bars().first()->value() > 0 && page->cursorRect().left() <= bars().first()->geometry().right() + 4,
        "follow cursor across tabs and grapheme clusters");
  check(beforeScroll == RichDocument::write(page->document()) && !page->history.canUndo(),
        "scroll positions are transient");
  for (int i = 0; i < 10; ++i) {
    page->moveCursor(QTextCursor::Start);
    page->setSideLayout(360 + i * 4, 45);
    page->moveCursor(QTextCursor::End);
    app.processEvents();
    check(first.layout()->lineCount() == 1 && bars().size() == 1 &&
          bars().first()->value() > 0 && page->toPlainText() == complex,
          "synchronous tab reflow keeps cursor and line intact");
  }
  QTest::keyClicks(page, "more");
  app.processEvents();
  singleLine();
  check(page->toPlainText() == complex + "more" &&
            bars().first()->value() >= bars().first()->maximum() - 2, "typing at scrolled end");
  trigger("自动换行");
  check(first.blockFormat().tabPositions().isEmpty(), "restore natural tabs");
  trigger(scroll);
  {
    // Keep MARK visible even at the largest scroll offset with four-cell tabs.
    const QStringList prefixes{"abcdefghijklmn", "外部配置与控制", "    │   ├── mem",
                               "a\tbcdefghijkl", "中英abc测试123", "e\u0301📁中文012345"};
    QStringList lines;
    for (const auto &prefix : prefixes)
      lines << prefix + "MARK " + longLine;
    load("```text\n" + lines.join('\n') + "\n```");
    check(bars().size() == 1, "one scrollbar for mixed code");
    auto *mixed = bars().first();
    auto markerX = [&](int n) {
      const auto b = page->document()->findBlockByNumber(n);
      QTextCursor c(b);
      c.setPosition(b.position() + prefixes[n].size());
      return page->cursorRect(c).x();
    };
    QList<int> origins;
    for (int i = 0; i < lines.size(); ++i)
      origins << markerX(i);
    for (int dx : {1, 3, 7, 10, 14, 18, 23, 36, 49, 72, 47, 15, 0}) {
      mixed->setValue(dx);
      app.processEvents();
      for (int i = 0; i < lines.size(); ++i) {
        const int moved = origins[i] - markerX(i);
        if (qAbs(moved - dx) > 1)
          fprintf(stderr, "mixed scroll line=%d offset=%d moved=%d\n", i, dx, moved);
        check(qAbs(moved - dx) <= 1, "all code rows move together in pixels");
      }
    }
    check(!page->history.canUndo(), "scroll is not an edit");
    // Compare painted columns, not only cursor positions. The first four
    // Chinese characters occupy the same eight cells as the spaces below.
    notebook.setMinimumWidth(1680);
    app.processEvents();
    load("```text\n外部配置 ──> context: 当前/下一配置\n"
         "                  │\n                  ├──> tfg: 自身KCM装表\n"
         "外部系数 <──> io: 线性装入/读出\n" + longLine + "\n```");
    page->setSideLayout(680,16);
    page->moveCursor(QTextCursor::Start);
    wheel(page->cursorRect().center(), {}, {0, 120*18}, Qt::ControlModifier);
    auto *diagram = bars().first();
    auto rowRect = [&](int n) {
      return page->cursorRect(QTextCursor(page->document()->findBlockByNumber(n)));
    };
    const auto spaceLine = page->document()->findBlockByNumber(1).layout()->lineAt(0);
    const qreal cell = spaceLine.cursorToX(1)-spaceLine.cursorToX(0);
    const auto config = page->document()->begin().layout()->lineAt(0);
    check(qAbs(config.cursorToX(4)-config.cursorToX(0)-8*cell)<0.5, "four CJK characters occupy eight cells");
    const int left = diagram->x();
    auto snapshot = [&] {
      app.processEvents();
      return page->viewport()->grab().toImage();
    };
    const auto unscrolled = snapshot();
    const QRect originalRows[] = {rowRect(0),rowRect(1),rowRect(2),rowRect(3)};
    const auto originalTrack = diagram->geometry();
    for (int delta : {qRound(cell),qRound(5*cell),qRound(6.5*cell),qRound(7*cell),1,0}) {
      diagram->setValue(delta);
      const auto moved = snapshot();
      check(diagram->geometry()==originalTrack, "horizontal scrolling keeps the track fixed");
      const auto ratio = moved.devicePixelRatio();
      if (!dir.isEmpty() && (delta == 0 || delta == qRound(6.5*cell)))
        moved.save(QDir(dir).filePath("diagram-"+QString::number(delta)+".png"));
      for (int n=0; n<4; ++n) {
        check(rowRect(n).top()==originalRows[n].top() && rowRect(n).height()==originalRows[n].height(),
              "horizontal scrolling keeps every grid row on its original baseline");
        auto firstInk = [&](const QImage &image, int dx) {
          const auto rect = originalRows[n];
          for (int x=qRound((left + 8.5*cell-dx)*ratio); x<qRound((left+19.5*cell-dx)*ratio); ++x)
            for (int y=qRound(rect.top()*ratio); y<qRound(rect.bottom()*ratio); ++y)
              if (image.valid(x,y) && qGray(image.pixel(x,y))<120)
                return x;
          return -1;
        };
        const int before = firstInk(unscrolled,0), after = firstInk(moved,delta);
        if (before<0 || after<0 || qAbs(before-after-delta*ratio)>ratio) {
          qCritical()<<"diagram row"<<n<<rowRect(n)<<"cell"<<cell<<"offset"<<delta<<"ink"<<before<<after<<diagram->geometry();
          if (!dir.isEmpty()) {
            unscrolled.save(QDir(dir).filePath("diagram-before.png"));
            moved.save(QDir(dir).filePath("diagram-after.png"));
          }
        }
        check(before>=0 && after>=0 && qAbs(before-after-delta*ratio)<=ratio, "diagram moves as one grid");
      }
    }
    wheel(page->cursorRect().center(), {}, {0, -120*18}, Qt::ControlModifier);
    load("```text\n" + longLine + "\n" + QString("short\n").repeated(90) + "```\n");
    page->moveCursor(QTextCursor::Start);
    app.processEvents();
    check(bars().size() == 1 && !bars().first()->isVisible(), "bar below viewport");
    const QPoint overCode(page->viewport()->width()/2, page->cursorRect().center().y());
    wheel(overCode, {-20, 0}, {});
    check(bars().first()->value() == 20, "swipe works with scrollbar offscreen");
    const int oldY = vertical->value();
    wheel(overCode, {-1, -24}, {-1, -120});
    check(bars().first()->value() == 20 && vertical->value() > oldY, "vertical wheel stays on page");
    if (!qEnvironmentVariableIsSet("GUIDANCE_WINDOWED_EDIT") ||
        qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1) {
      auto *doc = page->document();
      QPointer<QAbstractTextDocumentLayout> layout = doc->documentLayout();
      const auto original = page->toPlainText();
      check(page->viewpoint().windowed(), "long fence uses resident code bands");
      LayoutTrace::Sample work;
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
      page->alignToViewportTop(QTextCursor(doc->lastBlock()), page->viewport()->height()/2);
      app.processEvents();
      page->viewport()->grab();
      check(bars().size() == 1 && bars().first()->isVisible() && bars().first()->value() == 20,
            "jump to the end of a fence retains its distant maximum width and offset");
      bars().first()->setValue(47);
      page->alignToViewportTop(QTextCursor(doc->begin()), 0);
      app.processEvents();
      page->viewport()->grab();
      check(bars().size() == 1 && bars().first()->value() == 47 && !bars().first()->isVisible() &&
            layout && layout == doc->documentLayout() && page->viewpoint().windowed() &&
            !work.partitions && !work.clones && page->toPlainText() == original && !page->history.canUndo(),
            "horizontal movement stays local and never mutates the document");
    }
  }
  if (!qEnvironmentVariableIsSet("GUIDANCE_WINDOWED_EDIT") ||
      qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1) {
    // Explicit centering can move the page origin hundreds of pixels to
    // the right. Automatic alignment exposes the first cell instead.
    const auto mixed = "~~~text\n" + longLine + "\n~~~\n\n| 宽表 |\n|---|\n|" +
                       QString("甲乙").repeated(180) + "|\n\n" + QString("following paragraph\n").repeated(32);
    load(mixed);
    check(page->viewpoint().windowed() && bars().size() == 1, "mixed table/code view");
    const int initialWidth = bars().first()->width();
    const int initialOffset = bars().first()->geometry().left()-page->textColumn().left();
    trigger("缩小过宽表格");
    page->viewport()->grab();
    const auto grid = Markdown::tables(page->document()).first();
    check(page->horizontalScrollBar()->maximum() > 0 &&
          page->viewport()->rect().contains(page->cursorRect(grid->firstCursorPosition()).center()) &&
          bars().size() == 1 && bars().first()->width() == initialWidth &&
          bars().first()->geometry().left()-page->textColumn().left() == initialOffset,
          "automatic overflow hid the first cell or moved the code scroller");
    trigger("缩小过宽表格");
    load(mixed + "\n<!--guidance-tables:[[4,360,{\"align\":\"center\"}]]-->\n");
    trigger("缩小过宽表格");
    page->viewport()->grab();
    check(page->horizontalScrollBar()->maximum() > 0 && bars().size() == 1 &&
          page->textColumn().left() + page->horizontalScrollBar()->value() > page->viewport()->width()/2,
          "natural table creates a wider centered canvas");
    check(bars().first()->width() == initialWidth &&
          bars().first()->geometry().left()-page->textColumn().left() == initialOffset,
          "wide table changed the adjacent code width or indent");
    trigger("缩小过宽表格");
  }
  const QString cell = "<pre><code class=\"language-cpp\">" + longLine + "</code></pre>";
  load("|" + cell + "|" + cell + "|\n|---|---|\n");
  auto *table = Markdown::tables(page->document()).value(0);
  check(table && table->columns() == 2 && bars().size() == 2, "two independent cell bars");
  first = table->cellAt(0, 0).firstCursorPosition().block();
  singleLine();
  wheel({bars().last()->geometry().center().x(),page->cursorRect(QTextCursor(first)).center().y()},
        {-25, 0}, {});
  check(bars().last()->value() == 25 && !bars().first()->value(), "gesture targets only hovered cell");
  bars().last()->setValue(0);
  bars().first()->setValue(bars().first()->maximum());
  check(bars().last()->value() == 0, "independent scrolling");
  page->setTextCursor(QTextCursor(first));
  trigger("删除代码块");
  QTest::keyClicks(page, "text");
  app.processEvents();
  check(table->columns() == 2 && first.text() == "text" &&
            table->cellAt(0, 1).firstCursorPosition().block().text() == longLine &&
            bars().size() == 1, "delete only current cell code");

  const auto big = "```cpp\n" + QString("int value = 123; // 中文\n").repeated(3200) + "```";
  load(big);
  auto *doc = page->document();
  auto middle = doc->findBlockByNumber(1600);
  auto lineInk = [](const QList<QTextLayout::FormatRange> &ranges) {
    for (const auto &r : ranges)
      if (r.start == 0 && r.format.boolProperty(CodeSyntax::SyntaxInk))
        return r.format.foreground().color();
    return QColor();
  };
  auto color = [&](QTextBlock b) {
    return lineInk(b.layout()->formats());
  };
  auto visibleInk = [&](const QTextBlock &row) {
    // Let the preceding edit finish its own caret/viewport adjustment.
    app.processEvents();
    page->alignToViewportTop(QTextCursor(row),page->viewport()->height()/2);
    app.processEvents();
    const auto visible = page->viewpoint().visibleBlocks();
    if (!visible.contains(row.blockNumber()) || !row.layout()->lineCount())
      qFatal("jump to code row %d projected [%d,%d), lines %d", row.blockNumber(), visible.first,
             visible.end, row.layout()->lineCount());
    return color(row);
  };
  const bool projected = page->viewpoint().windowed();
  auto checkUnseen = [&] {
    const auto untouched = doc->findBlockByNumber(800);
    check(untouched.userData() == nullptr && untouched.userState() == -1 &&
          !page->viewpoint().visibleBlocks().contains(800), "offscreen row retained lexer data");
  };
  if (!projected)
    check(QTest::qWaitFor([&] { return color(doc->lastBlock()).isValid(); }, 5000),
          "large native fence reaches last line");
  const auto normalInk = projected ? visibleInk(middle) : color(middle.next());
  check(!page->history.canUndo() && normalInk.isValid(), "syntax does not create edits");
  if (projected) {
    check(visibleInk(doc->lastBlock()) == normalInk && visibleInk(middle) == normalInk,
          "projected syntax lost after a jump");
    checkUnseen();
  }
  auto edit = QTextCursor(middle);
  const int editY = projected ? page->cursorRect(edit).top() : 0;
  const int editScroll = vertical->value();
  edit.insertText("/*");
  if (projected) {
    // Qt can merge distant highlighting damage into the insertion notice.
    // Check before visibleInk deliberately jumps to the next line.
    auto sameScreenRow = [&] {
      return page->viewpoint().visibleBlocks().contains(middle.blockNumber()) &&
             middle.layout()->lineCount() > 0 && vertical->value() == editScroll &&
             qAbs(page->cursorRect(edit).top() - editY) <= 1;
    };
    check(sameScreenRow(), "editing a code row jumped to a different viewport");
    check(color(middle) != normalInk, "edited characters retained stale syntax");
    app.processEvents();
    check(sameScreenRow(), "code row moved on the first frame after editing");
    const auto comment = visibleInk(middle.next());
    check(comment.isValid() && comment != normalInk && visibleInk(doc->lastBlock()) == comment,
          "jump bypassed the earlier multiline comment");
    checkUnseen();
  } else {
    check(QTest::qWaitFor([&] { return color(doc->lastBlock()) != normalInk; }, 5000) &&
          color(middle.next()).isValid() && color(middle.next()) != normalInk,
          "multiline comment changes following lines");
  }
  page->undoWithCursor();
  check((projected ? visibleInk(doc->lastBlock()) == normalInk :
         QTest::qWaitFor([&] { return color(doc->lastBlock()) == normalInk; }, 5000)) &&
        !page->history.canUndo(), "undo restores lexer state");
  // Undo can replace the entire frame and reuse an old QTextBlock handle
  // for a different logical row. Resolve the paste target afresh.
  middle = doc->findBlockByNumber(1600);
  check(middle.text() == "int value = 123; // 中文", "undo lost original code row");
  edit = QTextCursor(middle);
  page->setTextCursor(edit);
  edit.insertText("/*\n注释\n*/\n");
  middle = doc->findBlockByNumber(1600);
  check(middle.text() == "/*" && middle.next().text() == "注释" && middle.next().next().text() == "*/" &&
        middle.next().next().next().text() == "int value = 123; // 中文" &&
        !page->textCursor().hasSelection() && page->textCursor().blockNumber() == 1603,
        "multiline paste moved the caret or changed the wrong code rows");
  if (projected) {
    check(visibleInk(doc->lastBlock()) == normalInk, "closed comment still reached tail");
    visibleInk(middle.next());
    checkUnseen();
  }
  check(QTest::qWaitFor([&] { return color(middle.next()).isValid() &&
        color(middle.next()) != normalInk && color(middle.next().next().next()) == normalInk; }),
        "pasted comment closes before existing text");
  edit.insertText("/*");
  load("ordinary");
  QTest::qWait(40);
  check(page->toPlainText() == "ordinary" && page->document()->begin().layout()->formats().isEmpty(),
        "discard queued native work on document switch");
  if (!qEnvironmentVariableIsSet("GUIDANCE_WINDOWED_EDIT") ||
      qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1) {
    load("~~~text\n" + longLine + "\n" + longLine.left(150) + "\n" +
         QString("short\n").repeated(240) + "~~~\n");
    auto *body = page->document();
    auto &index = page->codeScroll.fences;
    check(page->viewpoint().windowed() && index.longest() == 242 && bars().size() == 1,
          "mounted fence and initial maximum");
    const int wideMax = bars().first()->maximum();
    auto range = [&](int row, int start, int end) {
      const auto span = index.span(row);
      check(span.first == start && span.end == end, "edited fence boundaries");
    };
    range(240, 0, 242);
    page->alignToViewportTop(QTextCursor(body->lastBlock()), page->viewport()->height()/2);
    app.processEvents();
    page->viewport()->grab();
    check(bars().size() == 1 && bars().first()->maximum() == wideMax,
          "a far band knows the measured maximum");
    QTextCursor cut(body);
    cut.setPosition(body->findBlockByNumber(1).position(), QTextCursor::KeepAnchor);
    cut.removeSelectedText();
    QTest::qWait(45);
    page->viewport()->grab();
    range(230, 0, 241);
    check(index.longest() == 241 && bars().size() == 1 && bars().first()->maximum() < wideMax,
          "deleting the widest line shrinks a distant scrollbar");
    page->undoWithCursor();
    app.processEvents();
    page->alignToViewportTop(QTextCursor(body->begin()), 0);
    page->viewport()->grab();
    range(230, 0, 242);
    check(bars().size() == 1 && bars().first()->maximum() == wideMax, "undo restores width");
    const auto divided = body->findBlockByNumber(100);
    QTextCursor divide(divided);
    auto style = divided.blockFormat();
    style.clearProperty(QTextFormat::BlockCodeLanguage);
    style.clearProperty(QTextFormat::BlockCodeFence);
    divide.setBlockFormat(style);
    QTest::qWait(35);
    range(99, 0, 100);
    range(101, 101, 242);
    check(!index.span(100).valid() && index.longest() == 141, "split and renumber");
    page->undoWithCursor();
    app.processEvents();
    range(101, 0, 242);
    check(index.longest() == 242, "undo joins both sides");
    load(QString("ordinary paragraph\n").repeated(600) +
         "~~~cpp\nint small = 0;\nint other = 1;\n~~~\n\nseparator\n\n" + big);
    body = page->document();
    const auto shortLine = body->find("int small").block();
    const auto farLine = body->findBlockByNumber(body->blockCount()-100);
    check(body->lastBlock().userState() == -1 && !body->lastBlock().userData(),
          "unseen long fence was pre-highlighted");
    LayoutTrace::Sample trace;
    QScopedValueRollback<LayoutTrace::Sample *> guard(LayoutTrace::current, &trace);
    QTextCursor(body->begin()).insertText("more ");
    QTest::qWait(100);
    check(!trace.highlightRows && !trace.lexerRows, "ordinary edit touched a code lexer");
    QTextCursor(farLine).insertText("static ");
    QTest::qWait(100);
    check(!trace.lexerRows && !trace.highlightRows && !farLine.userData(),
          "invisible long fence edit started a background scan");
    const auto previous = trace.lexerRows;
    QTextCursor(shortLine).insertText("static ");
    check(QTest::qWaitFor([&] { return trace.highlightRows > 0; }, 1000) &&
          trace.highlightRows == 2 && trace.lexerRows == previous,
          "short fence timer does not scan other fences or prose");
    check(visibleInk(farLine).isValid() && trace.lexerRows > 0 && trace.lexerRows < 512,
          "jump to edited line must only lex the projected band");
    QTextCursor create(body->findBlockByNumber(40));
    auto plain = create.blockFormat();
    auto code = plain;
    code.setProperty(QTextFormat::BlockCodeLanguage, "cpp");
    code.setNonBreakableLines(true);
    create.setBlockFormat(code);
    check(!Markdown::code(create.block()) && !index.span(40).valid(),
          "a language or a no-wrap layout alone must not create a code block");
    code.setProperty(QTextFormat::BlockCodeFence, "`");
    create.setBlockFormat(code);
    range(40, 40, 41);
    create.setBlockFormat(plain);
    check(!index.span(40).valid(), "new fence removed without stale numbering");
    check(!trace.partitions && !trace.clones, "code edits rebuilt the whole document");

    // A prose-only import has no fence index. Paste 1024 rows of 64 units
    // (including separators), then cross the lexer limit by seven units.
    load(QString("first\n\n").repeated(400));
    auto at = page->textCursor();
    at.movePosition(QTextCursor::End);
    page->setTextCursor(at);
    const auto codeRow = QString("int x = 1; // ").leftJustified(63, 'a') + '\n';
    check(page->insertTextAsMarkdown("```cpp\n" + codeRow.repeated(512) + "static " +
                                     codeRow.repeated(512) + "```\n", true), "paste first long fence");
    app.processEvents();
    const int target = page->document()->find("static int x").blockNumber();
    auto pasted = [&] { return page->document()->findBlockByNumber(target); };
    auto longSyntax = [&] {
      const auto run = index.span(target);
      return run.valid() && run.end-run.first == 1024 &&
             index.incomingState(run, pasted()) == MarkdownHighlighter::CodeCpp;
    };
    auto shortSyntax = [&] {
      const auto run = index.span(target);
      const auto b = pasted();
      return run.valid() && run.end-run.first == 1024 && index.incomingState(run, b) < 0 &&
             b.text().startsWith("int x") && b.begin().fragment().charFormat().hasProperty(QTextFormat::ForegroundBrush);
    };
    check(longSyntax() && visibleInk(pasted()).isValid(), "first pasted fence was not indexed");
    QTextCursor shorten(pasted());
    shorten.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor, 7);
    shorten.removeSelectedText();
    check(QTest::qWaitFor(shortSyntax), "short lexer did not take over after deletion");
    page->undoWithCursor();
    check(longSyntax() && pasted().text().startsWith("static int x") && visibleInk(pasted()).isValid(),
          "undo did not restore long projected fence");
    page->redoWithCursor();
    check(QTest::qWaitFor(shortSyntax), "redo lost short syntax after a large paste");
  }
  return 0;
}
} // namespace code_layout_probe
