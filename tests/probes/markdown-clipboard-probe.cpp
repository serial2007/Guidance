#include "tests/probe.h"
#include <QtTest/QTest>

namespace markdown_clipboard_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    fprintf(stderr,"FAIL %s\n",reason);
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  preferences().setValue("zoom", 6);
  preferences().setValue("fontSize", 11);
  NotebookWindow window(root.path());
  check(window.start(), "start");
  window.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  Editor *ed = nullptr;
  for (auto *w : window.findChildren<QWidget *>())
    if ((ed = dynamic_cast<Editor *>(w)))
      break;
  check(page && ed, "editor");
  ed->setPureMarkdownMode(true);
  auto key = [&](Qt::Key key) {
    QTest::keyClick(page,key,Qt::ControlModifier);
    app.processEvents();
  };
  ed->load("# 标题\n\n**Bold** *Italic* ~~Strike~~ `inline` [Link](https://example.org) $x^2$\n\n"
           "1. First\n2. Second\n\n```cpp\nint n;\n```\n\n|one|two|\n|---|---|\n|three|four|\n", "");
  page->selectAll();
  key(Qt::Key_C);
  if (qEnvironmentVariableIsSet("GUIDANCE_CLIPBOARD_HOLD")) {
    QTimer::singleShot(180000,&app,&QCoreApplication::quit);
    return app.exec();
  }
  const auto *clipboard = app.clipboard()->mimeData();
  check(clipboard->hasText() && clipboard->hasHtml() &&
        clipboard->hasFormat("text/markdown") && clipboard->hasFormat("application/x-guidance-rich"),
        "clipboard provides plain, HTML, Markdown and native data");
  const auto md=QString::fromUtf8(clipboard->data("text/markdown"));
  const auto html=clipboard->html();
  check(html.indexOf("<!--StartFragment-->")>=0 &&
        html.indexOf("<!--StartFragment-->")<html.indexOf("<h1") &&
        html.indexOf("<!--EndFragment-->")>html.lastIndexOf("</table>"),"complete Office fragment");
  fprintf(stderr,"clipboard:\n%s\n",qPrintable(md));
  check(md.contains("# 标题") && md.contains("**Bold**") && md.contains("`inline`") &&
        md.contains("$x^2$") && !md.contains("style="), "Markdown flavor");
  QTextDocument external;
  external.setHtml(clipboard->html());
  check(external.find("Bold").charFormat().fontWeight()>=QFont::Bold &&
        external.find("Italic").charFormat().fontItalic() &&
        external.find("Strike").charFormat().fontStrikeOut() &&
        external.find("Link").charFormat().isAnchor() && external.find("First").currentList() &&
        !Markdown::tables(&external).isEmpty() && !external.find("$x^2$").isNull() && !clipboard->hasImage(),
        "independent HTML consumer receives rich text, list, table and inline LaTeX");
  auto verify = [&] {
    auto *doc=page->document();
    fprintf(stderr,"pasted:\n%s\n",qPrintable(Markdown::write(doc,true)));
    check(doc->find("标题").blockFormat().headingLevel()==1 &&
          doc->find("Bold").charFormat().fontWeight()>=QFont::Bold &&
          doc->find("Italic").charFormat().fontItalic() &&
          doc->find("Strike").charFormat().fontStrikeOut(), "heading and emphasis");
    check(doc->find("inline").charFormat().fontFixedPitch() &&
          doc->find("Link").charFormat().isAnchor() &&
          Markdown::code(doc->find("int n;").block()), "inline, link and code");
    check(doc->find("First").currentList() &&
          doc->find("First").currentList()->format().style()==QTextListFormat::ListDecimal &&
          Markdown::tables(doc).size()==1 &&
          Markdown::write(doc,true).contains("$x^2$"), "numbering, table and editable formula");
  };
  ed->load("","");
  key(Qt::Key_V);
  verify();
  key(Qt::Key_Z);
  check(page->document()->isEmpty(),"one undo removes paste");
  key(Qt::Key_Y);
  verify();
  auto *standard = new QMimeData;
  standard->setData("text/markdown",md.toUtf8());
  standard->setText("fallback");
  app.clipboard()->setMimeData(standard);
  ed->load("","");
  key(Qt::Key_V);
  verify();
  ed->load("**bold**","");
  page->selectAll();
  key(Qt::Key_X);
  check(page->document()->isEmpty(),"cut");
  ed->load("prefix ","");
  page->moveCursor(QTextCursor::End);
  key(Qt::Key_V);
  check(page->document()->find("bold").charFormat().fontWeight()>=QFont::Bold,
        "cut and paste inside paragraph");
  page->selectAll();
  page->copyPlain();
  check(!app.clipboard()->mimeData()->hasHtml() && !app.clipboard()->mimeData()->hasFormat("text/markdown"),
        "explicit plain copy");
  auto run = [&](const QString &name) {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text()==name && a->isEnabled()) {
        a->trigger();
        app.processEvents();
        return;
      }
    check(false,qPrintable(name));
  };
  ed->load("plain **Formatted** tail", "");
  page->setTextCursor(page->document()->find("ormat"));
  run("复制（保留格式）");
  ed->showSource(true);
  auto *source=ed->findChild<QMarkdownTextEdit *>();
  source->selectAll();
  QTest::keyClick(source,Qt::Key_V,Qt::ControlModifier);
  check(source->toPlainText()=="**ormat**","partial rich selection pasted as Markdown source");
  source->selectAll();
  run("粘贴为纯文本");
  check(source->toPlainText()=="ormat","source menu requests literal fallback");
  source->selectAll();
  run("粘贴（保留格式）");
  source->selectAll();
  run("复制为纯文本");
  check(!app.clipboard()->mimeData()->hasFormat("text/markdown"),"plain source menu");
  source->selectAll();
  run("复制（保留格式）");
  ed->showSource(false);
  ed->load("","");
  run("粘贴（保留格式）");
  check(page->toPlainText()=="ormat" && page->document()->begin().begin().fragment().charFormat().fontWeight()>=QFont::Bold,
        "source to rendered Markdown");
  ed->load("","");
  auto *web = new QMimeData;
  web->setHtml("<h2>Section</h2><ol><li><b style='color:red'>first</b></li><li><em>second</em></li></ol>"
               "<p><a href='https://example.org'>link</a></p><table><tr><td>cell</td></tr></table>");
  web->setText("Section\n1. first\n2. second\nlink\ncell");
  app.clipboard()->setMimeData(web);
  run("粘贴（保留格式）");
  auto *doc=page->document();
  fprintf(stderr,"external HTML imported:\n%s\n",qPrintable(Markdown::write(doc,true)));
  check(doc->find("Section").blockFormat().headingLevel()==2 &&
        doc->find("first").currentList() && doc->find("first").charFormat().fontWeight()>=QFont::Bold &&
        doc->find("first").charFormat().foreground().color()!=Qt::red &&
        doc->find("second").charFormat().fontItalic() && doc->find("link").charFormat().isAnchor() &&
         doc->find("cell").currentTable(),"HTML structure without CSS");
  // Word processors also export visually numbered paragraphs without ol/li.
  ed->load("","");
  auto *office=new QMimeData;
  office->setText("1. 甲\n2. 乙\n间隔\n• 丙");
  office->setHtml(R"(<html><body><!--StartFragment-->
    <p class=MsoListParagraph style='mso-list:l0 level1 lfo1;color:red'><![if !supportLists]><span
    style='mso-list:Ignore'>1.<span>&nbsp; </span></span><![endif]><b>甲</b></p>
    <p style='mso-list:l0 level1 lfo1'><!--[if !supportLists]--><span
    style='mso-list:Ignore'>2. </span><!--[endif]--><i>乙</i></p>
    <p>间隔</p>
    <p style='mso-list:l1 level1 lfo2'><![if !supportLists]><span
    style='mso-list:Ignore'>•&nbsp;</span><![endif]>丙</p><!--EndFragment--></body></html>)");
  app.clipboard()->setMimeData(office);
  key(Qt::Key_V);
  doc=page->document();
  const auto first=doc->find("甲"), second=doc->find("乙"), bullet=doc->find("丙");
  check(first.currentList() && first.currentList()==second.currentList() &&
        first.currentList()->format().style()==QTextListFormat::ListDecimal &&
        first.block().text()=="甲" && second.block().text()=="乙" &&
        first.charFormat().fontWeight()>=QFont::Bold && second.charFormat().fontItalic() &&
        first.charFormat().foreground().color()!=Qt::red && !doc->find("间隔").currentList() &&
        bullet.currentList() && bullet.currentList()->format().style()==QTextListFormat::ListDisc &&
        bullet.block().text()=="丙","Office HTML markers become real lists without duplicate numbering or CSS");
  ed->load("","");
  run("粘贴为纯文本");
  check(page->toPlainText()==office->text() && !page->document()->begin().textList(),
        "explicit plain paste bypasses Office HTML");
  // Qt starts a fresh paragraph for a list fragment even when the paste
  // already starts at a paragraph boundary in a nonempty document.
  for (bool web : {false, true}) {
    ed->setPureMarkdownMode(!web);
    ed->load("前文\n\n替换", {});
    page->setTextCursor(page->document()->find("替换"));
    QMimeData list;
    list.setText("1. 甲\n2. 乙");
    if (web)
      list.setHtml("<ol><li>甲</li><li>乙</li></ol>");
    page->pasteMime(&list, WritingPage::Paste::Rich);
    const auto a = page->document()->find("甲"), b = page->document()->find("乙");
    check(page->toPlainText() == "前文\n甲\n乙" && a.currentList() && a.currentList() == b.currentList() &&
          a.currentList()->itemNumber(a.block()) == 0 && a.currentList()->itemNumber(b.block()) == 1,
          "paste at paragraph start must reuse the destination line and preserve numbering");
    page->undoWithCursor();
    check(page->toPlainText() == "前文\n替换", "undo list replacement");
    page->redoWithCursor();
    check(page->toPlainText() == "前文\n甲\n乙", "redo list replacement");
  }
  ed->load("前文", {});
  page->moveCursor(QTextCursor::End);
  QTest::keyClick(page, Qt::Key_Return);
  QTest::keyClick(page, Qt::Key_Return);
  const auto prefix = page->toPlainText();
  QMimeData bullets;
  bullets.setText("- 甲\n- 乙");
  page->pasteMime(&bullets, WritingPage::Paste::Markdown);
  check(page->toPlainText() == prefix + "甲\n乙" && page->document()->find("甲").currentList(),
        "reuse empty paragraph without consuming previous blank lines");
  page->undoWithCursor();
  check(page->toPlainText() == prefix, "undo restores original empty paragraph");
  QMimeData literal;
  literal.setText("\r\n原有空行");
  page->pasteMime(&literal, WritingPage::Paste::Plain);
  check(page->toPlainText() == prefix + "\n原有空行", "plain paste keeps leading CRLF");
  for (bool intentional : {false, true}) {
    ed->load("", {});
    QMimeData web;
    web.setHtml("<div><br></div><p><b>正文</b></p>");
    web.setText(intentional ? "\n正文" : "正文");
    page->pasteMime(&web, WritingPage::Paste::Rich);
    check(page->toPlainText() == web.text() && page->document()->find("正文").charFormat().fontWeight() >= QFont::Bold,
          "respect explicit web line breaks without importing a placeholder twice");
  }
  ed->load("```txt\nreplace\n```", {});
  page->setTextCursor(page->document()->find("replace"));
  QMimeData htmlCode;
  htmlCode.setHtml("<p>A&nbsp;B<br>C</p><p>D</p>");
  page->pasteMime(&htmlCode, WritingPage::Paste::Rich);
  check(page->document()->toRawText() == QStringLiteral("A\u00a0B\u2029C\u2029D"),
        "HTML-only code paste preserves NBSP and converts browser breaks to code lines");
  for (auto mode : {WritingPage::Paste::Markdown, WritingPage::Paste::Rich}) {
    const auto original = QStringLiteral("~~~cpp\nreplace\n~~~");
    ed->load(original, {});
    page->setTextCursor(page->document()->find("replace"));
    QMimeData markdownOnly;
    markdownOnly.setData("text/markdown", "**literal**\r\n    - item");
    page->pasteMime(&markdownOnly, mode);
    const auto saved = ed->currentMarkdown();
    check(EditHistory::captureUnits(page->document()) == "**literal**\n    - item" &&
          page->document()->lastBlock().blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == "cpp",
          "Markdown-only clipboard stays literal in the existing code block");
    check(ed->stepHistory(false) && ed->currentMarkdown() == original &&
          ed->stepHistory(true) && ed->currentMarkdown() == saved, "literal code paste history");
  }
  {
    ed->load("replace", {});
    page->setTextCursor(page->document()->find("replace"));
    QMimeData web;
    web.setHtml("<html><body><!--StartFragment--><div><br></div><!--EndFragment--></body></html>");
    page->pasteMime(&web, WritingPage::Paste::Markdown);
    check(page->textCursor().selectedText() == "replace" && !ed->hasPendingEdits(),
          "empty HTML must not delete a selection");
    web.setHtml("<pre><code class='language-verilog'>module example;\n    wire clk;\nendmodule</code></pre>");
    page->pasteMime(&web, WritingPage::Paste::Markdown);
    check(!page->document()->find("wire clk;").isNull() && page->document()->find("replace").isNull() &&
          !Markdown::code(page->document()->begin()), "HTML-only program text remains prose without a fence");
    check(ed->stepHistory(false) && ed->currentMarkdown() == "replace", "undo HTML-only paste");
    page->setTextCursor(page->document()->find("replace"));
    web.setHtml("<table><tr><td>A</td><td>B</td></tr><tr><td>C</td><td>D</td></tr></table>");
    page->pasteMime(&web, WritingPage::Paste::Markdown);
    const auto *grid = page->document()->find("D").currentTable();
    check(grid && grid->rows() == 2 && grid->columns() == 2, "HTML-only table retained its grid");
  }
  // The ordinary browser clipboard offers both HTML and line-oriented
  // text. The latter has no cell owners. It must not flatten the table
  // or cause any untouched paragraph to become part of a cell.
  for (bool pure : {false,true}) {
    ed->setPureMarkdownMode(pure);
    const auto raw=QStringLiteral("Left\n\nreplace\n\nRight");
    ed->load(raw,{});
    page->setTextCursor(page->document()->find("replace"));
    QMimeData web;
    web.setText("A\tB\nC\tD");
    web.setHtml("<html><body><!--StartFragment--><div><table><thead><tr><th>A</th><th>B</th></tr>"
                "</thead><tbody><tr><td><strong>C</strong></td><td>D</td></tr></tbody></table>"
                "</div><!--EndFragment--></body></html>");
    auto grid=[&] {
      auto *doc=page->document();
      const auto tables=Markdown::tables(doc);
      check(tables.size()==1 && tables.first()->rows()==2 && tables.first()->columns()==2,
            "HTML with a TSV alternative lost its grid");
      auto *t=tables.first();
      check(t->cellAt(0,0).firstCursorPosition().block().text()=="A" &&
            t->cellAt(0,1).firstCursorPosition().block().text()=="B" &&
            t->cellAt(1,0).firstCursorPosition().block().text()=="C" &&
            t->cellAt(1,1).firstCursorPosition().block().text()=="D" &&
            t->cellAt(1,0).lastCursorPosition().charFormat().fontWeight()>=QFont::Bold,
            "imported cell contents or emphasis displaced");
    };
    page->pasteMime(&web,WritingPage::Paste::Markdown);
    app.processEvents();
    grid();
    const auto saved=ed->currentMarkdown();
    check(saved.startsWith("Left\n\n") && saved.endsWith("\n\nRight") && !saved.contains("replace"),
          "web paste wrote outside the selected paragraph");
    check(ed->stepHistory(false) && ed->currentMarkdown()==raw,"web paste undo failed");
    check(ed->stepHistory(true) && ed->currentMarkdown()==saved,"web paste redo failed");
    grid();
    ed->load(saved,{});
    grid();
    ed->load(raw,{});
    page->setTextCursor(page->document()->find("replace"));
    page->pasteMime(&web,WritingPage::Paste::Plain);
    check(Markdown::tables(page->document()).isEmpty() && page->document()->toRawText().contains("A\tB"),
          "explicit plain paste must retain the text alternative");
  }
  for (const auto &field : QStringList{"<code>\\|</code>", "<a href='https://x.org/a|b'>x</a>",
                                         "<a href='https://x.org/a|b'>[abc](de)</a>",
                                         "<br>", "<ul><li>B</li></ul>"}) {
    for (bool pure : {false,true}) {
      ed->setPureMarkdownMode(pure);
      const auto left=QStringLiteral("左 &#65; &amp; __bold__\n\n");
      const auto right=QStringLiteral("\n\n右 A &amp; **bold**");
      ed->load(left+"target"+right,{});
      page->setTextCursor(page->document()->find("target"));
      QMimeData web;
      web.setHtml("<table><tr><th>L</th><th>R</th></tr><tr><td>"+field+"</td><td>Last</td></tr></table>");
      web.setText("L\tR\n"+QTextDocumentFragment::fromHtml(field).toPlainText()+"\tLast");
      page->pasteMime(&web,WritingPage::Paste::Rich);
      app.processEvents();
      auto cell=[&] {
        const auto tables=Markdown::tables(page->document());
        check(tables.size()==1 && tables.first()->rows()==2 && tables.first()->columns()==2,
              "replacement lost the external table");
        return tables.first()->cellAt(1,0).lastCursorPosition();
      };
      for (int step=0;step<2;++step) {
        auto pos=cell();
        if (step) {
          page->setTextCursor(pos);
          QInputMethodEvent ev;
          ev.setCommitString("Z");
          QApplication::sendEvent(page,&ev);
          app.processEvents();
          check(cell().block().text().endsWith("Z"),"cell input rejected");
        }
        if (field.contains("[abc]"))
          check(cell().block().text()==(step ? "[abc](de)Z" : "[abc](de)"),
                "literal link label became a nested link");
        const auto live=page->document()->toRawText();
        const auto wire=ed->currentMarkdown();
        check(wire.startsWith(left) && wire.endsWith(right),"web replacement overwrote another paragraph");
        ed->load(wire,{});
        check(page->document()->toRawText()==live,"table replacement failed to round trip");
        if (!step && field.startsWith("<a "))
          check(cell().charFormat().anchorHref()=="https://x.org/a|b","link in table changed target");
      }
    }
  }
  ed->setPureMarkdownMode(true);
  const auto from=root.filePath("from"),to=root.filePath("to");
  check(QDir().mkpath(from+"/assets") && QDir().mkpath(to),"asset roots");
  QImage original(19,11,QImage::Format_RGB32);
  original.fill(Qt::green);
  check(original.save(from+"/assets/green.png"),"fixture PNG");
  ed->setAssetDirectory(from);
  {
    QImage second(13,17,QImage::Format_RGB32);
    second.fill(Qt::blue);
    check(second.save(from+"/assets/blue.png"),"second fixture PNG");
    const QString body = "前 $a<b$ ![甲](assets/green.png) 中 $z$ ![乙](assets/blue.png) 后";
    ed->load(body, {});
    page->selectAll();
    page->copyRich();
    const auto *data = app.clipboard()->mimeData();
    const auto urls = data->urls();
    check(urls.size() == 3 && data->hasFormat("application/x-guidance-rich") &&
          data->html().count("data:image/png;base64,") == 2 &&
          data->text().contains("$a<b$") && data->text().contains("$z$"),
          "multiple images should be separate from TeX in the text and HTML formats");
    const auto preview=QImage::fromData(data->data("image/png"));
    check(data->hasImage() && !preview.isNull() &&
          preview.pixelColor(preview.width()/2,preview.height()/4)==QColor(Qt::green) &&
          preview.pixelColor(preview.width()/2,preview.height()-1)==QColor(Qt::blue),
          "an image-only reader must see both images in order");
    check(QImage(urls.at(0).toLocalFile()).convertToFormat(original.format()) == original &&
          QImage(urls.at(1).toLocalFile()).convertToFormat(second.format()) == second,
          "clipboard file order and pixels");
    QFile note(urls.last().toLocalFile());
    check(note.open(QIODevice::ReadOnly), "missing portable clipboard document");
    const auto content = QString::fromUtf8(note.readAll());
    note.close();
    check(content.contains("$a<b$") && content.contains("$z$") && !content.contains("assets/") &&
          content.contains("image-1.png") && content.contains("image-2.png") &&
          content.indexOf("image-1.png") < content.indexOf("$z$") &&
          content.indexOf("$z$") < content.indexOf("image-2.png"), "attachment references and order");
    check(ed->currentMarkdown() == body, "copy edited source");
    ed->load("", {});
    page->pasteRich();
    const auto roundTrip = Markdown::write(page->document(), true);
    check(roundTrip.contains("$a<b$") && roundTrip.contains("$z$") &&
          roundTrip.count("![") == 2, "native paste lost pictures or editable formulas");
    app.clipboard()->clear();
    check(!QFileInfo::exists(urls.first().toLocalFile()), "clipboard temp files outlived their owner");
  }
  {
    const auto paragraph=QStringLiteral("outer paragraphs ").repeated(120)+"\n\n";
    const auto large=paragraph.repeated(35)+"![a](assets/green.png)\n\n"+paragraph.repeated(35)+
                     "![b](assets/blue.png)\n\nend";
    ed->load(large,{});
    page->selectAll();
    key(Qt::Key_C);
    const auto *mime=app.clipboard()->mimeData();
    const auto bitmap=QImage::fromData(mime->data("image/png"));
    check(mime->text().endsWith("end") && mime->html().count("data:image/png;base64,")==2 &&
          mime->urls().size()==3 && !bitmap.isNull() &&
          bitmap.pixelColor(bitmap.width()/2,bitmap.height()/4)==QColor(Qt::green) &&
          bitmap.pixelColor(bitmap.width()/2,bitmap.height()*3/4)==QColor(Qt::blue),
          "offscreen images must survive both file and raster clipboard formats");
    check(ed->currentMarkdown()==large,"copy modified a large selection");
  }
  ed->load("**green** ![pixel](assets/green.png) $x+1$","");
  page->selectAll();
  key(Qt::Key_C);
  ed->setAssetDirectory(to);
  ed->load("","");
  key(Qt::Key_V);
  const auto pasted=Markdown::write(page->document(),true);
  const auto copied=QRegularExpression("assets/[a-z0-9]+\\.png").match(pasted).captured();
  check(!copied.isEmpty() && QImage(to+"/"+copied).convertToFormat(original.format())==original &&
        pasted.contains("**green**") && pasted.contains("$x+1$"),"cross-document asset, formula and emphasis");
  check(QFile::remove(from+"/assets/green.png") && QFile::remove(to+"/"+copied),"discard draft assets");
  ed->load("","");
  key(Qt::Key_V);
  const auto restored=Markdown::write(page->document(),true);
  check(restored.contains("$x+1$") && restored.contains("**green**") && restored.contains(copied) &&
        QImage(to+"/"+copied).convertToFormat(original.format())==original,
        "clipboard survives removal of source draft without flattening formula");
  ed->load("```bash\ncmake -S . -B build\n```\n\n```sh\necho \"$HOME\"\n```\n\n"
           "```zsh\ngit status\n```\n\n```rust\nfn main() {}\n```\n\n"
           "```cmake\nadd_executable(app main.cpp)\n```", "");
  for (auto word : {"cmake","echo","git","fn","add_executable"}) {
    const auto hit=page->document()->find(word);
    check(!hit.isNull() && Markdown::code(hit.block()) &&
          hit.charFormat().hasProperty(QTextFormat::ForegroundBrush),word);
  }
  ed->showSource(true);
  app.processEvents();
  for (auto word : {"cmake","echo","git","fn","add_executable"}) {
    bool colored=false;
    for(auto b=source->document()->begin();b.isValid();b=b.next())
      if(b.text().startsWith(word))
        for(const auto &r:b.layout()->formats())
          if(r.start==0 && r.format.hasProperty(QTextFormat::ForegroundBrush))
            colored=true;
    check(colored,word);
  }
  return 0;
}
} // namespace markdown_clipboard_probe
