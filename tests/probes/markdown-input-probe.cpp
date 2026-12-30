#include "document/markdown.h"
#include "document/document.h"
#include "document/formula.h"

namespace markdown_input_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  int failures = 0;
  auto check = [&](bool ok, const char *reason) {
    if (ok) return;
    qWarning() << "Markdown input" << reason << doc.toRawText();
    ++failures;
  };

  // Check the original input directly. Writing the document first could
  // protect a token which was unprotected in the user's source.
  for (const auto &name : QStringList{"span","ruby","b","a"}) {
    const auto broken="</"+name+"><"+name+">orphan";
    const auto last="suffix</"+name+">";
    const auto text=broken+"\n# Heading\n\n**safe**\n\n"+last;
    const auto ranges=Markdown::SourceLines::damaged(text);
    check(ranges.size()==2 && ranges.first().end==broken.size() &&
          ranges.last().first==text.size()-last.size(),"dangling inline tag poisoned independent paragraphs");
  }
  // A deeply indented run is literal even when the Markdown library
  // accepts looser fences. It must not absorb later error diagnostics.
  for (const auto &indent : QStringList{"    ", "\t", " \t", ">     ", "- item\n\t  "}) {
    for (const auto &marker : QStringList{"```cpp", "~~~~text"}) {
      const auto text=indent+marker+"\n\n$broken\n\n**after**";
      const auto rows=Markdown::SourceLines::damaged(text);
      check(rows.size()==1 && text.mid(rows[0].first,rows[0].end-rows[0].first)=="$broken",
            "literal fence muted diagnostics in the next paragraph");
      Markdown::read(&doc,text);
      check(Markdown::sourceLine(doc.find("$broken").block()) &&
            doc.find("after").charFormat().fontWeight()>=QFont::Bold,
            "literal fence changed the ownership of following rows");
    }
  }
  for (const auto &error : QStringList{"$x", "[unfinished", "`", "**open", "<span>",
                                      "<span style='color:rgb(1,2'>oops</span>"}) {
    for (int row = 0; row < 2; ++row) {
      QStringList lines{"| Left | **right** |","|:---|---:|","| body | [link](file.md) |",
                        "| next | `x|y` |"};
      lines[row ? 2 : 0]="| "+error+" | **right** |";
      const auto input=lines.join('\n')+"\n\n**tail**";
      const auto ranges=Markdown::SourceLines::damaged(input);
      check(ranges.size()==1 && ranges.first().cell &&
            input.mid(ranges.first().first,ranges.first().end-ranges.first().first)==error,
            "one broken field owns neither a pipe nor a neighbouring field");
      Markdown::read(&doc,input);
      const auto tables=Markdown::tables(&doc);
      check(tables.size()==1 && tables[0]->rows()==3 && tables[0]->columns()==2,
            "a repair token must not end a table");
      if (tables.size()!=1 || tables[0]->rows()!=3 || tables[0]->columns()!=2) continue;
      const auto grid=tables.first();
      const auto field=grid->cellAt(row,0).firstCursorPosition().block();
      check(Markdown::sourceLine(field) && field.text()==error &&
            grid->cellAt(row,1).lastCursorPosition().charFormat().fontWeight()>=QFont::Bold &&
            grid->cellAt(2,1).firstCursorPosition().block().text()=="x|y" &&
            doc.find("tail").charFormat().fontWeight()>=QFont::Bold, "field isolation and literal spelling");
      const auto saved=Markdown::write(&doc);
      check(saved.contains(error) && Markdown::SourceLines::damaged(saved).size()==1,
            "table export styled a repair field or lost its spelling");
    }
  }
  for (const auto &cells : QStringList{"<span>left | right</span>", "**left | right**", "[left | right](url)"}) {
    const auto text="| A | B |\n|---|---|\n| "+cells+" |";
    Markdown::read(&doc,text);
    check(Markdown::tables(&doc).size()==1 && !Markdown::SourceLines::damaged(text).isEmpty(),
          "unclosed markup matched across a cell boundary");
  }
  // Literal code owns the entire cell before Markdown damage, even for
  // incomplete C++ and even when the following field itself needs repair.
  for (const bool open : {false,true}) {
    const QString header=open ? "A | B\n--- | ---\n" : "| A | B |\n|---|---|\n";
    const QString body="<pre><code class=\"language-cpp\">int *p;&#10;arr[</code></pre>";
    auto source=header+(open ? "" : "| ")+body+" | **unfinished"+(open ? "" : " |");
    for (int pass=0;pass<2;++pass) {
      const auto damaged=Markdown::SourceLines::damaged(source);
      check(damaged.size()==1 && damaged[0].cell &&
            source.mid(damaged[0].first,damaged[0].end-damaged[0].first)=="**unfinished",
            "code cell opened Markdown or hid its neighbour");
      Markdown::read(&doc,source);
      const auto first=doc.find("int *p;"),second=doc.find("arr[");
      check(first.currentTable() && first.currentTable()==second.currentTable() &&
            Markdown::sameCodeBlock(first.block(),second.block()) &&
            first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)=="cpp",
            "native code field changed into a repair field");
      source=Markdown::write(&doc);
    }
  }
  for (int n=0;n<6;++n) {
    const QString field="left"+QString(n,u'\\')+"&#x2029;right";
    const auto parts=SourceFormat::cellParagraphs(field);
    check(parts.size()==(n%2 ? 1 : 2) && parts.first().first==0 &&
          parts.last().second==field.size(),"quoted paragraph marker split the wrong cell");
  }
  for (const auto &ticks : QStringList{"`","``"}) {
    const auto payload=ticks+"a&#x2029;b"+ticks;
    const auto source="|A|B|\n|---|---|\n|"+payload+"|ok|";
    check(SourceFormat::cellParagraphs(payload).size()==1 &&
          Markdown::SourceLines::damaged(source).isEmpty(),"code entity became a paragraph");
    Markdown::read(&doc,source);
    check(doc.find("a&#x2029;b").charFormat().fontFixedPitch(),"literal entity lost its inline code owner");
  }
  {
    const auto raw=QStringLiteral("|A|B|\n|---|---|\n|**unfinished&#x2029;**ok**|right|");
    const auto repairs=Markdown::SourceLines::damaged(raw);
    check(repairs.size()==1 && raw.mid(repairs[0].first,repairs[0].end-repairs[0].first)=="**unfinished",
          "one damaged paragraph consumed another in the same cell");
    Markdown::read(&doc,raw);
    const auto bad=doc.find("**unfinished"),good=doc.find("ok");
    check(bad.currentTable() && bad.currentTable()==good.currentTable() && Markdown::sourceLine(bad.block()) &&
          !Markdown::sourceLine(good.block()) && good.charFormat().fontWeight()>=QFont::Bold,
          "repair crossed a cell paragraph boundary");
  }
  for (const auto &valid : QStringList{"**hello\nworld**","[hello\nworld](index.md)",
                                       "`hello\nworld`","<span style='color:red'>hello\nworld</span>",
                                       "[hello][id]\n\n[id]:\n  index.md\n  \"Title\""}) {
    check(Markdown::SourceLines::damaged(valid).isEmpty(),"paired continuation misclassified as a repair row");
  }
  Markdown::read(&doc,"[hello][id]\n\n[id]:\n   index.md\n   \"Title\"");
  check(doc.find("hello").charFormat().anchorHref()=="index.md" &&
        doc.find("hello").charFormat().toolTip()=="Title","parser-only markers in a link definition");
  for (const auto &text : QStringList{"<span\n style='color:red'>visible</span>",
                                     "<span style='color:red;\n font-size:12pt'>visible</span>"}) {
    Markdown::read(&doc,text);
    check(doc.toPlainText()=="visible" && !Markdown::sourceLine(doc.begin()),
          "a newline within a closed HTML attribute created a repair row");
  }
  for (const auto &text : QStringList{"[title\npart][id]\n\n[id]: link.md",
                       "[cap](index.md \"title <b>\")",
                       "`a\n<span> $x$`", "<span>**a\nb**</span>",
                       "[link][id]\n\n[id]:\n file.md\n \"a <b> $x$ b\""}) {
    check(Markdown::SourceLines::damaged(text).isEmpty(),"literal or matched syntax crossed a scope");
  }
  for (const auto &text : QStringList{"<span>first\nlast</span> $oops",
                                      "**first\nlast** $oops","$$x\ny$$ $oops"}) {
    const auto regions=Markdown::SourceLines::damaged(text+"\n\n**unrelated**");
    check(regions.size()==2 && regions[0].first==0 && regions[1].end==text.size(),
          "one damaged endpoint must not leave its peer live or cross a paragraph break");
  }
  Markdown::read(&doc,"**hello\nworld**\noops **fail");
  check(doc.find("hello").charFormat().fontWeight()>=QFont::Bold &&
        doc.find("world").charFormat().fontWeight()>=QFont::Bold &&
        Markdown::sourceLine(doc.lastBlock()),"unrelated E broke a complete inline span");
  for (const auto &partial : QStringList{"[", "正文 [链接", "![图", "[标题](", "**", "__", "~~"}) {
    const auto raw = partial+"\n**下行**";
    Markdown::read(&doc,raw);
    check(Markdown::sourceLine(doc.begin()) && doc.begin().text()==partial &&
          doc.lastBlock().text()=="下行" && !Markdown::sourceLine(doc.lastBlock()) &&
          Markdown::write(&doc)==raw, "an incomplete opener must stay on its own row");
  }
  for (const auto &valid : QStringList{"[文本]", "[a [b] c]", "[文档](index.md)", "\\*\\*",
                                       "a__b", "a * b", "~~~\n[\n~~~", "`[`", "---", "***"})
    check(Markdown::SourceLines::damaged(valid).isEmpty(), "complete or literal punctuation misclassified");
  for (const auto &middle : QStringList{"<2>","< 5","<中>","<>","<2 + 3>"}) {
    const auto original="fd\n"+middle+"\nggg";
    Markdown::read(&doc,original);
    check(doc.toPlainText()==original && doc.blockCount()==3 &&
          Markdown::write(&doc)==original,"literal comparisons preserve hard breaks on both sides");
  }
  for (const auto &broken : QStringList{"<span style=\"color:red>value</span>",
          "<p style='line-height:calc(1 + 3'>open</p>","<style>p { color:blue; </style>",
          "<style>p { color:/* open; }</style>", "<style>p { content:'open; }</style>",
          "<style>p { color:blue; }", "<style>\np {color: blue;\n</style>"}) {
    const auto original="**before**\n"+broken+"\n**after**";
    Markdown::read(&doc,original);
    check(doc.toPlainText()=="before\n"+broken+"\nafter" &&
          Markdown::sourceLine(doc.begin().next()) && !Markdown::sourceLine(doc.lastBlock()) &&
          doc.find("after").charFormat().fontWeight()>=QFont::Bold && Markdown::write(&doc)==original,
          "damaged CSS must stay literal without swallowing subsequent markup");
  }
  for (const auto &valid : QStringList{"<span style=\"color:rgb(0,0,0)\">ok</span>",
          "<style>\np { content:'}'; /* [ */ color:var(--x, rgb(1,2,3)); }\n</style>",
          "`<style>p {`", "~~~css\nbody { color: var(\n~~~", "$a_{i}$"})
    check(Markdown::SourceLines::damaged(valid).isEmpty(),"balanced or opaque CSS reported as broken");
  // Vary both delimiters and run lengths, including a tempting but
  // insufficient closer. The same bytes inside a completed fence are
  // opaque even when they contain another incomplete construct.
  for (const auto marker : {u'`',u'~'}) {
    for (int length = 3; length <= 9; ++length) {
      const auto open = QString(length,marker) + "md";
      for (int extra : {-1,0,2}) {
        const auto close = QString(length+extra,marker);
        const auto raw = open+"\n$broken\n"+close+"\n\n**tail**";
        Markdown::read(&doc,raw);
        const auto first=doc.begin();
        check(doc.find("tail").charFormat().fontWeight()>=QFont::Bold &&
              (extra<0 ? Markdown::sourceLine(first) && first.text()==open &&
                         Markdown::sourceLine(first.next()) && first.next().text()=="$broken"
                       : Markdown::code(first) && first.text()=="$broken" &&
                         !Markdown::sourceLine(first)), "fence width or opener corrupted the following paragraph");
      }
    }
  }
  Markdown::read(&doc, "&CounterClockwiseContourIntegral; &NotEqualTilde; &Afr; &#x1F680; &#65279; &nbsp;");
  check(doc.toRawText() == QStringLiteral("\u2233 \u2242\u0338 \U0001d504 \U0001f680 \ufeff \u00a0"),
        "full HTML names, combining marks, supplementary characters and spaces");
  Markdown::read(&doc, "&Amp; &madeUp; &#0; &#xD800; &#1114112; &#x0x41; &amp;copy; \\&amp; `&copy;`");
  check(doc.toRawText() == "&Amp; &madeUp; &#0; &#xD800; &#1114112; &#x0x41; &copy; &amp; &copy;",
        "invalid, escaped and verbatim entities remain literal");

  Markdown::read(&doc, "![](empty.png)![a&amp;b](label.png \"caption\")");
  const bool twoImages = doc.toRawText() == QString(2, QChar::ObjectReplacementCharacter);
  check(twoImages, "one object per image");
  if (twoImages) {
    QTextCursor image(&doc);
    image.setPosition(1);
    const auto first = image.charFormat();
    check(first.isImageFormat() && first.toImageFormat().name() == "empty.png" &&
          first.stringProperty(QTextFormat::ImageAltText).isEmpty(), "empty image label");
    image.setPosition(2);
    const auto second = image.charFormat();
    check(second.isImageFormat() && second.toImageFormat().name() == "label.png" &&
          second.stringProperty(QTextFormat::ImageAltText) == "a&b" &&
          second.stringProperty(QTextFormat::ImageTitle) == "caption", "image label spans and title");
  }

  for (const auto &linked : {QStringLiteral("[![图](a.png)](doc.md)"),
                             QStringLiteral("<a href=\"doc.md\"><img src=\"a.png\" /></a>")}) {
    Markdown::read(&doc, linked);
    for (int pass = 0; pass < 2; ++pass) {
      const auto f = doc.begin().begin().fragment().charFormat();
      check(f.isImageFormat() && f.toImageFormat().name() == "a.png" && f.anchorHref() == "doc.md",
            "link covers an image, including after serialization");
      if (!pass) Markdown::read(&doc, Markdown::write(&doc));
    }
  }
  for (const auto &nested : QStringList{"> <img src=\"plot.png\">","> ![figure](plot.png)"}) {
    Markdown::read(&doc,nested);
    check(doc.begin().blockFormat().intProperty(QTextFormat::BlockQuoteLevel)==1 &&
          doc.begin().begin().fragment().charFormat().isImageFormat(),
          "the outer quote must survive insertion of the first object");
  }
  {
    QString text="[$x$](doc.md)";
    for (int pass=0;pass<2;++pass) {
      Formula::readMarkdown(&doc,text,[](const QString &tex,bool display,double) {
        QTextImageFormat object;
        object.setName("fixture");
        object.setProperty(FormulaMeta::Source,tex);
        object.setProperty(FormulaMeta::Display,display);
        return object;
      },{},Formula::ReadMode::Metadata);
      const auto label=doc.begin().begin().fragment().charFormat();
      check(FormulaMeta::isFormula(label) && label.anchorHref()=="doc.md",
            "formula replaced the outer link");
      text=Markdown::write(&doc);
    }
  }
  Markdown::read(&doc, "甲\n\n<!-- comment -->\n\n乙");
  check(doc.blockCount() == 2 && doc.lastBlock().text() == "乙", "comment creates no extra paragraph");
  Markdown::read(&doc, "<span style=\"font-weight:BOLD;color:rgb(10,20,30);letter-spacing:3px;word-spacing:5px\">"
                       "甲<b>乙</b>丙</span>丁");
  const auto nested = doc.find("乙").charFormat();
  check(nested.fontLetterSpacing() == 3 && nested.fontWordSpacing() == 5 &&
        nested.foreground().color() == QColor(10,20,30) && doc.find("甲").charFormat().fontWeight() >= QFont::Bold &&
        doc.find("丁").charFormat().fontLetterSpacing() == 0, "nested CSS does not leak into adjacent text");

  Markdown::read(&doc, "[甲<span style=\"color:#ab3456\">乙<b>丙</b></span>丁](note.md \"标题\")尾");
  check(doc.toRawText() == "甲乙丙丁尾", "styled link text");
  for (const auto &letter : QStringList{"甲", "乙", "丙", "丁"}) {
    const auto f = doc.find(letter).charFormat();
    check(f.isAnchor() && f.anchorHref() == "note.md" && f.toolTip() == "标题",
          "link target and title cover every style run");
    check((f.foreground().color() == QColor("#ab3456")) == (letter == "乙" || letter == "丙") &&
          (f.fontWeight() >= QFont::Bold) == (letter == "丙"), "nested link style boundaries");
  }
  check(!doc.find("尾").charFormat().isAnchor(), "link ends at closing bracket");

  Markdown::read(&doc, "<ruby>甲<rt>a  &Afr;&amp;lt;&unknown; &amp&amp;</rt>乙<rt><b>b</b>&amp;c</rt></ruby>");
  check(doc.toRawText() == "甲乙" && doc.find("甲").charFormat().stringProperty(Ruby::Reading) ==
        QStringLiteral("a  \U0001d504&lt;&unknown; &amp&") &&
        doc.find("乙").charFormat().stringProperty(Ruby::Reading) == "b&c",
        "plain readings decode once, nested readings still parse inline markup");

  Markdown::read(&doc, "- first\n- \n- \n- last");
  const auto *list = doc.begin().textList();
  check(doc.blockCount() == 4 && list && list->count() == 4 &&
        list->item(1).text().isEmpty() && list->item(2).text().isEmpty() &&
        doc.toPlainText() == "first\n\n\nlast", "two adjacent empty list items");

  for (const auto &prefix : QStringList{"- 父\n\t- ", "1.  列表\n\n    ", "> 1.  列表\n> \n>     "}) {
    Markdown::read(&doc, prefix + "前**（甲）**后");
    check(doc.lastBlock().text() == "前（甲）后" &&
          doc.find("甲").charFormat().fontWeight() >= QFont::Bold, "CJK emphasis in indented list prose");
  }
  for (const auto &prefix : QStringList{"", "1.  列表\n\n    "}) {
    Markdown::read(&doc, prefix + "    前**（甲）**后");
    check(Markdown::bodyLine(doc.lastBlock()) && doc.lastBlock().text() == "    前（甲）后" &&
          doc.find("甲").charFormat().fontWeight() >= QFont::Bold,
          "extra indentation preserves prose and inline emphasis");
  }
  for (const auto &literal : QStringList{"~~~text\n前**（甲）**后\n~~~", "- ~~~md\n  前**（甲）**后\n  ~~~"}) {
    Markdown::read(&doc, literal);
    check(Markdown::code(doc.lastBlock()) && doc.lastBlock().text() == "前**（甲）**后",
          "inline boundary hints never enter code");
  }
  Markdown::read(&doc, "~~~text\n    ~~~\n**literal**\n~~~");
  check(doc.blockCount() == 2 && Markdown::code(doc.lastBlock()) &&
        doc.toPlainText() == "    ~~~\n**literal**", "deeply indented marker remains fence payload");
  for (const auto &delimiter : {QString(3, '~'), QString(3, QChar(96))}) {
    for (const auto &indent : QStringList{"    ", "\t", " \t", "   \t  "}) {
      const auto deep = indent + delimiter + "text\n" + indent + "plain\n" + indent + delimiter;
      Markdown::read(&doc, deep);
      check(doc.toPlainText() == deep && Markdown::bodyLine(doc.begin()) && Markdown::bodyLine(doc.lastBlock()),
            "a delimiter indented beyond the fence grammar is ordinary text");
    }
    const auto nested = "> 1.  parent\n> \n>     " + delimiter + "text\n>     first\n>         " +
                        delimiter + "\n>     last\n>     " + delimiter;
    Markdown::read(&doc, nested);
    check(doc.blockCount() == 4 && doc.begin().next().next().text() == "    " + delimiter &&
          Markdown::code(doc.lastBlock()) && doc.lastBlock().text() == "last",
          "quote and list columns are removed before identifying the closing fence");
    auto child = "- parent\n  - " + delimiter + "text\n    first\n        " + delimiter +
                 "\n    last\n    " + delimiter;
    for (int pass = 0; pass < 2; ++pass) {
      Markdown::read(&doc, child);
      check(doc.blockCount() == 4 && doc.begin().next().next().text() == "    " + delimiter &&
            Markdown::code(doc.lastBlock()) && doc.lastBlock().text() == "last",
            "a tab spanning parent and child columns preserves the child fence");
      child = Markdown::write(&doc, true);
    }
  }

  const auto plain = QStringLiteral("module top (\n    input  wire [3:0] D,\n    input  wire       WE_n\n);"
                                    "\n\n    always @ * begin\n        if (!WE_n)\n            regs[WA] <= D;"
                                    "\n    end\n\nendmodule");
  for (bool pure : {false, true}) {
    auto source = plain;
    for (int pass = 0; pass < 2; ++pass) {
      Markdown::read(&doc, source);
      auto block = doc.begin();
      for (const auto &line : plain.split('\n', Qt::SkipEmptyParts)) {
        check(Markdown::bodyLine(block) && block.text() == line, "unfenced lines keep text and indentation");
        for (auto it = block.begin(); !it.atEnd(); ++it) {
          const auto f = it.fragment().charFormat();
          check(!f.fontItalic() && !f.fontUnderline() && !f.isAnchor() && !f.fontFixedPitch(),
                "literal punctuation did not introduce markup");
        }
        block = block.next();
      }
      check(!block.isValid(), "no extra paragraph after ordinary text");
      source = Markdown::write(&doc, pure);
    }
  }

  Markdown::read(&doc, "| A | | | D |\n|---|---|---|---|\n| 1 | | | &#32;x&#32; |\n"
                       "| 2 | | | **&NotEqualTilde;&#x1F680;&#32;** |");
  const auto grids = Markdown::tables(&doc);
  const auto *grid = grids.value(0);
  const bool rectangle = grids.size() == 1 && grid->rows() == 3 && grid->columns() == 4;
  check(rectangle, "table dimensions");
  if (rectangle) {
    for (int row = 0; row < 3; ++row) {
      for (int col : {1, 2}) {
        const auto cell = grid->cellAt(row, col);
        check(cell.row() == row && cell.column() == col && cell.columnSpan() == 1 &&
              cell.rowSpan() == 1 && cell.firstPosition() == cell.lastPosition(), "distinct empty cells");
      }
    }
    check(grid->cellAt(1, 3).firstCursorPosition().block().text() == " x ", "cell edge spaces");
    const auto styled = grid->cellAt(2, 3).lastCursorPosition();
    check(styled.block().text() == QStringLiteral("\u2242\u0338\U0001f680 ") &&
          styled.charFormat().fontWeight() >= QFont::Bold, "styled cell entities");
  }

  // A full export follows the normal exclusion of emphasis edge spaces.
  // Reading the original spelling must still give the space its authored style.
  Markdown::read(&doc, "a**&#32;**b");
  QTextCursor space(&doc);
  space.setPosition(2);
  check(doc.toRawText() == "a b" && space.charFormat().fontWeight() >= QFont::Bold &&
        Markdown::write(&doc) == "a b" && space.charFormat().fontWeight() >= QFont::Bold,
        "reading a styled space and exporting it leaves the document intact");
  QString tasks = "| A | B | C |\n|---|---|---|\n| [x] | - [ ] 待办 | &#91;x&#93; |\n"
                  "| &lbrack;x&rbrack; | \\[x] | a**&#65;**b |";
  for (int pass = 0; pass < 2; ++pass) {
    Markdown::read(&doc, tasks);
    const auto *table = Markdown::tables(&doc).value(0);
    if (!table || table->rows() != 3 || table->columns() != 3) return 2;
    auto block = [&](int r, int c) { return table->cellAt(r, c).firstCursorPosition().block(); };
    using Marker = QTextBlockFormat::MarkerType;
    check(block(1, 0).blockFormat().marker() == Marker::Checked && block(1, 0).text().isEmpty() &&
          block(1, 1).blockFormat().marker() == Marker::Unchecked && block(1, 1).text() == "待办",
          "only original task prefixes produce markers");
    for (const auto &literal : {block(1, 2), block(2, 0), block(2, 1)})
      check(!literal.textList() && literal.text() == "[x]", "escaped checkbox is literal text");
    const auto letters = block(2, 2);
    QTextCursor middle(letters);
    middle.setPosition(letters.position() + 2);
    check(letters.text() == "aAb" && middle.charFormat().fontWeight() >= QFont::Bold,
          "an emphasized entity between words retains its style");
    tasks = Markdown::write(&doc);
  }

  Markdown::read(&doc, QStringLiteral("A\n\u200b\nB\n\n\nC"));
  check(doc.blockCount() == 5 && doc.toPlainText() == QStringLiteral("A\n\u200b\nB\n\nC"),
        "a literal zero-width space is distinct from a blank paragraph");
  Markdown::read(&doc, "```cpp\n```");
  check(doc.blockCount() == 1 && doc.begin().text().isEmpty() && Markdown::code(doc.begin()) &&
        doc.begin().blockFormat().stringProperty(QTextFormat::BlockCodeLanguage) == "cpp",
        "empty fenced code block retains its language");
  // A tab used to indent the Markdown container is structural. Every
  // tab in the code, even on a whitespace-only line, belongs to the text.
  struct Fence { QString open, indent; };
  const Fence fences[] = {{"", ""}, {"  ", "  "}, {"- ", "  "}, {"> - ", ">   "}, {"- > ", "  > "},
                          {"1.  item\n\n    ", "    "}, {"> 1.  item\n> \n>     ", ">     "},
                          {"1.  item\n\t- ", "\t  "}};
  const QStringList body{"\talpha  * \\_ \\*  ", " \t \tbeta", "\t", "", "\t\tgamma\tend",
                         "<ruby>甲<rt>jia</rt></ruby>"};
  for (const auto &f : fences) {
    auto input = f.open + "~~~text\n";
    for (const auto &line : body) input += f.indent + line + '\n';
    input += f.indent + "~~~\t";
    for (int pass = 0; pass < 2; ++pass) {
      Markdown::read(&doc, input);
      QStringList lines;
      for (auto b = doc.begin(); b.isValid(); b = b.next())
        if (Markdown::code(b)) lines.append(b.text());
      check(lines == body, "fence indentation changed payload tabs or swallowed the closer");
      input = Markdown::write(&doc, true);
    }
  }
  const QString snippet = "\tif (a * b) {\n\t\tvalue = A_1;  \n\t}";
  for (int n = 0; n <= 4; ++n) {
    const auto expected = snippet + QString(qMax(0, n - 1), '\n');
    auto text = RawCode::fenced(snippet + QStringLiteral("\r\n").repeated(n), "cpp");
    for (int pass = 0; pass < 2; ++pass) {
      Markdown::read(&doc, text);
      check(doc.toPlainText() == expected && Markdown::code(doc.lastBlock()),
            "only the last line terminator belongs to the closer");
      text = Markdown::write(&doc);
    }
  }
  for (const auto &payload : QStringList{"a|b", "a\\|b", "a||b", "`x|y`"}) {
    const auto marker = payload.startsWith('`') ? QStringLiteral("`` ") : QStringLiteral("`");
    auto spelling = "| A | B | C |\n|---|---|---|\n| L | " + marker + payload +
                    marker.trimmed().rightJustified(marker.size(), ' ') + " | R |";
    for (int pass=0; pass<3; ++pass) {
      Markdown::read(&doc, spelling);
      const auto *grid = Markdown::tables(&doc).value(0);
      if (!grid || grid->columns()!=3 || grid->rows()!=2) return 3;
      const auto middle = grid->cellAt(1, 1).lastCursorPosition();
      check(middle.block().text() == payload && middle.charFormat().fontFixedPitch() &&
            grid->cellAt(1, 2).firstCursorPosition().block().text() == "R", "literal pipe in inline code");
      spelling = Markdown::write(&doc);
    }
  }
  for (const auto &marker : QStringList{"```", "~~~"}) {
    const auto md = "```cpp\na\naa\n```\n\n" + marker + "cpp\nb\nbb\n" + marker + "\n\n";
    Markdown::read(&doc, md);
    auto separate = [](const QTextDocument &d) {
      const auto a = d.begin(), b = d.lastBlock();
      return d.blockCount()==4 && Markdown::sameCodeBlock(a, a.next()) &&
             Markdown::sameCodeBlock(b.previous(), b) && !Markdown::sameCodeBlock(a.next(), b.previous());
    };
    check(separate(doc) && Markdown::write(&doc)==md, "two explicit fences with identical language");
    QTextDocument copy;
    check(RichDocument::read(&copy, RichDocument::write(&doc)) && separate(copy),
          "native clipboard preserves separate openers");
  }
  // A parser line terminator outside of HTML is structural. A run of
  // visible spaces next to an empty anchor belongs to the document.
  for (const auto &html : QStringList{"<a id=\"x\"></a>", "<pre><code>x</code></pre>"}) {
    const auto source = "    ~~~text\n    " + html + "\n    y\n    ~~~";
    Markdown::read(&doc, source);
    const auto text = doc.toRawText();
    const auto line = doc.begin().next();
    check(line.text() == (html.startsWith("<a") ? "    " : "x") && !Markdown::code(line),
          "HTML block boundary changed text");
    for (bool pure : {false, true}) {
      QTextDocument again;
      const auto saved = Markdown::write(&doc, pure);
      Markdown::read(&again, saved);
      check(again.toRawText() == text && Markdown::write(&again, pure) == saved,
            "blank text in ordinary Markdown must round-trip");
    }
  }
  for (const auto &marker : QStringList{"~~~","```"}) {
    for (const auto &padding : QStringList{"\t  ","      "}) {
      const auto raw = "- "+marker+"cpp\n"+padding+marker+"\n  after\n  "+marker+"\n\n**ok**";
      Markdown::read(&doc,raw);
      const auto first=doc.begin(), second=first.next();
      check(first.text()=="    "+marker && Markdown::code(first) &&
            second.text()=="after" && Markdown::code(second) && second.next()==doc.lastBlock() &&
            doc.find("ok").charFormat().fontWeight()>=QFont::Bold,
            "a partially consumed list tab still indents a literal fence");
    }
    for (const auto &text : QStringList{"after","**after**","[after](file.md)"}) {
      Markdown::read(&doc,"- "+marker+"cpp\n  x\n  "+marker+"\n  "+text);
      const auto first=doc.begin(), last=doc.lastBlock();
      check(first.text()=="x" && Markdown::code(first) && last.text()=="after" &&
            !Markdown::verbatim(last) && !doc.find("after").charFormat().fontFixedPitch() &&
            last.blockFormat().indent()==1 && !last.textList(),
            "a tight list continuation must not write back into the closed code owner");
    }
  }
  return failures ? 1 : 0;
}
} // namespace markdown_input_probe
