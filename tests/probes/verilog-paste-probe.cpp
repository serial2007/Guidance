#include "tests/probe.h"
#include <iostream>
#include <QtTest/QTest>

namespace verilog_paste_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
int run(int argc,char**argv){
 QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 auto prose = [](QTextDocument *doc) {
   for (auto b=doc->begin(); b.isValid(); b=b.next())
     req(!Markdown::code(b), "program text without a fence must remain prose");
   const auto saved = Markdown::write(doc);
   req(!saved.contains("```") && !saved.contains("~~~"), "export invented a code fence");
 };
 const QString program = QStringLiteral(R"v(module cd74hc670 (
    input  wire [3:0] D,
    input  wire [1:0] WA,
    input  wire [1:0] RA,
    input  wire       WE_n,
    input  wire       RE_n,
    output wire [3:0] Q
);

    reg [3:0] regs [0:3];

    always @ * begin
        if (!WE_n)
            regs[WA] <= D;
    end

    assign Q = RE_n ? 4'bzzzz : regs[RA];

endmodule)v");
 const auto lines = program.split('\n');
 // The same payload must not be classified by indentation, file syntax,
 // HTML highlighting, or the user's preferred paste mode.
 for (const auto mode : {"markdown", "rich"}) {
   preferences().setValue("pasteMode", mode);
   for (int flavor=0; flavor<3; ++flavor) {
     ed->load("", {});
     ed->setPureMarkdownMode(false);
     page->setFocus();
     auto *mime = new QMimeData;
     mime->setText(program);
     if (flavor==1) mime->setData("text/markdown", program.toUtf8());
     if (flavor==2) mime->setHtml("<pre><code class='language-verilog'>"+program.toHtmlEscaped()+"</code></pre>");
     app.clipboard()->setMimeData(mime);
     QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
     app.processEvents();
     prose(page->document());
     const auto saved = ed->currentMarkdown();
     req(!ed->hasPendingEdits() && !saved.contains("```"), "unfenced paste on disk");
     QTextDocument reopened;
     Markdown::read(&reopened, saved);
     prose(&reopened);
     if (!flavor) {
       QStringList actual;
       for (auto b=page->document()->begin(); b.isValid(); b=b.next())
         if (!b.text().isEmpty()) actual << b.text();
       req(actual == program.split('\n', Qt::SkipEmptyParts), "ordinary lines and indent preserved");
     }
   }
   // Literal insertion in an existing block takes its language solely
   // from the existing fence, including an intentionally empty language.
   for (const auto &tag : QStringList{"", "text", "cpp"}) {
     ed->load("~~~"+tag+"\nreplace\n~~~", {});
     ed->setEditingCursor(page->document()->find("replace"));
     app.clipboard()->setText(program);
     QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
     req(page->toPlainText()==program, "literal insertion in fence");
     for (auto b=page->document()->begin(); b.isValid(); b=b.next())
       req(Markdown::code(b) && b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)==tag,
           "destination owns the language");
   }
 }
 struct Target { QString before, selected, after; };
 const Target targets[] = {{}, {"left", {}, {}}, {{}, {}, "right"},
                           {"left", {}, "right"}, {"left", "replace", "right"}};
 for (const auto &target : targets) {
   const auto prior = target.before + target.selected + target.after;
   for (const auto mode : {"markdown", "rich"}) {
     preferences().setValue("pasteMode", mode);
     for (int flavor=0; flavor<4; ++flavor) {
       ed->load(prior, {});
       ed->setPureMarkdownMode(false);
       page->setFocus();
       QTextCursor at(page->document());
       at.setPosition(target.before.size());
       at.setPosition(target.before.size()+target.selected.size(), QTextCursor::KeepAnchor);
       ed->setEditingCursor(at);
       auto *mime = new QMimeData;
       const auto wrapped = RawCode::fenced(program, "verilog");
       mime->setText(flavor == 3 ? program : wrapped);
       if (flavor == 1) mime->setHtml("<span>"+wrapped.toHtmlEscaped()+"</span>");
       if (flavor >= 2) mime->setData("text/markdown", wrapped.toUtf8());
       app.clipboard()->setMimeData(mime);
       QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
       app.processEvents();
       auto verify = [&](QTextDocument *doc) {
         auto b = doc->begin();
         if (!target.before.isEmpty()) {
           req(Markdown::bodyLine(b) && b.text()==target.before, "prefix belongs to prose");
           b=b.next();
         }
         for (const auto &line : lines) {
           req(Markdown::code(b) && b.text()==line &&
               b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)=="verilog",
               "one intact code block including empty lines");
           b=b.next();
         }
         if (!target.after.isEmpty()) {
           req(Markdown::bodyLine(b) && b.text()==target.after, "suffix belongs to prose");
           b=b.next();
         }
         req(!b.isValid(), "no extra paragraphs");
       };
       verify(page->document());
       req(Markdown::code(page->textCursor().block()), "paste ends inside code");
       const auto saved = ed->currentMarkdown();
       req(!ed->hasPendingEdits() && saved.contains("```verilog\n"+program+"\n```"), "verbatim payload on save");
       QTextDocument copy;
       Markdown::read(&copy, saved);
       verify(&copy);
       req(ed->stepHistory(false) && ed->currentMarkdown()==prior, "paste undoes as one edit");
       req(ed->stepHistory(true) && ed->currentMarkdown()==saved, "paste redoes as one edit");
     }
   }
 }
 ed->load("", {});
 app.clipboard()->setText(program);
 page->pastePlain();
 req(page->toPlainText()==program && !Markdown::code(page->document()->begin()), "literal paste remains literal");
 preferences().setValue("pasteMode", "markdown");
 struct Sample { QString file,language,body; };
 const QList<Sample> samples={
   {"test.v","verilog",program},
   {"sample.txt","text",program},
   {"test.sv","systemverilog","module top;\nlogic clk;\nendmodule"},
   {"test.vhd","vhdl","library ieee;\nentity top is\nend entity;"},
   {"test.py","python","def run():\n    return 42"},
   {"test.sh","bash","#!/bin/bash\necho \"$HOME\""},
   {"test.zsh","zsh","#!/bin/zsh\necho \"$PWD\""},
   {"test.c","c","#include <stdio.h>\nint main() { return 0; }"},
   {"test.cpp","cpp","#include <iostream>\nint main() { return 0; }"},
   {"CMakeLists.txt","cmake","cmake_minimum_required(VERSION 3.24)\nproject(Example)"},
   {"test.rs","rust","fn main() { println!(\"Hello\"); }"}};
 QAction *insert=nullptr;
 for(auto *a:d.findChildren<QAction *>())
   if(a->text()=="插入文档…") insert=a;
 req(insert,"insert action");
 auto insertFile = [&](const QString &file, const QString &contents) {
   const auto name=data.filePath(file);
   req(MdStore::writeBytes(name,contents.toUtf8()),"write sample");
   QTimer::singleShot(0,&d,[name] {
     auto *dialog=qobject_cast<QFileDialog *>(QApplication::activeModalWidget());
     req(dialog,"insert file dialog");
     dialog->findChild<QLineEdit *>("fileNameEdit")->setText(name);
     QMetaObject::invokeMethod(dialog,"accept");
   });
   insert->trigger();
 };
 const auto html = QStringLiteral("<b>literal</b>\n<div>unchanged</div>");
 ed->load("~~~text\nreplace\n~~~", {});
 ed->setEditingCursor(page->document()->find("replace"));
 insertFile("example.html",html);
 req(page->toPlainText()==html && Markdown::code(page->document()->begin()) &&
     Markdown::code(page->document()->lastBlock()), "file insertion preserves literal code");
 for(const auto &sample:samples) {
   ed->load("", {});
   app.clipboard()->setText(sample.body);
   QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
   prose(page->document());
   ed->load("", {});
   insertFile(sample.file, sample.body);
   prose(page->document());
   req(page->toPlainText()==sample.body, qPrintable(sample.file));
   ed->load("", {});
   app.clipboard()->setText(RawCode::fenced(sample.body, sample.language));
   QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
   const auto first=page->document()->begin();
   req(Markdown::code(first) && first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)==sample.language &&
       page->toPlainText()==sample.body, "only explicit fences select code and language");
 }
 return 0;}
} // namespace verilog_paste_probe
