#include "tests/probe.h"
#include <iostream>

namespace verilog_paste_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void dump(QTextDocument*doc,const char*tag){std::cerr<<"== "<<tag<<" blocks="<<doc->blockCount()<<"\n";for(auto b=doc->begin();b.isValid();b=b.next()){std::cerr<<"["<<b.text().left(40).toStdString()<<"] code="<<Markdown::code(b)<<" lang="<<b.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage).toStdString()<<" lm="<<b.blockFormat().leftMargin()<<" bg="<<(b.blockFormat().hasProperty(QTextFormat::BackgroundBrush))<<" fixed="<<QTextCursor(b).charFormat().fontFixedPitch()<<"\n";}}
int run(int argc,char**argv){
 QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preferences().setValue("fontSize",11);
 QString dir=data.path()+"/store";QDir().mkpath(dir);dataDirectory()=dir;QDir().mkpath(dir+"/assets");
 NotebookWindow d(dir);d.start();d.resize(1100,700);d.show();app.processEvents();
 Editor*ed=nullptr;for(auto*w:d.findChildren<QWidget*>())if((ed=dynamic_cast<Editor*>(w)))break;
 auto*page=static_cast<WritingPage*>(ed->findChild<QTextEdit*>());req(ed&&page,"widgets");
 QString raw="module cd74hc670 (\n    input D0, D1, D2, D3,\n    input WE, RE,\n    output Q0, Q1, Q2, Q3\n);\n    wire [3:0] din = {D3, D2, D1, D0};";
 QString fenced="```verilog\n"+raw+"\n```\n";
 for(auto pair:QList<QPair<QString,QString>>{{"raw",raw},{"fenced",fenced}}){
  ed->load("","");page->setTextCursor(QTextCursor(page->document()));app.processEvents();
  QApplication::clipboard()->setText(pair.second);page->pasteRich();app.processEvents();
  dump(page->document(),pair.first.toUtf8().constData());
  QString md=Markdown::write(page->document());std::cerr<<"md=["<<md.toStdString()<<"]\n";
  req(md.contains("```verilog") && md.contains("wire [3:0] din"),"verilog text retained");
 }
 struct Sample { QString file,language,body; };
 const QList<Sample> samples={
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
 for(const auto &sample:samples) {
   auto verify=[&]{
     const auto block=page->document()->begin();
     req(Markdown::code(block) && block.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage)==sample.language &&
         page->toPlainText().contains(sample.body),qPrintable(sample.file));
   };
   ed->load("","");
   QApplication::clipboard()->setText(sample.body);
   page->pasteRich();
   verify();
   ed->load("","");
   const auto name=data.filePath(sample.file);
   req(MdStore::writeBytes(name,sample.body.toUtf8()),"write sample");
   QTimer::singleShot(0,&d,[name] {
     auto *dialog=qobject_cast<QFileDialog *>(QApplication::activeModalWidget());
     req(dialog,"insert file dialog");
     dialog->findChild<QLineEdit *>("fileNameEdit")->setText(name);
     QMetaObject::invokeMethod(dialog,"accept");
   });
   insert->trigger();
   verify();
 }
 return 0;}
} // namespace verilog_paste_probe
