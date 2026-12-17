#include "markdownhighlighter.h"
#include <QtWidgets>
#include <iostream>
int main(int argc,char**argv){QApplication app(argc,argv);
 QList<QPair<QString,QString>> cases={
  {"verilog","module top; wire a; reg b; always @(posedge clk) begin b <= 4'b1010; end endmodule // comment"},
  {"systemverilog","module top; logic clk; always_ff @(posedge clk) begin clk <= '0; end endmodule // comment"},
  {"vhdl","library ieee; use ieee.std_logic_1164.all; entity top is port(clk : in std_logic); end entity; -- comment"},
  {"bash","if [ -f \"$HOME\" ]; then echo \"hi\" # comment\nfi"},
  {"zsh","for f in *.txt; do echo ${f}; done # comment"},
  {"shell","export PATH=$PATH:/bin; echo ok # comment"}
 };
 for(auto &c:cases){
  QTextDocument doc;doc.setPlainText("```"+c.first+"\n"+c.second+"\n```\n");MarkdownHighlighter h(&doc);h.rehighlight();
  int colored=0;bool comment=false;for(auto b=doc.begin();b.isValid();b=b.next()){
    if(!b.text().contains(c.second.left(12)))continue;
    for(const auto&r:b.layout()->formats()){if(r.format.hasProperty(QTextFormat::ForegroundBrush)){colored++;auto col=r.format.foreground().color();if(col==QColor("#6e7781")||col==QColor("#8b949e")||col.name()=="#6e7781")comment=true;}}
  }
  std::cerr<<c.first.toStdString()<<" ranges="<<colored<<" comment="<<comment<<"\n";
 }
 return 0;}
