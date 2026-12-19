#include "markdownhighlighter.h"
#include "editor/codesyntax.h"
#include "document/rawcode.h"
#include <QtWidgets>
#include <iostream>

namespace syntax_lang_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QList<QPair<QString, QString>> cases = {
      {"verilog", "module top; wire a; reg b; always @(posedge clk) begin b <= "
                  "4'b1010; end endmodule // comment"},
      {"systemverilog", "module top; logic clk; always_ff @(posedge clk) begin "
                        "clk <= '0; end endmodule // comment"},
      {"vhdl", "library ieee; use ieee.std_logic_1164.all; entity top is "
               "port(clk : in std_logic); end entity; -- comment"},
      {"bash", "if [ -f \"$HOME\" ]; then echo \"hi\" # comment\nfi"},
      {"zsh", "for f in *.txt; do echo ${f}; done # comment"},
      {"shell", "export PATH=$PATH:/bin; echo ok # comment"},
      {"sh","cmake -S . -B build # comment"},
      {"Bash","cargo build --release # comment"},
      {"rust","fn main() { let x = 42; } // comment"},
      {"rs","pub fn run() -> i32 { 42 } // comment"},
      {"CMake","add_executable(main main.cpp) # comment"},
      {"cpp","int main() { return 0; } // comment"},
      {"python","def hello(x): return x+1 # comment"},
      {"js","const n = 123; // comment"},
      {"typescript","const x: number = 1; // comment"},
      {"java","public class Test {} // comment"},
      {"csharp","public class Test {} // comment"},
      {"kotlin","fun test() = 4 // comment"},
      {"swift","let n = 3 // comment"},
      {"go","func main() { println(1) } // comment"},
      {"powershell","Write-Host \"hello\" # comment"},
      {"php","<?php echo 42; // comment"},
      {"ruby","puts \"hello\" # comment"},
      {"lua","local x = 3 -- comment"},
      {"sql","SELECT 1 FROM test -- comment"},
      {"yaml","name: \"build\" # comment"},
      {"toml","name = \"build\" # comment"},
      {"dockerfile","FROM alpine:latest\n# comment"},
      {"matlab","x = sin(3); % comment"}};
  bool all = true;
  for (auto &c : cases) {
    QTextDocument doc;
    doc.setPlainText("```" + c.first + "\n" + c.second + "\n```\n");
    MarkdownHighlighter h(&doc);
    h.rehighlight();
    int colored = 0;
    bool comment = false;
    for (auto b = doc.begin(); b.isValid(); b = b.next()) {
      if (b == doc.begin() || b.text().startsWith("```"))
        continue;
      for (const auto &r : b.layout()->formats()) {
        if (r.format.hasProperty(QTextFormat::ForegroundBrush)) {
          colored++;
          auto col = r.format.foreground().color();
          if (b.text().mid(r.start,r.length).contains("comment"))
            std::cerr << "comment color=" << col.name().toStdString() << " ";
          if (col == QColor("#6e7781"))
            comment = true;
        }
      }
    }
    std::cerr << c.first.toStdString() << " ranges=" << colored
              << " comment=" << comment << "\n";
    if (colored < 2 || !comment)
      all = false;
  }
  for (const QString lang : {"bash","sh","zsh","rust","cmake","powershell","go","kotlin","sql"})
    if (!CodeSyntax::languages().contains(lang))
      return 2;
  if (RawCode::fileLanguage(QFileInfo("CMakeLists.txt")) != "cmake" ||
      RawCode::detect("fn main() { println!(\"hi\"); }") != "rust" ||
      RawCode::detect("cmake_minimum_required(VERSION 3.24)\nproject(Hello)") != "cmake")
    return 3;
  QTextDocument doc;
  doc.setPlainText("  ~~~Rust title\n/* begin\nlet x = 1;\n*/\n~~~\nend");
  MarkdownHighlighter h(&doc);
  h.rehighlight();
  auto color = [&] {
    for (auto &r : doc.findBlockByNumber(2).layout()->formats())
      if (!r.start)
        return r.format.foreground().color();
    return QColor();
  };
  if (color()!=QColor("#6e7781")) return 4;
  doc.documentLayout();
  QTextCursor edit(doc.findBlockByNumber(1));
  edit.select(QTextCursor::LineUnderCursor);
  edit.insertText("// begin");
  if (color()!=QColor("#cf222e")) return 5;
  doc.setPlainText("```rust\n// note\n```\n```bash\n# note\n```\nend");
  h.rehighlight();
  auto commentAt = [&](int n) {
    for (const auto &r : doc.findBlockByNumber(n).layout()->formats())
      if (r.format.foreground().color()==QColor("#6e7781"))
        return true;
    return false;
  };
  if (!commentAt(1) || !commentAt(4) || commentAt(6)) return 6;
  edit = QTextCursor(doc.begin());
  edit.select(QTextCursor::LineUnderCursor);
  edit.insertText("```python");
  if (commentAt(1) || !commentAt(4)) return 7;
  edit = QTextCursor(doc.findBlockByNumber(1));
  edit.select(QTextCursor::LineUnderCursor);
  edit.insertText("# note");
  if (!commentAt(1)) return 8;
  edit.insertText(QString(4100,'x'));
  if (!commentAt(4) || MarkdownHighlighter::isCodeBlock(doc.lastBlock().userState())) return 9;
  auto large = QString("```cpp\n") + QString("int x = 23; // line\n").repeated(3500) +
               "```\n```rust\n// note\n```\nend";
  QElapsedTimer elapsed;
  elapsed.start();
  doc.setPlainText(large);
  h.rehighlight();
  if (!commentAt(3503) || MarkdownHighlighter::isCodeBlock(doc.lastBlock().userState())) return 10;
  std::cerr << "large fence ms=" << elapsed.elapsed() << "\n";
  return all ? 0 : 1;
}
} // namespace syntax_lang_probe
