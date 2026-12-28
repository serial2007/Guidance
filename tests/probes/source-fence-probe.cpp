#include "editor/sourceoutline.h"
#include <QApplication>

namespace source_fence_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  const auto sample = QStringLiteral("**bold** and `inline`");
  QStringList rows = {
      "# Heading", "    " + sample, "", "\t" + sample, "    int x = 0;", "",
      "    - " + sample, "", "module example;", "    wire enable;", "endmodule",
      "", "```", "    " + sample, "```", "", "~~~cpp", "\tint x = 0;", "~~~", "",
      "        " + sample};
  QList<int> visits{17, 13, 20, 6, 4, 3, 1, 8, 9, 10};
  QSet<int> payload{13, 17};
  auto fence = [&](const QString &open, const QString &literal, const QString &close) {
    const int first = rows.size();
    rows << open << "body" << literal << sample << close << sample;
    // The next row still belongs to the opener. The same inline markup
    // must regain its ordinary highlighting after the actual close.
    for (int n : {first+3, first+2, first+1}) {
      visits.append(n);
      payload.insert(n);
    }
    visits.append(first+5);
  };
  for (const auto &marker : QStringList{"```", "~~~"}) {
    fence(marker + marker.front(), marker, marker + marker);
    fence(marker + "cpp", "    " + marker, "  " + marker + "\t");
    fence(" " + marker + "cpp", "\t" + marker, marker);
    fence(marker + "cpp", marker + "text", marker + marker.front());
  }
  const auto text = rows.join(u'\n');
  QTextDocument full, window;
  full.setPlainText(text);
  window.setPlainText(text);
  MarkdownHighlighter native(&full), local(&window);
  native.rehighlight();
  Logical::SemanticLines lines;
  lines.reset(text);
  Logical::SourceOutline prepared, index;
  prepared.reset(lines);
  if (!index.adopt(prepared, &window) || !index.canRestart(&window)) return 1;

  // Enter the fenced payloads before the opener has ever been highlighted.
  // Each restart must derive its predecessor solely from the actual index.
  for (int n : visits) {
    const auto block = window.findBlockByNumber(n);
    const auto first = index.before(block);
    local.beginWindow(n, first.previous, first.opener, [&](int row) { return index.closersFrom(row); });
    local.setPendingStart(block.next().isValid() ? QTextCursor(block.next()) : QTextCursor());
    local.rehighlightBlock(block);
    local.endWindow();
    const auto expected = full.findBlockByNumber(n);
    const bool fenced = payload.contains(n);
    const int state = block.userState();
    const auto proseState = n == 6 ? MarkdownHighlighter::List : MarkdownHighlighter::NoState;
    // Named lexers allocate a distinct generation for each document.
    const bool matches = state == expected.userState() || (state >= 600 && expected.userState() >= 600);
    if (!matches || block.layout()->formats() != expected.layout()->formats() ||
        (fenced ? !MarkdownHighlighter::isCodeBlock(state) : state != proseState)) {
      qWarning() << "source fence state" << n << state << expected.userState() << block.text();
      return 2;
    }
    if (!fenced && block.text().contains(sample)) {
      const int bold = block.text().indexOf("bold");
      const int code = block.text().indexOf("inline");
      bool strong = false;
      for (const auto &span : block.layout()->formats())
        if (span.start <= bold && bold < span.start + span.length)
          strong = span.format.fontWeight() >= QFont::Bold;
      if (!strong || !native.isPosInACodeSpan(n, code) || !local.isPosInACodeSpan(n, code)) {
        qWarning() << "indentation suppressed inline markup" << n << block.text();
        return 3;
      }
    }
  }
  return 0;
}
} // namespace source_fence_probe
