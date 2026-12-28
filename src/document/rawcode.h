#pragma once

#include <QJsonDocument>
#include <QFileInfo>
#include <QHash>
#include <QJsonParseError>
#include <QRegularExpression>
#include <QString>
#include <QStringList>

namespace RawCode {

inline bool fencedLine(QStringView line, QString &fence) {
  if (!fence.isEmpty()) {
    if (line.startsWith(fence) && line.count(fence.front()) == line.size())
      fence.clear();
    return true;
  }
  if (!line.startsWith(u"```") && !line.startsWith(u"~~~"))
    return false;
  int count = 3;
  while (count < line.size() && line[count] == line.front())
    ++count;
  fence = line.left(count).toString();
  return true;
}

inline QString normalized(QString text) {
  text.replace("\r\n", "\n");
  text.replace('\r', '\n');
  return text;
}

inline bool matches(const QString &pattern, const QString &text) {
  // detect() uses a fixed set of language patterns on every paste.
  static thread_local QHash<QString, QRegularExpression> compiled;
  auto it = compiled.constFind(pattern);
  if (it == compiled.cend())
    it = compiled.insert(pattern, QRegularExpression(pattern));
  return it->match(text).hasMatch();
}

inline int countMatchingLines(const QRegularExpression &re,
                              const QString &text) {
  int count = 0;
  for (const auto &match : re.globalMatch(text)) {
    Q_UNUSED(match);
    ++count;
  }
  return count;
}

inline QString suffixLanguage(QString suffix) {
  suffix = suffix.trimmed().toLower();
  if (suffix == "v" || suffix == "vh")
    return QStringLiteral("verilog");
  if (suffix == "sv" || suffix == "svh")
    return QStringLiteral("systemverilog");
  if (suffix == "vhd" || suffix == "vhdl")
    return QStringLiteral("vhdl");
  if (suffix == "sh" || suffix == "bash")
    return QStringLiteral("bash");
  if (suffix == "zsh")
    return QStringLiteral("zsh");
  if (suffix == "py" || suffix == "pyw")
    return QStringLiteral("python");
  if (suffix == "c")
    return QStringLiteral("c");
  if (suffix == "h" || suffix == "cc" || suffix == "cpp" || suffix == "cxx" ||
      suffix == "hpp" || suffix == "hh" || suffix == "hxx")
    return QStringLiteral("cpp");
  if (suffix == "js" || suffix == "mjs" ||
      suffix == "cjs")
    return QStringLiteral("javascript");
  if (suffix == "ts")
    return QStringLiteral("typescript");
  if (suffix == "rs")
    return QStringLiteral("rust");
  if (suffix == "go")
    return QStringLiteral("go");
  if (suffix == "java")
    return QStringLiteral("java");
  if (suffix == "sql")
    return QStringLiteral("sql");
  if (suffix == "json" || suffix == "jsonc")
    return QStringLiteral("json");
  if (suffix == "html" || suffix == "htm")
    return QStringLiteral("html");
  if (suffix == "xml" || suffix == "svg")
    return QStringLiteral("xml");
  if (suffix == "css")
    return QStringLiteral("css");
  if (suffix == "yml" || suffix == "yaml")
    return QStringLiteral("yaml");
  if (suffix == "ini" || suffix == "cfg")
    return QStringLiteral("ini");
  static const QHash<QString, QString> more{
    {"ps1","powershell"}, {"psm1","powershell"}, {"cs","csharp"}, {"fs","fsharp"},
    {"kt","kotlin"}, {"kts","kotlin"}, {"rb","ruby"}, {"pl","perl"}, {"jl","julia"},
    {"bat","batch"}, {"cmd","batch"}, {"mm","objectivec"}, {"m","matlab"},
    {"s","asm"}, {"cu","cuda"}, {"cuh","cuda"}, {"mk","makefile"}, {"tex","latex"},
    {"f90","fortran"}, {"f","fortran"}, {"ex","elixir"}, {"erl","erlang"}, {"hs","haskell"},
    {"proto","protobuf"}, {"pas","pascal"}, {"gradle","groovy"}, {"clj","clojure"}};
  static const QStringList direct = QStringLiteral(
      "cmake jsx tsx swift php lua r scala dart vue svelte scss sass less toml asm diff "
      "kotlin groovy zig nim perl qml dockerfile makefile fish ksh graphql").split(' ');
  return direct.contains(suffix) ? suffix : more.value(suffix);
}

inline QString fileLanguage(const QFileInfo &file) {
  const auto name = file.fileName().toLower();
  if (name == "cmakelists.txt")
    return "cmake";
  if (name == "makefile" || name == "gnumakefile")
    return "makefile";
  if (name == "dockerfile" || name.startsWith("dockerfile."))
    return "docker";
  return suffixLanguage(file.suffix());
}

inline QString detectShell(const QString &text,
                           const QStringList &lines) {
  const QString first = lines.isEmpty() ? QString() : lines.first().trimmed();
  if (first.startsWith(QStringLiteral("#!"))) {
    const QString lower = first.toLower();
    if (lower.contains(QStringLiteral("zsh")))
      return QStringLiteral("zsh");
    if (lower.contains(QStringLiteral("bash")))
      return QStringLiteral("bash");
    if (lower.contains(QStringLiteral("python")))
      return QStringLiteral("python");
    if (matches(QStringLiteral(R"((^|[\s/])(?:sh|dash|ksh)(?:\s|$))"), lower))
      return QStringLiteral("sh");
  }
  if (lines.size() < 2)
    return {};
  int score = 0;
  if (matches(QStringLiteral(R"((?m)^\s*(?:export|unset|alias|source)\s+[A-Za-z_])"),
              text))
    score += 2;
  if (matches(QStringLiteral(R"((?m)^\s*[A-Za-z_][A-Za-z0-9_]*=(?:"[^"]*"|'[^']*'|\S+))"),
              text))
    score += 1;
  if (matches(QStringLiteral(R"(\$\{|\$\(|\$[A-Za-z_][A-Za-z0-9_]*|\$[0-9@#?])"),
              text))
    score += 1;
  if (matches(QStringLiteral(R"((?m)^\s*(?:if|elif)\b[^\n]*;\s*then\b|^\s*(?:fi|done|esac)\s*$)"),
              text))
    score += 2;
  if (matches(QStringLiteral(R"((?m)^\s*(?:for|while|case)\b[^\n]*\b(?:do|in)\b)"),
              text))
    score += 1;
  if (matches(QStringLiteral(R"((?m)^\s*(?:echo|printf|cd|ls|cat|grep|sed|awk|curl|wget|git|sudo|apt|apt-get|dnf|yum|pacman|chmod|chown|mkdir|rm|cp|mv|touch|tar|unzip|make|cmake|python3?|pip3?|npm|node)\b)"),
              text))
    score += 2;
  if (text.contains(QStringLiteral("&&")) || text.contains(QStringLiteral("||")) ||
      text.contains(QStringLiteral(" | ")) || text.contains(QStringLiteral("$(")))
    score += 2;
  return score >= 4 ? QStringLiteral("bash") : QString();
}

inline QString detect(const QString &input) {
  const QString text = normalized(input);
  const QString trimmed = text.trimmed();
  if (trimmed.isEmpty())
    return {};
  if (matches(QStringLiteral(R"((?m)^\s{0,3}(?:```|~~~))"), text))
    return {};
  const QStringList lines = trimmed.split('\n');
  QStringList nonEmpty;
  for (const QString &line : lines)
    if (!line.trimmed().isEmpty())
      nonEmpty.append(line);
  if (nonEmpty.isEmpty())
    return {};

  // JSON is unambiguous when the whole snippet parses.
  if (trimmed.startsWith('{') || trimmed.startsWith('[')) {
    QJsonParseError error;
    const QJsonDocument doc = QJsonDocument::fromJson(trimmed.toUtf8(), &error);
    if (error.error == QJsonParseError::NoError &&
        (doc.isObject() || doc.isArray()))
      return QStringLiteral("json");
  }

  if (matches(QStringLiteral(R"((?im)^\s*(?:cmake_minimum_required|add_executable|target_link_libraries|target_include_directories|add_library)\s*\()"), text))
    return "cmake";
  if (matches(QStringLiteral(R"((?m)^\s*(?:pub\s+)?(?:async\s+)?fn\s+\w+\s*(?:<[^>]*>)?\s*\([^)]*\)\s*(?:->|\{)|^\s*use\s+(?:std|crate)::)"), text))
    return "rust";
  if (matches(QStringLiteral(R"((?m)^\s*package\s+\w+\s*$)"), text) &&
      matches(QStringLiteral(R"((?m)^\s*func\s+\w+\s*\()"), text))
    return "go";
  // Shell/Python shebang is explicit.
  const QString shell = detectShell(text, nonEmpty);
  if (!shell.isEmpty())
    return shell;

  // Verilog / SystemVerilog.
  const bool verilogModule =
      matches(QStringLiteral(R"((?m)^\s*(?:module|macromodule)\s+[A-Za-z_\\])"),
              text) ||
      matches(QStringLiteral(R"((?m)^\s*endmodule\b)"), text);
  const bool verilogSignals =
      matches(QStringLiteral(R"((?m)^\s*(?:wire|reg|logic|input|output|inout|parameter|localparam|assign|always|initial|generate|function|task)\b)"),
              text);
  const bool verilogAlways =
      matches(QStringLiteral(R"((?m)^\s*(?:always_ff|always_comb|always_latch|always\s*@))"),
              text);
  if (verilogModule || (nonEmpty.size() >= 2 && verilogSignals &&
                        (verilogAlways || text.contains(';')))) {
    const bool systemVerilog =
        matches(QStringLiteral(R"(\b(?:always_ff|always_comb|always_latch|interface|modport|typedef\s+enum|typedef\s+struct|package\s+\w+\s*;|import\s+\w+::|assert\s+property|covergroup|logic\s+\[)"),
                text) ||
        matches(QStringLiteral(R"((?m)^\s*logic\s+(?:\[[^\]]*\]\s*)?[A-Za-z_]\w*)"),
                text);
    return systemVerilog ? QStringLiteral("systemverilog")
                         : QStringLiteral("verilog");
  }

  // VHDL.
  if (matches(QStringLiteral(R"((?im)^\s*(?:library\s+ieee\b|use\s+ieee\b|entity\s+[A-Za-z_]\w*\s+is\b|architecture\s+[A-Za-z_]\w*\s+of\b|end\s+(?:architecture|entity|process)\b))"),
              text) ||
      (matches(QStringLiteral(R"((?i)\b(?:std_logic|std_logic_vector|port\s*\(|port\s+map|process\s*\()\b)"),
               text) &&
       matches(QStringLiteral(R"((?im)^\s*(?:signal\s+\w+\s*:|begin\b|end\s+process\b))"),
               text))) {
    return QStringLiteral("vhdl");
  }

  // Python.
  int pythonScore = 0;
  if (matches(QStringLiteral(R"((?m)^\s*(?:def|class)\s+[A-Za-z_]\w*[^\n]*:\s*$)"),
              text))
    pythonScore += 2;
  if (matches(QStringLiteral(R"((?m)^\s*(?:import\s+[A-Za-z_][\w.]*|from\s+[A-Za-z_][\w.]*\s+import\b))"),
              text))
    pythonScore += 2;
  if (matches(QStringLiteral(R"(if\s+__name__\s*==\s*['"]__main__['"]\s*:)"),
              text))
    pythonScore += 2;
  if (matches(QStringLiteral(R"(\bself\.\w+|\bprint\s*\(|\belif\s+[^\n]+:)"),
              text))
    pythonScore += 1;
  if (pythonScore >= 3 ||
      (pythonScore >= 2 && matches(QStringLiteral(R"((?m)^\s+(?:return|if|for|while|with|try)\b)"),
                                   text)))
    return QStringLiteral("python");

  // C / C++.
  if (matches(QStringLiteral(R"((?m)^\s*#\s*include\s*[<"])"), text) ||
      matches(QStringLiteral(R"(\busing\s+namespace\s+std\s*;|\bstd::)"), text) ||
      matches(QStringLiteral(R"((?m)^\s*int\s+main\s*\([^)]*\)\s*\{?)"), text)) {
    const bool cpp =
        matches(QStringLiteral(R"(#\s*include\s*<(?:iostream|vector|string|map|set|algorithm|memory|utility|functional|cmath|cstdio)>|\bstd::|\bclass\s+\w+|\bnamespace\s+\w+|\btemplate\s*<)"),
                text);
    return cpp ? QStringLiteral("cpp") : QStringLiteral("c");
  }

  // SQL.
  if (matches(QStringLiteral(R"((?im)^\s*(?:select|insert\s+into|update\s+\w+\s+set|delete\s+from|create\s+table|alter\s+table|drop\s+table)\b)"),
              text) &&
      matches(QStringLiteral(R"((?i)\b(?:from|into|values|where|set|table)\b)"), text))
    return QStringLiteral("sql");

  // Java.
  if (matches(QStringLiteral(R"((?m)^\s*(?:public\s+)?(?:class|interface)\s+[A-Za-z_]\w*)"),
              text) &&
      matches(QStringLiteral(R"(\b(?:public|private|protected|static|System\.out\.println)\b)"),
              text))
    return QStringLiteral("java");

  // JavaScript / TypeScript.
  if (matches(QStringLiteral(R"(\b(?:console\.log|=>|function\s+[A-Za-z_$][\w$]*\s*\(|document\.|window\.|require\s*\())"),
              text) &&
      (matches(QStringLiteral(R"((?m)^\s*(?:const|let|var|function|import|export)\b)"),
               text) ||
       text.contains(';')))
    return matches(QStringLiteral(R"(:\s*(?:string|number|boolean|any|void)\b|\b(?:interface|type)\s+\w+\s*=)"),
                   text)
               ? QStringLiteral("typescript")
               : QStringLiteral("javascript");

  // HTML / XML source.
  if (matches(QStringLiteral(R"((?i)^\s*(?:<!doctype\s+html\b|<html\b))"), trimmed))
    return QStringLiteral("html");
  if (matches(QStringLiteral(R"(^\s*<\?xml\b)"), trimmed))
    return QStringLiteral("xml");

  return {};
}

inline QString fenced(const QString &input, const QString &language) {
  QString code = normalized(input);
  // The newline preceding the closer terminates the last source line.
  // Any earlier line feeds are empty lines within the code block.
  if (code.endsWith('\n'))
    code.chop(1);
  int maxRun = 0, run = 0;
  for (const QChar ch : code) {
    if (ch == QLatin1Char('`')) {
      ++run;
      maxRun = qMax(maxRun, run);
    } else {
      run = 0;
    }
  }
  const QString fence(qMax(3, maxRun + 1), QLatin1Char('`'));
  return fence + language + QLatin1Char('\n') + code + QLatin1Char('\n') +
         fence + QLatin1Char('\n');
}

} // namespace RawCode
