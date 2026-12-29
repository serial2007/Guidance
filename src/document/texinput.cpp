// Native TeX input pipeline. Based on the MathJax base, newcommand, AMS,
// mathtools and braket package definitions (Apache-2.0).
#include "document/texinput.h"
#include "document/texcommands.h"
#include <QHash>
#include <QMap>
#include <deque>
#include <optional>

namespace Formula::TeX {
namespace {
using namespace Rules;
using Tokens = QList<QString>;
constexpr int maxExpansions = 1000;
constexpr int maxUnits = 1 << 16;
bool letter(QChar c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }
bool controlWord(QStringView token) { return token.size() > 1 && token[0] == '\\' && letter(token[1]); }
Tokens lex(QStringView s) {
  Tokens out;
  int first = 0;
  while (first < s.size()) {
    int end = first + 1;
    if (s[first] == '%') {
      while (end < s.size() && s[end] != '\n')
        ++end;
      first = end + 1;
      continue;
    }
    if (s[first] == '\\' && end < s.size()) {
      if (letter(s[end])) {
        while (end < s.size() && letter(s[end]))
          ++end;
        if (s.sliced(first, end - first) == u"\\verb" && end < s.size()) {
          const auto delimiter = s[end++];
          while (end < s.size() && s[end] != delimiter)
            ++end;
          if (end < s.size()) ++end;
        }
      } else {
        const auto scalar = s[end++];
        if (scalar.isHighSurrogate() && end < s.size() && s[end].isLowSurrogate()) ++end;
      }
    } else if (s[first].isHighSurrogate() && end < s.size() && s[end].isLowSurrogate())
      ++end;
    out.append(s.sliced(first, end - first).toString());
    first = end;
  }
  return out;
}
QString join(const Tokens &tokens) {
  QString s = QStringLiteral("");
  bool control = false;
  for (const auto &t : tokens) {
    if (t.isEmpty()) continue;
    if (control && letter(t.front())) s += ' ';
    s += t;
    control = controlWord(t);
  }
  return s;
}
struct Macro {
  int arity = 0;
  std::optional<Tokens> defaultArg;
  Tokens prefix, body, end;
  QList<Tokens> delimiters;
  QString left, right, before, after;
  bool paired = false;
};
struct Context {
  QHash<QString, Macro> macros, environments;
  QHash<QString, QString> labels;
  // Definitions needed by layout must accompany each independent SVG
  // request. Key by kind and name, so redefinitions replace old values.
  QMap<QString, QString> declarations;
  int declarationUnits = 0;
};
struct Invalid {};
struct Reference {
  qsizetype position;
  QString label;
  bool parens;
};
struct Deferred {
  qsizetype index;
  Tokens tokens;
  QList<Reference> refs;

  QString resolve(const Context &context) {
    int remaining = maxUnits;
    for (const auto &ref : std::as_const(refs)) {
      auto tag = context.labels.value(ref.label, QStringLiteral("???"));
      if (ref.parens) tag = "(" + tag + ")";
      remaining -= tag.size() + 7;
      if (remaining < 0) return {};
      tokens[ref.position] = "\\text{" + tag + "}";
    }
    return join(tokens);
  }
};
class Expander {
  std::deque<QString> stream;
  Context &context;
  int remaining = maxUnits, steps = maxExpansions;
  Tokens result;
  QList<Reference> refs;
  QStringList open;
  QString pendingTag;
  QStringList pendingLabels;
  QString token() {
    if (stream.empty()) throw Invalid{};
    auto t = std::move(stream.front());
    stream.pop_front();
    return t;
  }
  bool take(const QString &t) {
    if (stream.empty() || stream.front() != t) return false;
    stream.pop_front();
    return true;
  }
  void skip() {
    while (!stream.empty() && stream.front().size() == 1 && stream.front()[0].isSpace())
      stream.pop_front();
  }
  void push(const Tokens &tokens) {
    if (--steps < 0) throw Invalid{};
    for (auto it = tokens.crbegin(); it != tokens.crend(); ++it) {
      remaining -= it->size();
      if (remaining < 0) throw Invalid{};
      stream.push_front(*it);
    }
  }
  Tokens group(bool optional = false) {
    int depth = 0;
    Tokens value;
    for (;;) {
      auto t = token();
      if (optional && !depth && t == "]") return value;
      if (t == "{") ++depth;
      if (t == "}" && --depth < 0) {
        if (optional) throw Invalid{};
        return value;
      }
      value.append(std::move(t));
    }
  }
  Tokens argument() {
    skip();
    if (take("{")) return group();
    auto t = token();
    if (t == "}") throw Invalid{};
    return {t};
  }
  std::optional<Tokens> option() {
    skip();
    if (take("[")) return group(true);
    return {};
  }
  QString name() {
    const auto value = argument();
    if (value.size() != 1 || !value[0].startsWith('\\')) throw Invalid{};
    return value[0];
  }
  static int count(const Tokens &a) {
    bool ok;
    int n = join(a).toInt(&ok);
    if (!ok || n < 0 || n > 9) throw Invalid{};
    return n;
  }
  void signature(Macro &m) {
    if (auto n = option()) m.arity = count(*n);
    if (m.arity > 0) m.defaultArg = option();
  }
  void define(bool env) {
    take("*");
    const auto id = env ? join(argument()).trimmed() : name();
    Macro m;
    signature(m);
    m.body = argument();
    if (env) m.end = argument();
    (env ? context.environments : context.macros).insert(id, m);
  }
  void def() {
    const auto id = name();
    skip();
    Macro m;
    while (!take("{")) {
      auto t = token();
      if (t == "#") {
        const auto v = token();
        if (v.size() != 1 || v.front().digitValue() != ++m.arity || m.arity > 9) throw Invalid{};
        m.delimiters.append(Tokens{});
      } else
        (m.arity ? m.delimiters.last() : m.prefix).append(t);
    }
    m.body = group();
    context.macros.insert(id, m);
  }
  Tokens delimited(const Tokens &delimiter) {
    if (delimiter.isEmpty()) return argument();
    Tokens result;
    int depth = 0;
    while (true) {
      if (!depth && stream.size() >= size_t(delimiter.size()) &&
          std::equal(delimiter.cbegin(), delimiter.cend(), stream.begin())) {
        for (int k = 0; k < delimiter.size(); ++k)
          stream.pop_front();
        if (result.size() > 1 && result.first() == "{" && result.last() == "}") {
          int level = 0;
          for (int k = 0; k < result.size() - 1; ++k) {
            if (result[k] == "{") ++level;
            if (result[k] == "}" && --level == 0) return result;
          }
          return result.mid(1, result.size() - 2);
        }
        return result;
      }
      const auto t = token();
      if (t == "{") ++depth;
      if (t == "}" && --depth < 0) throw Invalid{};
      result.append(t);
    }
  }
  Tokens substitute(const Tokens &body, const QList<Tokens> &args) const {
    Tokens result;
    for (int i = 0; i < body.size(); ++i) {
      if (body[i] != "#" || i + 1 == body.size()) {
        result.append(body[i]);
        continue;
      }
      const auto &n = body[++i];
      if (n == "#") {
        result.append(n);
        continue;
      }
      const int index = n.front().digitValue() - 1;
      if (index < 0 || index >= args.size()) throw Invalid{};
      if (result.size() + args[index].size() > remaining) throw Invalid{};
      result.append(args[index]);
    }
    return result;
  }
  void invoke(const Macro &m) {
    QString size;
    bool automatic = false;
    skip();
    if (m.paired) {
      automatic = take("*");
      if (!automatic)
        if (const auto scale = option()) size = join(*scale);
    }
    for (const auto &s : m.prefix)
      if (!take(s)) throw Invalid{};
    QList<Tokens> args;
    for (int i = 0; i < m.arity; ++i) {
      if (!i && m.defaultArg)
        args.append(option().value_or(*m.defaultArg));
      else
        args.append(delimited(m.delimiters.value(i)));
    }
    auto expanded = substitute(m.body, args);
    if (m.paired) {
      const auto left = automatic ? QStringLiteral("\\left") : size.isEmpty() ? QString() : size + "l";
      const auto right = automatic ? QStringLiteral("\\right") : size.isEmpty() ? QString() : size + "r";
      for (auto &t : expanded)
        if (t == "\\delimsize") t = automatic ? QStringLiteral("\\middle") : size;
      auto prefix = substitute(lex(m.before), args);
      prefix.append(lex(left + m.left));
      prefix.append(expanded);
      prefix.append(lex(right + m.right));
      prefix.append(substitute(lex(m.after), args));
      expanded = std::move(prefix);
    }
    push(expanded);
  }
  void definePair(OpCode op) {
    const auto id = name();
    Macro m;
    m.paired = true;
    m.arity = 1;
    const bool basic = op == OpCode::DeclarePairedDelimiter;
    if (!basic)
      if (auto n = option()) m.arity = count(*n);
    if (op == OpCode::DeclarePairedDelimiterXPP) m.before = join(argument());
    m.left = join(argument());
    m.right = join(argument());
    if (op == OpCode::DeclarePairedDelimiterXPP) m.after = join(argument());
    m.body = basic ? lex(u"#1") : argument();
    context.macros.insert(id, m);
  }
  void declaration(const QString &word, OpCode op) {
    const auto id = join(argument());
    QString command = word + "{" + id + "}";
    const auto key = op == OpCode::UseTagForm   ? word
                     : op == OpCode::NewTagForm ? QStringLiteral("\\newtagform") + id
                                                : word + id;
    if (op == OpCode::NewTagForm)
      if (auto font = option()) command += "[" + join(*font) + "]";
    if (op != OpCode::UseTagForm) {
      command += "{" + join(argument()) + "}";
      command += "{" + join(argument()) + "}";
    }
    context.declarationUnits += command.size() - context.declarations.value(key).size();
    if (context.declarationUnits > maxUnits) throw Invalid{};
    context.declarations.insert(key, command);
    result.append(command);
  }
  void finishRow() {
    for (const auto &key : std::as_const(pendingLabels))
      context.labels.insert(key, pendingTag.isEmpty() ? QStringLiteral("???") : pendingTag);
    pendingLabels.clear();
    pendingTag.clear();
  }
  void environment(const QString &word) {
    const auto id = join(argument()).trimmed();
    const auto macro = context.environments.constFind(id);
    if (macro == context.environments.cend()) {
      result << word << "{" << id << "}";
      return;
    }
    if (word == "\\begin") {
      open.append(id);
      invoke(*macro);
    } else {
      if (open.isEmpty() || open.takeLast() != id) throw Invalid{};
      push(macro->end);
    }
  }

public:
  explicit Expander(Context &ctx, QStringView expression) : context(ctx) {
    if (expression.size() > maxUnits) throw Invalid{};
    for (const auto &command : std::as_const(context.declarations))
      result.append(command);
    const auto all = lex(expression);
    stream.insert(stream.end(), all.begin(), all.end());
  }
  QString run(qsizetype index, QList<Deferred> &pending) {
    while (!stream.empty()) {
      auto word = token();
      if (!word.startsWith('\\')) {
        result.append(word);
        continue;
      }
      auto user = context.macros.constFind(word);
      if (user != context.macros.cend()) {
        invoke(*user);
        continue;
      }
      const auto key = QStringView(word).mid(1);
      const auto &entry = find(commands, key);
      switch (entry.op) {
      case OpCode::NewCommand:
        define(false);
        break;
      case OpCode::NewEnvironment:
        define(true);
        break;
      case OpCode::MacroDef:
        def();
        break;
      case OpCode::Let: {
        const auto alias = name();
        skip();
        take("=");
        skip();
        const auto target = token();
        Macro m;
        if (context.macros.contains(target))
          m = context.macros.value(target);
        else
          m.body = {target};
        context.macros.insert(alias, m);
        break;
      }
      case OpCode::HandleDeclareOp: {
        const bool limits = take("*");
        const auto id = name();
        Macro m;
        m.body = {QStringLiteral("\\operatorname")};
        if (limits) m.body.append("*");
        m.body << "{";
        m.body.append(argument());
        m.body << "}";
        context.macros.insert(id, m);
        break;
      }
      case OpCode::DeclarePairedDelimiter:
      case OpCode::DeclarePairedDelimiterX:
      case OpCode::DeclarePairedDelimiterXPP:
        definePair(entry.op);
        break;
      case OpCode::DefineColor:
      case OpCode::NewTagForm:
      case OpCode::UseTagForm:
      case OpCode::NewExtArrow:
        declaration(word, entry.op);
        break;
      case OpCode::BeginEnd:
        environment(word);
        break;
      case OpCode::MacroWithTemplate:
      case OpCode::Macro: {
        Macro m;
        m.body = lex(value(entry));
        m.arity = value(entry, 1).toInt();
        if (entry.op == OpCode::MacroWithTemplate) {
          m.prefix = lex(value(entry, 2));
          for (int i = 0; i < m.arity; ++i)
            m.delimiters.append(lex(value(entry, i + 3)));
        } else if (!entry.args[2].empty())
          m.defaultArg = lex(value(entry, 2));
        invoke(m);
        break;
      }
      case OpCode::HandleRef: {
        // Record only the corresponding control token. Searching the
        // finished string would also rewrite \verb and escaped commands.
        refs.append(Reference{result.size(), join(argument()).trimmed(), entry.args[0] == "true"});
        result.append(QString());
        break;
      }
      case OpCode::HandleLabel:
        pendingLabels.append(join(argument()).trimmed());
        break;
      case OpCode::HandleTag: {
        const bool star = take("*");
        const auto tag = argument();
        pendingTag = join(tag);
        result << word;
        if (star) result << "*";
        result << "{";
        result.append(tag);
        result << "}";
        break;
      }
      case OpCode::HandleNoTag:
        pendingTag.clear();
        result.append(word);
        break;
      case OpCode::Cr:
      case OpCode::CrLaTeX:
        finishRow();
        result.append(word);
        break;
      default:
        result.append(word);
        break;
      }
      if (result.size() > maxUnits) throw Invalid{};
    }
    if (!open.isEmpty()) throw Invalid{};
    finishRow();
    if (!refs.isEmpty()) {
      pending.append(Deferred{index, std::move(result), std::move(refs)});
      return {};
    }
    auto expanded = join(result);
    if (expanded.size() > maxUnits) throw Invalid{};
    return expanded;
  }
};
} // namespace

QStringList expand(const QStringList &expressions) {
  Context context;
  QList<Deferred> pending;
  QStringList out;
  out.reserve(expressions.size());
  for (const auto &input : expressions) {
    if (!input.contains('\\') && !input.contains('%')) {
      out.append(input);
      continue;
    }
    Context candidate = context;
    try {
      const auto expression = Expander(candidate, input).run(out.size(), pending);
      context = std::move(candidate);
      out.append(expression);
    } catch (const Invalid &) {
      // Null selects NoErrors for the original expression. A successful
      // definition-only expansion is empty but non-null.
      out.append(QString());
    }
  }
  for (auto &item : pending)
    out[item.index] = item.resolve(context);
  return out;
}
QString expand(const QString &expression) { return expand(QStringList{expression}).first(); }
} // namespace Formula::TeX
