#include "codesyntax.h"
#include "markdownhighlighter.h"
#include <QCache>
#include <QFile>
#include <QJSEngine>
#include <QJsonArray>
#include <QJsonDocument>
#include <QJsonObject>
#include <QRegularExpression>
#include <QTextDocument>

namespace CodeSyntax {
namespace {
QByteArray resource(const QString &name) {
  QFile file(":/syntax/" + name);
  return file.open(QFile::ReadOnly) ? file.readAll() : QByteArray();
}

struct Span {
  int start, length;
  QColor color;
};
using Spans = QList<Span>;

struct Registry {
  QJsonObject grammars = QJsonDocument::fromJson(resource("grammars.json")).object();
  QHash<QString, QString> names;
  Registry() {
    for (auto it = grammars.begin(); it != grammars.end(); ++it) {
      names.insert(it.key(), it.key());
      for (const auto &alias : it.value().toObject()["aliases"].toArray())
        names.insert(alias.toString(), it.key());
    }
    auto aliases = [this](QString id, QString list) {
      for (const auto &word : list.split(' '))
        names.insert(word, id);
    };
    aliases("bash", "sh shell zsh ksh dash fish csh tcsh shellscript console terminal");
    aliases("rust", "rs");
    aliases("cpp", "c++ cc cxx hpp hxx hh cuda cu");
    aliases("c", "h");
    aliases("csharp", "c# cs");
    aliases("go", "golang");
    aliases("javascript", "node mjs cjs");
    aliases("python", "python3 py3 pyw");
    aliases("powershell", "ps1 pwsh");
    aliases("makefile", "make");
    aliases("json", "jsonc");
    aliases("ini", "cfg");
    aliases("vhdl", "vhd");
    aliases("verilog", "vh");
    aliases("nasm", "asm x86");
    aliases("sql", "mysql postgres postgresql sqlite");
    aliases("markup", "vue svelte");
  }
};
const Registry &registry() {
  static const Registry value;
  return value;
}

class Lexer {
  QJSEngine engine;
  QJSValue tokenize;
  QSet<QString> loaded;
  QCache<QString, Spans> cache{2 * 1024 * 1024};
  bool load(const QString &id) {
    if (loaded.contains(id))
      return true;
    const auto grammar = registry().grammars[id].toObject();
    if (grammar.isEmpty())
      return false;
    for (const auto &dep : grammar["requires"].toArray())
      if (!load(dep.toString()))
        return false;
    const auto result = engine.evaluate(grammar["source"].toString(), id + ".js");
    if (result.isError())
      return false;
    loaded.insert(id);
    return true;
  }
public:
  Lexer() {
    engine.evaluate(QString::fromUtf8(resource("core.js")), "prism.js");
    engine.evaluate(QString::fromUtf8(resource("tokens.js")), "tokens.js");
    tokenize = engine.globalObject().property("tokenize");
  }
  bool scan(const QString &id, const QString &code, Spans &spans) {
    const auto key = id + '\n' + code;
    if (const auto *cached = cache.object(key)) {
      spans = *cached;
      return true;
    }
    if (!load(id))
      return false;
    // Only bundled grammars are evaluated. Document text is a string argument.
    const auto result = tokenize.call({id, code});
    if (!result.isString())
      return false;
    const auto items = QJsonDocument::fromJson(result.toString().toUtf8()).array();
    for (int i = 0; i + 2 < items.size(); i += 3)
      spans.append({items[i].toInt(), items[i+1].toInt(), QColor::fromRgb(items[i+2].toInt())});
    if (id == "bash") {
      // Prism only knows a fixed set of commands. Cover external programs
      // and command-line switches without painting over strings or comments.
      static const QRegularExpression commands(
          R"((?m)(?:^|[;|&])[\t ]*(?:\$ )?([a-zA-Z_./][\w./+-]*)|(?<=\s)(--?[A-Za-z][\w-]*))");
      int next = 0;
      Spans extra;
      for (const auto &m : commands.globalMatch(code)) {
        const int group = m.capturedStart(1) >= 0 ? 1 : 2;
        const int from = m.capturedStart(group), end = m.capturedEnd(group);
        while (next < spans.size() && spans[next].start + spans[next].length <= from)
          ++next;
        if (next == spans.size() || spans[next].start >= end)
          extra.append({from, end - from, QColor(group == 1 ? "#8250df" : "#0550ae")});
      }
      spans.append(extra);
      std::sort(spans.begin(), spans.end(), [](const Span &a, const Span &b) { return a.start < b.start; });
    }
    cache.insert(key, new Spans(spans), 128 + 2 * key.size() + spans.size() * sizeof(Span));
    return true;
  }
};

Lexer &lexer() {
  static thread_local Lexer instance;
  return instance;
}

struct Fence {
  int revision = 0, state = 0;
  QString marker, language;
  QList<Spans> lines;
};
struct LineData : QTextBlockUserData {
  QSharedPointer<Fence> fence;
  int line;
  LineData(QSharedPointer<Fence> f, int n) : fence(std::move(f)), line(n) {}
};

bool readFence(QTextBlock first, Fence &fence) {
  static const QRegularExpression start(R"(^ {0,3}(`{3,}|~{3,})[ \t]*(?:\{\.)?([a-zA-Z0-9_.#+-]+)(?:[\s}].*)?$)");
  const auto match = start.match(first.text());
  if (!match.hasMatch())
    return false;
  fence.language = registry().names.value(match.captured(2).toLower());
  if (fence.language.isEmpty())
    return false;
  fence.marker = match.captured(1);
  fence.revision = first.document()->revision();
  QString code;
  QList<int> offsets;
  for (auto b = first.next(); b.isValid(); b = b.next()) {
    const auto text = b.text();
    const auto trimmed = text.trimmed();
    if (trimmed.startsWith(fence.marker) && trimmed.count(fence.marker[0]) == trimmed.size())
      break;
    // Preserve the fast native fallback for unusually large input.
    if (text.size() > 4000 || code.size() + text.size() > 65536)
      return false;
    offsets.append(code.size());
    code += text + '\n';
  }
  Spans spans;
  if (!lexer().scan(fence.language, code, spans))
    return false;
  int next = 0;
  offsets.append(code.size());
  for (int i = 0; i + 1 < offsets.size(); ++i) {
    const int from = offsets[i], end = offsets[i+1] - 1;
    Spans line;
    while (next < spans.size() && spans[next].start < end) {
      const auto &span = spans[next];
      const int a = qMax(from, span.start), z = qMin(end, span.start + span.length);
      if (z > a)
        line.append({a - from, z - a, span.color});
      if (span.start + span.length > end)
        break;
      ++next;
    }
    fence.lines.append(line);
  }
  return true;
}
}

QVector<QColor> colors(const QString &language, const QString &code) {
  const auto id = registry().names.value(language);
  if (id.isEmpty() || code.size() > 65536)
    return {};
  for (const auto line : QStringView(code).tokenize(u'\n'))
    if (line.size() > 4000 || line.trimmed().startsWith(u"```"))
      return {};
  Spans spans;
  if (!lexer().scan(id, code + '\n', spans))
    return {};
  QVector<QColor> result(code.size());
  for (const auto &span : spans) {
    const int end = qMin(code.size(), span.start + span.length);
    for (int i = qMax(0, span.start); i < end; ++i)
      result[i] = span.color;
  }
  return result;
}

QStringList languages() {
  auto list = registry().grammars.keys();
  list.append({"systemverilog", "sh", "zsh", "shell", "html", "xml", "cuda", "vue", "svelte"});
  list.removeDuplicates();
  list.sort();
  return list;
}

int highlight(QTextBlock block, const QString &text, const QTextCharFormat &base,
              QList<QTextLayout::FormatRange> &ranges) {
  const auto prev = block.previous();
  auto *previous = prev.isValid() ? dynamic_cast<LineData *>(prev.userData()) : nullptr;
  auto *old = dynamic_cast<LineData *>(block.userData());
  if (old)
    block.setUserData(nullptr);
  if (!previous && ((prev.isValid() && MarkdownHighlighter::isCodeBlock(prev.userState())) ||
                     text.size() < 3 || (!text.startsWith('`') && !text.startsWith('~') &&
                                        !text.startsWith(' '))))
    return -1;
  int line = previous ? previous->line + 1 : -1;
  auto fence = previous ? previous->fence : QSharedPointer<Fence>();
  if (!fence || fence->revision != block.document()->revision()) {
    fence = QSharedPointer<Fence>::create();
    if (!readFence(block.document()->findBlockByNumber(block.blockNumber() - line - 1), *fence)) {
      // An edit inside a live fence can push it over the lexer limit. A
      // generation number is not a native language/tilde state.
      if (previous) {
        ranges.append({0, int(text.size()), base});
        return previous->fence->marker.startsWith('~') ? MarkdownHighlighter::CodeBlockTilde
                                                       : MarkdownHighlighter::CodeBlock;
      }
      return -1;
    }
    // A changed token can affect every following line of a multiline string.
    // Propagate rehighlighting up to the closing fence.
    static thread_local int generation = 600;
    generation = generation >= 1000000000 ? 600 : generation + 1;
    fence->state = generation;
  }
  if (line >= fence->lines.size())
    return fence->marker.startsWith('~') ? MarkdownHighlighter::CodeBlockTildeEnd
                                         : MarkdownHighlighter::CodeBlockEnd;
  block.setUserData(new LineData(fence, line));
  if (line >= 0) {
    ranges.append({0, int(text.size()), base});
    for (const auto &span : fence->lines.at(line)) {
      auto fmt = base;
      fmt.setForeground(span.color);
      ranges.append({span.start, span.length, fmt});
    }
  }
  return fence->state;
}
}
