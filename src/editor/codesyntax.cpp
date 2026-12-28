#include "editor/codesyntax.h"
#include "document/fenceboundary.h"
#include "document/markdown.h"
#include "editor/layouttrace.h"
#include "markdownhighlighter.h"
#include "storage/languagedata.h"
#include <QCache>
#include <QElapsedTimer>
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
  const QString path = LanguageData::path(QStringLiteral("syntax"), name);
  if (path.isEmpty())
    return {};
  QFile file(path);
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
  int marker = 0;
  QString language;
  QList<Spans> lines;
};
struct LineData : QTextBlockUserData {
  QSharedPointer<Fence> fence;
  int line;
  LineData(QSharedPointer<Fence> f, int n) : fence(std::move(f)), line(n) {}
};

bool readOpener(QStringView text, Fence &fence) {
  const auto token = RawCode::FenceBoundary::read(text);
  if (!token.marker) return false;
  fence.marker = token.marker;
  if (!token.bare) {
    const auto info = text.trimmed().sliced(qAbs(token.marker)).trimmed();
    static const QRegularExpression tag(R"(^(?:\{\.)?([a-zA-Z0-9_.#+-]+)(?:[\s}].*)?$)");
    const auto match = tag.matchView(info);
    if (match.hasMatch()) fence.language = registry().names.value(match.captured(1).toLower());
  }
  // Carry the actual width for anonymous and unsupported wide fences.
  // They need no tokenization or lookahead.
  return !fence.language.isEmpty() || qAbs(token.marker) > 3;
}

bool readFence(QTextBlock first, Fence &fence) {
  if (!readOpener(first.text(), fence))
    return false;
  fence.revision = first.document()->revision();
  if (fence.language.isEmpty()) return true;
  QString code;
  QList<int> offsets;
  for (auto b = first.next(); b.isValid(); b = b.next()) {
    const auto text = b.text();
    if (RawCode::FenceBoundary::read(text).closes(fence.marker))
      break;
    // Preserve the fast native fallback for unusually large input.
    if (text.size() > 4000 || code.size() + text.size() > LexerLimit)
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

// Use the native lexer on a single scratch line. Calling rehighlightBlock
// on the real document would also reformat every following line on a state
// change, bypassing the timer budget and erasing horizontal clipping.
class NativeLexer::Scanner : public MarkdownHighlighter {
  int input = NoState;
  QString previous;
  QList<QTextLayout::FormatRange> ink;
  void highlightBlock(const QString &text) override {
    setCurrentBlockState(input);
    highlightSyntax(text);
  }
public:
  QCache<QString, NativeTransition> transitions{128 * 1024};
  Scanner() {
    setDocument(new QTextDocument(this));
    document()->setUndoRedoEnabled(false);
    document()->setLayoutEnabled(false);
  }
  int initial(const QString &language) const {
    return _langStringToEnum.value(language, CodeBlock);
  }
  QList<QTextLayout::FormatRange> scan(const QString &text, int &state) {
    if (text.size() > 4000) return {};
    if (text != previous || state != input) {
      input = state;
      previous = text;
      document()->setPlainText(text);
      rehighlightBlock(document()->begin());
      ink.clear();
      for (const auto &r : document()->begin().layout()->formats()) {
        if (!r.format.hasProperty(QTextFormat::ForegroundBrush))
          continue;
        QTextCharFormat f;
        f.setProperty(SyntaxInk, true);
        f.setForeground(r.format.foreground());
        ink.append({r.start, r.length, f});
      }
    }
    state = document()->begin().userState();
    return ink;
  }
};

NativeLexer::NativeLexer() = default;
NativeLexer::~NativeLexer() = default;
NativeLexer::Scanner &NativeLexer::instance() {
  if (!scanner) scanner = std::make_unique<Scanner>();
  return *scanner;
}
int NativeLexer::initial(const QString &language) {
  return instance().initial(language.trimmed().toLower());
}
NativeTransition NativeLexer::transition(const QString &text, int base) {
  // Native highlightSyntax only changes its state on a block-comment
  // delimiter. Even these may be hidden by strings or line comments.
  if (text.size() > 4000 || (!text.contains(u"/*") && !text.contains(u"*/"))) return {};
  base &= ~1;
  auto &s = instance();
  const auto key = QChar(ushort(base)) + text;
  if (const auto *cached = s.transitions.object(key)) return *cached;
  int normal = base, continued = base+1;
  s.scan(text, normal);
  s.scan(text, continued);
  const NativeTransition result{quint8(normal & 1), quint8(continued & 1)};
  s.transitions.insert(key, new NativeTransition(result), 64 + 2*key.size());
  return result;
}
QList<QTextLayout::FormatRange> NativeLexer::ink(const QString &text, int &state) {
  if (LayoutTrace::current) ++LayoutTrace::current->lexerRows;
  return instance().scan(text, state);
}

static bool setInk(QTextBlock b, QList<QTextLayout::FormatRange> ranges) {
  const auto old = b.layout()->formats();
  // Clipping comes last: offscreen characters must stay transparent.
  for (const auto &r : old)
    if (!r.format.boolProperty(SyntaxInk))
      ranges.append(r);
  if (old == ranges) return false;
  b.layout()->setFormats(ranges);
  return true;
}

LongFences::LongFences() {
  timer.setSingleShot(true);
  QObject::connect(&timer, &QTimer::timeout, &timer, [this] { paintSlice(); });
}
LongFences::~LongFences() = default;
void LongFences::reset() {
  timer.stop();
  runs.clear();
  dirtyFirst = dirtyLast = {};
}
void LongFences::clear(QTextBlock b) {
  if (b.userState() != -1) {
    if (setInk(b, {}))
      const_cast<QTextDocument *>(b.document())->markContentsDirty(b.position(), b.length());
    b.setUserState(-1);
  }
}
void LongFences::add(const QTextBlock &first, const QTextBlock &last) {
  auto start = QTextCursor(first);
  start.setKeepPositionOnInsert(true);
  const auto language = first.blockFormat().stringProperty(QTextFormat::BlockCodeLanguage);
  const auto where = std::lower_bound(runs.begin(), runs.end(), first.position(),
      [](const Run &run, int pos) { return run.first.position() < pos; });
  runs.insert(where, Run{start, QTextCursor(last), start, QTextCursor(last), language});
  timer.start(0);
}
void LongFences::discard(int first, int end) {
  auto from = std::lower_bound(runs.begin(), runs.end(), first,
      [](const Run &run, int row) { return run.last.blockNumber() < row; });
  auto to = from;
  while (to != runs.end() && to->first.blockNumber() < end) ++to;
  if (from != to) runs.erase(from,to);
  if (runs.isEmpty()) {
    timer.stop();
    dirtyFirst = dirtyLast = {};
  }
}
bool LongFences::changed(QTextDocument *doc, int pos, int added) {
  auto it = std::lower_bound(runs.begin(), runs.end(), pos,
      [](const Run &run, int p) { return run.last.position() < p; });
  if (it != runs.end()) {
    auto &run = *it;
    if (run.first.isNull() || run.first.document() != doc ||
        pos < run.first.block().position() + run.first.block().length() ||
        pos + added >= run.last.block().position())
      return false;
    const auto first = doc->findBlock(pos), last = doc->findBlock(pos + added);
    for (auto b = first; b.isValid() && b.position() <= last.position(); b = b.next()) {
      const auto f = b.blockFormat();
      if (!Markdown::code(b) ||
          f.stringProperty(QTextFormat::BlockCodeLanguage) != run.language)
        return false;
    }
    if (windowed && windowed()) {
      // A deletion may put this fence back on the short lexer path.
      const auto end = run.last.block();
      if (end.position()+end.length()-1-run.first.block().position() <= LexerLimit)
        return false;
      // A changed input state can affect a projected leaf much later in
      // this fence. Notify after contentsChange, without visiting the gap.
      if (dirtyFirst.isNull() || first.position() < dirtyFirst.position())
        dirtyFirst = QTextCursor(first);
      if (dirtyLast.isNull() || end.position() > dirtyLast.position())
        dirtyLast = QTextCursor(end);
      timer.start(0);
      return true;
    }
    if (run.next.isNull() || first.position() < run.next.position()) {
      run.next = QTextCursor(first);
      run.next.setKeepPositionOnInsert(true);
    }
    if (run.through.isNull() || last.position() > run.through.position())
      run.through = QTextCursor(last);
    timer.start(60);
    return true;
  }
  return false;
}
void LongFences::paintSlice() {
  if (windowed && windowed()) {
    if (!dirtyFirst.isNull() && !dirtyLast.isNull()) {
      const int first = dirtyFirst.blockNumber(), end = dirtyLast.blockNumber()+1;
      dirtyFirst = dirtyLast = {};
      if (refreshRows) refreshRows(first, end);
    }
    return;
  }
  QElapsedTimer elapsed;
  elapsed.start();
  for (auto &run : runs) {
    if (run.next.isNull())
      continue;
    auto b = run.next.block();
    auto *doc = run.next.document();
    const int start = b.position();
    int end = start;
    int lines = 0;
    bool changed = false;
    int state = b == run.first.block() ? lexer.initial(run.language) : b.previous().userState();
    while (b.isValid()) {
      const int old = b.userState();
      changed |= setInk(b, lexer.ink(b.text(), state));
      end = b.position() + b.length();
      b.setUserState(state);
      if (b == run.last.block() || (b.position() >= run.through.position() && state == old)) {
        b = {};
        break;
      }
      b = b.next();
      // markContentsDirty shapes the changed lines after lexing. Cap that
      // work too, especially when many identical lines hit the scan cache.
      if (++lines >= 64 || elapsed.elapsed() >= 2)
        break;
    }
    run.next = b.isValid() ? QTextCursor(b) : QTextCursor();
    if (b.isValid())
      run.next.setKeepPositionOnInsert(true);
    else
      run.through = {};
    if (changed) doc->markContentsDirty(start, end - start);
    if (b.isValid() || elapsed.elapsed() >= 2) {
      timer.start(5);
      return;
    }
  }
}

QVector<QColor> colors(const QString &language, const QString &code) {
  const auto id = registry().names.value(language);
  if (id.isEmpty() || code.size() > LexerLimit)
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

bool supportsFence(QStringView opener) {
  Fence fence;
  return readOpener(opener, fence) && !fence.language.isEmpty();
}

int highlight(QTextBlock block, const QString &text, const QTextCharFormat &base,
              QList<QTextLayout::FormatRange> &ranges, int restartFrom) {
  const auto prev = restartFrom == -2 ? block.previous() : QTextBlock();
  auto *previous = prev.isValid() ? dynamic_cast<LineData *>(prev.userData()) : nullptr;
  auto *old = dynamic_cast<LineData *>(block.userData());
  if (old)
    block.setUserData(nullptr);
  if (restartFrom == -3) return -1; // Already in a native code block.
  if (restartFrom < 0 && !previous &&
      ((prev.isValid() && MarkdownHighlighter::isCodeBlock(prev.userState())) ||
       text.size() < 3 || (!text.startsWith('`') && !text.startsWith('~') && !text.startsWith(' '))))
    return -1;
  // Fence::lines excludes both delimiters. Only the projected block gets
  // LineData, so subsequent rows can continue without touching earlier ones.
  const int line = restartFrom >= 0 ? block.blockNumber() - restartFrom - 1
                                   : previous ? previous->line + 1 : -1;
  if (line < -1)
    return -1;
  auto fence = previous ? previous->fence : QSharedPointer<Fence>();
  if (!fence || fence->revision != block.document()->revision()) {
    fence = QSharedPointer<Fence>::create();
    if (!readFence(block.document()->findBlockByNumber(block.blockNumber() - line - 1), *fence)) {
      // An edit inside a live fence can push it over the lexer limit. A
      // generation number is not a native language/tilde state.
      if (previous) {
        ranges.append({0, int(text.size()), base});
        return previous->fence->marker < 0 ? MarkdownHighlighter::CodeBlockTilde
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
  if (fence->language.isEmpty()) {
    if (line >= 0 && RawCode::FenceBoundary::read(text).closes(fence->marker))
      return fence->marker < 0 ? MarkdownHighlighter::CodeBlockTildeEnd : MarkdownHighlighter::CodeBlockEnd;
    block.setUserData(new LineData(fence, line));
    if (line >= 0) ranges.append({0, int(text.size()), base});
    return fence->state;
  }
  if (restartFrom >= 0 && line > fence->lines.size())
    return -1;
  if (line >= fence->lines.size())
    return fence->marker < 0 ? MarkdownHighlighter::CodeBlockTildeEnd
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
