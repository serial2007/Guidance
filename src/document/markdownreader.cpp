#include "document/markdownblocks.h"
#include "document/formulasource.h"
#include <md4c.h>
#include <limits>

namespace Markdown {
namespace {
constexpr unsigned readerFlags = MD_FLAG_NOINDENTEDCODEBLOCKS | MD_FLAG_PERMISSIVEAUTOLINKS |
                                 MD_FLAG_TABLES | MD_FLAG_STRIKETHROUGH |
                                 MD_FLAG_TASKLISTS | MD_FLAG_UNDERLINE;
// Consume structure before constructing Qt objects. A list owns its items,
// a table owns its cell grid and an image owns all of its label events.
QString utf8(const MD_CHAR *text, MD_SIZE size) {
  if (!size) return {};
  return QStringDecoder(QStringDecoder::Utf8, QStringConverter::Flag::Stateless |
                        QStringConverter::Flag::ConvertInitialBom)(QByteArrayView(text, size));
}

QString attribute(const MD_ATTRIBUTE &a) {
  if (!a.size) return {};
  if (!a.substr_types) return utf8(a.text, a.size);
  QString value;
  for (unsigned i = 0; a.substr_offsets[i] < a.size; ++i) {
    const auto start = a.substr_offsets[i];
    auto part = utf8(a.text + start, a.substr_offsets[i+1]-start);
    value += a.substr_types[i] == MD_TEXT_ENTITY ? SourceFormat::decodeEntities(part) : part;
  }
  return value;
}

void linkStyle(QTextCharFormat &format, const QString &url, const QString &title) {
  format.setAnchor(true);
  format.setAnchorHref(url);
  format.setForeground(paperPalette().link());
  if (!title.isEmpty()) format.setToolTip(title);
}

void codeFace(QTextCharFormat &format) {
  // A code marker selects a face, never an authored size.
  format.setFontFixedPitch(true);
  format.setFontFamilies(QFontDatabase::systemFont(QFontDatabase::FixedFont).families());
}

QColor cssColor(const QString &value) {
  if (!value.startsWith("rgb")) return QColor(value);
  static const QRegularExpression rgb(
      R"(^rgba?\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)(?:\s*,\s*([\d.]+))?\s*\)$)");
  const auto m = rgb.match(value);
  if (!m.hasMatch()) return {};
  auto channel = [&](int i) { return qBound(0, m.captured(i).toInt(), 255); };
  QColor result(channel(1), channel(2), channel(3));
  if (m.hasCaptured(4)) result.setAlphaF(qBound(0., m.captured(4).toDouble(), 1.));
  return result;
}

void inlineStyle(QTextCharFormat &format, const QString &css) {
  // Keep declarations that the writer does not regenerate on this span.
  // Attaching them to the active face also covers nested markup, without
  // inserting synthetic runs that disturb emphasis or space boundaries.
  static const QRegularExpression native(
      R"(^(?:font-family:\s*.+|font-size:\s*[\d.]+pt|font-weight:\s*(?:700|bold)|font-style:\s*italic|(?:background-)?color:\s*(?:#[\da-f]{3,8}|[a-z]+)|vertical-align:\s*(?:sub|super)|text-decoration:\s*(?:none|underline|line-through|underline line-through))$)",
      QRegularExpression::CaseInsensitiveOption);
  QStringList extra;
  const auto inherited = format.stringProperty(InlineMeta::ExtraCss);
  if (!inherited.isEmpty()) extra << inherited;
  for (const auto &rule : SourceFormat::declarations(css)) {
    const auto key = rule.section(':', 0, 0).trimmed().toLower();
    auto value = rule.section(':', 1).trimmed();
    if (key == "--guidance-font-queue") {
      QStringList families;
      for (const auto &name : value.split(',', Qt::SkipEmptyParts))
        families << QUrl::fromPercentEncoding(name.toUtf8());
      format.setProperty(FontMeta::Queue, families);
      continue;
    }
    if (key == "--guidance-english") {
      format.setProperty(FontMeta::English, QUrl::fromPercentEncoding(value.toUtf8()));
      continue;
    }
    if (!native.match(rule).hasMatch()) extra << rule;
    if (key.startsWith("--") || value.contains("var(", Qt::CaseInsensitive)) continue;
    if (key != "font-family") value = value.toLower();
    if (key == "font-family") {
      QStringList names;
      for (auto family : value.split(',', Qt::SkipEmptyParts)) {
        family = family.trimmed();
        if (family.size() >= 2 && family.front() == family.back() &&
            (family.front() == QChar(39) || family.front() == '"'))
          family = family.mid(1, family.size()-2);
        if (!family.isEmpty()) names << family;
      }
      if (!names.isEmpty()) format.setFontFamilies(names);
    } else if (key == "font-size") {
      const auto size = value.chopped(qMin(2, int(value.size()))).toDouble();
      if (size > 0 && std::isfinite(size)) {
        if (value.endsWith("pt", Qt::CaseInsensitive)) format.setFontPointSize(size);
        else if (value.endsWith("px", Qt::CaseInsensitive)) format.setFontPointSize(size * 0.75);
      }
    } else if ((key == "letter-spacing" || key == "word-spacing") && value.endsWith("px")) {
      bool ok = false;
      const auto amount = value.chopped(2).toDouble(&ok);
      if (!ok || !std::isfinite(amount)) continue;
      if (key == "letter-spacing") {
        format.setFontLetterSpacingType(QFont::AbsoluteSpacing);
        format.setFontLetterSpacing(amount);
      } else {
        format.setFontWordSpacing(amount);
      }
    } else if (key == "font-weight") {
      format.setFontWeight(value == "bold" || value.toInt() >= 600 ? QFont::Bold : QFont::Normal);
    } else if (key == "font-style") {
      format.setFontItalic(value == "italic" || value == "oblique");
    } else if (key == "text-decoration") {
      format.setFontUnderline(value.contains("underline"));
      format.setFontStrikeOut(value.contains("line-through"));
      format.setFontOverline(value.contains("overline"));
    } else if (key == "vertical-align") {
      if (value == "super") format.setVerticalAlignment(QTextCharFormat::AlignSuperScript);
      if (value == "sub") format.setVerticalAlignment(QTextCharFormat::AlignSubScript);
    } else if (key == "color" || key == "background-color" || key == "background") {
      const auto ink = cssColor(value);
      if (ink.isValid()) {
        if (key == "color") format.setForeground(ink);
        else format.setBackground(ink);
      }
    }
  }
  if (!extra.isEmpty()) format.setProperty(InlineMeta::ExtraCss, extra.join(';'));
}

class Reader final {
  QTextCursor cursor;
  bool started = false;
  int quotes = 0;
  struct List {
    QTextListFormat format;
    QTextList *group = nullptr;
    bool pending = false;
    QTextBlockFormat::MarkerType marker = QTextBlockFormat::MarkerType::NoMarker;
  };
  QList<List> lists;
  QTextTable *grid = nullptr;
  int row = -1, column = -1;
  QTextCharFormat face;
  QList<QTextCharFormat> spans;
  struct Tag { QString name; QTextCharFormat before; };
  QList<Tag> tags;
  QTextImageFormat image;
  int imageDepth = 0;
  QString alt, html;
  bool htmlBlock = false, literalCode = false, codeBreak = false;

  bool itemPending() const { return !lists.isEmpty() && lists.last().pending; }
  void block(QTextBlockFormat f = {}, const QTextCharFormat &initial = {}) {
    tags.clear();
    face = initial;
    if (quotes) {
      f.setProperty(QTextFormat::BlockQuoteLevel, quotes);
      f.setLeftMargin(40 * quotes);
      f.setRightMargin(40 * quotes);
    }
    if (itemPending()) f.setMarker(lists.last().marker);
    else if (!lists.isEmpty()) f.setIndent(lists.size());
    if (started) cursor.insertBlock(f, initial);
    else {
      cursor.setBlockFormat(f);
      cursor.setBlockCharFormat(initial);
      started = true;
    }
    if (itemPending()) {
      auto &owner = lists.last();
      if (owner.group) owner.group->add(cursor.block());
      else owner.group = cursor.createList(owner.format);
      owner.pending = false;
    }
  }
  void paragraph() {
    QTextBlockFormat f;
    f.setTopMargin(6);
    f.setBottomMargin(6);
    block(f);
  }
  void ensureItem() {
    // Tight lists omit the paragraph event. Empty items have no text
    // event at all, but must still acquire exactly one real paragraph.
    if (itemPending()) paragraph();
  }

  void insertImage(QTextImageFormat object) {
    if (face.isAnchor()) {
      object.setAnchor(true);
      object.setAnchorHref(face.anchorHref());
      object.setToolTip(face.toolTip());
    }
    cursor.insertImage(object);
  }

  void inlineHtml(const QString &tag) {
    static const QRegularExpression element(R"(^<(/?)([a-zA-Z][a-zA-Z0-9-]*)\b)");
    const auto match = element.match(tag);
    if (!match.hasMatch()) return;
    const auto name = match.captured(2).toLower();
    if (!match.captured(1).isEmpty()) {
      if (!tags.isEmpty() && tags.last().name == name) face = tags.takeLast().before;
      return;
    }
    if (name == "br") {
      cursor.insertText(QString(QChar::LineSeparator), face);
      return;
    }
    static const QRegularExpression attributes(
        R"rx(\s([a-zA-Z][\w:-]*)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+)))rx");
    QHash<QString,QString> attrs;
    for (const auto &m : attributes.globalMatch(tag))
      attrs.insert(m.captured(1).toLower(), SourceFormat::decodeEntities(m.capturedView(m.lastCapturedIndex())));
    if (name == "img") {
      QTextImageFormat img;
      img.setName(attrs.value("src"));
      img.setProperty(QTextFormat::ImageAltText, attrs.value("alt"));
      img.setProperty(QTextFormat::ImageTitle, attrs.value("title"));
      if (attrs.value("width").toDouble() > 0) img.setWidth(attrs.value("width").toDouble());
      if (attrs.value("height").toDouble() > 0) img.setHeight(attrs.value("height").toDouble());
      insertImage(img);
      return;
    }
    if (tag.endsWith("/>")) return;
    tags.append({name, face});
    if (name == "a" && attrs.contains("href")) linkStyle(face, attrs.value("href"), attrs.value("title"));
    else if (name == "b" || name == "strong") face.setFontWeight(QFont::Bold);
    else if (name == "i" || name == "em") face.setFontItalic(true);
    else if (name == "s" || name == "strike" || name == "del") face.setFontStrikeOut(true);
    else if (name == "u" || name == "ins") face.setFontUnderline(true);
    else if (name == "code" || name == "tt") codeFace(face);
    else if (name == "sub") face.setVerticalAlignment(QTextCharFormat::AlignSubScript);
    else if (name == "sup") face.setVerticalAlignment(QTextCharFormat::AlignSuperScript);
    else if (name == "font") {
      if (attrs.contains("face")) face.setFontFamilies({attrs.value("face")});
      const QColor color(attrs.value("color"));
      if (color.isValid()) face.setForeground(color);
    }
    if (attrs.contains("style")) inlineStyle(face, attrs.value("style"));
  }

  int enter(MD_BLOCKTYPE type, void *detail) {
    switch (type) {
    case MD_BLOCK_QUOTE: ++quotes; break;
    case MD_BLOCK_UL:
    case MD_BLOCK_OL: {
      ensureItem();
      QTextListFormat format;
      format.setIndent(lists.size()+1);
      if (type == MD_BLOCK_UL) {
        const auto mark = static_cast<MD_BLOCK_UL_DETAIL *>(detail)->mark;
        format.setStyle(mark == '*' ? QTextListFormat::ListCircle :
                        mark == '+' ? QTextListFormat::ListSquare : QTextListFormat::ListDisc);
      } else {
        const auto &ol = *static_cast<MD_BLOCK_OL_DETAIL *>(detail);
        format.setStyle(QTextListFormat::ListDecimal);
        format.setNumberSuffix(QString(QChar::fromLatin1(ol.mark_delimiter)));
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
        format.setStart(ol.start);
#endif
      }
      lists.append(List{format});
      break;
    }
    case MD_BLOCK_LI: {
      const auto &item = *static_cast<MD_BLOCK_LI_DETAIL *>(detail);
      auto &owner = lists.last();
      owner.pending = true;
      using Marker = QTextBlockFormat::MarkerType;
      owner.marker = !item.is_task ? Marker::NoMarker :
                     item.task_mark == ' ' ? Marker::Unchecked : Marker::Checked;
      break;
    }
    case MD_BLOCK_P: paragraph(); break;
    case MD_BLOCK_H: {
      const int level = static_cast<MD_BLOCK_H_DETAIL *>(detail)->level;
      QTextBlockFormat f;
      f.setHeadingLevel(level);
      QTextCharFormat font;
      font.setFontWeight(QFont::Bold);
      font.setProperty(QTextFormat::FontSizeAdjustment, 4-level);
      block(f, font);
      break;
    }
    case MD_BLOCK_HR: {
      QTextBlockFormat f;
      f.setProperty(QTextFormat::BlockTrailingHorizontalRulerWidth, 1);
      block(f);
      break;
    }
    case MD_BLOCK_CODE: {
      const auto &code = *static_cast<MD_BLOCK_CODE_DETAIL *>(detail);
      auto f = openFence(QString(QChar::fromLatin1(code.fence_char)), attribute(code.lang));
      if (!f.hasProperty(QTextFormat::BlockCodeFence)) return 1;
      f.setNonBreakableLines(true);
      QTextCharFormat font;
      codeFace(font);
      block(f, font);
      literalCode = true;
      codeBreak = false;
      break;
    }
    case MD_BLOCK_HTML: htmlBlock = true; break;
    case MD_BLOCK_TABLE: {
      ensureItem();
      const auto &t = *static_cast<MD_BLOCK_TABLE_DETAIL *>(detail);
      const auto rows = quint64(t.head_row_count)+t.body_row_count;
      if (!t.col_count || !rows || rows*t.col_count >= std::numeric_limits<int>::max()) return 1;
      QTextTableFormat f;
      f.setCellPadding(4);
      f.setBorderCollapse(true);
      grid = cursor.insertTable(int(rows), int(t.col_count), f);
      if (!grid) return 1;
      row = -1;
      started = true;
      break;
    }
    case MD_BLOCK_TR: ++row; column = -1; break;
    case MD_BLOCK_TH:
    case MD_BLOCK_TD: {
      if (!grid || row >= grid->rows() || ++column >= grid->columns()) return 1;
      cursor = grid->cellAt(row, column).firstCursorPosition();
      face = {};
      tags.clear();
      const auto align = static_cast<MD_BLOCK_TD_DETAIL *>(detail)->align;
      if (align != MD_ALIGN_DEFAULT) {
        QTextBlockFormat f;
        f.setAlignment(align == MD_ALIGN_CENTER ? Qt::AlignHCenter :
                       align == MD_ALIGN_RIGHT ? Qt::AlignRight : Qt::AlignLeft);
        f.setProperty(TableMeta::ColumnAlignment, int(f.alignment()));
        cursor.setBlockFormat(f);
      }
      break;
    }
    default: break;
    }
    return 0;
  }

  void leave(MD_BLOCKTYPE type) {
    switch (type) {
    case MD_BLOCK_QUOTE: --quotes; break;
    case MD_BLOCK_LI: ensureItem(); break;
    case MD_BLOCK_UL:
    case MD_BLOCK_OL: lists.removeLast(); break;
    case MD_BLOCK_CODE: literalCode = codeBreak = false; break;
    case MD_BLOCK_TABLE:
      cursor.setPosition(grid->lastPosition()+1);
      grid = nullptr;
      break;
    case MD_BLOCK_HTML:
      if (!html.trimmed().startsWith("<!--")) {
        block();
        // MD4C terminates an HTML block with a source line ending. The
        // paragraph owns that boundary. Passing it to Qt creates a space.
        if (html.endsWith(u'\n')) html.chop(1);
        cursor.insertHtml(html);
      }
      html.clear();
      htmlBlock = false;
      break;
    default: break;
    }
  }
  void open(MD_SPANTYPE type, void *detail) {
    ensureItem();
    spans.append(face);
    switch (type) {
    case MD_SPAN_EM: face.setFontItalic(true); break;
    case MD_SPAN_STRONG: face.setFontWeight(QFont::Bold); break;
    case MD_SPAN_U: face.setFontUnderline(true); break;
    case MD_SPAN_DEL: face.setFontStrikeOut(true); break;
    case MD_SPAN_CODE: codeFace(face); break;
    case MD_SPAN_A: {
      const auto &a = *static_cast<MD_SPAN_A_DETAIL *>(detail);
      linkStyle(face, attribute(a.href), attribute(a.title));
      break;
    }
    case MD_SPAN_IMG: {
      if (imageDepth++) break;
      const auto &img = *static_cast<MD_SPAN_IMG_DETAIL *>(detail);
      image = QTextImageFormat();
      image.setName(attribute(img.src));
      image.setProperty(QTextFormat::ImageTitle, attribute(img.title));
      break;
    }
    default: break;
    }
  }
  void close(MD_SPANTYPE type) {
    face = spans.takeLast();
    if (type == MD_SPAN_IMG && !--imageDepth) {
      // Emit exactly once, even for an empty alt or multiple inline runs.
      image.setProperty(QTextFormat::ImageAltText, alt);
      insertImage(image);
      alt.clear();
    }
  }
  void text(MD_TEXTTYPE type, QString value) {
    ensureItem();
    if (type == MD_TEXT_ENTITY) value = SourceFormat::decodeEntities(value);
    if (imageDepth) {
      alt += value;
    } else if (literalCode) {
      // MD4C terminates every line with LF. Only the next payload proves
      // that a pending LF belongs between two real code lines.
      for (auto part : QStringView(value).tokenize(u'\n')) {
        if (part.isEmpty() && part.data() == value.constData()+value.size()) break;
        if (codeBreak) {
          auto f = cursor.blockFormat();
          f.setObjectIndex(-1);
          f.clearProperty(QTextFormat::BlockMarker);
          f.setIndent(lists.size());
          cursor.insertBlock(f, face);
        }
        if (!part.isEmpty()) cursor.insertText(part.toString(), face);
        codeBreak = part.data()+part.size() < value.constData()+value.size();
      }
    } else if (htmlBlock) {
      html += value;
    } else if (type == MD_TEXT_HTML) {
      inlineHtml(value);
    } else if (type == MD_TEXT_BR) {
      const auto active = face;
      paragraph();
      face = active;
    } else {
      cursor.insertText(type == MD_TEXT_SOFTBR ? QStringLiteral(" ") : value, face);
    }
  }

public:
  explicit Reader(QTextDocument *doc) : cursor(doc) {}
  bool parse(const QByteArray &bytes) {
    if (bytes.size() > std::numeric_limits<MD_SIZE>::max()) return false;
    MD_PARSER parser{};
    parser.flags = readerFlags;
    parser.enter_block = [](MD_BLOCKTYPE t, void *d, void *self) { return static_cast<Reader *>(self)->enter(t,d); };
    parser.leave_block = [](MD_BLOCKTYPE t, void *, void *self) { static_cast<Reader *>(self)->leave(t); return 0; };
    parser.enter_span = [](MD_SPANTYPE t, void *d, void *self) { static_cast<Reader *>(self)->open(t,d); return 0; };
    parser.leave_span = [](MD_SPANTYPE t, void *, void *self) { static_cast<Reader *>(self)->close(t); return 0; };
    parser.text = [](MD_TEXTTYPE t, const char *s, MD_SIZE n, void *self) {
      static_cast<Reader *>(self)->text(t, utf8(s,n));
      return 0;
    };
    cursor.beginEditBlock();
    const int error = md_parse(bytes.constData(), MD_SIZE(bytes.size()), &parser, this);
    cursor.endEditBlock();
    return error == 0;
  }
};
void markBreak(QTextCursor &cursor) {
  QTextBlockFormat format;
  format.setProperty(BlockMeta::HardBreak, true);
  if (!cursor.blockFormat().hasProperty(LayoutMeta::ParagraphDefault))
    format.setBottomMargin(paragraphGap(cursor.document()));
  cursor.mergeBlockFormat(format);
}

BlockKind endOwner(QTextDocument *doc) {
  const auto last = doc->lastBlock();
  if (last.length() == 1 && last.previous().isValid() && QTextCursor(last.previous()).currentTable())
    return BlockKind::Table;
  return blockKind(last);
}
} // namespace

// Legacy HTML can still describe an old heading after its Markdown prefix
// was removed. Check structure at import, without building a second document.
// Only reconcile a complete, unambiguous paragraph. Rich-only input and
// fragments that cannot be paired retain their original formatting.
QHash<int, int> companionHeadingChanges(const QTextDocument *doc, const QString &source) {
  if (source.isEmpty()) return {};
  struct Check {
    struct Candidate { int block, level = 0, matches = 0; };
    QHash<QString, Candidate> candidates;
    QString text;
    int level = 0;
    bool supported = true;
    void finish() {
      if (supported && !text.isEmpty()) {
        auto found = candidates.find(text);
        if (found != candidates.end()) {
          found->level = level;
          ++found->matches;
        }
      }
      text.clear();
      level = 0;
      supported = true;
    }
  } check;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (!b.blockFormat().headingLevel() || b.length() <= 1) continue;
    const auto text = b.text();
    check.candidates.insert(text, {check.candidates.contains(text) ? -1 : b.blockNumber()});
  }
  if (check.candidates.isEmpty()) return {};
  MD_PARSER parser{};
  parser.flags = readerFlags;
  parser.enter_block = [](MD_BLOCKTYPE type, void *detail, void *ctx) {
    auto &state = *static_cast<Check *>(ctx);
    state.finish();
    if (type == MD_BLOCK_H) state.level = static_cast<MD_BLOCK_H_DETAIL *>(detail)->level;
    state.supported = type == MD_BLOCK_P || type == MD_BLOCK_LI || type == MD_BLOCK_H;
    return 0;
  };
  parser.leave_block = [](MD_BLOCKTYPE, void *, void *ctx) { static_cast<Check *>(ctx)->finish(); return 0; };
  parser.enter_span = [](MD_SPANTYPE type, void *, void *ctx) {
    if (type == MD_SPAN_IMG) static_cast<Check *>(ctx)->supported = false;
    return 0;
  };
  parser.leave_span = [](MD_SPANTYPE, void *, void *) { return 0; };
  parser.text = [](MD_TEXTTYPE type, const MD_CHAR *s, MD_SIZE n, void *ctx) {
    auto &state = *static_cast<Check *>(ctx);
    if (type == MD_TEXT_NORMAL && state.supported) state.text += utf8(s, n);
    else if (type != MD_TEXT_HTML) state.supported = false;
    return 0;
  };
  const auto bytes = source.toUtf8();
  if (bytes.size() > std::numeric_limits<MD_SIZE>::max() ||
      md_parse(bytes.constData(), MD_SIZE(bytes.size()), &parser, &check)) return {};
  QHash<int, int> changes;
  for (const auto &item : std::as_const(check.candidates))
    if (item.block >= 0 && item.matches == 1 &&
        doc->findBlockByNumber(item.block).blockFormat().headingLevel() != item.level)
      changes.insert(item.block, item.level);
  return changes;
}

void appendEmptyParagraphs(QTextDocument *doc, int count) {
  if (!count) return;
  QTextCursor end(doc->lastBlock());
  end.movePosition(QTextCursor::EndOfBlock);
  const auto paragraph = standardParagraphFormat(doc);
  end.beginEditBlock();
  for (int n = 0; n < count; ++n) {
    if (bodyLine(end.block())) markBreak(end);
    end.insertBlock(paragraph, QTextCharFormat());
  }
  end.endEditBlock();
}

// CSS escapes, strings and comments make their contents opaque to bracket
// matching. Check the physical spelling only, without resolving properties.
static constexpr char16_t cssCloser(char16_t token) {
  return token == u'(' ? u')' : token == u'[' ? u']' : token == u'{' ? u'}' : 0;
}
static_assert(cssCloser(u'{') == u'}' && cssCloser(u'(') == u')' &&
              cssCloser(u'[') == u']' && !cssCloser(u'}'));
static bool closedCss(QStringView value) {
  QString expected;
  QChar quote;
  for (qsizetype i = 0; i < value.size(); ++i) {
    const auto c = value[i];
    if (c == u'\\') {
      if (++i == value.size()) return false;
    } else if (!quote.isNull()) {
      if (c == quote) quote = {};
      else if (c == u'\n') return false;
    } else if (c == u'\'' || c == u'"') quote = c;
    else if (c == u'/' && i+1 < value.size() && value[i+1] == u'*') {
      const auto end = value.indexOf(u"*/",i+2);
      if (end < 0) return false;
      i = end+1;
    } else if (auto close = cssCloser(c.unicode())) expected += close;
    else if (c == u')' || c == u']' || c == u'}') {
      if (expected.isEmpty() || expected.back()!=c) return false;
      expected.chop(1);
    }
  }
  return expected.isEmpty() && quote.isNull();
}
// Ask the same Markdown parser which punctuation is left as text. Code,
// escapes, URL destinations, and matched formatting do not open a second
// construct. Markdown permits literal punctuation, so require a marker
// at a content boundary, not an operator, numeric range or identifier.
static bool unmatchedInline(QStringView line) {
  // Include the start of a label even before the user types "](".
  static const QRegularExpression possible(R"([*_$~\x60\\]|\]\(|\[|</?[a-zA-Z])");
  if (!possible.matchView(line).hasMatch()) return false;
  auto text = line.toString();
  static const QRegularExpression escapes(R"rx((\x60++)[^\n]*?\1|\\(.))rx");
  if (text.contains(u'\\')) {
    const auto original = text;
    for (const auto &m : escapes.globalMatch(original)) {
      if (!m.hasCaptured(2)) continue;
      // A backslash also quotes ordinary Markdown punctuation. A complete
      // TeX span was already consumed before the Markdown lexer runs.
      const auto escaped = m.capturedView(2).front();
      if (escaped == u'(' || escaped == u'[') {
        const auto tail = QStringView(original).sliced(m.capturedEnd());
        const auto close = escaped == u'(' ? u')' : u']';
        if (!tail.contains(close) && !tail.contains(u'&')) return true;
      }
      text[m.capturedStart()] = text[m.capturedStart()+1] = u'x';
    }
  }
  const auto bytes = cjkInlineBoundaries(text).toUtf8();
  struct Check {
    bool damaged = false;
    int brackets = 0;
    void literal(QByteArrayView part) {
      if (part.contains('$') || part.contains('`') || part.contains("](") ||
          part.contains("![")) {
        damaged = true;
        return;
      }
      const auto underscores = part.count('_');
      for (qsizetype i = 0; i < part.size();) {
        const char c = part[i++];
        if (c == '[') ++brackets;
        if (c == ']' && brackets) --brackets;
        if (c != '*' && c != '~' && c != '_') continue;
        const auto start = i-1;
        while (i < part.size() && part[i] == c) ++i;
        if (c == '~' && i-start == 1) continue;
        // MD4C leaves a pair literal when one edge is inside an identifier.
        if (c == '_' && underscores > i-start) continue;
        const bool left = start && !QChar::fromLatin1(part[start-1]).isSpace();
        const bool right = i < part.size() && !QChar::fromLatin1(part[i]).isSpace();
        // A delimiter run can be the entire unfinished row. Block rules
        // and matched spans have already been consumed by the parser.
        const bool identifier = c == '_' && left && right;
        if (left != right || (i-start >= 2 && !identifier)) damaged = true;
      }
    }
  } check;
  MD_PARSER parser{};
  parser.flags = readerFlags;
  parser.enter_block = parser.leave_block = [](MD_BLOCKTYPE,void*,void*) { return 0; };
  parser.enter_span = parser.leave_span = [](MD_SPANTYPE,void*,void*) { return 0; };
  parser.text = [](MD_TEXTTYPE type, const char *p, MD_SIZE n, void *data) {
    if (type == MD_TEXT_NORMAL) static_cast<Check *>(data)->literal({p, n});
    return 0;
  };
  md_parse(bytes.constData(), MD_SIZE(bytes.size()), &parser, &check);
  return check.damaged || check.brackets;
}

QList<SourceLines::Range> SourceLines::damaged(const QString &source) {
  static const QRegularExpression syntax(R"([*_$~\x60\\<\[\]|])");
  if (!syntax.match(source).hasMatch()) return {};
  struct Line {
    int first, end;
    bool opaque = false, broken = false, table = false;
  };
  QVector<Line> lines;
  for (const auto text : QStringView(source).tokenize(u'\n')) {
    const int start = int(text.data()-source.constData());
    lines.append({start, start+int(text.size())});
  }
  auto lineAt = [&](int n) {
    const auto &r = lines.at(n);
    return QStringView(source).sliced(r.first,r.end-r.first);
  };

  // Only a complete fence owns its payload. Once a container ends or
  // EOF is reached, release the following lines to the normal grammar.
  // A suffix bound avoids rescanning runs of unmatched language headers.
  QString input = source;
  if (source.contains(u"```") || source.contains(u"~~~")) {
    // Use the largest remaining closer *of each kind*. Repeated
    // unmatched openers cannot each scan to a shorter/different closer.
    QVector<QPair<int,int>> closers(lines.size()+1);
    for (int i = int(lines.size())-1; i >= 0; --i) {
      closers[i] = closers[i+1];
      const auto line = lineAt(i).trimmed();
      if (line.isEmpty() || (line.back() != u'`' && line.back() != u'~')) continue;
      int length = 1;
      while (length < line.size() && line[line.size()-1-length]==line.back()) ++length;
      auto &limit = line.back()==u'`' ? closers[i].first : closers[i].second;
      limit = qMax(limit, length);
    }
    SourceFormat::InlineContext context;
    int open = -1;
    for (int i = 0; i <= lines.size(); ++i) {
      const auto state = i == lines.size() ? SourceFormat::InlineContext::Prose : context.scan(lineAt(i)).kind;
      if (state == SourceFormat::InlineContext::Payload) continue;
      if (state == SourceFormat::InlineContext::Close) {
        for (int j = open; j <= i; ++j) lines[j].opaque = true;
        open = -1;
        continue;
      }
      if (open < 0 && state == SourceFormat::InlineContext::Open) {
        open = i;
        const auto marker = context.delimiter();
        const auto limit = marker > 0 ? closers[i+1].first : closers[i+1].second;
        if (qAbs(marker) <= limit) continue;
      }
      if (open >= 0) {
        auto &line = lines[open];
        line.broken = true;
        std::fill(input.begin()+line.first,input.begin()+line.end,u' ');
        context = {};
        i = std::exchange(open,-1);
      }
    }
  }

  QList<Formula::MarkdownSource> math;
  if (Formula::mayHaveFormula(input)) {
    QString ignored;
    Formula::maskMarkdown(input, math, ignored);
  }
  // GFM permits open-sided rows. Use the table reader's real header and
  // column boundaries before classifying an orphan pipe row.
  if (input.contains(u'|')) {
    for (const auto &table : SourceFormat::tableRows(input))
      for (int n = table.first; n < lines.size() && n <= table.first+table.rows; ++n)
        lines[n].table = true;
  }
  // Match supported inline HTML across source lines too. A missing end
  // belongs to its opener only, never to all the following paragraphs.
  static const QRegularExpression tags(
      R"rx((\x60++)[^\n]*?\1|\\.|<!--.*?-->|<(/?)(span|font|p|a|b|i|s|del|strike|strong|em|u|ins|code|tt|sub|sup|ruby|rt|rp|table|thead|tbody|tfoot|tr|th|td|style|div|mark|pre|blockquote|ol|ul|li|h[1-6])(?=[\s/>]|$)(?:[^>"']|"[^"]*"|'[^']*')*(>|"[^"]*$|'[^']*$|$))rx",
      QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression style(R"rx(\sstyle\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+)))rx",
                                        QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression endStyle(R"(</style\s*>)", QRegularExpression::CaseInsensitiveOption);
  QList<QPair<QString,int>> stack;
  int styleEnd = -1;
  int index = 0;
  for (int i = 0; i < lines.size(); ++i) {
    auto &r = lines[i];
    if (r.opaque || r.broken || r.first == r.end || r.first < styleEnd) continue;
    auto line = lineAt(i);
    if (!r.table && line.trimmed().startsWith(u'|') &&
        SourceFormat::tableCells(line.toString()).size() >= 2)
      r.broken = true;
    while (index < math.size() && math[index].end <= r.first) ++index;
    QString clean;
    if (index < math.size() && math[index].start < r.end) {
      clean = line.toString();
      for (int n = index; n < math.size() && math[n].start < r.end; ++n)
        std::fill(clean.begin()+qMax(0,math[n].start-r.first), clean.begin()+(qMin(r.end,math[n].end)-r.first), u'x');
      line = clean;
    }
    if (line.contains(u'<')) {
      for (const auto &m : tags.globalMatchView(line)) {
        if (!m.hasCaptured(3)) continue;
        const auto tag = m.captured(3).toLower();
        if (m.capturedView(4) != u">") { r.broken = true; continue; }
        if (tag == "style" && m.capturedView(2).isEmpty()) {
          const int start = r.first + m.capturedEnd();
          const auto close = endStyle.match(input,start);
          if (!close.hasMatch()) { r.broken = true; continue; }
          styleEnd = close.capturedEnd();
          if (!closedCss(QStringView(input).sliced(start,close.capturedStart()-start))) {
            for (int n=i; n<lines.size() && lines[n].first<styleEnd; ++n)
              lines[n].broken = lines[n].end>lines[n].first;
          }
          break;
        }
        for (const auto &attribute : style.globalMatchView(m.capturedView()))
          if (!closedCss(attribute.capturedView(attribute.lastCapturedIndex()))) r.broken = true;
        if (m.capturedView().endsWith(u"/>")) continue;
        if (m.capturedView(2).isEmpty()) stack.append({tag,i});
        else if (stack.isEmpty() || stack.last().first != tag) r.broken = true;
        else stack.removeLast();
      }
    }
    if (styleEnd <= r.first) r.broken |= unmatchedInline(line);
  }
  for (const auto &tag : std::as_const(stack)) lines[tag.second].broken = true;

  QList<Range> result;
  for (const auto &line : std::as_const(lines))
    if (line.broken) result.append({line.first,line.end});
  return result;
}

void SourceLines::protect(QString &source) {
  const auto ranges = damaged(source);
  if (ranges.isEmpty()) return;
  marker = QChar(0xe005);
  while (source.contains(marker)) marker += QChar(0xe006);
  QString masked;
  int copied = 0;
  for (const auto range : ranges) {
    masked += QStringView(source).sliced(copied,range.first-copied);
    // A bare token could become a continuation of the preceding list,
    // a table cell, or the title above a setext marker. Separate parser
    // blocks only; remember the author's single LF on both sides.
    const bool before = range.first >= 2 && source.at(range.first-2) != u'\n';
    const bool after = range.end+1 < source.size() && source.at(range.end+1) != u'\n';
    if (before && range.first > copied+1) masked += u'\n';
    masked += marker;
    if (after) masked += u'\n';
    rows.append({source.mid(range.first,range.end-range.first), before, after});
    copied = range.end;
  }
  masked += QStringView(source).sliced(copied);
  source = std::move(masked);
}

void SourceLines::restore(QTextDocument *doc) const {
  if (rows.isEmpty()) return;
  QTextCursor cursor(doc);
  QTextCharFormat face;
  codeFace(face);
  for (const auto &line : rows) {
    cursor = doc->find(marker, cursor);
    if (cursor.isNull()) break;
    if (line.before && bodyLine(cursor.block().previous())) {
      QTextCursor previous(cursor.block().previous());
      markBreak(previous);
    }
    QTextBlockFormat format;
    format.setProperty(BlockMeta::SourceLine, true);
    format.setProperty(QTextFormat::BlockCodeLanguage, QStringLiteral("markdown"));
    if (line.after || cursor.blockFormat().boolProperty(BlockMeta::HardBreak))
      format.setProperty(BlockMeta::HardBreak, true);
    cursor.setBlockFormat(format);
    cursor.setBlockCharFormat(face);
    cursor.insertText(line.text, face);
  }
}

void read(QTextDocument *doc, QString source,
          const std::function<void(int)> &progress, const SourceLines *protectedLines) {
  const auto original = source;
  if (source.contains('\r')) source = RawCode::normalized(std::move(source));
  SourceLines local;
  if (!protectedLines) {
    local.protect(source);
    protectedLines = &local;
  }
  // Read historical footers without emitting new ones.
  static const QRegularExpression layout(
      R"(\n*<!--guidance-tables:(\[[^\n]*\])-->\s*$)");
  auto match = layout.match(source);
  QJsonArray sizes;
  if (match.hasMatch()) {
    sizes = QJsonDocument::fromJson(match.captured(1).toUtf8()).array();
    source.truncate(match.capturedStart());
  }
  const auto styles = TableCss::extract(source);
  QString marker = QChar(0xe003);
  while (source.contains(marker))
    marker += QChar(0xe004);
  const auto rubyMarker = marker + "ruby";
  const auto rubyNotes = Ruby::prepare(source, rubyMarker);
  // A GFM row must occupy one source line. Protect code cells from the
  // Markdown parser, then restore real code paragraphs inside their cells.
  static const QRegularExpression codeCell(
      R"rx((?<=\|)[ \t]*<pre><code class="language-([a-zA-Z0-9_+#.-]*)">([^<\n]*)</code></pre>[ \t]*(?=\|))rx");
  QList<QRegularExpressionMatch> cells;
  if (source.contains("<pre><code class=\"language-")) {
    auto it = codeCell.globalMatch(source);
    while (it.hasNext())
      cells << it.next();
    for (qsizetype i = cells.size(); i-- > 0;) {
      const auto &m = cells.at(i);
      source.replace(m.capturedStart(), m.capturedLength(),
                     marker + "c" + QString::number(i) + marker);
    }
  }
  const QString header = marker + "header" + marker;
  // Keep closing emphasis after punctuation (e.g. **【性格】**) right-flanking.
  // A private-use character immediately after the stars defeats that rule.
  const QString lineBreak = ":" + marker + "br" + marker;
  const QString cssToken = marker + "css";
  QStringList anchors, paragraphs;
  QSet<int> legacy;
  const auto tabToken = SourceFormat::tabToken(header);
  if (progress) progress(10);
  source = SourceFormat::splitStyles(source, cssToken, &anchors, &paragraphs, &legacy);
  const auto listToken = marker + "list" + marker;
  const auto listStyles = ListMarkers::prepare(source, listToken);
  // Markdown consumes explicit backslash escapes. Remember only those literal
  // characters so exporting again cannot turn them into formatting.
  const auto literalToken = marker + "literal";
  const QString delimiters = "*~_";
  if (source.contains("\\*") || source.contains("\\~") || source.contains("\\_")) {
    // Skip code, HTML tags, link targets and escaped backslashes.
    static const QRegularExpression escaped(
        R"rx((`+).*?\1|<[^>]*>|\]\([^)]*\)|\\([*~_])|\\.)rx");
    QString masked;
    SourceFormat::InlineContext context;
    qsizetype start = 0;
    for (const auto line : QStringView(source).tokenize(u'\n')) {
      if (!context.allowsMarkup(line) || !line.contains('\\'))
        continue;
      for (const auto &m : escaped.globalMatchView(line)) {
        if (!m.hasCaptured(2))
          continue;
        const auto pos = line.data() - source.constData() + m.capturedStart();
        masked += QStringView(source).mid(start, pos - start);
        masked += literalToken + QString::number(delimiters.indexOf(m.capturedView(2)));
        start = pos + m.capturedLength();
      }
    }
    if (start)
      source = masked + source.mid(start);
  }
  SourceFormat::Columns columns;
  if (progress) progress(15);
  int terminalFeeds = 0;
  const auto preparedSource = SourceFormat::prepareTables(source, header, lineBreak, &columns, &terminalFeeds);
  if (progress) progress(20);
  const auto preparedMarkdown = cjkInlineBoundaries(preparedSource);
  if (progress) progress(25);
  doc->clear();
  if (!Reader(doc).parse(preparedMarkdown.toUtf8())) {
    doc->setPlainText(original);
    return;
  }
  if (progress) progress(32);
  if (preparedSource.contains(literalToken)) {
    QTextCursor literal(doc);
    literal.beginEditBlock();
    for (int i = 0; i < delimiters.size(); ++i) {
      QTextCursor run(doc);
      const auto token = literalToken + QString::number(i);
      while (!(run = doc->find(token, run)).isNull()) {
        auto f = run.charFormat();
        f.setProperty(InlineMeta::Escaped, true);
        run.insertText(QString(delimiters.at(i)), f);
      }
    }
    literal.endEditBlock();
  }
  ListMarkers::restore(doc, listToken, listStyles);
  if (!paragraphs.isEmpty()) {
    const QRegularExpression token(cssToken + "p(\\d+)" + cssToken);
    QTextCursor run(doc);
    while (!(run = doc->find(token, run)).isNull()) {
      const int index = run.selectedText().mid(cssToken.size() + 1).chopped(cssToken.size()).toInt();
      run.removeSelectedText();
      const auto css = paragraphs.value(index);
      applyParagraphStyle(run, css);
      if (legacy.contains(index) || css.isEmpty()) {
        auto format = run.blockFormat();
        if (legacy.contains(index)) format.setProperty(BlockMeta::LegacyStyle,css);
        if (css.isEmpty()) format.setProperty(BlockMeta::LegacyEmpty,true);
        run.setBlockFormat(format);
      }
    }
  }
  if (!anchors.isEmpty()) {
    const QRegularExpression token(cssToken + "a(\\d+)" + cssToken);
    QTextCursor run(doc);
    while (!(run = doc->find(token, run)).isNull()) {
      const int index = run.selectedText().mid(cssToken.size() + 1).chopped(cssToken.size()).toInt();
      run.removeSelectedText();
      auto format = run.blockFormat();
      auto ids = format.property(BlockMeta::Anchors).toStringList();
      ids.append(anchors.at(index));
      format.setProperty(BlockMeta::Anchors, ids);
      run.setBlockFormat(format);
    }
  }
  if (progress) progress(33);
  Ruby::restore(doc, rubyMarker, rubyNotes);
  if (preparedSource.contains(tabToken)) {
    QTextCursor tab(doc);
    while (!(tab = doc->find(tabToken, tab)).isNull())
      tab.insertText("\t");
  }
  if (preparedSource.contains(header + "parent")) {
    QTextCursor parent(doc);
    while (!(parent = doc->find(header + "parent", parent)).isNull()) {
      parent.removeSelectedText();
      parent.deleteChar();
    }
  }
  if (preparedSource.contains(header + "ws")) {
    const QRegularExpression token(header + "ws(?:[0-9a-f]{4}){1,4}" + header);
    QTextCursor space(doc);
    while (!(space = doc->find(token, space)).isNull()) {
      // Restore the entire scalar (or named character sequence) atomically.
      const auto match = space.selectedText();
      QString decoded;
      for (int p = header.size()+2; p < match.size()-header.size(); p += 4)
        decoded += QChar(QStringView(match).sliced(p, 4).toUShort(nullptr, 16));
      space.insertText(decoded, space.charFormat());
    }
  }
  if (preparedSource.contains(header + "empty")) {
    QTextCursor empty(doc);
    while (!(empty = doc->find(header + "empty", empty)).isNull())
      empty.removeSelectedText();
  }
  if (progress) progress(33);
  if (preparedSource.contains(lineBreak)) {
    QTextCursor hit(doc);
    int foundBreaks = 0;
    while (!(hit = doc->find(lineBreak, hit)).isNull()) {
      if (progress && !(++foundBreaks % 4096)) progress(33);
      hit.removeSelectedText();
      if (bodyLine(hit.block()) && bodyLine(hit.block().next())) markBreak(hit);
    }
  }
  if (!cells.isEmpty()) {
    const QRegularExpression token(marker + "c(\\d+)" + marker);
    QTextCursor c(doc);
    while (!(c = doc->find(token, c)).isNull()) {
      const int i = c.selectedText().mid(marker.size() + 1).chopped(marker.size()).toInt();
      const auto &m = cells.at(i);
      if (!c.currentTable()) {
        c.insertText(m.captured(), c.charFormat());
        continue;
      }
      QString text = m.captured(2);
      text.replace("&#10;", "\n").replace("&#124;", "|").replace("&#36;", "$")
          .replace("&#96;", "`").replace("&#92;", "\\").replace("&lt;", "<")
          .replace("&gt;", ">").replace("&quot;", "\"").replace("&amp;", "&");
      c.removeSelectedText();
      QTextBlockFormat bf = c.blockFormat();
      bf.merge(openFence("`", m.captured(1)));
      c.setBlockFormat(bf);
      QTextCharFormat cf;
      cf.setFontFixedPitch(true);
      c.insertText(text, cf);
    }
  }
  int n = 0;
  for (auto *table : tables(doc)) {
    const auto legacy = sizes.at(n).toArray();
    if (legacy.isEmpty() || styles.contains(n)) {
      TableCss::apply(table, styles.value(n));
    } else {
      QList<int> widths;
      for (int i = 1; i < legacy.size() && i <= table->columns(); ++i)
        widths << qBound(0, legacy.at(i).toInt(), 4000);
      layoutTable(table, widths, qBound(0, legacy.at(0).toInt(TableMeta::DefaultPadding), 60));
      restoreTableOptions(table, legacy.at(table->columns() + 1).toObject());
    }
    const auto layout = columns.value(n++);
    if (layout.joinsNext) {
      const auto seam = doc->findBlock(table->lastPosition()+1);
      const auto tail = seam.next();
      if (seam.isValid() && seam.length() == 1 && tail.isValid() && !QTextCursor(tail).currentTable()) {
        const auto after = tail.blockFormat();
        const auto face = QTextCursor(tail).blockCharFormat();
        QTextCursor join(seam);
        join.deleteChar();
        join.setBlockFormat(after);
        join.setBlockCharFormat(face);
      }
    }
    // Only source task markers become interactive. Decoded text such as
    // &#91;x&#93; is ordinary cell content even when it looks like a box.
    for (const auto &task : layout.tasks) {
      if (task.row >= table->rows() || task.column >= table->columns()) continue;
      const auto cell = table->cellAt(task.row, task.column);
      if (cell.row() != task.row || cell.column() != task.column) continue;
      auto cursor = cell.firstCursorPosition();
      const auto block = cursor.block();
      if (code(block) || !block.text().startsWith(task.prefix)) continue;
      cursor.setPosition(cursor.position() + task.prefix.size(), QTextCursor::KeepAnchor);
      cursor.removeSelectedText();
      cursor.createList(QTextListFormat::ListDisc);
      auto format = cursor.blockFormat();
      format.setMarker(task.prefix.contains("[ ]") ? QTextBlockFormat::MarkerType::Unchecked
                                                  : QTextBlockFormat::MarkerType::Checked);
      cursor.setBlockFormat(format);
    }
  }
  static const QRegularExpression dimensions(R"((?:\||;size=)(\d{1,5})(?:x(\d{1,5}))?$)");
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (progress && !(b.blockNumber() % 4096)) progress(34);
    auto text = b.text();
    for (int i = 0; i < text.size(); ++i) {
      if (text.at(i) != QChar::ObjectReplacementCharacter)
        continue;
      QTextCursor c(b);
      c.setPosition(b.position() + i);
      c.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      auto f = c.charFormat().toImageFormat();
      if (!f.isValid())
        continue;
      QString alt = f.stringProperty(QTextFormat::ImageAltText);
      static const QRegularExpression rotation(
          R"(^guidance:rotate=(-?[\d.]+);original=(assets/[^/\\:"\s]+)$)");
      const auto rotated = rotation.match(f.stringProperty(QTextFormat::ImageTitle));
      if (rotated.hasMatch()) {
        const auto angle = rotated.captured(1).toDouble();
        const auto ref = QUrl::fromPercentEncoding(rotated.captured(2).toUtf8());
        if (angle && qAbs(angle) <= 360 && ref.lastIndexOf('/') == 6 &&
            !ref.contains('\\') && !ref.contains(':') && !ref.contains(QChar::Null)) {
          f.setProperty(ImageMeta::Rotation, angle);
          f.setProperty(ImageMeta::Original, ref);
          f.clearProperty(QTextFormat::ImageTitle);
          c.setCharFormat(f);
        }
      }
      auto m = dimensions.match(alt);
      if (!m.hasMatch())
        continue;
      f.setWidth(qBound(1, m.captured(1).toInt(), 8192));
      f.setProperty(ImageMeta::ExplicitSize, m.captured(2).isEmpty() ? 1 : 2);
      if (!m.captured(2).isEmpty())
        f.setHeight(qBound(1, m.captured(2).toInt(), 8192));
      f.setProperty(QTextFormat::ImageAltText, alt.left(m.capturedStart()));
      c.setCharFormat(f);
    }
  }
  protectedLines->restore(doc);
  const auto owner = endOwner(doc);
  const auto boundary = BlockBoundary::end(owner);
  // QTextTable already ends in a root paragraph. A horizontal rule is
  // itself a paragraph, so the reader must supply its closing edge.
  appendEmptyParagraphs(doc, boundary.additional(terminalFeeds) +
                             (owner == BlockKind::Rule ? boundary.implicit : 0));
}

} // namespace Markdown
