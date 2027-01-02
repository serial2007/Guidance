#include "document/cssbalance.h"
#include "document/legacyfooter.h"
#include "document/markdownblocks.h"
#include "document/markuptoken.h"
#include "document/formulasource.h"
#include "document/imagelabel.h"
#include "document/inlinescope.h"
#include <limits>

namespace Markdown {
namespace {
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

QTextImageFormat imageAttributes(const MD_SPAN_IMG_DETAIL &img) {
  QTextImageFormat image;
  image.setName(attribute(img.src));
  const auto title=attribute(img.title);
  image.setProperty(QTextFormat::ImageTitle,title);
  // Check raw spelling before decoding a title. A literal '=' in a
  // user title goes through the ordinary attribute encoder.
  ImageMeta::RotationRecord rotation;
  if (img.title.size && QByteArrayView(img.title.text,img.title.size).startsWith("guidance:rotate=") &&
      rotation.read(title)) {
    image.setProperty(ImageMeta::Rotation,rotation.angle);
    image.setProperty(ImageMeta::Original,rotation.ref);
    image.setProperty(QTextFormat::ImageTitle,rotation.title);
  }
  return image;
}

void linkStyle(QTextCharFormat &format, const QString &url, const QString &title) {
  format.setAnchor(true);
  format.setAnchorHref(url);
  format.setForeground(paperPalette().link());
  if (!title.isEmpty()) format.setToolTip(title);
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

// Consume the escapes used by fontFamilyCss exactly once. Leave
// unfamiliar CSS escapes intact rather than discarding their slash.
QString unquoteFamily(QStringView text) {
  QString result;
  for (qsizetype i=0;i<text.size();++i) {
    if (text[i]==u'\\' && i+1<text.size()) {
      const auto c=text[i+1];
      if (c==u'\\' || c==u'"' || c==u'\'') {
        result+=c;
        ++i;
        continue;
      }
      if ((c==u'a' || c==u'd') && i+2<text.size() && text[i+2]==u' ') {
        result+=c==u'a' ? u'\n' : u'\r';
        i+=2;
        continue;
      }
    }
    result+=text[i];
  }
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
      for (auto family : cssFields(value,u',')) {
        if (family.size() >= 2 && family.front() == family.back() &&
            (family.front() == QChar(39) || family.front() == '"'))
          family = unquoteFamily(QStringView(family).sliced(1,family.size()-2));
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

void applyFenceCss(QTextCharFormat &font, const QString &css) {
  QTextCharFormat parsed;
  inlineStyle(parsed,css);
  font = codeEffects(font,parsed,true);
  if (parsed.fontPointSize() > 0) font.setFontPointSize(parsed.fontPointSize());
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
  const SourceFormat::Columns *expected = nullptr;
  qsizetype seen = 0;
  int row = -1, column = -1;
  QTextCharFormat face;
  QList<QTextCharFormat> spans;
  struct Tag { QString name; QTextCharFormat before; };
  QList<Tag> tags;
  QTextImageFormat image;
  int imageDepth = 0;
  ImageLabel alt;
  // MD4C may split the contents into several events. Decode a protected
  // span only after its closing event, never inside a code block.
  std::optional<QString> inlineCode;
  QString html;
  bool htmlBlock = false, literalCode = false, codeBreak = false;
  bool inlineClosed = false;

  bool itemPending() const { return !lists.isEmpty() && lists.last().pending; }
  void inheritQuote(QTextBlockFormat &f) const {
    if (!quotes) return;
    f.setProperty(QTextFormat::BlockQuoteLevel, quotes);
    f.setLeftMargin(40 * quotes);
    f.setRightMargin(40 * quotes);
  }
  void block(QTextBlockFormat f = {}, const QTextCharFormat &initial = {}) {
    inlineClosed = false;
    tags.clear();
    face = initial;
    inheritQuote(f);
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
  void ensureInlineOwner() {
    // MD4C also omits the paragraph event for a tight item's continuation
    // after a child block. The marker is already owned. Only an actual
    // inline event opens the continuation, never the end of the item.
    if (itemPending() || (inlineClosed && !lists.isEmpty() && !grid && !htmlBlock && !literalCode))
      paragraph();
  }

  void insertImage(QTextImageFormat object) {
    inheritLink(object,face);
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
      setHorizontalRule(f);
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
      const auto info = utf8(code.info.text,code.info.size);
      const auto match = FenceStyle::find(info);
      if (match.hasMatch()) applyFenceCss(font,match.captured(2));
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
      if (expected && seen<expected->size()) {
        const auto &shape=expected->at(seen);
        if (quint64(shape.preparedRows)!=rows || shape.alignment.size()!=t.col_count) return 1;
      }
      ++seen;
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
        // Qt can replace the initial block format when the fragment
        // starts with an object. Reapply only the outer Markdown owner.
        const int start=cursor.position();
        cursor.insertHtml(html);
        if (quotes) {
          auto b=cursor.document()->findBlock(start);
          for (;b.isValid() && b.position()<=cursor.position();b=b.next()) {
            if (QTextCursor(b).currentTable()) continue;
            auto f=b.blockFormat();
            inheritQuote(f);
            if (f!=b.blockFormat()) QTextCursor(b).setBlockFormat(f);
          }
        }
      }
      html.clear();
      htmlBlock = false;
      break;
    default: break;
    }
    // The root paragraph following a table already provides this slot.
    inlineClosed = type != MD_BLOCK_TABLE;
  }
  void open(MD_SPANTYPE type, void *detail) {
    ensureInlineOwner();
    spans.append(face);
    switch (type) {
    case MD_SPAN_EM: face.setFontItalic(true); break;
    case MD_SPAN_STRONG: face.setFontWeight(QFont::Bold); break;
    case MD_SPAN_U: face.setFontUnderline(true); break;
    case MD_SPAN_DEL: face.setFontStrikeOut(true); break;
    case MD_SPAN_CODE:
      codeFace(face);
      if (!imageDepth) inlineCode.emplace();
      break;
    case MD_SPAN_A: {
      const auto &a = *static_cast<MD_SPAN_A_DETAIL *>(detail);
      linkStyle(face, attribute(a.href), attribute(a.title));
      break;
    }
    case MD_SPAN_IMG: {
      if (imageDepth++) break;
      const auto &img = *static_cast<MD_SPAN_IMG_DETAIL *>(detail);
      image = imageAttributes(img);
      break;
    }
    default: break;
    }
  }
  void close(MD_SPANTYPE type) {
    if (type==MD_SPAN_CODE && inlineCode) {
      cursor.insertText(InlineCode::read(*inlineCode),face);
      inlineCode.reset();
    }
    face = spans.takeLast();
    if (type == MD_SPAN_IMG && !--imageDepth) {
      // Emit exactly once, even for an empty alt or multiple inline runs.
      alt.finish(image);
      insertImage(image);
    }
  }
  void text(MD_TEXTTYPE type, QString value) {
    ensureInlineOwner();
    if (type == MD_TEXT_ENTITY) value = SourceFormat::decodeEntities(value);
    if (imageDepth) {
      alt.append(value,type==MD_TEXT_NORMAL);
    } else if (inlineCode) {
      *inlineCode+=value;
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
    } else if (type == MD_TEXT_BR && cursor.blockFormat().headingLevel()) {
      // One heading can span several source lines. Keep its line breaks
      // inside the heading so every run inherits the same size and grid.
      cursor.insertText(QString(QChar::LineSeparator), face);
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
  bool parse(const QByteArray &bytes,const SourceFormat::Columns *shapes=nullptr) {
    expected=shapes;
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
    return error == 0 && (!expected || seen>=expected->size());
  }
};

// Recover inside the prepared coordinate space. Keep all parser-only
// tokens until the shared restoration passes below. Never promote the
// entire file to plain text because one parse or frame shape was lost.
void recoverOwners(QTextDocument *doc,const QString &prepared,const SourceFormat::Columns &shapes) {
  const auto lines=prepared.split(u'\n');
  doc->clear();
  QTextCursor out(doc);
  auto literal=[&](QStringView line) {
    QTextCharFormat face;
    codeFace(face);
    out.setBlockFormat(SourceLines::format(false));
    out.insertText(line.toString(),face);
  };
  auto section=[&](int first,int end,const SourceFormat::TableLayout *shape) {
    if (first>=end) return;
    const auto part=lines.mid(first,end-first).join(u'\n');
    if (part.trimmed().isEmpty()) return;
    QTextDocument fragment;
    fragment.setLayoutEnabled(false);
    fragment.setUndoRedoEnabled(false);
    fragment.setBaseUrl(doc->baseUrl());
    fragment.setDefaultFont(doc->defaultFont());
    SourceFormat::Columns one;
    if (shape) one.append(*shape);
    if (Reader(&fragment).parse(ParserBytes::encode(part),shape ? &one : nullptr)) {
      if (out.block().length()>1) out.insertBlock(QTextBlockFormat(),QTextCharFormat());
      out=installContents(out,fragment);
      return;
    }
    if (shape && shape->preparedRows>0 && !shape->alignment.isEmpty() &&
        shape->alignment.size()<std::numeric_limits<int>::max() &&
        qint64(shape->preparedRows)*shape->alignment.size()<std::numeric_limits<int>::max()) {
      const int width=int(shape->alignment.size());
      if (auto *frame=out.insertTable(shape->preparedRows,width)) {
        for (int r=0;r<frame->rows();++r) {
          const auto &row=lines.at(first+r+int(r>0));
          const auto cells=SourceFormat::tableCells(row,width);
          if (cells.size()!=width) {
            if (ScopeKernel::spanning(1,width)) frame->mergeCells(r,0,1,width);
            out=frame->cellAt(r,0).firstCursorPosition();
            literal(row);
            auto f=out.blockFormat();
            f.setProperty(BlockMeta::LiteralTableRow,true);
            out.setBlockFormat(f);
            continue;
          }
          for (int c=0;c<width;++c) {
            out=frame->cellAt(r,c).firstCursorPosition();
            literal(RepairField::decode(SourceFormat::cellValue(row,cells[c])));
            const auto a=shape->alignment.at(c);
            if (a!=u'-') {
              auto f=out.blockFormat();
              f.setAlignment(a==u'C' ? Qt::AlignHCenter : a==u'R' ? Qt::AlignRight : Qt::AlignLeft);
              f.setProperty(TableMeta::ColumnAlignment,int(f.alignment()));
              out.setBlockFormat(f);
            }
          }
        }
        out.setPosition(frame->lastPosition()+1);
        return;
      }
    }
    for (int n=first;n<end;++n) {
      if (n!=first || out.block().length()>1) out.insertBlock(QTextBlockFormat(),QTextCharFormat());
      literal(lines.at(n));
      if (n+1<end) {
        auto f=out.blockFormat();
        f.setProperty(BlockMeta::HardBreak,true);
        out.setBlockFormat(f);
      }
    }
  };
  int start=0;
  for (const auto &shape:shapes) {
    const int first=shape.preparedFirst;
    const auto end=qint64(first)+1+shape.preparedRows;
    if (first<start || end>lines.size() || shape.preparedRows<=0) continue;
    section(start,first,nullptr);
    section(first,int(end),&shape);
    start=int(end);
  }
  section(start,int(lines.size()),nullptr);
}
void markBreak(QTextCursor &cursor) {
  QTextBlockFormat format;
  format.setProperty(BlockMeta::HardBreak, true);
  if (!cursor.blockFormat().hasProperty(LayoutMeta::ParagraphDefault))
    format.setBottomMargin(paragraphGap(cursor.document()));
  cursor.mergeBlockFormat(format);
}

BlockKind endOwner(QTextDocument *doc) {
  const auto last = doc->lastBlock();
  // A joined block with no glyphs (for example a rule) still owns
  // its own end boundary. Only an empty body block is a frame stop.
  if (last.length() == 1 && blockKind(last) == BlockKind::Body &&
      last.previous().isValid() && QTextCursor(last.previous()).currentTable())
    return BlockKind::Table;
  return blockKind(last);
}
} // namespace

// Follow the same span events and attribute decoder as the body reader.
// In particular, title quotes and named references are not path bytes.
QSet<QString> localImageReferences(const QString &source) {
  struct Scan {
    QSet<QString> paths;
    int depth=0;
  } scan;
  if (!source.contains("![")) return {};
  MD_PARSER parser{};
  parser.flags=readerFlags;
  parser.enter_block=parser.leave_block=[](MD_BLOCKTYPE,void*,void*) { return 0; };
  parser.enter_span=[](MD_SPANTYPE type,void *detail,void *context) {
    auto &s=*static_cast<Scan *>(context);
    if (type!=MD_SPAN_IMG || s.depth++) return 0;
    const auto img=imageAttributes(*static_cast<MD_SPAN_IMG_DETAIL *>(detail));
    if (img.name().startsWith("assets/")) s.paths.insert(img.name());
    const auto original=img.stringProperty(ImageMeta::Original);
    if (!original.isEmpty())
      s.paths.insert(QString::fromLatin1(QUrl::toPercentEncoding(original,"/")));
    return 0;
  };
  parser.leave_span=[](MD_SPANTYPE type,void*,void *context) {
    if (type==MD_SPAN_IMG) --static_cast<Scan *>(context)->depth;
    return 0;
  };
  parser.text=[](MD_TEXTTYPE,const MD_CHAR*,MD_SIZE,void*) { return 0; };
  QString masked;
  QList<Formula::MarkdownSource> formulas;
  const auto bytes=ParserBytes::encode(Formula::mayHaveFormula(source) && Formula::maskMarkdown(source,formulas,masked)
                    ? masked : source);
  if (bytes.size()<=std::numeric_limits<MD_SIZE>::max())
    md_parse(bytes.constData(),MD_SIZE(bytes.size()),&parser,&scan);
  return scan.paths;
}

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
  const auto bytes = ParserBytes::encode(source);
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

// Keep opening slots local to a single owner. In particular, neither an
// unmatched mark nor a numeric range may reach across a cell separator.
// Only the parser copy receives the extra punctuation.
class InlineBoundaries final {
  const QString &source;
  QString parsed;
  qsizetype copied=0;
  void scan(QStringView line) {
    static const QRegularExpression token(
        R"rx(\\.|(`++).*?\1|<[^>\n]*>|!\[[^\]\n]*(?=\])|\]\((?:[^()\n]++|\([^()\n]*\))*\)|(?:https?://|www\.)\S+|(\*++|_++|~++))rx");
    qsizetype opening[3][4]{};
    QList<QPair<qsizetype, QLatin1StringView>> boundaries;
    auto at = [&](qsizetype i) { return i < 0 || i >= line.size() ? QChar(' ') : line.at(i); };
    auto han = [](QChar c) { return c.script() == QChar::Script_Han; };
    for (const auto &m : token.globalMatchView(line)) {
      const auto mark = m.capturedView(2);
      if (mark.isEmpty() || !BoundaryKernel::accepts(mark.front().unicode(),mark.size()))
        continue;
      const auto start=m.capturedStart(2);
      if (start<0 || !BoundaryKernel::fits(start,mark.size(),line.size())) continue;
      const auto end=start+mark.size();
      const bool wordBoundary = mark.front() != '*';
      // A partial strike can begin or end inside a word or page number,
      // including in a link label. Leave single tildes in numeric ranges
      // (1~2, 3~4) and underscores in identifiers alone.
      const bool strike = mark == u"~~";
      auto &open = opening[QStringView(u"*_~").indexOf(mark.front())][mark.size()];
      const auto prev = at(start - 1), next = at(end);
      // Escape a numeric range in the parser input so the strikethrough
      // extension cannot pair tildes from separate ranges.
      if (numericRange(mark, prev.isDigit(), next.isDigit())) {
        boundaries.append({start, QLatin1StringView("\\")});
        continue;
      }
      if (BoundaryKernel::closing(open!=0,prev.isSpace(),open && start>open-1+mark.size())) {
        const auto left = at(open - 2), first = at(open - 1 + mark.size());
        // A bilingual label can start with a Latin acronym, end in a
        // Chinese parenthesis and be followed immediately by a digit.
        const auto content = line.sliced(open - 1 + mark.size(), start - (open - 1 + mark.size()));
        const bool mixed = strike || (!wordBoundary && (han(left) || han(next) ||
                           std::any_of(content.begin(), content.end(), han)));
        auto adjacent = [&](QChar ch) { return han(ch) || (mixed && ch.isLetterOrNumber()); };
        // An authored character can need a reference in the source (for
        // example the literal delimiter in bold text). Its '&' and ';'
        // must not prevent emphasis beside another word or an inline object.
        auto entityEdge = [&](bool leading) {
          const auto count = qMin<qsizetype>(SourceFormat::entityLimit, content.size());
          const auto edge = leading ? content.first(count) : content.last(count);
          const auto amp = leading ? 0 : edge.lastIndexOf(u'&');
          const auto semi = leading ? edge.indexOf(u';') : count - 1;
          return amp >= 0 && semi > amp + 1 &&
                 !SourceFormat::cursorEntity(edge.sliced(amp + 1, semi - amp - 1)).isEmpty();
        };
        if (BoundaryKernel::edge(adjacent(left),first.isPunct(),first.isSymbol(),wordBoundary,
                                 first==u'&',left.isSpace(),left.isPunct(),first==u'&' && entityEdge(true)))
          boundaries.append({open - 1, QLatin1StringView("<!---->")});
        if (BoundaryKernel::edge(adjacent(next),prev.isPunct(),prev.isSymbol(),wordBoundary,
                                 prev==u';',next.isSpace(),next.isPunct(),prev==u';' && entityEdge(false)))
          boundaries.append({end, QLatin1StringView("<!---->")});
        open = 0;
      } else if (BoundaryKernel::opening(next.isSpace(),wordBoundary,strike,prev.isLetterOrNumber(),han(prev))) {
        open = start + 1;
      }
    }
    if (boundaries.isEmpty()) return;
    std::sort(boundaries.begin(), boundaries.end());
    for (const auto &[pos, insertion] : std::as_const(boundaries)) {
      const auto cut = line.data() - source.constData() + pos;
      parsed += QStringView(source).mid(copied, cut - copied);
      parsed += insertion;
      copied = cut;
    }
  }
public:
  explicit InlineBoundaries(const QString &text):source(text) {}
  QString apply() {
    if (!source.contains('*') && !source.contains('_') && !source.contains('~')) return source;
    const auto tables=source.contains(u'|') ? SourceFormat::tableRows(source) : QList<SourceFormat::TableRows>{};
    SourceFormat::InlineContext context;
    qsizetype table=0;
    int row=-1;
    for (auto line:QStringView(source).tokenize(u'\n')) {
      ++row;
      if (!context.allowsMarkup(line) ||
          (!line.contains('*') && !line.contains('_') && !line.contains('~'))) continue;
      while (table<tables.size() && row>tables.at(table).first+tables.at(table).rows) ++table;
      if (table==tables.size() || row<tables.at(table).first) {
        scan(line);
        continue;
      }
      if (row==tables.at(table).first+1) continue;
      for (const auto part:CodeCell::fields(line.toString(),tables.at(table).columns))
        if (!part.literal() && part.first<part.stop)
          scan(line.sliced(part.first,part.stop-part.first));
    }
    return copied ? parsed+source.mid(copied) : source;
  }
};
QString cjkInlineBoundaries(const QString &source) {
  return InlineBoundaries(source).apply();
}

// One event stream per connected run, never one parser per physical
// line. Cell contents cannot open headings, lists or fenced blocks.
static QBitArray inlineDamage(QStringView text, QList<InlineSpan> &spans) {
  if (std::none_of(text.cbegin(),text.cend(),
                   [](QChar c) { return InlineKernel::mayDamage(c.unicode()); }))
    return QBitArray(text.count(u'\n')+1);
  const auto bytes=ParserBytes::encode(cjkInlineBoundaries(text.toString()));
  return InlineRows(bytes).damage(spans,0);
}

// MD4C consumes an unfinished raw HTML block through EOF. Detect its
// owner before asking MD4C for inline spans. Only the damaged opening
// row is masked; the source and physical offsets remain unchanged.
QString SourceLines::shieldBlocks(QString &input, QVector<Unit> &lines) {
  if (!input.contains(u'<')) return InlineRows::shield(input);
  // Each expression reports either the first end (capture 1) or a new
  // owner. No speculative search retries the suffix after a new opener.
  struct Pair { QStringView opening; QRegularExpression boundary; };
  static const auto insensitive=QRegularExpression::CaseInsensitiveOption;
  static const Pair raw[]={
    {u"<!--",QRegularExpression(R"((-->)|<!--)")},
    {u"<![CDATA[",QRegularExpression(R"((\]\]>)|<!\[CDATA\[)")},
    {u"<?",QRegularExpression(R"((\?>)|<\?)")},
    {u"<script",QRegularExpression(R"((</script\s*>)|<script(?=[\s>]|$))",insensitive)},
    {u"<textarea",QRegularExpression(R"((</textarea\s*>)|<textarea(?=[\s>]|$))",insensitive)},
    {u"<!",QRegularExpression(R"((>)|<)")}
  };
  SourceFormat::InlineContext context;
  qsizetype covered=0;
  for (int i=0; i<lines.size(); ++i) {
    auto &row=lines[i];
    const auto full=QStringView(input).sliced(row.first,row.end-row.first);
    const auto prefix=context.scan(full).prefix;
    if (row.opaque || row.broken || row.first<covered) continue;
    const auto text=full.sliced(prefix).trimmed();
    if (!text.startsWith(u'<')) continue;
    for (const auto &rule:raw) {
      if (!text.startsWith(rule.opening,Qt::CaseInsensitive)) continue;
      const auto rest=text.sliced(rule.opening.size());
      if (rule.opening==u"<!" && (rest.isEmpty() || !rest.front().isLetter())) continue;
      if (rule.opening[1].isLetter() && !rest.isEmpty() && rest.front()!=u'>' && !rest.front().isSpace())
        continue;
      const auto stop=rule.boundary.matchView(input,rest.data()-input.constData());
      // A closer in a fenced sample belongs to the sample. The
      // first new owner invalidates this opener, never the sample.
      bool crosses=false;
      for (int n=i+1; n<lines.size() && lines[n].first<stop.capturedEnd() && !crosses; ++n)
        crosses=lines[n].opaque || lines[n].broken;
      if (ScopeKernel::ownsStyle(stop.hasCaptured(1),crosses)) {
        covered=stop.capturedEnd();
      } else {
        row.broken=true;
        std::fill(input.begin()+row.first,input.begin()+row.end,u' ');
      }
      break;
    }
  }
  return InlineRows::shield(input);
}

QList<SourceLines::Range> SourceLines::damaged(const QString &source,QString *shield,QList<int> *tagBreaks,
                                              QList<Range> *formulas) {
  if (shield) *shield=source;
  const auto candidate=[](QChar c) { return InlineKernel::mayDamage(c.unicode()); };
  if (std::none_of(source.cbegin(),source.cend(),candidate)) return {};
  using Line = Unit;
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
      const auto parsed = i == lines.size()
          ? SourceFormat::InlineContext::Line{SourceFormat::InlineContext::Prose,0,0}
          : context.scan(lineAt(i));
      const auto state = parsed.kind;
      // MD4C relaxes fence indentation under NOINDENTEDCODEBLOCKS.
      // Protect the same literal run as prepareTables, including residual
      // columns of a tab consumed by the enclosing list.
      if (i < lines.size() && open < 0 && state == SourceFormat::InlineContext::Prose) {
        const auto literal=SourceFormat::literalFence(lineAt(i).sliced(parsed.prefix),parsed.overhang);
        if (!literal.isEmpty())
          std::fill_n(input.begin()+(literal.data()-source.constData()),literal.size(),u'x');
      }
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

  auto lexical=shieldBlocks(input,lines);
  if (shield) *shield=lexical;
  QList<Formula::MarkdownSource> math;
  if (Formula::mayHaveFormula(lexical)) {
    QString ignored;
    Formula::maskMarkdown(input,math,ignored,nullptr,nullptr,&lexical);
  }
  // GFM permits open-sided rows. Use the table reader's real header and
  // column boundaries before classifying an orphan pipe row.
  if (input.contains(u'|')) {
    for (const auto &table : SourceFormat::tableRows(input))
      for (int n = table.first; n < lines.size() && n <= table.first+table.rows; ++n) {
        lines[n].table = true;
        lines[n].columns = table.columns;
        if (table.literalRows.contains(n)) lines[n].broken = true;
      }
  }
  // Expand the table into its real field ranges before scanning any
  // inline syntax. Each cell is an independent inline document. Neither
  // its E placeholder nor any unmatched tag can consume a neighbour.
  if (input.contains(u'|')) {
    QVector<Line> units;
    units.reserve(lines.size());
    for (const auto &row : std::as_const(lines)) {
      if (!row.table || row.opaque || row.broken) {
        units.append(row);
        continue;
      }
      const auto raw = source.mid(row.first,row.end-row.first);
      for (const auto part:CodeCell::fields(raw,row.columns))
        units.append({row.first+part.first,row.first+part.stop,part.literal(),false,true});
    }
    lines.swap(units);
  }
  // The masking pass keeps offsets and physical line boundaries. A
  // formula may span several lines but may never own the surrounding LF.
  QList<InlineSpan> spans;
  qsizetype rowIndex=0;
  for (const auto &item : std::as_const(math)) {
    if (formulas) formulas->append({item.start,item.end});
    while (rowIndex<lines.size() && lines[rowIndex].end<=item.start) ++rowIndex;
    const auto first=rowIndex;
    while (rowIndex+1<lines.size() && lines[rowIndex+1].first<item.end) ++rowIndex;
    if (first<rowIndex) spans.append({first,rowIndex});
    auto *p = input.data();
    auto *q = lexical.data();
    for (int j=item.start; j<item.end; ++j)
      if (p[j]!=u'\n') p[j]=q[j]=u'x';
  }
  // Match supported inline HTML across source lines too. A missing end
  // belongs to its opener only, never to all the following paragraphs.
  static const QRegularExpression tags(
      R"rx((\x60++)[^\n]*?\1|\\.|<!--.*?-->|<(/?)(span|font|p|a|b|i|s|del|strike|strong|em|u|ins|code|tt|sub|sup|ruby|rt|rp|table|thead|tbody|tfoot|tr|th|td|style|div|mark|pre|blockquote|ol|ul|li|h[1-6])(?=[\s/>]|$)(?:[^>"']|"[^"]*"|'[^']*')*(>|"[^"]*$|'[^']*$|$))rx",
      QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression style(R"rx(\sstyle\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+)))rx",
                                        QRegularExpression::CaseInsensitiveOption);
  const StyleBoundary styles(lexical);
  QList<QPair<QString,int>> stack;
  int styleEnd = -1;
  int barrier = -1;
  int tagEnd = -1;
  for (int i = 0; i < lines.size(); ++i) {
    auto &r = lines[i];
    // Inline tags end at the block boundary, just as Reader::block
    // discards its inline stack. A distant closer must not turn every
    // intervening paragraph into repair text. Blocks may contain blanks.
    if (r.table || r.opaque || QStringView(lexical).sliced(r.first,r.end-r.first).trimmed().isEmpty()) {
      barrier=i;
      static const QRegularExpression blockTag(
        R"(^(?:div|blockquote|pre|table|thead|tbody|tfoot|tr|th|td|ol|ul|li)$)");
      while (!stack.isEmpty() && !blockTag.match(stack.last().first).hasMatch())
        lines[stack.takeLast().second].broken=true;
    }
    r.stylesheet = r.first < styleEnd;
    if (r.opaque || r.broken || r.first == r.end || r.stylesheet) continue;
    const auto line = QStringView(lexical).sliced(r.first,r.end-r.first);
    if (!r.table && line.trimmed().startsWith(u'|') &&
        SourceFormat::tableCells(source.mid(r.first,r.end-r.first),1).size() >= 2)
      r.broken = true;
    const auto floor = r.table ? stack.size() : 0;
    if (line.contains(u'<')) {
      for (auto m : tags.globalMatchView(line)) {
        if (!m.hasCaptured(3) || r.first+m.capturedStart()<tagEnd) continue;
        // A physical LF can be whitespace inside a tag. Inspect the
        // continuation only up to the next independent construct. Do
        // not let an unterminated attribute borrow another tag's '>'.
        if (m.capturedView(4)!=u">" && !r.table) {
          int j=i;
          while (j+1<lines.size() && !lines[j+1].opaque && !lines[j+1].table &&
                 !lines[j+1].broken && lines[j+1].first<lines[j+1].end) {
            const auto &next=lines[++j];
            const auto part=QStringView(lexical).sliced(next.first,next.end-next.first);
            if (part.contains(u'<') || part.contains(u'>')) break;
          }
          const auto view=QStringView(lexical).sliced(r.first,lines[j].end-r.first);
          const auto end=view.indexOf(u'<',m.capturedStart()+1);
          auto match=tags.matchView(end<0 ? view : view.first(end),m.capturedStart(),
                                   QRegularExpression::NormalMatch,QRegularExpression::AnchorAtOffsetMatchOption);
          if (match.hasCaptured(3) && match.capturedView(4)==u">") {
            m=std::move(match);
            tagEnd=r.first+m.capturedEnd();
            while (j>i && lines[j].first>=tagEnd) --j;
            if (tagBreaks)
              for (int n=i;n<j;++n) tagBreaks->append(lines.at(n).end);
            spans.append({i,j});
          }
        }
        const auto tag = m.captured(3).toLower();
        if (m.capturedView(4) != u">") { r.broken = true; continue; }
        if (tag == "style" && m.capturedView(2).isEmpty()) {
          const int start = r.first + m.capturedEnd();
          const auto close=styles.close(start);
          bool crosses=r.table && close.past>r.end;
          for (int n=i+1; n<lines.size() && lines[n].first<close.past && !crosses; ++n)
            crosses=lines[n].opaque || lines[n].table || lines[n].broken;
          if (!ScopeKernel::ownsStyle(close.hasMatch(),crosses)) { r.broken=true; continue; }
          styleEnd = close.past;
          r.stylesheet = true;
          if (!closedCss(QStringView(lexical).sliced(start,close.first-start))) {
            for (int n=i; n<lines.size() && lines[n].first<styleEnd; ++n)
              lines[n].broken = lines[n].end>lines[n].first;
          }
          break;
        }
        for (const auto &attribute : style.globalMatchView(m.capturedView()))
          if (!closedCss(SourceFormat::decodeEntities(attribute.capturedView(attribute.lastCapturedIndex())))) r.broken = true;
        if (m.capturedView().endsWith(u"/>")) continue;
        if (m.capturedView(2).isEmpty()) {
          if (!r.broken) stack.append({tag,i});
        }
        else if (!ScopeKernel::closesTag(stack.size()>floor,!stack.isEmpty() && stack.last().first==tag,true))
          r.broken = true;
        else {
          const auto first=stack.takeLast().second;
          if (first>barrier && first<i) spans.append({first,i});
        }
      }
    }
    if (r.table && stack.size()>floor) {
      r.broken = true;
      stack.resize(floor);
    }
  }
  for (const auto &tag : std::as_const(stack)) lines[tag.second].broken = true;

  auto continuous = [&](const Line &r) {
    return ScopeKernel::continuous(r.first==r.end,r.opaque,r.broken,r.table,r.stylesheet);
  };
  // Blank rows terminate inline pairing but not link definitions. Keep
  // the original row ranks and append each field as its own paragraph.
  // The same reference environment is thus used for every cell without
  // rescanning the definition list once per field.
  QString ordinary;
  ordinary.reserve(input.size());
  QVector<qsizetype> fields;
  for (qsizetype i=0; i<lines.size();++i) {
    auto &r=lines[i];
    if (i) ordinary+=u'\n';
    const auto line=QStringView(input).sliced(r.first,r.end-r.first);
    if (continuous(r)) ordinary+=line;
    else if (r.table && !r.opaque && !r.broken && !r.stylesheet && r.first<r.end)
      fields.append(i);
  }
  for (auto i : std::as_const(fields)) {
    const auto &r=lines.at(i);
    ordinary+=u"\n\nx ";
    ordinary+=QStringView(input).sliced(r.first,r.end-r.first);
  }
  const auto damage=inlineDamage(ordinary,spans);
  for (qsizetype i=0;i<lines.size();++i)
    if (continuous(lines[i])) lines[i].unmatched=damage.testBit(i);
  for (qsizetype i=0;i<fields.size();++i)
    lines[fields.at(i)].unmatched=damage.testBit(lines.size()+1+2*i);

  return resolve(lines,spans);
}

QList<SourceLines::Range> SourceLines::resolve(QVector<Unit> &lines,const QList<InlineSpan> &spans) {
  // Removing one endpoint of a valid span would strand its peer. Compute
  // connected intervals in one sweep, including nested/overlapping spans.
  // No search from each broken row and no reparsing of shrinking suffixes.
  for (const auto span : spans) {
    // Appended fields have bit positions, never parent row addresses.
    if (span.last>=lines.size()) continue;
    auto &edge=lines[span.first].through;
    edge=ScopeKernel::reach(edge,span.last);
  }
  QList<Range> result;
  qsizetype first=0, through=0;
  bool fault=false;
  for (qsizetype i=0; i<lines.size(); ++i) {
    const auto &r=lines.at(i);
    through=ScopeKernel::reach(through,r.through);
    fault |= ScopeKernel::literal(r.opaque,r.broken,r.unmatched);
    // Seal on both sides of a cell/code boundary, even if a third-party
    // span runs past the last address of the current interpretation.
    const bool boundary=i+1==lines.size() || lines.at(i+1).table || lines.at(i+1).opaque;
    if (!ScopeKernel::cut(boundary || r.table || r.opaque,i,through)) continue;
    if (fault) for (auto j=first; j<=i; ++j) {
      const auto &line=lines.at(j);
      if (ScopeKernel::report(fault,line.opaque,line.first==line.end))
        result.append({line.first,line.end,line.table,line.columns});
    }
    first=i+1;
    through=0;
    fault=false;
  }
  return result;
}

void SourceLines::protect(QString &source,QString *syntax) {
  QList<int> tagBreaks;
  const auto ranges=damaged(source,syntax,&tagBreaks,nullptr);
  // A physical break inside a confirmed tag is HTML whitespace. MD4C
  // streams it as separate callbacks and the block writer would otherwise
  // see only a partial tag. Fold once, on parser copies only. Do not
  // touch a broken group, including the LF right after its last unit.
  qsizetype error=0;
  for (const auto at:std::as_const(tagBreaks)) {
    while (error<ranges.size() && ranges[error].end<at) ++error;
    if (error<ranges.size() && ranges[error].first<=at) continue;
    source[at]=u' ';
  }
  if (ranges.isEmpty()) {
    if (syntax && !tagBreaks.isEmpty()) *syntax=InlineRows::shield(source);
    return;
  }
  marker=MarkupToken::reserve(MarkupToken::Role::Repair,source);
  QString masked;
  int copied = 0;
  for (const auto range : ranges) {
    masked += QStringView(source).sliced(copied,range.first-copied);
    // A bare token could become a continuation of the preceding list,
    // a table cell, or the title above a setext marker. Separate parser
    // blocks only; remember the author's single LF on both sides.
    const bool before = ScopeKernel::separate(range.cell,range.first >= 2 && source.at(range.first-2) != u'\n');
    const bool after = ScopeKernel::separate(range.cell,range.end+1 < source.size() && source.at(range.end+1) != u'\n');
    if (before && range.first > copied+1) masked += u'\n';
    // The placeholder only supplies the existing row's shape to MD4C.
    // Its contents are never scanned as cell markup or exported as padding.
    if (range.rowColumns) {
      const auto raw=QStringView(source).sliced(range.first,range.end-range.first);
      masked += raw.first(SourceFormat::tablePayload(raw).data()-raw.data());
      masked += u'|' + marker + QString(range.rowColumns,u'|');
    } else masked += marker;
    if (after) masked += u'\n';
    rows.append({source.mid(range.first,range.end-range.first), before, after, range.rowColumns});
    copied = range.end;
  }
  masked += QStringView(source).sliced(copied);
  // A repaired seam can change a distant reference or a multiline
  // span. Old byte ownership cannot be spliced onto the new input.
  if (syntax) *syntax=InlineRows::shield(masked);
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
    auto repair = format(line.after || cursor.blockFormat().boolProperty(BlockMeta::HardBreak));
    if (cursor.currentTable()) {
      const auto f=cursor.blockFormat();
      repair.setAlignment(f.alignment());
      if (f.hasProperty(TableMeta::ColumnAlignment))
        repair.setProperty(TableMeta::ColumnAlignment,f.property(TableMeta::ColumnAlignment));
    }
    if (line.rowColumns) {
      auto *grid=cursor.currentTable();
      if (grid && grid->columns()==line.rowColumns) {
        const int row=grid->cellAt(cursor.position()).row();
        if (ScopeKernel::spanning(1,grid->columns()))
          grid->mergeCells(row,0,1,grid->columns());
        cursor=grid->cellAt(row,0).firstCursorPosition();
        cursor.movePosition(QTextCursor::EndOfBlock,QTextCursor::KeepAnchor);
      }
      repair.setProperty(BlockMeta::LiteralTableRow,true);
    }
    cursor.setBlockFormat(repair);
    // A cell's paragraph marker also carries its span and padding.
    // Replacing that marker makes its physical boundaries disagree with Qt.
    cursor.mergeBlockCharFormat(face);
    cursor.insertText(cursor.currentTable() && !line.rowColumns ? RepairField::decode(line.text) : line.text, face);
  }
}

void read(QTextDocument *doc, QString source,
          const std::function<void(int)> &progress, const SourceLines *protectedLines) {
  if (source.contains('\r')) source = RawCode::normalized(std::move(source));
  SourceLines local;
  if (!protectedLines) {
    local.protect(source);
    protectedLines = &local;
  }
  // Read historical footers without emitting new ones.
  using Footer=SourceFormat::LegacyFooter;
  QJsonArray sizes;
  if (const auto footer=Footer::locate(source,Footer::Kind::Tables)) {
    const auto data=QJsonDocument::fromJson(footer->array(source).toUtf8());
    if (data.isArray()) {
      sizes=data.array();
      source.truncate(footer->bodyEnd);
    }
  }
  const auto styles = TableCss::extract(source);
  const auto marker=MarkupToken::reserve(MarkupToken::Role::Inline,source);
  // Like formula anchors, the surrogate must expose the same delimiter
  // boundaries as the opening and closing HTML tags.
  const auto rubyMarker = u':' + marker + "ruby:";
  const auto rubyNotes = Ruby::prepare(source, rubyMarker);
  // A GFM row must occupy one source line. Protect code cells from the
  // Markdown parser, then restore real code paragraphs inside their cells.
  const auto cells=CodeCell::collect(source);
  for (qsizetype i = cells.size(); i-- > 0;) {
    const auto &m = cells.at(i);
    source.replace(m.start,m.spelling.size(),marker + "c" + QString::number(i) + marker);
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
  if (!Reader(doc).parse(ParserBytes::encode(preparedMarkdown),&columns))
    recoverOwners(doc,preparedMarkdown,columns);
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
        c.insertText(m.spelling, c.charFormat());
        continue;
      }
      const auto text=SourceFormat::decodeEntities(m.body);
      c.removeSelectedText();
      QTextBlockFormat bf = c.blockFormat();
      const auto at = m.language.indexOf(CodeCell::style);
      const auto lang = at<0 ? m.language : m.language.left(at);
      bf.merge(openFence("`", SourceFormat::decodeEntities(lang)));
      c.setBlockFormat(bf);
      QTextCharFormat cf;
      codeFace(cf);
      if (at>=0) applyFenceCss(cf,SourceFormat::decodeEntities(QStringView(m.language).sliced(at+CodeCell::style.size())));
      c.setBlockCharFormat(cf);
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
  if (progress) progress(34);
  protectedLines->restore(doc);
  const auto owner = endOwner(doc);
  const auto boundary = BlockBoundary::end(owner);
  // QTextTable already ends in a root paragraph. A horizontal rule is
  // itself a paragraph, so the reader must supply its closing edge.
  appendEmptyParagraphs(doc, boundary.additional(terminalFeeds) +
                             (owner == BlockKind::Rule ? boundary.implicit : 0));
}

} // namespace Markdown
