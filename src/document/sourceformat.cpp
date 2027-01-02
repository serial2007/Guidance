#include "document/sourceformat.h"
#include "document/edit.h"
#include "document/columnkernel.h"
#include "document/paragraphmarker.h"
#include "document/markupkernel.h"
#include "document/inlinescope.h"
#include "document/markdown.h"
#include "document/formulasource.h"
#include "document/scopekernel.h"
#include <QDataStream>
#include <QCache>
#include <QMutex>
#include "document/htmlentities.h"
#include "document/textdiff.h"
#include "document/fenceboundary.h"
#include <algorithm>
#include <iterator>
#include <limits>
#include "editor/monometrics.h"
#include <QRegularExpression>

namespace SourceFormat {
// A sequence of rows with no text is not necessarily a definition:
// rules, empty lists and fences also have invisible source. Ask the
// actual reader to certify that a candidate emits no block of its own.
static bool definitionsOnly(QStringView candidate) {
  const auto bytes=Markdown::ParserBytes::encode(candidate);
  if (bytes.isEmpty() || bytes.size()>std::numeric_limits<MD_SIZE>::max()) return false;
  MD_PARSER parser{};
  parser.flags=Markdown::readerFlags;
  parser.enter_block=parser.leave_block=[](MD_BLOCKTYPE type,void*,void*) {
    return int(type!=MD_BLOCK_DOC);
  };
  parser.enter_span=parser.leave_span=[](MD_SPANTYPE,void*,void*) {return 1;};
  parser.text=[](MD_TEXTTYPE,const MD_CHAR*,MD_SIZE,void*) {return 1;};
  return md_parse(bytes.constData(),MD_SIZE(bytes.size()),&parser,nullptr)==0;
}

void References::bind(const QString &source, QStringView body, bool hasRepair, const OriginRuns *retained) {
  past.clear();
  gaps.clear();
  const auto before=std::exchange(joined,{});
  const auto empty=std::exchange(silent,{});
  definitions.clear();
  displayStops.clear();
  // Continuations and zero-glyph owners occur in every syntax family.
  // Only a literal, unmodified projection can skip the ownership pass.
  if (!hasRepair && QStringView(source)==body && !source.contains(u'[')) return;
  // An E row separates parser paragraphs. Without that boundary MD4C
  // may read a following declaration as ordinary continuation text.
  // Keep physical positions in the original coordinate space.
  QString input=source;
  if (hasRepair || (source.contains(u'\n') && (source.contains(u"$$") || source.contains(u"\\[")))) {
    QList<Markdown::SourceLines::Range> formulas;
    const auto literals=Markdown::SourceLines::mapped(source,formulas);
    if (hasRepair) {
      for (const auto range : literals) {
        if (range.cell) continue;
        std::fill_n(input.begin()+range.first,range.end-range.first,u' ');
      }
    }
    // A covered LF is owned by the complete display, including any
    // quoted would-be closer. Never infer a stop from a later row.
    qsizetype row=0;
    for (const auto &f : std::as_const(formulas)) {
      while (row<literals.size() && literals.at(row).end<=f.first) ++row;
      if (row<literals.size() && literals.at(row).first<f.end) continue;
      const auto lf=QStringView(source).sliced(f.first,f.end-f.first).indexOf(u'\n');
      if (lf>=0) displayStops.insert(f.first+int(lf),f.end);
    }
  }
  const auto bytes=Markdown::ParserBytes::encode(input);
  const Markdown::InlineRows observed(bytes);
  const auto rows=input.split(u'\n');
  const auto continued=observed.continuations(rows,false);
  // A loose list may continue over blank source rows. Let the reader's
  // actual outer list delimit the analysis, even when resolving a
  // reference joins two previously separate visual lists.
  int at=0;
  qsizetype rank=0;
  for (const auto &span : observed.listScopes()) {
    int previous=-1;
    while (rank<=span.last) {
      const auto &row=rows.at(rank);
      if (rank>=span.first && !row.trimmed().isEmpty()) {
        if (previous>=0 && previous+1<at) gaps.insert(previous,at);
        previous=at+int(row.size());
      }
      at+=int(row.size())+1;
      ++rank;
    }
  }
  int pos=0;
  for (qsizetype i=0; i<rows.size();) {
    const auto &row=rows.at(i);
    const auto trimmed=QStringView(row).trimmed();
    if (observed.visible(i) || !trimmed.startsWith(u'[')) {
      pos+=int(row.size())+1;
      ++i;
      continue;
    }
    const int first=pos;
    const auto begin=i;
    // Validate the longest invisible prefix first. A neighbouring
    // divider or empty image can emit no text either. Its presence
    // cannot invalidate an earlier declaration or hide the next one.
    while (i<rows.size() && !observed.visible(i) && !rows.at(i).trimmed().isEmpty()) {
      pos+=int(rows.at(i).size())+1;
      ++i;
    }
    auto candidate=QStringView(source).sliced(first,pos-first-1);
    const auto colon=candidate.indexOf(u"]:");
    if (colon<0) continue;
    while (candidate.size()>=colon+2 && !definitionsOnly(candidate)) {
      --i;
      pos-=int(rows.at(i).size())+1;
      candidate=candidate.first(qMax(0,pos-first-1));
    }
    if (candidate.size()<colon+2) {
      i=begin+1;
      pos=first+int(row.size())+1;
      continue;
    }
    // Keep the context intact, but assign each physical row its own
    // extent. An adjacent declaration can still be displaying its E row.
    for (int at=first;at<pos;) {
      const auto lf=source.indexOf(u'\n',at);
      const int end=lf<0 ? pos : int(lf)+1;
      past.insert(at,end);
      at=end;
    }
    definitions+=candidate;
    definitions+=u"\n\n";
  }
  // Record only the LFs swallowed by inline syntax. Hidden declaration
  // rows have separate ownership even when they directly follow a label.
  int start=0, head=-1;
  for (qsizetype i=0;i+1<rows.size();++i) {
    const int lf=start+int(rows.at(i).size());
    const bool soft=observed.softBreak(i) && (!proseLine(rows.at(i)) || !proseLine(rows.at(i+1)));
    if ((continued.testBit(i) || soft) && !past.contains(start) && !past.contains(lf+1) &&
        !rows.at(i).trimmed().isEmpty() && !rows.at(i+1).trimmed().isEmpty()) {
      // A held E opener must keep every interior row until the whole
      // group is projected. Only the first LF may authorize a join.
      if (head<0) head=lf;
      joined.insert(head,lf+1+int(rows.at(i+1).size()));
    } else head=-1;
    start=lf+1;
  }
  // A block event can have no glyphs (a divider), and an object can have
  // no text callback (an image with an empty label). Query the same reader
  // for ambiguous markup only. Its output never supplies source spelling.
  std::unique_ptr<QTextDocument> fragment;
  start=0;
  for (qsizetype i=0;i<rows.size();) {
    const int lf=start+int(rows.at(i).size());
    const int last=continuation(lf);
    const bool literal=rows.at(i).trimmed().isEmpty();
    bool glyph=false, markup=false;
    int end=start;
    do {
      glyph |= observed.glyph(i);
      // The preparation pass can turn leading whitespace into real
      // glyphs even when the raw parser saw a structural delimiter.
      const auto &part=rows.at(i);
      markup |= observed.visible(i) || part.contains(u'[') ||
                (!part.isEmpty() && part.front().isSpace());
      end+=int(rows.at(i).size())+1;
      ++i;
    } while (end<=last);
    if (!literal && !glyph && !past.contains(start)) {
      if (markup) {
        if (!fragment) {
          fragment=std::make_unique<QTextDocument>();
          fragment->setLayoutEnabled(false);
          fragment->setUndoRedoEnabled(false);
        }
        // The outer scanner already classified errors. Classifying the
        // fragment again would turn a paired, invisible block boundary
        // into a standalone E line with visible characters.
        const Markdown::SourceLines classified;
        Markdown::read(fragment.get(),contextual(source.mid(start,last-start)),{},&classified);
        // A final divider comes with a synthetic caret paragraph.
        // That extra separator is not ink on its source row.
        glyph=fragment->characterCount()>1 && !Markdown::horizontalRule(fragment->begin());
      }
      if (!glyph)
        for (int at=start; at<=last;) {
          silent.insert(at);
          const auto nl=source.indexOf(u'\n',at);
          if (nl<0) break;
          at=int(nl)+1;
        }
    }
    start=end;
  }
  // The source commit precedes projection. Existing rows still occupy
  // their old slots until the projection publishes the changed groups.
  // Translate only complete retained intervals. No glyph comparison.
  if (retained && hasRepair) {
    for (int pos=0; pos<source.size();) {
      const int nl=int(source.indexOf(u'\n',pos));
      const int end=nl<0 ? int(source.size()) : nl;
      const auto run=retained->containing(pos);
      if (run.length && end<=run.start+run.length) {
        const int original=run.original+(pos-run.start);
        const int lf=original+(end-pos);
        const int stop=before.value(lf,lf);
        if (stop<=run.original+run.length) {
          if (stop==lf) joined.remove(end);
          else joined.insert(end,end+(stop-lf));
        }
        if (empty.contains(original)) silent.insert(pos);
        else silent.remove(pos);
      }
      pos=end+1;
    }
  }
}

namespace {
// MD4C reports raw references, including unknown names. A zero first point
// tells both the reader and the cursor map to leave the entire token literal.
constexpr std::array<char32_t, 2> decodeEntity(std::u16string_view name) {
  if (name.empty() || name.size() > entityLimit - 2) return {};
  if (name.front() == u'#') {
    const bool hex = name.size() > 1 && (name[1] == u'x' || name[1] == u'X');
    const auto digits = name.substr(hex ? 2 : 1);
    if (digits.empty() || digits.size() > (hex ? 6u : 7u)) return {};
    char32_t point = 0;
    for (auto c : digits) {
      point *= hex ? 16 : 10;
      if (c >= u'0' && c <= u'9') point += c - u'0';
      else if (hex && c >= u'A' && c <= u'F') point += c - u'A' + 10;
      else if (hex && c >= u'a' && c <= u'f') point += c - u'a' + 10;
      else return {};
    }
    if (point > 0x10ffff || QChar::isSurrogate(point)) return {};
    return {point, 0};
  }
  size_t first = 0, last = std::size(Html5::named);
  while (first < last) {
    const auto mid = first + (last - first) / 2;
    const auto &entry = Html5::named[mid];
    const auto order = name.compare(entry.name);
    if (order == 0) return entry.points;
    if (order < 0) last = mid;
    else first = mid + 1;
  }
  return {};
}
static_assert(decodeEntity(u"amp")[0] == u'&' && !decodeEntity(u"Amp")[0] &&
              decodeEntity(u"nbsp")[0] == 0x00a0 && decodeEntity(u"#160")[0] == 0x00a0 &&
              decodeEntity(u"CounterClockwiseContourIntegral")[0] == 0x2233 &&
              decodeEntity(u"NotEqualTilde")[0] == 0x2242 && decodeEntity(u"NotEqualTilde")[1] == 0x338 &&
              decodeEntity(u"Afr")[0] == 0x1d504 && !decodeEntity(u"amp;")[0]);
static_assert(decodeEntity(u"#X1f680")[0] == 0x1f680 && decodeEntity(u"#1114111")[0] == 0x10ffff &&
              !decodeEntity(u"#0")[0] && !decodeEntity(u"#xD800")[0] && !decodeEntity(u"#1114112")[0] &&
              !decodeEntity(u"#x0000041")[0] && !decodeEntity(u"#00000065")[0] &&
              !decodeEntity(u"#+65")[0] && !decodeEntity(u"#x0x41")[0]);
} // namespace

QString cursorEntity(QStringView name) {
  const auto points = decodeEntity({name.utf16(), size_t(name.size())});
  if (!points[0]) return {};
  // Each code point is text, even U+FEFF. A stream decoder consumes it as a BOM.
  QString value;
  value.append(QChar::fromUcs4(points[0]));
  if (points[1]) value.append(QChar::fromUcs4(points[1]));
  return value;
}

QString decodeEntities(QStringView text) {
  QString result;
  qsizetype copied = 0;
  for (auto at = text.indexOf(u'&'); at >= 0; at = text.indexOf(u'&', at + 1)) {
    const auto token = text.mid(at, entityLimit);
    const auto end = token.indexOf(u';');
    if (end < 3) continue;
    const auto decoded = cursorEntity(token.sliced(1, end - 1));
    if (decoded.isEmpty()) continue;
    result += text.sliced(copied, at - copied);
    result += decoded;
    at += end;
    copied = at + 1;
  }
  if (!copied) return text.toString();
  result += text.sliced(copied);
  return result;
}

QString decodeDestination(QStringView text) {
  QString result;
  qsizetype start=0;
  for (qsizetype i=0; i+1<text.size(); ++i) {
    if (text[i]!=u'\\' || !MarkupKernel::punctuation(text[i+1].unicode())) continue;
    result+=decodeEntities(text.sliced(start,i-start));
    result+=text[++i];
    start=i+1;
  }
  return result+decodeEntities(text.sliced(start));
}

void Origins::reset(const QString &source, const QString &html) {
  *this = {};
  if (html.isEmpty() && !LegacyFooter::find(source) && !source.contains(tableContinuation))
    return;
  text = source;
  rich = html;
  runs = {{0, 0, int(text.size())}};
}

struct OriginRuns::Page {
  // Branches have children and no text, leaves have no children.
  QVector<Tree> children;
  // Only cold leaves enter the cache. QCache evicts least recently used
  // entries by byte cost. Returning a shared vector pins its storage for
  // the caller even if another thread evicts the same leaf in the meantime.
  struct Cold {
    int count;
    SessionCache::Slice records;
    std::shared_ptr<const SessionCache::File> file;
    // description() exposes a stable writeback pointer for the lifetime
    // of the root. Keep those immutable, usually tiny annotations anchored.
    QVector<std::shared_ptr<const Writeback>> notes;
    struct Pool {
      QMutex mutex;
      QCache<const Cold *, QVector<Piece>> pages{SessionCache::leafBudget};
    };
    static Pool &pool() {
      static Pool cache;
      return cache;
    }
    ~Cold() {
      auto &cache = pool();
      QMutexLocker lock(&cache.mutex);
      cache.pages.remove(this);
    }
    QVector<Piece> read() const {
      auto &cache = pool();
      {
        QMutexLocker lock(&cache.mutex);
        if (const auto *rows = cache.pages.object(this)) return *rows;
      }
      QDataStream in(file->view(records));
      QVector<Piece> rows(count);
      qsizetype cost = count*sizeof(Piece);
      for (int i = 0; i < count; ++i) {
        auto &item = rows[i];
        SessionCache::Slice span;
        in >> item.start >> item.original >> item.length >> item.bufferStart >> span.offset >> span.bytes;
        item.buffer = file->text(span);
        item.writing = notes.value(i);
        cost += item.buffer.size()*2;
      }
      QMutexLocker lock(&cache.mutex);
      if (cost <= cache.pages.maxCost())
        cache.pages.insert(this, new QVector<Piece>(rows), cost);
      return rows;
    }
  };
  std::shared_ptr<Cold> cold;
  QVector<Piece> entries;
  bool archived = false;
  QVector<Piece> rows() const { return cold ? cold->read() : entries; }
  int height = 0, first = 0, end = 0, units = 0, originals = 0;
  // Immutable raw offsets, unaffected by lazy shifts of body positions.
  // The two adjacent subtrees suffice to validate a new hidden edit.
  int firstNote = -1, pastNote = -1;
  void includeNotes(int begin, int stop) {
    if (begin < 0) return;
    if (firstNote < 0) firstNote = begin;
    pastNote = stop;
  }
};

void OriginRuns::measure(SessionCache::Usage &usage) const {
  if (endWriting && usage.first(endWriting.get())) {
    usage.bytes+=sizeof(Writeback);
    usage.add(endWriting->source);
    if (endWriting->boundary) usage.add(endWriting->boundary->source);
  }
  auto visit = [&](auto &self, const Tree &edge) -> void {
    const auto *page = edge.node.get();
    if (!page || page->archived || !usage.first(page)) return;
    usage.bytes += sizeof(Page) + page->children.size()*sizeof(Tree) + page->entries.size()*sizeof(Piece);
    for (const auto &item : page->entries) {
      usage.add(item.buffer);
      if (item.writing) {
        usage.add(item.writing->source);
        if (item.writing->boundary) usage.add(item.writing->boundary->source);
      }
    }
    for (const auto &child : page->children) self(self,child);
  };
  visit(visit,root);
}

void OriginRuns::park(SessionCache::Writer &writer) {
  auto freeze = [&](auto &self, Tree &edge) -> void {
    const auto &old = edge.node;
    if (!old || old->archived) return;
    const auto found = writer.pages.constFind(old.get());
    if (found != writer.pages.cend()) {
      edge.node = std::static_pointer_cast<const Page>(*found);
      return;
    }
    auto page = std::make_shared<Page>(*old);
    page->archived = true;
    writer.pages.insert(old.get(), page);
    if (old->height) {
      for (auto &child : page->children) self(self, child);
    } else {
      const auto &entries = old->rows();
      QByteArray bytes;
      QDataStream out(&bytes, QIODevice::WriteOnly);
      page->cold = std::make_shared<Page::Cold>();
      for (int i = 0; i < entries.size(); ++i) {
        const auto &item = entries.at(i);
        const auto span = writer.put(item.buffer);
        out << item.start << item.original << item.length << item.bufferStart << span.offset << span.bytes;
        if (item.writing) {
          page->cold->notes.resize(entries.size());
          page->cold->notes[i] = item.writing;
        }
      }
      page->cold->count = int(entries.size());
      page->cold->records = writer.put(bytes);
      page->cold->file = writer.backing();
      page->entries = {};
    }
    edge.node = std::move(page);
  };
  freeze(freeze, root);
}

void OriginRuns::Piece::slice(int skip, int count) {
  Q_ASSERT(skip >= 0 && count > 0 && skip <= length-count);
  if (!skip && count == length) return;
  start += skip;
  original += skip;
  length = count;
  writing.reset();
  // A tiny survivor must not pin an entire paste after undo evicts it.
  // Copy only the cut edge, and only after geometric shrinkage. Old roots
  // continue to share their original owner, including its logical offsets.
  constexpr int smallBuffer = 4096 / sizeof(QChar);
  if (buffer.size() > smallBuffer && length <= buffer.size()/8) {
    buffer = QStringView(buffer).sliced(offset(), length).toString();
    bufferStart = original;
  }
}

int OriginRuns::Tree::first() const { return node->first+shift; }
int OriginRuns::Tree::end() const { return node->end+shift; }
int OriginRuns::Tree::count() const {
  return node->height ? int(node->children.size()) : node->cold ? node->cold->count : int(node->entries.size());
}
OriginRuns::Tree OriginRuns::Tree::child(int index) const {
  auto next = node->children.at(index);
  next.shift += shift;
  return next;
}
OriginRuns::Piece OriginRuns::Tree::piece(int index) const {
  auto item = node->cold ? node->cold->read().at(index) : node->entries.at(index);
  item.start += shift;
  return item;
}
// First entry whose exclusive upper bound is greater than pos. Sparse
// legacy format maps can have holes. Complete versions have none.
int OriginRuns::Tree::lower(int pos) const {
  int a = 0, b = count();
  const auto pinned = node->cold ? node->cold->read() : QVector<Piece>{};
  const auto &rows = node->cold ? pinned : node->entries;
  while (a < b) {
    const int i = a+(b-a)/2;
    const int past = node->height ? node->children.at(i).end() : rows.at(i).end();
    if (past+shift <= pos) a = i+1;
    else b = i;
  }
  return a;
}
OriginRuns::Tree OriginRuns::leaf(QVector<Piece> entries) {
  if (entries.isEmpty()) return {};
  Q_ASSERT(entries.size() <= fanout);
  auto page = std::make_shared<Page>();
  page->first = page->end = entries.first().start;
  for (const auto &item : std::as_const(entries)) {
    Q_ASSERT(item.start >= page->end && item.length > 0);
    if (item.retained() && item.writing && !item.writing->consumed)
      page->includeNotes(item.writing->first, item.writing->last);
    page->end = item.end();
    page->units += item.length;
    page->originals += item.retained();
  }
  page->entries = std::move(entries);
  return {std::move(page)};
}
OriginRuns::Tree OriginRuns::branch(QVector<Tree> children) {
  if (children.isEmpty()) return {};
  if (children.size() == 1) return children.first();
  Q_ASSERT(children.size() <= fanout);
  auto page = std::make_shared<Page>();
  page->first = page->end = children.first().first();
  page->height = children.first().node->height+1;
  for (const auto &child : std::as_const(children)) {
    Q_ASSERT(child.count() >= minimum && child.count() <= fanout);
    Q_ASSERT(child.node->height+1 == page->height && child.first() >= page->end);
    page->includeNotes(child.node->firstNote, child.node->pastNote);
    page->end = child.end();
    page->units += child.node->units;
    page->originals += child.node->originals;
  }
  page->children = std::move(children);
  return {std::move(page)};
}
// Bulk loading spreads each level evenly, including the final page.
OriginRuns::Tree OriginRuns::build(const Run *runs, qsizetype size) {
  if (!size || (size == 1 && !runs->length)) return {};
  auto pages = [](qsizetype count) { return (count+fanout-1)/fanout; };
  QVector<Tree> level;
  for (auto n = pages(size); n; --n) {
    const auto count = size/n;
    QVector<Piece> entries;
    entries.reserve(count);
    for (int i = 0; i < count; ++i) entries.append(Piece{*runs++, 0, {}, {}});
    level.append(leaf(std::move(entries)));
    size -= count;
  }
  while (level.size() > 1) {
    QVector<Tree> next;
    qsizetype first = 0;
    for (auto n = pages(level.size()); n; --n) {
      const auto count = (level.size()-first)/n;
      next.append(branch(level.mid(first, count)));
      first += count;
    }
    level = std::move(next);
  }
  return level.first();
}

// Join adjacent roots by opening only the touching spines. At equal
// height redistribute at most two pages. At different heights the taller
// root contributes a non-root child (at least half full), so the returned
// children always satisfy minimum occupancy. A short root may collapse.
QVector<OriginRuns::Tree> OriginRuns::stitch(Tree a, Tree b) {
  Q_ASSERT(a.node && b.node && a.end() <= b.first());
  const int ha = a.node->height, hb = b.node->height;
  if (!ha && !hb) {
    QVector<Piece> values;
    values.reserve(a.count()+b.count());
    for (int i = 0; i < a.count(); ++i) values.append(a.piece(i));
    for (int i = 0; i < b.count(); ++i) values.append(b.piece(i));
    return pack(std::move(values), leaf);
  }
  QVector<Tree> children;
  children.reserve(ha == hb ? a.count()+b.count() : fanout+1);
  if (ha >= hb)
    for (int i = 0; i < a.count()-int(ha>hb); ++i) children.append(a.child(i));
  if (ha > hb) children += stitch(a.child(a.count()-1), b);
  if (ha < hb) children += stitch(a, b.child(0));
  if (hb >= ha)
    for (int i = int(hb>ha); i < b.count(); ++i) children.append(b.child(i));
  return pack(std::move(children), branch);
}
OriginRuns::Tree OriginRuns::join(Tree a, Tree b) {
  if (!a.node) return b;
  if (!b.node) return a;
  return branch(stitch(a, b));
}
// Split a range at a logical UTF-16 offset. Drop fully covered pages
// without enumerating them. Only an edge piece can need a new slice.
OriginRuns::Tree OriginRuns::clip(Tree t, int pos, bool prefix) {
  if (!t.node) return {};
  if (pos <= t.first()) return prefix ? Tree{} : t;
  if (pos >= t.end()) return prefix ? t : Tree{};
  const int i = t.lower(pos);
  Q_ASSERT(i < t.count());
  if (!t.node->height) {
    QVector<Piece> entries;
    entries.reserve(t.count());
    if (prefix) {
      for (int n = 0; n < i; ++n) entries.append(t.piece(n));
      auto last = t.piece(i);
      if (last.start < pos) {
        last.slice(0, pos-last.start);
        entries.append(last);
      }
    } else {
      auto first = t.piece(i);
      const int skip = qMax(0, pos-first.start);
      first.slice(skip, first.length-skip);
      entries.append(first);
      for (int n = i+1; n < t.count(); ++n) entries.append(t.piece(n));
    }
    return leaf(std::move(entries));
  }
  auto part = clip(t.child(i), pos, prefix);
  QVector<Tree> kept;
  kept.reserve(t.count());
  const bool direct = part.node && part.node->height+1 == t.node->height && part.count() >= minimum;
  if (direct && !prefix) kept.append(part);
  for (int n = prefix ? 0 : i+1; n < (prefix ? i : t.count()); ++n) kept.append(t.child(n));
  if (direct && prefix) kept.append(part);
  if (direct) return branch(std::move(kept));
  auto whole = branch(std::move(kept));
  return prefix ? join(whole, part) : join(part, whole);
}
OriginRuns::Piece OriginRuns::edge(Tree t, bool last) {
  while (t.node->height) t = t.child(last ? t.count()-1 : 0);
  return t.piece(last ? t.count()-1 : 0);
}
OriginRuns::Tree OriginRuns::splice(Tree t, int pos, int removed, int added, const QString &buffer,
                                    const std::shared_ptr<const Writeback> &writing) {
  if ((!removed && !added) || (!t.node && buffer.isEmpty())) return t;
  const int end = pos+removed, shift = added-removed;
  // Descend once to the lowest page owning both seams. A deletion also
  // needs both neighbours, since a split original may become contiguous.
  if (!t.node || !t.node->height) {
    QVector<Piece> items;
    const int count = t.node ? t.count() : 0;
    items.reserve(count+2);
    const int first = count ? t.lower(pos) : 0;
    for (int n = 0; n < first; ++n) items.append(t.piece(n));
    if (first < count) {
      auto a = t.piece(first);
      if (a.start < pos) {
        a.slice(0, pos-a.start);
        items.append(a);
      }
    }
    if (!buffer.isEmpty()) items.append(Piece{{pos, 0, added}, 0, buffer, writing});
    for (int n = count ? t.lower(end) : 0; n < count; ++n) {
      auto b = t.piece(n);
      const int skip = qMax(0, end-b.start);
      b.slice(skip, b.length-skip);
      b.start += shift;
      if (!added && !items.isEmpty() && items.last().adjacent(b)) items.last().length += b.length;
      else items.append(b);
    }
    if (items.size() <= fanout) return leaf(std::move(items));
    return branch(pack(std::move(items), leaf));
  }
  const int i = qMin(t.lower(pos), t.count()-1);
  const auto child = t.child(i);
  if ((added && (i == t.count()-1 || end <= child.end())) ||
      (!added && pos > child.first() && end < child.end())) {
    auto part = splice(child, pos, removed, added, buffer, writing);
    if (part.node && part.node->height == child.node->height && part.count() >= minimum) {
      auto children = t.node->children;
      part.shift -= t.shift;
      children[i] = std::move(part);
      if (shift)
        for (int n = i+1; n < children.size(); ++n) children[n].shift += shift;
      auto result = branch(std::move(children));
      result.shift = t.shift;
      return result;
    }
    // A split returns a new two-child root. Absorb it into the parent.
    if (part.node && part.node->height == t.node->height) {
      QVector<Tree> children;
      children.reserve(t.count()+part.count()-1);
      for (int n = 0; n < i; ++n) children.append(t.child(n));
      for (int n = 0; n < part.count(); ++n) children.append(part.child(n));
      for (int n = i+1; n < t.count(); ++n) {
        auto next = t.child(n);
        next.shift += shift;
        children.append(next);
      }
      return branch(pack(std::move(children), branch));
    }
    // A deficient child borrows or merges through the same join as a
    // range spanning several children. Reuse all untouched siblings.
    QVector<Tree> left, right;
    for (int n = 0; n < i; ++n) left.append(t.child(n));
    for (int n = i+1; n < t.count(); ++n) {
      auto next = t.child(n);
      next.shift += shift;
      right.append(next);
    }
    return join(join(branch(std::move(left)), part), branch(std::move(right)));
  }
  auto left = clip(t, pos, true);
  auto right = clip(t, end, false);
  if (right.node) right.shift += added-removed;
  Tree middle;
  if (!buffer.isEmpty()) {
    Q_ASSERT(buffer.size() == added);
    middle = leaf({Piece{{pos, 0, added}, 0, buffer, writing}});
  } else if (!added && left.node && right.node) {
    auto a = edge(left, true);
    const auto b = edge(right, false);
    // Never coalesce equal-looking text from different owners.
    if (a.adjacent(b)) {
      left = clip(left, a.start, true);
      right = clip(right, b.end(), false);
      a.length += b.length;
      middle = leaf({std::move(a)});
    }
  }
  return join(join(left, middle), right);
}
void OriginRuns::replace(int pos, int removed, int added) {
  editedEnd = false;
  if (endWriting && pos+removed>=covered()) endWriting.reset();
  root = splice(root, pos, removed, added, {});
}
void OriginRuns::replace(int pos, int removed, QString inserted) {
  editedEnd = false;
  if (endWriting && pos+removed>=covered()) endWriting.reset();
  const int size = int(inserted.size());
  root = splice(root, pos, removed, size, ownedText(std::move(inserted)));
}
bool OriginRuns::read(Tree t, int &at, int end, QString &out, const QString *basis) {
  if (!t.node || at == end) return true;
  for (int i = t.lower(at); i < t.count() && at < end; ++i) {
    if (t.node->height) {
      if (!read(t.child(i), at, end, out, basis)) return false;
    } else {
      const auto r = t.piece(i);
      if (at < r.start || (!basis && r.retained())) return false;
      const int past = qMin(end, r.end());
      const auto &buffer = r.retained() ? *basis : r.buffer;
      const auto offset = qint64(r.offset())+(at-r.start);
      if (offset<0 || offset>buffer.size() || past-at>buffer.size()-offset) return false;
      out += QStringView(buffer).sliced(offset, past-at);
      at = past;
    }
  }
  return true;
}
std::optional<QString> OriginRuns::text(int first, int length) const {
  if (first < 0 || length < 0 || length > (std::numeric_limits<int>::max)()-first) return {};
  QString result;
  const int end = first+length;
  if (!read(root, first, end, result, nullptr) || first != end) return {};
  return result;
}
std::optional<QString> OriginRuns::materialize(const QString &basis, int first, int length) const {
  if (first<0 || length<0 || first>covered() || length>covered()-first) return {};
  QString value;
  const int end=first+length;
  if (!read(root,first,end,value,&basis) || first!=end) return {};
  return value;
}
int OriginRuns::covered() const { return root.node ? root.node->units : 0; }
bool OriginRuns::isEmpty() const { return !root.node || !root.node->originals; }
std::optional<OriginRuns::Piece> OriginRuns::lookup(Tree t, int pos) {
  if (!t.node || pos < t.first() || pos >= t.end()) return {};
  while (t.node->height) t = t.child(t.lower(pos));
  const auto part = t.piece(t.lower(pos));
  if (pos < part.start) return {};
  return part;
}
OriginRuns::Run OriginRuns::containing(int pos) const {
  const auto r = lookup(root, pos);
  if (r && r->retained()) return *r;
  return {0, -1, 0};
}
// Nearest surviving original on each side of a caret. Skip entire
// input-only subtrees using their summaries, even after a very long paste.
std::optional<OriginRuns::Run> OriginRuns::neighbour(Tree t, int at, bool previous) {
  if (!t.node || !t.node->originals || (previous ? t.first() >= at : t.end() <= at)) return {};
  const int i = previous ? qMin(t.lower(at-1), t.count()-1) : t.lower(at);
  for (int n = i; n >= 0 && n < t.count(); n += previous ? -1 : 1) {
    if (t.node->height) {
      if (auto r = neighbour(t.child(n), at, previous)) return r;
    } else {
      const auto piece = t.piece(n);
      if (piece.retained() && ColumnKernel::earlier(at,piece.start,piece.end(),previous)) return piece;
    }
  }
  return {};
}

std::optional<OriginRuns::Gap> OriginRuns::gapAt(int at, int originalLength) const {
  if (at < 0 || at > covered() || (root.node && (root.first() || root.end() != covered()))) return {};
  const auto a = neighbour(root, at, true), b = neighbour(root, at, false);
  const int start = a ? a->start+a->length : 0;
  const int end = b ? b->start : covered();
  const int left = a ? a->original+a->length : 0;
  const int right = b ? b->original : originalLength;
  if (originalLength<0 || start<0 || end<0 || left<0 || right<0 ||
      !OwnerKernel::bounds(start,end,at,left,right,originalLength)) return {};
  return Gap{*this, left, right-left, start, end-start};
}

bool OriginRuns::describe(Gap g, int originalLength, Writeback writing) {
  const auto actual = gapAt(g.start, originalLength);
  if (!g.current(*this) || !actual || actual->start != g.start || actual->length != g.length || (!g.length && !g.removed) ||
      actual->before != g.before || actual->removed != g.removed || writing.body != g.before ||
      writing.consumed != g.removed || writing.units != g.length ||
      writing.first < 0 || writing.last < writing.first || !writing.source.isValidUtf16()) return false;
  if (!g.length) {
    if (g.start==covered()) {
      writing.source = ownedText(std::move(writing.source));
      endWriting = std::make_shared<const Writeback>(std::move(writing));
      return true;
    }
    // A deletion spells an empty input. Its right seam is the surviving
    // source unit, and therefore travels with that unit through rebasing.
    const auto next = lookup(root, g.start);
    if (!next || !next->retained() || next->original != g.before+g.removed || next->writing) return false;
    auto seam = *next;
    seam.slice(0, 1);
    writing.source = ownedText(std::move(writing.source));
    seam.writing = std::make_shared<const Writeback>(std::move(writing));
    root = join(join(clip(root, g.start, true), leaf({seam})), clip(root, g.start+1, false));
    return true;
  }
  auto value = text(g.start, g.length);
  if (!value) return false;
  writing.source = ownedText(std::move(writing.source));
  root = splice(root, g.start, g.length, g.length, *value,
                std::make_shared<const Writeback>(std::move(writing)));
  return true;
}
const OriginRuns::Writeback *OriginRuns::description(Gap g) const {
  if (!g.current(*this)) return nullptr;
  if (!g.length && g.start==covered() && endWriting) {
    const auto &w=*endWriting;
    return w.body==g.before && w.consumed==g.removed && !w.units ? &w : nullptr;
  }
  const auto r = lookup(root, g.start);
  if (!r || r->start != g.start || !r->writing) return nullptr;
  if (g.length ? r->retained() || r->length != g.length || r->original
               : !r->retained() || r->original != g.before+g.removed) return nullptr;
  const auto &w = *r->writing;
  return w.body == g.before && w.consumed == g.removed && w.units == g.length ? &w : nullptr;
}

std::shared_ptr<const OriginRuns::Writeback> OriginRuns::annotationAt(int pos) const {
  const auto unit = lookup(root, pos);
  return unit && unit->retained() && unit->start == pos && unit->writing && !unit->writing->consumed
      ? unit->writing : nullptr;
}
bool OriginRuns::annotate(QStringView source, int position, int original, Writeback writing) {
  const auto owner = lookup(root, position);
  if (!owner || !owner->retained() || owner->original+(position-owner->start) != original ||
      writing.units || writing.consumed || writing.body != original || writing.first < 0 ||
      writing.last < writing.first || !writing.source.isValidUtf16() ||
      !SourceEdit::RangeBuilder<>::boundary(source, writing.first) ||
      !SourceEdit::RangeBuilder<>::boundary(source, writing.last)) return false;
  auto prior = clip(root, position, true);
  auto next = clip(root, position+1, false);
  if ((prior.node && prior.node->pastNote > writing.first) ||
      (next.node && next.node->firstNote >= 0 && writing.last > next.node->firstNote)) return false;
  auto unit = *owner;
  unit.slice(position-unit.start, 1);
  writing.source = ownedText(std::move(writing.source));
  unit.writing = std::make_shared<const Writeback>(std::move(writing));
  root = join(join(prior, leaf({unit})), next);
  return true;
}

bool OriginRuns::intact(int length) const {
  if (editedEnd || endWriting || length != covered()) return false;
  if (!length) return !root.node;
  if (!root.node || root.first() || root.end() != length || root.node->originals != 1) return false;
  const auto r = containing(0);
  return !r.original && r.length == length && !edge(root, false).writing;
}
OriginRuns::Iterator::Iterator(Tree tree, bool all) : includeInput(all) {
  if (tree.node) path.append(Level{tree, 0});
  advance();
}
void OriginRuns::Iterator::advance() {
  while (!path.isEmpty()) {
    auto &level = path.last();
    if (level.index == level.tree.count()) {
      path.removeLast();
    } else if (level.tree.node->height) {
      auto child = level.tree.child(level.index++);
      if (includeInput || child.node->originals) path.append(Level{std::move(child), 0});
    } else if (includeInput || level.tree.piece(level.index).retained()) {
      break;
    } else ++level.index;
  }
}

PieceText::PieceText(QString text) : basis(ownedText(std::move(text))), length(int(basis.get().size())) {
  pieces = {{0, 0, length}};
}
bool PieceText::boundary(int at) const {
  if (!at || at == length) return true;
  auto unit = [&](int i) -> QChar {
    const auto r = OriginRuns::lookup(pieces.root, i);
    Q_ASSERT(r);
    // Both absolute offsets can approach INT_MAX. Only their local
    // difference fits in the remaining extent of the backing string.
    return (r->retained() ? basis.get() : r->buffer).at(r->offset() + (i-r->start));
  };
  const auto a = unit(at-1);
  if (a.isHighSurrogate()) return !unit(at).isLowSurrogate();
  return a != u'\r' || unit(at) != u'\n';
}
std::optional<QString> PieceText::text(int first, int size) const {
  if (first < 0 || size < 0 || first > length || size > length-first ||
      !boundary(first) || !boundary(first+size)) return {};
  QString result;
  result.reserve(size);
  const int end = first+size;
  if (!OriginRuns::read(pieces.root, first, end, result, &basis.get()) || first != end) return {};
  return result;
}
bool PieceText::replace(int at, int removed, QString value) {
  if (at < 0 || removed < 0 || at > length || removed > length-at ||
      value.size() > (std::numeric_limits<int>::max)()-(length-removed) ||
      !boundary(at) || (removed && !boundary(at+removed)) || !value.isValidUtf16()) return false;
  splice(at, removed, std::move(value));
  return true;
}
// Public replacements check arbitrary coordinates above. The scoped writer
// instead consumes a partition of the original, with no caller-supplied offsets.
void PieceText::splice(int at, int removed, QString value) {
  const int next = length-removed+int(value.size());
  pieces.replace(at, removed, std::move(value));
  length = next;
  Q_ASSERT_X(length == pieces.covered(), "PieceText", "Each UTF-16 unit must have exactly one owner");
}

bool PieceText::applyChanges(QStringView before, QStringView after,
                             const QList<TextDiff::Change> &changes) {
  if (before.size() != length) return false;
  auto next = *this;
  const bool ok = TextDiff::visitChanges(before, after, changes,
      [&](const TextDiff::Change &c, QStringView replacement) {
        // Earlier splices already moved this seam to its destination rank.
        return before.sliced(c.before, c.removed) == replacement ||
               next.replace(c.after, c.removed, replacement.toString());
      });
  if (!ok) return false;
  *this = std::move(next);
  return true;
}

bool PieceText::sharesLeafWith(int at, const PieceText &other, int there) const {
  if (at < 0 || at >= length || there < 0 || there >= other.length) return false;
  auto page = [](OriginRuns::Tree tree, int pos) {
    while (tree.node->height) tree = tree.child(tree.lower(pos));
    return tree.node;
  };
  return page(pieces.root, at) == page(other.pieces.root, there);
}

void Origins::replace(int pos, int removed, int added) { runs.replace(pos, removed, added); }
int Origins::original(int pos) const {
  const auto r = runs.containing(pos);
  return r.length ? r.original + (pos - r.start) : -1;
}
bool Origins::intact() const { return runs.intact(text.size()); }

// Format All rewrites the whole selection as one Qt edit, even when
// only formula whitespace and table padding/separators changed.
void Origins::reformat(const QString &before, const QString &after) {
  if (runs.isEmpty())
    return;
  QList<Run> next;
  auto padding = [](QChar ch) { return ch.isSpace() || ch == '|' || ch == '-'; };
  int i = 0, j = 0;
  while (i < before.size() && j < after.size()) {
    if (before[i] != after[j]) {
      if (padding(after[j]))
        ++j;
      else if (padding(before[i]))
        ++i;
      else
        break;
      continue;
    }
    const int old = original(i);
    if (old >= 0) {
      if (!next.isEmpty() && next.last().start + next.last().length == j &&
          next.last().original + next.last().length == old)
        ++next.last().length;
      else
        next.append({j, old, 1});
    }
    ++i;
    ++j;
  }
  runs = std::move(next);
}

// The first four indentation columns can be spaces, a tab or a mixture.
// A marker beyond this point is text, even with NOINDENTEDCODEBLOCKS.
QStringView literalFence(QStringView line, int overhang) {
  int n = 0;
  while (n < line.size() && (line[n] == u' ' || line[n] == u'\t')) ++n;
  if (n + overhang < 4 && !line.first(n).contains(u'\t')) return {};
  line = line.sliced(n);
  return line.first(qAbs(RawCode::FenceBoundary::read(line).marker));
}

bool proseLine(QStringView s) {
  // Indentation alone does not create a block. Structural Markdown
  // (including setext headings and explicit fences) keeps its own rules.
  if (!literalFence(s).isEmpty()) return true;
  static const QRegularExpression structural(
      R"(^(#{1,6}(\s|$)|>|[-+*]\s|\d+[.)]\s|`{3,}|~{3,}|[-=*_]{2,}\s*$|<(?!(?i:span|a)\b)(?:[!?]|/?[a-zA-Z][a-zA-Z0-9-]*(?=[\s/>]))|\[[^\]]+\]:))");
  while (!s.isEmpty() && (s.front() == u' ' || s.front() == u'\t')) s = s.sliced(1);
  return !s.trimmed().isEmpty() && !structural.matchView(s).hasMatch();
}

namespace {
const QRegularExpression listItem(R"(^(\t*)(?:[-+*]|(\d{1,9})[.)])(?:[ \t]+|$))");
const QRegularExpression quotePrefix(R"(^ {0,3}>[ \t]?)");
// RawCode::FenceBoundary sees only the unconsumed characters. Include
// any columns contributed by a tab already consumed by the parent list.
bool deepIndent(QStringView line, int overhang) {
  int spaces = 0;
  while (spaces < 4 && spaces < line.size() && line[spaces] == u' ') ++spaces;
  return overhang + spaces >= 4;
}
int nextColumn(int column, QChar ch) {
  return ch == u'\t' ? column + 4 - column % 4 : column + 1;
}
// Padding after the marker belongs to the list's content column.
int contentColumn(int start, QStringView prefix) {
  int width = start, markerEnd = start;
  for (auto ch : prefix) {
    width = nextColumn(width, ch);
    if (!ch.isSpace()) markerEnd = width;
  }
  return width == markerEnd ? markerEnd + 1 : width;
}
} // namespace

InlineContext::Line InlineContext::scan(QStringView line) {
  bool intact=false;
  return scanWithParents(line,intact);
}

InlineContext::Line InlineContext::scanWithParents(QStringView line,bool &intact) {
  const auto size = line.size();
  int depth = 0, base = 0, overhang = 0;
  for (int width : std::as_const(containers)) {
    if (!width) {
      if (deepIndent(line, overhang)) break;
      const auto quote = quotePrefix.matchView(line);
      if (!quote.hasMatch()) break;
      line = line.sliced(quote.capturedEnd());
      base = overhang = 0;
    } else {
      // A tab can cross the parent content column. Its remaining columns
      // still indent a child marker even though the character was consumed.
      int col = overhang, n = 0;
      while (col < width && n < line.size() && (line[n] == u' ' || line[n] == u'\t'))
        col = nextColumn(base + col, line[n++]) - base;
      if (col < width && n < line.size()) break;
      overhang = qMax(0, col - width);
      base += width;
      line = line.sliced(n);
    }
    ++depth;
  }
  intact=depth==containers.size();
  if (depth < containers.size()) {
    containers.resize(depth);
    fence = 0;
  }
  if (fence) {
    if (!deepIndent(line, overhang))
      RawCode::FenceBoundary::read(line).consume(fence);
    return {fence ? Payload : Close, overhang, size - line.size()};
  }

  // Alternating list and quote prefixes are ordered; a quote inside an
  // item must not be treated as a quote containing a list. A marker in
  // the payload never opens a new container.
  while (!line.isEmpty()) {
    int spaces = 0;
    while (spaces < 3 && spaces < line.size() && line[spaces] == u' ') ++spaces;
    if (spaces == line.size()) break;
    const auto ch = line[spaces];
    if (ch == u'>') {
      if (deepIndent(line, overhang)) break;
      const auto quote = quotePrefix.matchView(line);
      if (!quote.hasMatch()) break;
      containers.append(0);
      line = line.sliced(quote.capturedEnd());
      base = overhang = 0;
    } else if (ch.isDigit() || QStringView(u"-+*\t").contains(ch)) {
      const auto marker = listItem.matchView(line.sliced(spaces));
      if (!marker.hasMatch()) break;
      const int next = contentColumn(base + overhang + spaces, marker.capturedView());
      containers.append(next - base);
      base = next;
      overhang = 0;
      line = line.sliced(spaces + marker.capturedEnd());
    } else {
      if (!deepIndent(line, overhang) && RawCode::FenceBoundary::read(line).consume(fence)) {
        openingIndent = overhang + spaces;
        return {Open, overhang, size - line.size()};
      }
      break;
    }
  }
  return {Prose, overhang, size - line.size()};
}

// A quote or list marker is outside the first column. Slice the original
// input, so every caller keeps absolute character positions in this row.
QStringView tablePayload(QStringView line) {
  line=line.trimmed();
  if (line.startsWith(u'|')) return line;
  InlineContext context;
  const auto parsed=context.scan(line);
  return line.sliced(parsed.prefix);
}

// Probe the next physical row using the live list/quote stack. A
// lookahead must neither consume an unrelated fence nor bind a row of
// the same arity from a different container.
bool InlineContext::tableContinuation(QStringView line) const {
  if (!line.contains(u'|')) return false;
  auto next=*this;
  bool intact=false;
  const auto parsed=next.scanWithParents(line,intact);
  const auto payload=line.sliced(parsed.prefix);
  return intact && parsed.kind==Prose && next.containers.size()==containers.size() &&
         !deepIndent(payload,parsed.overhang) && !payload.startsWith(u'\t');
}

namespace {
int width(const QString &text) {
  int cells = 0;
  for (const auto &run:MonoMetrics::runs(text)) cells+=run.cells;
  return cells;
}

// Parsing, editing and formatting must agree on the original cell edges.
// Preserve indentation and optional outer pipes as absolute row offsets.
QList<QPair<int,int>> fieldsOf(const QString &line, bool spans) {
  const auto payload=tablePayload(line);
  const auto text=payload.trimmed();
  if (!text.contains('|') || RawCode::FenceBoundary::read(payload).marker) return {};
  const int offset = int(text.data()-line.constData());
  QList<QPair<int,int>> fields;
  Formula::MathScope math;
  const CellCode code(spans ? text : QStringView{});
  int start = text.startsWith('|') ? 1 : 0;
  for (int i = start; i < text.size(); ++i) {
    const auto unit = text.at(i).unicode();
    const auto next = i+1<text.size() ? text.at(i+1).unicode() : 0;
    const auto lead=InlineKernel::leading(unit,next,spans && MathKernel::openMath(unit,next));
    if (lead==InlineKernel::Lead::MathStart) {
      const bool dollar = unit==u'$';
      const bool display = MathKernel::displayMath(unit,next);
      const int width = int(MathKernel::mathWidth(dollar,display));
      const int close = math.search(text,i+width,dollar,display);
      if (close>i+width && !text.sliced(i+width,close-i-width).trimmed().isEmpty())
        i = close+width-1;
      else
        i += width-1;
    } else if (lead==InlineKernel::Lead::EscapeStart) {
      ++i;
    } else if (spans && lead==InlineKernel::Lead::CodeStart) {
      const int end=code.end(i);
      if (end>i) i=end-1;
    } else if (lead==InlineKernel::Lead::FieldEdge) {
      fields.append({offset+start, offset+i});
      start = i + 1;
    }
  }
  // Once a row has opened, its first field exists even when both its
  // payload and the closing edge are empty. A closing delimiter after
  // an emitted field must never add a second, phantom field.
  if (start < text.size() || fields.isEmpty())
    fields.append({offset+start, offset+int(text.size())});
  return fields;
}
// A dollar that could close a malformed field may instead open a
// complete neighbouring formula. Reserve complete field-sized spans
// before considering inlines. Search and end-field cursors only move
// forward, independently for the four possible closing tokens.
using Fields = QList<QPair<int,int>>;
Fields wholeFields(const QString &line, const Fields &raw, int expected) {
  Fields result;
  Formula::MathScope math;
  struct Candidate { int close=-1, field=0; bool atEdge=false; };
  std::array<Candidate,4> ends{};
  const auto text = QStringView(line);
  for (int field=0; field<raw.size(); ++field) {
    const int first = raw.at(field).first;
    int start = first, end = raw.at(field).second;
    trimCellPadding(text,start,end);
    const auto unit = start<end ? text.at(start).unicode() : 0;
    const auto next = start+1<end ? text.at(start+1).unicode() : 0;
    if (MathKernel::openMath(unit,next)) {
      const bool dollar = unit==u'$';
      const bool display = MathKernel::displayMath(unit,next);
      const int width = int(MathKernel::mathWidth(dollar,display));
      const int from = start+width;
      auto &hit = ends[2*int(dollar)+int(display)];
      if (from>hit.close) {
        hit.close = math.search(text,from,dollar,display);
        hit.atEdge = false;
        if (hit.close>=0) {
          const int past = hit.close+width;
          while (hit.field+1<raw.size() && raw.at(hit.field).second<past) ++hit.field;
          int last = raw.at(hit.field).second, left = past;
          trimCellPadding(text,left,last);
          hit.atEdge = left==last;
        }
      }
      if (hit.atEdge && hit.field>field && hit.field-field<=raw.size()-expected)
        field = hit.field;
    }
    result.append({first,raw.at(field).second});
  }
  return result;
}

QStringList row(const QString &line, int expected = 0) {
  QStringList cells;
  for (auto range : tableCells(line,expected))
    cells.append(cellValue(line,range));
  return cells;
}

QString separator(const QStringList &cells, bool exported) {
  static const QRegularExpression rule("^:?-+:?$");
  QString result;
  for (const auto &cell : cells) {
    if (!(exported && cell.isEmpty()) && !rule.match(cell).hasMatch())
      return {};
    result += cell.startsWith(':') ? (cell.endsWith(':') ? 'C' : 'L')
                                  : (cell.endsWith(':') ? 'R' : '-');
  }
  return result;
}
} // namespace

QString formatTable(const QList<QStringList> &rows, const QString &alignment,
                    const QString &indent, const QHash<int,QString> &literal) {
  QList<int> widths(alignment.size(), 3);
  for (const auto &cells : rows) {
    if (cells.size() != alignment.size()) return {};
    for (int col = 0; col < cells.size(); ++col)
      widths[col] = qMax(widths[col], width(cells[col]));
  }
  QStringList result;
  for (int r = 0; r < rows.size(); ++r) {
    if (literal.contains(r)) { result << literal.value(r); continue; }
    QString line = indent + '|';
    for (int c = 0; c < widths.size(); ++c) {
      const auto a = alignment[c];
      const auto &cell = rows[r][c];
      const int gap = widths[c] - width(cell);
      const int left = a == 'R' ? gap : a == 'C' ? gap / 2 : 0;
      line += ' ' + QString(left, ' ') + cell + QString(gap - left, ' ') + " |";
    }
    result << line;
    if (r == 0) {
      line = indent + '|';
      for (int c = 0; c < widths.size(); ++c) {
        QString bar(widths[c] + 2, '-');
        if (alignment[c] == 'L' || alignment[c] == 'C')
          bar.front() = ':';
        if (alignment[c] == 'R' || alignment[c] == 'C')
          bar.back() = ':';
        line += bar + '|';
      }
      result << line;
    }
  }
  return result.join('\n');
}

namespace {
QString transform(const QString &text, bool formulas, const Columns &alignments,
                  int first, int last, const QString &marker, const QString &lineBreak = {},
                  QList<TableRows> *tables = nullptr, BlockSources *index = nullptr,
                  Columns *columns = nullptr, int *terminalFeeds = nullptr) {
  if (terminalFeeds) *terminalFeeds = 0;
  const bool tabs = !marker.isEmpty() && text.contains('\t');
  const bool spaces = !marker.isEmpty() && (text.startsWith(' ') || text.contains("\n "));
  const auto tab = tabToken(marker);
  const bool tasks = !marker.isEmpty() && text.contains('[');
  if (!index && !tabs && !spaces && !tasks && !text.contains('|') && !formulas && (lineBreak.isEmpty() || !text.contains('\n')))
    return text;
  const auto lines = text.split('\n');
  QBitArray inlineRows;
  if (!lineBreak.isEmpty() && lines.size()>1 &&
      (text.contains(u"]:") || text.contains(u"](") || text.contains(u"][") ||
       text.contains(u'`') || text.contains(u'<'))) {
    const auto bytes=Markdown::ParserBytes::encode(text);
    inlineRows=Markdown::InlineRows(bytes).continuations(lines,true);
  }
  if (index) {
    index->starts.reserve(lines.size()+1);
    int pos = 0;
    for (const auto &line : lines) {
      index->starts.append(pos);
      pos += int(line.size())+1;
    }
    index->starts.append(pos);
  }
  if (last < 0)
    last = lines.size() - 1;
  QStringList output;
  const auto &item = listItem;
  static const QRegularExpression headingOrQuote(R"(^(\t*)((?:> *)+(?:#{1,6} +)?|#{1,6} +)(\t*))");
  auto prose = [tabs, &item](const QString &s) {
    if (tabs && s.startsWith('\t'))
      return !item.match(s).hasMatch() && !headingOrQuote.match(s).hasMatch();
    return proseLine(s);
  };
  InlineContext context;
  // Only the explicit formatting command may replace formula whitespace.
  // The table index must be independent of math pairing: it supplies the
  // very boundaries on which the formula scanner relies.
  QList<QPair<int,int>> blocks;
  int math = 0;
  if (formulas && Formula::mayHaveFormula(text)) {
    QList<Formula::MarkdownSource> ranges;
    QString masked;
    Formula::maskMarkdown(text,ranges,masked);
    int row = 0, at = 0;
    for (const auto &item : std::as_const(ranges)) {
      if (!item.display) continue;
      while (at+lines.at(row).size()<item.start) at+=int(lines.at(row++).size())+1;
      const int start = row;
      if (!QStringView(text).sliced(at,item.start-at).trimmed().isEmpty()) continue;
      while (at+lines.at(row).size()<item.end) at+=int(lines.at(row++).size())+1;
      if (QStringView(text).sliced(item.end,at+lines.at(row).size()-item.end).trimmed().isEmpty())
        blocks.append({start,row});
    }
  }
  int listDepth = -1;
  int table = 0;
  int blankRun = 0, lastFrame = -2;
  // A row of ASCII padding has no Markdown glyph. Count its boundary
  // everywhere, including at EOF. Tabs and code payloads are literal.
  auto blank = [](QStringView row) {
    return std::all_of(row.begin(), row.end(), [](QChar c) { return c == u' '; });
  };
  for (int i = 0; i < lines.size(); ++i) {
    auto line = lines[i];
    const auto trimmed = line.trimmed();
    const auto parsed = context.scan(line);
    const auto payload = QStringView(lines[i]).sliced(parsed.prefix);
    // Empty source rows are accounted for exactly once, independently
    // of whether the neighbouring paragraph just became a heading, a
    // list, a quote or a fenced block. Never inspect literal code rows.
    if (!lineBreak.isEmpty() && parsed.kind != InlineContext::Payload &&
        parsed.kind != InlineContext::Close) {
      if (blank(line)) {
        ++blankRun;
        output << line;
        continue;
      }
      if (blankRun) {
        const bool start = i == blankRun;
        const bool priorFrame = lastFrame == i-blankRun-1;
        const bool nextFrame = (start || priorFrame) && i < last && line.contains('|') &&
            !separator(row(lines.at(i+1)), false).isEmpty();
        const auto structural = MarkupKernel::reserved(start,priorFrame,nextFrame);
        const auto extra = MarkupKernel::additional(blankRun,structural);
        for (auto n=extra; n; --n) output << lineBreak << QString();
        blankRun = 0;
      }
    }
    if (parsed.kind == InlineContext::Close || parsed.kind == InlineContext::Payload ||
        (parsed.kind == InlineContext::Open && !parsed.prefix)) {
      const int fenceIndent = context.fenceIndent();
      if (parsed.kind == InlineContext::Close && tabs) {
        // MD4C 0.5.2 accepts spaces but not tabs after a closing fence.
        // Strip only parser-side trailing padding, never the stored source.
        while (line.endsWith(u'\t') || line.endsWith(u' ')) line.chop(1);
      } else if (parsed.kind == InlineContext::Payload && !marker.isEmpty() && deepIndent(payload, parsed.overhang) &&
          RawCode::FenceBoundary::read(payload.trimmed()).closes(context.delimiter())) {
        // NOINDENTEDCODEBLOCKS also relaxes MD4C's closing-fence indent.
        // Keep the literal marker owned by the payload, like the source index.
        line.replace(parsed.prefix + qMax(0, fenceIndent - parsed.overhang), 1, marker + "ws0020" + marker);
      } else if (parsed.kind == InlineContext::Payload && tabs && payload.contains(u'\t')) {
        // MD4C expands a line's indentation to spaces. Leave the container
        // and opening fence indentation to the parser. Once the first
        // payload tab is protected, all following tabs are literal text.
        int column = parsed.overhang;
        for (int p = 0; p < payload.size(); ++p) {
          const auto ch = payload[p];
          if (ch != u' ' && ch != u'\t') break;
          if (ch == u'\t' && column >= fenceIndent) {
            line.replace(line.size() - payload.size() + p, 1, tab);
            break;
          }
          column = nextColumn(column, ch);
        }
      }
      output << line;
      continue;
    }
    // Parser-only line markers and indentation entities would otherwise
    // enter a multiline destination, title, reference label or code span.
    if (!inlineRows.isEmpty() && inlineRows.testBit(i)) {
      output << line;
      continue;
    }
    const bool continued = i>0 && !inlineRows.isEmpty() && inlineRows.testBit(i-1);
    if (index && !trimmed.isEmpty() && (item.match(trimmed).hasMatch() || ListMarkers::candidate(line).second))
      index->items.append(i);
    if (!marker.isEmpty()) {
      const auto literal = literalFence(payload, parsed.overhang);
      if (!literal.isEmpty()) {
        const auto offset = literal.data() - lines[i].constData();
        const auto entity = literal.front() == u'~' ? QStringLiteral("&#126;") : QStringLiteral("&#96;");
        line.replace(offset, literal.size(), entity.repeated(literal.size()));
      }
    }
    if (tasks && trimmed.endsWith(']')) {
      static const QRegularExpression emptyTask(R"(^[ \t]*(?:[-+*]|\d{1,9}[.)])\h+\[[ xX]\]\h*$)");
      if (emptyTask.match(line).hasMatch())
        line += " " + marker + "empty";
    }
    // Check table ownership before parser-only indentation escaping. In a
    // continuation a tab belongs to the list, not to its first field.
    auto alignment = i>=first && i<last && parsed.kind==InlineContext::Prose &&
        !deepIndent(payload,parsed.overhang) && !payload.startsWith(u'\t') &&
        payload.contains(u'|') && context.tableContinuation(lines[i+1])
        ? separator(row(lines[i+1]), !alignments.isEmpty()) : QString();
    const auto header = alignment.isEmpty() ? QStringList() : row(line,int(alignment.size()));
    if (!continued && tabs && !line.isEmpty() && (header.isEmpty() || header.size()!=alignment.size())) {
      // Markdown drops trailing whitespace and consumes whitespace following
      // heading/quote markers. Hide literal tabs only in the parser input.
      if (line.back().isSpace() && !trimmed.isEmpty()) {
        int end = line.size();
        while (end && line.at(end - 1).isSpace())
          --end;
        if (end >= item.match(line).capturedEnd())
          line.replace(end, line.size() - end, line.mid(end).replace('\t', tab));
      }
      if (line.contains('\t')) {
        const auto prefix = headingOrQuote.match(line);
        if (prefix.hasMatch()) {
          const int count = prefix.capturedLength(1) + prefix.capturedLength(3);
          if (count)
            line.replace(0, prefix.capturedEnd(), prefix.captured(2) + tab.repeated(count));
        }
      }
      const auto m = item.match(line);
      const int depth = m.hasMatch() ? m.capturedLength(1) : -1;
      // Without a parent a nested list would lose its intended depth. Supply
      // missing levels only to the parser; Markdown::read removes them.
      if (depth > 0 && depth <= 32) {
        for (int level = listDepth + 1; level < depth; ++level)
          output << QString(level, '\t') + "- " + marker + "parent";
        // A number other than 1 cannot interrupt a Markdown paragraph.
        // Separate the first nested item from its parent in the parser input.
        if (depth > listDepth && m.hasCaptured(2) && m.captured(2).toInt() != 1)
          output << QString();
        output << (m.capturedEnd() == line.size() ? line + " " + marker + "empty" : line);
        listDepth = depth;
        continue;
      }
      listDepth = depth;
      // Guidance uses literal tabs for body indentation.
      if (depth < 0 && line.startsWith('\t')) {
        int n = 1;
        while (n < line.size() && line.at(n) == '\t')
          ++n;
        line.replace(0, n, tab.repeated(n));
      }
    }
    if (parsed.kind == InlineContext::Open) {
      output << line;
      continue;
    }
    if (math < blocks.size() && blocks[math].first == i) {
      const auto [start,end] = blocks[math++];
      const auto block = lines.mid(start,end-start+1).join(u'\n');
      if (start>=first && end<=last && !line.startsWith("    ")) {
        const auto indent = line.left(line.indexOf(trimmed));
        const auto body = block.trimmed();
        output << indent+body.first(2) << body.mid(2,body.size()-4).trimmed() << indent+body.last(2);
      } else output << block;
      i = end;
      continue;
    }
    if (alignment.isEmpty() || alignment.size() != header.size()) {
      // Let the parser consume the list's structural indentation. An
      // initial space reference keeps the remaining indentation literal.
      const auto column = parsed.prefix;
      if (!continued && spaces && column < line.size() && line.at(column) == ' ' &&
          QStringView(line).first(column).trimmed().isEmpty() && prose(line))
        line.replace(column, 1, "&#32;");
      if (!lineBreak.isEmpty() && prose(line) && i+2 <= last && lines[i+1].isEmpty()) {
        int next = i+2;
        while (next <= last && lines[next].isEmpty())
          ++next;
        // Only the interior of a prose run needs parser markers. At EOF
        // the actual block type determines how many breaks are structural.
        if (next <= last && next > i+2 && prose(lines[next]) &&
            !(next < last && lines[next].contains('|') &&
              !separator(row(lines[next+1]), false).isEmpty())) {
          output << line + lineBreak + "  ";
          for (int n = next - i - 2; n > 0; --n)
            output << lineBreak + "  ";
          i = next - 1;
          continue;
        }
      }
      if (!lineBreak.isEmpty() && i < last && prose(line) && prose(lines[i+1]) &&
          ParagraphKernel::syntheticBreak(
            i+2<=last && lines[i+1].contains('|') && !separator(row(lines[i+2]),false).isEmpty(),
            Markdown::ParagraphMarker::escapedEnd(line))) {
        // Only the in-memory parser input needs a hard-break suffix.
        auto body = line;
        while (body.endsWith(' '))
          body.chop(1);
        output << body + lineBreak + "  ";
      } else
        output << line;
      continue;
    }
    const int firstRow = i;
    if (!marker.isEmpty()) {
      // GFM tables need a block boundary before the header.
      if (!lineBreak.isEmpty() && i > 0 && prose(lines.at(i-1))) output << QString();
      // The parser emits one event per cell, including empty ones.
      TableLayout layout{alignment, 0, false, {}};
      auto recordTasks = [&](const QStringList &fields, int r) {
        if (!columns || !tasks) return;
        for (int col = 0; col < fields.size(); ++col) {
          if (const int length = tableTaskPrefix(fields[col]))
            layout.tasks.append({r, col, fields[col].left(length)});
        }
      };
      layout.preparedFirst=int(output.size());
      recordTasks(header, 0);
      output << line << lines.at(i+1);
      ++i;
      while (i<last && context.tableContinuation(lines[i+1])) {
        const auto fields = row(lines[i+1],int(header.size()));
        if (fields.size()!=header.size()) break;
        recordTasks(fields, i - firstRow);
        output << lines[++i];
      }
      // A previously saved terminal frame can already own both LFs.
      // Appending a continuation must not delete either original LF.
      const int seam=i+1+int(i<last && lines.at(i+1).isEmpty());
      const bool joins = columns && seam <= last && QStringView(lines[seam]) == tableContinuation;
      layout.preparedRows=i-firstRow;
      layout.joinsNext = joins;
      if (columns) columns->append(std::move(layout));
      if (joins) {
        i=seam;
        // Spaces on the far side of an inline frame are content, not
        // indentation. Retain them before the Markdown reader can trim them.
        int tail = i+1;
        while (tail <= last && lines.at(tail).isEmpty()) ++tail;
        if (tail <= last && (lines.at(tail).startsWith(u' ') || lines.at(tail).startsWith(u'\t'))) {
          while (++i < tail) output << QString();
          const auto &text = lines.at(i);
          int length = 0;
          QString literal;
          while (length < text.size() && (text.at(length) == u' ' || text.at(length) == u'\t')) {
            literal += marker + (text.at(length) == u' ' ? "ws0020" : "ws0009") + marker;
            ++length;
          }
          output << literal + text.mid(length);
        }
      } else if (!lineBreak.isEmpty()) {
        // MD4C accepts lines without a pipe as further table rows.
        // The structural reader has already ended this table. Pin the
        // same boundary in parser input, without consuming any source.
        if (i < last && !lines.at(i+1).isEmpty()) output << QString();
        lastFrame = i;
      }
      continue;
    }
    if (table < alignments.size() && alignments[table].alignment.size() == alignment.size()) {
      const auto &layout = alignments[table];
      alignment = layout.alignment;
      // Qt emits the same whitespace for a frame boundary and an empty
      // paragraph before a table. Use the actual document's paragraph count.
      while (!output.isEmpty() && output.last().isEmpty())
        output.removeLast();
      const int count = layout.blankLines + int(!output.isEmpty());
      for (int n = 0; n < count; ++n)
        output << QString();
    }
    ++table;
    QList<QStringList> rows{header};
    QSet<int> literalRows;
    ++i;
    while (i<last && context.tableContinuation(lines[i+1])) {
      auto cells = row(lines[i+1],int(header.size()));
      if (cells.size()!=header.size()) {
        if (!ScopeKernel::repairRow(cells.size(),tablePayload(lines[i+1]).trimmed().startsWith(u'|'))) break;
        literalRows.insert(++i);
        rows.append(QStringList(header.size()));
        continue;
      }
      rows << cells;
      ++i;
    }
    if (tables)
      tables->append({firstRow, int(rows.size()), int(header.size()), std::move(literalRows)});
    else {
      const auto formatted=formatTable(rows, alignment).split(u'\n');
      for (int r=0; r<formatted.size(); ++r) {
        const auto &original=lines.at(firstRow+r);
        if (literalRows.contains(firstRow+r)) { output << original; continue; }
        const auto column=tablePayload(original).trimmed().data()-original.constData();
        output << original.left(column)+formatted.at(r);
      }
      if (table <= alignments.size() && alignments.at(table-1).joinsNext)
        output << tableContinuation.toString();
    }
  }
  // An open fence owns its whole payload, including any trailing LFs.
  if (terminalFeeds && !context.delimiter()) {
    int end = last;
    while (end > 0 && blank(lines[end])) --end;
    *terminalFeeds = last - end;
  }
  return tables ? QString() : output.join('\n');
}
}

BlockSources blockSources(const QString &text) {
  BlockSources index;
  transform(text, false, {}, 0, -1, {}, {}, &index.tables, &index);
  return index;
}

namespace {
// A final bar is structural exactly when the selected field scanner
// consumed it as a boundary. Looking only at the previous backslash
// confuses escaped backslashes and bars inside protected spans.
bool openTail(const QString &line,const Fields &fields) {
  if (fields.isEmpty()) return false;
  const auto text=tablePayload(line).trimmed();
  return !text.startsWith(u'|') && text.endsWith(u'|') &&
         fields.last().second==text.data()-line.constData()+text.size()-1;
}

Fields selectedFields(const QString &line,int expected) {
  if (!expected) return fieldsOf(line,true);
  auto fields=fieldsOf(line,false);
  if (fields.size()<=expected) return fields;
  const auto whole=wholeFields(line,fields,expected);
  if (whole.size()==expected) return whole;
  if (whole.size()<expected && !openTail(line,fields)) return fields;
  return fieldsOf(line,true);
}
} // namespace

QList<QPair<int, int>> tableCells(const QString &line, int expected) {
  auto fields=selectedFields(line,expected);
  if (fields.size()+1==expected && openTail(line,fields))
    fields.append({fields.last().second+1,int(line.size())});
  return fields;
}

QList<TableRows> tableRows(const QString &text) {
  QList<TableRows> spans;
  transform(text, false, {}, 0, -1, {}, {}, &spans);
  return spans;
}
QList<int> tableStarts(const QString &text) {
  QList<int> result;
  int line = 0, pos = 0;
  for (auto table : tableRows(text)) {
    while (line < table.first) {
      pos = text.indexOf('\n', pos) + 1;
      ++line;
    }
    result.append(pos);
  }
  return result;
}

// CSS strings and functions can contain literal semicolons.
QStringList declarations(QString css) {
  return Markdown::cssFields(css,u';');
}

QString withoutProperty(const QString &css, const QString &property) {
  auto rules = declarations(css);
  rules.removeIf([&](const QString &rule) {
    return rule.section(':', 0, 0).trimmed().compare(property, Qt::CaseInsensitive) == 0;
  });
  return rules.join(';');
}

QString anchorId(const QString &tag) {
  static const QRegularExpression anchor(
      R"rx(^<(?:a|span)\s+(?:id|name)\s*=\s*(?:"([^"]+)"|'([^']+)'|([^\s>]+))\s*>)rx",
      QRegularExpression::CaseInsensitiveOption);
  const auto match = anchor.match(tag);
  return (match.captured(1) + match.captured(2) + match.captured(3))
      .replace("&quot;", "\"").replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&");
}

// A style spanning physical lines must also survive separate paragraph
// imports. Preserve paragraph metadata and anchors without adding visible text.
static QString processStyles(const QString &text, const QString &marker, QStringList *anchors,
                             QStringList *paragraphs, bool *balanced, QSet<int> *legacy=nullptr) {
  if (!text.contains('<') || (!balanced && !text.contains("style", Qt::CaseInsensitive) &&
      !text.contains("</span", Qt::CaseInsensitive) && !text.contains("</a>", Qt::CaseInsensitive)))
    return text;
  static const QRegularExpression token(
      R"rx((^ {0,3}(`{3,}|~{3,})[^\n]*)|\\.|(`+)[^\n]*?\3|<(/?)(span|a|p)\b(?:[^>"'\n]|"[^"\n]*"|'[^'\n]*')*>)rx",
      QRegularExpression::MultilineOption | QRegularExpression::CaseInsensitiveOption);
  static const QRegularExpression style(R"(\sstyle\s*=)", QRegularExpression::CaseInsensitiveOption);
  QString fence;
  QList<QRegularExpressionMatch> stack;
  struct Edit { int start, length; QString replacement; };
  QList<Edit> edits;
  auto discardOpeners = [&] {
    if (balanced) {
      *balanced &= stack.isEmpty();
      stack.clear();
      return;
    }
    for (const auto &open : std::as_const(stack))
      if (style.match(open.captured()).hasMatch())
        edits.append(Edit{int(open.capturedStart()), int(open.capturedLength()), {}});
    stack.clear();
  };
  for (const auto &m : token.globalMatch(text)) {
    if (m.hasCaptured(2)) {
      if (fence.isEmpty()) {
        discardOpeners();
        fence = m.captured(2);
      } else if (m.captured(2).startsWith(fence) && m.captured().trimmed() == m.captured(2))
        fence.clear();
      continue;
    }
    if (!fence.isEmpty() || !m.hasCaptured(5))
      continue;
    if (m.captured(4).isEmpty()) {
      stack.append(m);
      continue;
    }
    if (stack.isEmpty() || stack.last().captured(5).compare(m.captured(5), Qt::CaseInsensitive)) {
      if (balanced) {
        *balanced = false;
        return text;
      }
      if (stack.isEmpty())
        edits.append(Edit{int(m.capturedStart()), int(m.capturedLength()), {}});
      continue;
    }
    const auto open = stack.takeLast();
    if (balanced)
      continue;
    if (open.captured(5).compare("p",Qt::CaseInsensitive)==0) {
      static const QRegularExpression styledParagraph(
          R"rx(^<p\s+style\s*=\s*(["'])(.*?)\1\s*>$)rx",QRegularExpression::CaseInsensitiveOption);
      const auto tag=styledParagraph.match(open.captured());
      if (paragraphs && tag.hasMatch()) {
        const auto key=marker+"p"+QString::number(paragraphs->size())+marker;
        edits.append({int(open.capturedStart()),int(open.capturedLength()),key});
        edits.append({int(m.capturedStart()),int(m.capturedLength()),{}});
        paragraphs->append(tag.captured(2));
      }
      continue;
    }
    if (anchors && open.capturedEnd() == m.capturedStart()) {
      if (paragraphs && open.captured().startsWith("<span data-guidance-block style=\"")) {
        if (legacy) legacy->insert(int(paragraphs->size()));
        const auto css = open.captured().section('"', 1, 1);
        edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()),
                      marker + "p" + QString::number(paragraphs->size()) + marker});
        paragraphs->append(css);
        continue;
      }
      const auto id = anchorId(open.captured());
      if (!id.isEmpty()) {
        edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()),
                      marker + "a" + QString::number(anchors->size()) + marker});
        anchors->append(id);
        continue;
      }
    }
    const auto body = text.mid(open.capturedEnd(), m.capturedStart() - open.capturedEnd());
    if (!body.contains('\n') || body.contains('<')) continue;
    auto lines = body.split('\n');
    for (auto &line : lines)
      if (!line.isEmpty()) line = open.captured() + line + m.captured();
    edits.append({int(open.capturedStart()), int(m.capturedEnd() - open.capturedStart()), lines.join('\n')});
  }
  discardOpeners();
  std::sort(edits.begin(), edits.end(), [](const Edit &a, const Edit &b) { return a.start > b.start; });
  auto result = text;
  for (const auto &edit : std::as_const(edits))
    result.replace(edit.start, edit.length, edit.replacement);
  return result;
}

QString splitStyles(const QString &text, const QString &marker, QStringList *anchors, QStringList *paragraphs, QSet<int> *legacy) {
  return processStyles(text, marker, anchors, paragraphs, nullptr, legacy);
}

bool balancedStyles(const QString &text) {
  bool balanced = true;
  processStyles(text, {}, nullptr, nullptr, &balanced);
  return balanced;
}

QString format(const QString &text, bool formulas, const Columns &alignments,
               int first, int last) {
  return transform(text, formulas, alignments, first, last, {});
}

QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak,
                      Columns *columns, int *terminalFeeds) {
  return transform(text, false, {}, 0, -1, marker, lineBreak, nullptr, nullptr, columns, terminalFeeds);
}
}
