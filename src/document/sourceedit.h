#pragma once
#include "document/edit.h"
#include "document/editversion.h"
#include "document/sourceformat.h"
#include "document/textdiff.h"
#include <optional>
#include <type_traits>
#include <string_view>
#include <utility>

namespace SourceEdit {
// Only an actual difference in the edited representation can reach the
// serializer. The unchanged path returns the original spelling verbatim.
template<class Original, class View, class Rewrite>
constexpr Original onChange(const Original &original, const View &before,
                            const View &after, Rewrite rewrite) {
  if (before == after)
    return original;
  return rewrite();
}
static_assert([] {
  // No character API, constructor from text, or conversion to the view.
  // Identity of the selected object covers arbitrary payloads, including NULs.
  struct Opaque {};
  Opaque original, edited;
  int writes = 0;
  auto rewrite = [&] { ++writes; return &edited; };
  if (onChange(&original, 0, 0, rewrite) != &original || writes != 0)
    return false;
  return onChange(&original, 0, 1, rewrite) == &edited && writes == 1;
}(), "An unchanged view must never invoke a source rewrite");
static_assert(std::is_same_v<decltype(onChange(0, 0, 0, std::declval<int (*)()>())), int>,
              "Source reconciliation has no failure channel");

// Map normalized offsets back to raw offsets once, in increasing order.
class RawOffsets {
  QStringView raw;
  qsizetype pos = 0, normalized = 0;
public:
  constexpr explicit RawOffsets(QStringView text) : raw(text) {}
  constexpr qsizetype advance(qsizetype target) {
    // Stage both coordinates. An earlier or out-of-range target must
    // not move the cursor for the next request.
    if (target < normalized || target-normalized > raw.size()-pos) return -1;
    auto next = pos;
    for (auto i=normalized; i<target; ++i) {
      if (next == raw.size()) return -1;
      if (raw[next++] == u'\r' && next < raw.size() && raw[next] == u'\n')
        ++next;
    }
    pos = next;
    normalized = target;
    return pos;
  }
};
static_assert([] {
  RawOffsets offsets(u"a\r\nb\rc\n");
  return offsets.advance(1) == 1 && offsets.advance(7) == -1 && offsets.advance(2) == 3 &&
         offsets.advance(4) == 5 && offsets.advance(6) == 7 && offsets.advance(7) == -1;
}(), "Existing line breaks must retain their raw spans");

// At a new seam an original bare CR can land immediately before LF.
// Without a separating unit the decoder would collapse two logical lines
// into one. The inserted LF belongs to the join, never to a retained run.
class PhysicalText final {
  QStringView raw;
  RawOffsets offsets;
  QString out;
  const bool crlf;
  void append(QStringView fragment) {
    if (out.endsWith(u'\r') && fragment.startsWith(u'\n')) out += u'\n';
    out += fragment;
  }
public:
  PhysicalText(QStringView text, qsizetype size, bool windows)
      : raw(text), offsets(text), crlf(windows) { out.reserve(size); }
  void keep(int at, int size) {
    if (!size) return;
    const auto begin = offsets.advance(at);
    const auto end = offsets.advance(qsizetype(at)+size);
    Q_ASSERT(begin >= 0 && end >= begin);
    append(raw.sliced(begin,end-begin));
  }
  void write(QString value) {
    if (crlf) value.replace("\n","\r\n");
    append(value);
  }
  QString finish() && { return std::move(out); }
};

// When the edited root is available, it is the authority on which
// occurrence survives. Matching equal lines in a diff loses that fact.
inline QString preserveEndings(const QString &raw, const SourceFormat::PieceText &text, bool crlf) {
  PhysicalText output(raw,text.size(),crlf);
  text.visit([&](int at, int size) { output.keep(at,size); },
             [&](QString value) { output.write(std::move(value)); });
  return std::move(output).finish();
}

// A standalone export or legacy conversion has no associated edit root.
// Its normalized source is the projection of raw, and changed spans have
// logical coordinates. Neither representation can replace the raw tail.
inline QString preserveEndings(const QString &raw, const QString &before, const QString &after, bool crlf) {
  if (before == after) return raw;
  PhysicalText output(raw,after.size(),crlf);
  int previous = 0;
  for (const auto &c : TextDiff::changes(before, after)) {
    output.keep(previous,c.before-previous);
    output.write(after.mid(c.after,c.added));
    previous = c.before+c.removed;
  }
  output.keep(previous,int(before.size())-previous);
  return std::move(output).finish();
}

// Translate edit boundaries, never the contents. A boundary inside a
// differently spelled run is ambiguous. Do not guess or expand the edit.
template<class Iterator>
class SourceOffsets {
  Iterator next, end;
  qsizetype shift = 0;
public:
  constexpr SourceOffsets(Iterator first, Iterator last) : next(first), end(last) {}
  constexpr qsizetype locate(qsizetype pos, bool start) {
    while (next != end) {
      const auto &s = *next;
      if (s.before > pos || (s.before == pos && (!start || s.removed)))
        break;
      if (s.removed > pos - s.before)
        return -1;
      shift = qsizetype(s.after) + s.added - s.before - s.removed;
      ++next;
    }
    return pos + shift;
  }
};
static_assert([] {
  // Only offsets and lengths exist at this layer. No Markdown parser or
  // formatter can decide two spellings are interchangeable here.
  constexpr TextDiff::Change spans[] = {{1, 0, 1, 4}, {3, 3, 7, 2}};
  SourceOffsets offsets(spans, spans + 2);
  return offsets.locate(1, false) == 1 && offsets.locate(1, true) == 5 &&
         offsets.locate(3, false) == 7 && offsets.locate(4, true) == -1 &&
         offsets.locate(6, true) == 9 && offsets.locate(7, false) == 10;
}(), "Preserve source-only runs outside each edit and reject ambiguous boundaries");

inline std::optional<QString> project(const QString &source, const QString &before, const QString &after) {
  if (before == after)
    return source;
  const auto spelling = TextDiff::changes(before, source);
  SourceOffsets offsets(spelling.cbegin(), spelling.cend());
  RangeBuilder<> transaction(source);
  for (const auto &edit : TextDiff::changes(before, after)) {
    // At the end of a projection, keep source-only suffixes after the
    // insertion. Visible paragraph breaks already belong to the projection.
    const auto start = offsets.locate(edit.before, edit.before != before.size());
    const auto end = edit.removed ? offsets.locate(qsizetype(edit.before) + edit.removed, false) : start;
    if (start < 0 || end < start ||
        !transaction.replace(start, end - start, QStringView(after).sliced(edit.after, edit.added)))
      return {};
  }
  return std::move(transaction).commit();
}

struct Projection {
  QString source;
  bool exact;
  Projection(QString source, bool exact) : source(std::move(source)), exact(exact) {}
};
struct Baseline {
  QString exported;
  SourceFormat::Origins visible;

  void reset(QString text, QString output) {
    visible.text = std::move(text);
    visible.runs = {{0, 0, int(visible.text.size())}};
    exported = std::move(output);
  }

  // Anchor the diff at the exact UTF-16 ranges that survived Qt's changes.
  // This distinguishes repeated text even inside a single paragraph.
  QList<TextDiff::Change> edits(const QString &text) const {
    QList<TextDiff::Change> result;
    int x = 0, y = 0;
    auto gap = [&](int toX, int toY) {
      if (toX == x && toY == y)
        return;
      for (auto c : TextDiff::changes(QStringView(visible.text).sliced(x, toX - x),
                                      QStringView(text).sliced(y, toY - y))) {
        c.before += x;
        c.after += y;
        result.append(c);
      }
    };
    for (const auto &run : visible.runs) {
      if (run.start + run.length > text.size() ||
          QStringView(text).sliced(run.start, run.length) != QStringView(visible.text).sliced(run.original, run.length))
        return TextDiff::changes(visible.text, text);
      gap(run.original, run.start);
      x = run.original + run.length;
      y = run.start + run.length;
    }
    gap(visible.text.size(), text.size());
    return result;
  }

  // Map only visible characters. A raw diff against Markdown can place
  // a letter inside an HTML attribute, a URL or a formula.
  std::optional<QString> splice(const QString &source, const QString &text,
                                const SourceFormat::CursorMap &map,
                                const QList<TextDiff::Change> &delta, bool right,
                                QList<TextDiff::Change> *proposal = nullptr) const {
    const auto gaps = TextDiff::changes(visible.text, map.plain);
    auto gap = gaps.cbegin();
    int offset = 0;
    auto locate = [&](int pos) -> int {
      if (pos < 0 || pos >= visible.text.size())
        return -1;
      while (gap != gaps.cend() && gap->before + gap->removed <= pos) {
        offset = gap->after + gap->added - gap->before - gap->removed;
        ++gap;
      }
      return gap != gaps.cend() && gap->before <= pos ? -1 : map.sourceStart.at(pos + offset);
    };
    RangeBuilder<> transaction(source);
    QList<TextDiff::Change> mapped;
    int shift = 0;
    for (const auto &c : delta) {
      const int left = locate(c.before - 1);
      const int next = locate(c.before);
      int start = next;
      if (!c.removed) {
        // Both edges are valid insertion points, even with hidden markup
        // before the first or after the last visible character.
        if (!right) {
          start = c.before == 0 ? 0 : (left < 0 ? -1 : left + 1);
          // The left map entry points to the ampersand. Keep the
          // insertion inside its style run but outside the entire entity.
          if (left >= 0 && left < source.size() && source.at(left) == u'&') {
            const auto token = QStringView(source).mid(left, SourceFormat::entityLimit);
            const int end = int(token.indexOf(u';'));
            if (end > 1 && (next < 0 || left+end < next)) {
              const auto decoded = SourceFormat::cursorEntity(token.sliced(1, end-1));
              if (!decoded.isEmpty() && QStringView(visible.text).first(c.before).endsWith(decoded))
                start = left+end+1;
            }
          }
        } else if (c.before == visible.text.size())
          start = source.size();
      }
      if (start < 0 || (c.removed && (locate(c.before + c.removed - 1) != start + c.removed - 1 ||
          QStringView(source).mid(start, c.removed) != QStringView(visible.text).mid(c.before, c.removed))))
        return {};
      if (!transaction.replace(start, c.removed, QStringView(text).sliced(c.after, c.added)))
        return {};
      if (proposal) {
        mapped.append({start, c.removed, start+shift, c.added});
        shift += c.added-c.removed;
      }
    }
    auto result = std::move(transaction).commit();
    if (result && proposal) *proposal = std::move(mapped);
    return result;
  }

  template<class Map, class Verify>
  Projection apply(const QString &source, const QString &text, const QString &output,
                   Map mapSource, Verify verify) const {
    if (output == exported)
      return {source, true};
    if (output.isEmpty())
      return {QString{}, true};
    // An explicit format operation covering every visible owner leaves
    // no untouched run to which the old formatting can still belong.
    if (visible.runs.isEmpty() && !text.isEmpty() && visible.text == text)
      return {output, true};
    if (source == exported) {
      const auto projected = project(source, exported, output);
      return projected ? Projection{*projected, true} : Projection{output, false};
    }
    // Text changes may span multiple disjoint runs, even within one word.
    // Replay them on the original only if the result renders as edited.
    if (visible.text != text) {
      const auto delta = edits(text);
      const auto map = mapSource(source);
      const auto left = splice(source, text, map, delta, false);
      if (left && verify(*left))
        return {*left, true};
      const auto right = splice(source, text, map, delta, true);
      if (right && right != left && verify(*right))
        return {*right, true};
    }
    // Formatting and structural edits also change the markup. Compare
    // exports in the same representation and validate before using a merge.
    const auto merged = project(source, exported, output);
    // The importer tolerates orphan tags for display. Do not mistake
    // that recovery for a valid source edit when merging formatting.
    if (merged && (*merged == output || (SourceFormat::balancedStyles(*merged) && verify(*merged))))
      return {*merged, true};
    // A newly visible structural boundary may need additional markup.
    // Permit only insertions, and still require Edit to authorize every
    // position separately. No original code unit may be removed here.
    if (visible.text == text || !SourceFormat::balancedStyles(output))
      return {output, false};
    RangeBuilder<> additions(source);
    for (const auto &change : TextDiff::changes(source, output)) {
      if (change.removed || !additions.replace(change.before, 0,
            QStringView(output).sliced(change.after, change.added)))
        return {output, false};
    }
    auto expanded = std::move(additions).commit();
    if (expanded && verify(*expanded))
      return {*expanded, true};
    // Total source projection: canonical export is always saveable.
    return {output, false};
  }
};
struct MapFn { const SourceFormat::CursorMap &operator()(const QString &) const; };
struct VerifyFn { bool operator()(const QString &) const; };
static_assert(std::is_same_v<decltype(std::declval<const Baseline &>().apply(
                  std::declval<const QString &>(), std::declval<const QString &>(),
                  std::declval<const QString &>(), MapFn{}, VerifyFn{})), Projection>,
              "Baseline reconciliation is total");
static_assert(!std::is_default_constructible_v<Projection> &&
              std::is_constructible_v<Projection, QString, bool>,
              "Projection carries a source and an exactness flag");
} // namespace SourceEdit
