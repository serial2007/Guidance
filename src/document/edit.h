#pragma once
#include <limits>
#include <QScopedValueRollback>
#include <QTextCursor>
#include <array>
#include "document/readonlysource.h"
#include "document/editversion.h"
#include "document/editkernel.h"
#include "document/legacyfooter.h"
#include "document/inputmethod.h"
#include "document/sourceformat.h"
#include "document/textdiff.h"
#include <optional>
#include <type_traits>
#include <string_view>

class Editor;

namespace SourceEdit {
// Only the transaction owns the output. All positions refer to the immutable
// original. A rejected edit poisons the entire transaction, including its prefix.
template<class Output = QString>
class RangeBuilder {
  QStringView original;
  Output result{};
  qsizetype cursor = 0;

  constexpr bool appendExact(QStringView span, const Version *version = nullptr) {
    if (span.isEmpty())
      return true;
    const auto start = result.size();
    if constexpr (std::is_same_v<Output, QString>) {
      // An owning Qt string can share an immutable history endpoint. The
      // same length and storage prove equality without reading each unit.
      // A borrowed QString::fromRawData has no allocated capacity.
      if (!start && version && version->text().capacity() > 0 &&
          version->text().size() == span.size() && version->text().constData() == span.data()) {
        result = version->text();
        if (result.size() == span.size() && result.constData() == span.data())
          return true;
        result.clear();
      }
    }
    result += span;
    if (result.size() - start != span.size()) {
      cursor = -1;
      return false;
    }
    // std::equal only became constexpr in C++20.
    const auto *copied = result.utf16() + start;
    for (qsizetype i = 0; i < span.size(); ++i) {
      if (copied[i] != span.utf16()[i]) {
        cursor = -1;
        return false;
      }
    }
    return true;
  }

public:
  static constexpr bool boundary(QStringView s, qsizetype i) {
    if (i<0 || i>s.size()) return false;
    return i == 0 || i == s.size() ||
        EditKernel::intactBoundary(s[i - 1].isHighSurrogate() && s[i].isLowSurrogate(),
                                   s[i - 1] == u'\r' && s[i] == u'\n');
  }

  // Narrow a replacement to its changed middle, keeping entire UTF-16
  // scalars and physical line breaks. It cannot touch an adjacent slice.
  // A QStringView can be wider than a QTextDocument. Keep its coordinate
  // type until the consumer has checked its own storage limit.
  struct Middle { qsizetype before, removed, after, added; };
  static constexpr Middle middle(QStringView old, QStringView value) {
    qsizetype a = 0, b = old.size(), z = value.size();
    while (a < b && a < z && old[a] == value[a]) ++a;
    while (!boundary(old, a) || !boundary(value, a)) --a;
    while (b > a && z > a && old[b-1] == value[z-1]) { --b; --z; }
    while (!boundary(old, b) || !boundary(value, z)) { ++b; ++z; }
    return {a, b-a, a, z-a};
  }

  RangeBuilder(const RangeBuilder &) = delete;
  RangeBuilder &operator=(const RangeBuilder &) = delete;
  constexpr explicit RangeBuilder(QStringView source) : original(source) {}
  constexpr bool replace(qsizetype start, qsizetype length, QStringView replacement,
                         const Version *version = nullptr) {
    if (cursor < 0 || start < 0 || length < 0 ||
        !EditKernel::permits(cursor,original.size(),start,length) ||
        !boundary(original, start) || !boundary(original, start + length)) {
      cursor = -1;
      return false;
    }
    if (!appendExact(original.sliced(cursor, start - cursor)) ||
        !appendExact(replacement, !start && length == original.size() ? version : nullptr))
      return false;
    cursor = start + length;
    return true;
  }
  [[nodiscard]] constexpr std::optional<Output> commit() && {
    if (cursor < 0 || !appendExact(original.sliced(cursor)))
      return {};
    cursor = -1;
    return std::move(result);
  }
};

static_assert(!std::is_copy_constructible_v<RangeBuilder<>> &&
              !std::is_move_constructible_v<RangeBuilder<>>,
              "A transaction must have exactly one owner");

namespace detail {
struct FixedText {
  char16_t data[96]{};
  qsizetype used = 0;
  constexpr qsizetype size() const { return used; }
  constexpr const char16_t *utf16() const { return data; }
  constexpr void operator+=(QStringView s) {
    for (qsizetype i = 0; i < s.size(); ++i)
      data[used++] = s.utf16()[i];
  }
  constexpr bool equals(std::u16string_view s) const {
    return std::u16string_view(data, used) == s;
  }
};
static_assert([] {
  RangeBuilder<FixedText> tx(u"abc");
  if (!tx.replace(1, 1, u"x"))
    return false;
  const auto published = std::move(tx).commit();
  return published && published->equals(u"axc") && !tx.replace(3, 0, u"y") &&
         !std::move(tx).commit();
}(), "Commit consumes the transaction exactly once");
static_assert([] {
  struct Corrupt : FixedText {
    constexpr void operator+=(QStringView s) {
      FixedText::operator+=(s);
      data[used - 1] ^= 1;
    }
  };
  return !RangeBuilder<Corrupt>(u"x").commit();
}(), "Even a same-length substitution must invalidate the transaction");
static_assert([] {
  constexpr QStringView raw = u"\ufeff\\*<span style='x'>abc abc</span>  \r\n\n\r";
  for (qsizetype i = 0; i <= raw.size(); ++i) {
    RangeBuilder<FixedText> transaction(raw);
    const bool valid = transaction.replace(i, 0, u"中");
    const auto out = std::move(transaction).commit();
    if (i == raw.size() - 3) {
      if (valid || out) return false;
      continue;
    }
    if (!valid || !out || out->size() != raw.size() + 1 || out->data[i] != u'中')
      return false;
    for (qsizetype j = 0; j < raw.size(); ++j)
      if (out->data[j + (j >= i)] != raw.utf16()[j]) return false;
  }
  RangeBuilder<FixedText> p(u"abc abc abc");
  p.replace(1, 1, u"");
  p.replace(8, 3, u"字");
  const auto out = std::move(p).commit();
  return out && out->equals(u"ac abc 字");
}(), "A transaction may change only its specified ranges");
static_assert([] {
  for (auto c : {TextDiff::Change{-1,0,0,0}, {0,-1,0,0}, {0,1,0,0},
                 {2,0,0,0}, {1,1,0,0}, {4,1,0,0}, {5,0,0,0}}) {
    RangeBuilder<FixedText> transaction(u"a\U0001f600b");
    transaction.replace(0, 1, u"x");
    if (transaction.replace(c.before, c.removed, u"!") || std::move(transaction).commit())
      return false;
  }
  return true;
}(), "Reject overlapping, invalid and split UTF-16 ranges atomically");
} // namespace detail

// Half-open original coordinates. An insertion has a zero-width grant.
struct Grant {
  qsizetype first, last;
  constexpr bool permits(qsizetype pos, qsizetype count) const {
    return first >= 0 && last >= 0 && pos >= 0 && count >= 0 &&
           EditKernel::permits(first,last,pos,count);
  }
};
static_assert([] {
  for (int first = 0; first <= 6; ++first)
    for (int last = first; last <= 6; ++last)
      for (int pos = -1; pos <= 7; ++pos)
        for (int n = -1; n <= 7; ++n)
          if (Grant{first,last}.permits(pos,n) != (pos >= first && n >= 0 && pos + n <= last))
            return false;
  return !Grant{0, 3}.permits(1, std::numeric_limits<qsizetype>::max());
}(), "No replacement may cross its original grant");

// A gap is a slice of the remaining original. Only Edit constructs the
// writer, on its private copy of the persistent root. A serializer supplies
// just the value, never the offsets for either representation.
class GapWriter final {
  friend class Edit;
  const QStringView original;
  SourceFormat::PieceText &pieces;
  QList<TextDiff::Change> &changes;
  RangeBuilder<> &builder;

  GapWriter(QStringView text, SourceFormat::PieceText &root, QList<TextDiff::Change> &applied,
            RangeBuilder<> &destination)
      : original(text), pieces(root), changes(applied), builder(destination) {}
  GapWriter(const GapWriter &) = delete;

  [[nodiscard]] bool append(Grant grant, const QString &value) {
    // Only RangeBuilder emits source, including the retained prefix and
    // tail. The private root has already absorbed the previous edits.
    if (grant.first < 0 || grant.last < grant.first || grant.last > original.size()) return false;
    const auto removed = grant.last-grant.first;
    const auto base = pieces.size()-(original.size()-grant.first);
    if (!EditKernel::spliceable(pieces.size(),base,removed,value.size(),(std::numeric_limits<int>::max)()) ||
        !builder.replace(grant.first,removed,value)) return false;
    const auto old = original.sliced(grant.first,removed);
    const auto part = RangeBuilder<>::middle(old, value);
    if (part.removed || part.added) {
      // spliceable above bounds the original and final piece coordinates.
      const int at = int(base+part.after);
      const auto insert = value.mid(part.after, part.added);
      pieces.splice(at, int(part.removed), insert);
      changes.append({int(grant.first+part.before), int(part.removed), at, int(part.added)});
    }
    return true;
  }
};
static_assert(!std::is_default_constructible_v<GapWriter> && !std::is_copy_constructible_v<GapWriter> &&
              !std::is_constructible_v<GapWriter, QStringView, SourceFormat::PieceText &,
                                        QList<TextDiff::Change> &, RangeBuilder<> &>);

// A text operation declares the selection before Qt changes the view.
// A notification may encompass a larger layout run. Keep that run out of
// the grant, including when a replacement is reported as delete + insert.
class InputRange final {
  struct Intent {
    Grant extent;
    std::optional<InputMethod::Plan> split;
  };
  std::optional<Intent> active;
  // A non-copyable, non-movable capability token. Keeping the returned
  // Binding alive is the only way an edit can publish an authorized range
  // to record(); it restores the previous grant on scope exit.
  class Binding final {
    InputRange *owner;
    std::optional<Intent> previous;
    Binding(InputRange *owner, std::optional<Intent> previous)
        : owner(owner), previous(previous) {}
    friend class InputRange;
  public:
    Binding(const Binding &) = delete;
    Binding &operator=(const Binding &) = delete;
    Binding(Binding &&) = delete;
    Binding &operator=(Binding &&) = delete;
    ~Binding() { owner->active = previous; }
  };
public:
  [[nodiscard]] Binding bind(const QTextCursor &cursor, bool enabled = true) {
    auto previous = active;
    if (enabled && !cursor.isNull() && !cursor.hasComplexSelection()) {
      const int a=cursor.anchor(), b=cursor.position();
      active = Intent{a<0 || b<0 ? Grant{-1,-1}
                          : Grant{qsizetype(EditKernel::lowerEdge(a,b)),qsizetype(EditKernel::upperEdge(a,b))},{}};
    }
    return Binding(this, previous);
  }
  [[nodiscard]] Binding bindCommit(const InputMethod::Plan &plan, bool enabled) {
    auto previous = active;
    if (enabled) {
      active = Intent{{plan.firstCut(),plan.endCut()},{}};
      if (plan.separate()) active->split = plan;
    }
    return Binding(this,previous);
  }
  bool bound() const { return active.has_value(); }
  // QTextDocument::contentsChange reports two native extents. Its
  // uneditable terminator can occur on either side independently. Do
  // this once, before narrowing to a selection or reading the payload.
  static constexpr bool editableExtent(int before, int after, int pos, int &removed, int &added) {
    if (pos<0 || pos>before || pos>after || removed<0 || added<0 ||
        !EditKernel::noticeFits(before-pos, removed) ||
        !EditKernel::noticeFits(after-pos, added)) return false;
    const int take=int(EditKernel::noticeUnits(before-pos,removed));
    const int put=int(EditKernel::noticeUnits(after-pos,added));
    if (before-take!=after-put) return false;
    removed=take;
    added=put;
    return true;
  }
  static constexpr bool restrictChange(Grant &range, int &pos, int &removed, int &added) {
    constexpr int limit=std::numeric_limits<int>::max()-1;
    if (pos<0 || removed<0 || added<0 || range.first<0 || range.last<range.first ||
        range.last>limit || removed>limit-pos) return false;
    int outside=0;
    if (!range.permits(pos, removed)) {
      if (pos > range.first || pos + qsizetype(removed) < range.last)
        return false;
      outside = removed - int(range.last - range.first);
      if (added < outside)
        return false;
    }
    const int at=outside ? int(range.first) : pos;
    if (!EditKernel::spliceable(range.last,at,removed-outside,added-outside,limit)) return false;
    pos=at;
    removed-=outside;
    added-=outside;
    range.last = range.last-removed+added;
    return true;
  }
  // Return the exact receipt for undo. It describes only the already
  // recorded operation, including any narrowing of a Qt notification.
  // A wider notification can be narrowed only if the discarded units
  // really survived. The two edges and an IME hole have distinct offsets.
  template<class Same>
  static bool retained(const TextDiff::Change &c, int pos, int removed, int added,
                       const std::optional<InputMethod::Plan> &split, Same same) {
    const int left = c.before-pos;
    const int right = removed-left-c.removed;
    if (left < 0 || right < 0 || added-left-c.added != right ||
        !same(pos,pos,left) || !same(c.before+c.removed,c.after+c.added,right)) return false;
    if (!split) return true;
    const auto &p = *split;
    const int kept = c.removed-p.deleted()-p.erased();
    if (kept < 0 || kept > c.added) return false;
    return p.start() < p.target()
        ? same(p.start()+p.deleted(),p.start(),kept)
        : same(p.target()+p.erased(),p.target()+(c.added-kept),kept);
  }
  // A separate edit can be delivered inside the same Qt damage range.
  // Each differing interval gets its own receipt in post-input coordinates.
  // Never absorb an equal island, even between two equal-looking runs.
  template<class Issue>
  static void changedRuns(QStringView prior, QStringView current, int at, Issue issue) {
    Q_ASSERT(prior.size()==current.size());
    int i=0;
    while (i<current.size()) {
      if (prior.at(i)==current.at(i)) { ++i; continue; }
      const int first=i++;
      while (i<current.size() && prior.at(i)!=current.at(i)) ++i;
      issue(at+first,current.sliced(first,i-first));
    }
  }
  template<class Capture, class Previous>
  std::optional<TextDiff::Change> recordNotification(SourceFormat::Origins &origins, int after,
                                                     int pos, int removed, int added, Capture capture,
                                                     Previous previous, QList<TextDiff::Change> &extra) {
    if (!editableExtent(origins.runs.covered(),after,pos,removed,added)) return {};
    auto probe = *this;
    auto draft = origins;
    auto receipt = probe.record(draft,pos,removed,added,capture);
    auto observe = [&](int oldAt,int newAt,int count) {
      if (!count) return true;
      const auto prior=previous(oldAt,count);
      const auto current=capture(newAt,count);
      if (!prior || prior->size()!=count || current.size()!=count) return false;
      changedRuns(*prior,current,newAt,[&](int at,QStringView value) {
        const int n=int(value.size());
        draft.runs.replace(at,n,value.toString());
        extra.append({at,n,at,n});
      });
      return true;
    };
    if (!receipt) {
      if (removed==added) {
        // A format-only notification outside the selection owns no text.
        if (!observe(pos,pos,removed) || extra.isEmpty()) return {};
        receipt=extra.takeFirst();
      } else {
        // An independent insertion or deletion can precede a bound edit.
        // Capture it separately. The original capability never grows.
        InputRange independent;
        receipt=independent.record(draft,pos,removed,added,capture);
        if (!receipt) return {};
      }
    } else if (active && !retained(*receipt,pos,removed,added,active->split,observe)) {
      extra.clear();
      return {};
    }
    // Only a consumed split owns two cuts. An unrelated notification
    // may leave the split pending. Record the same order as runs.replace.
    // The public after coordinate locates the deletion in the final view.
    if (active && active->split && probe.active && !probe.active->split) {
      const auto &plan = *active->split;
      const int kept = receipt->removed - plan.deleted() - plan.erased();
      const int written = receipt->added - kept;
      const int seam = plan.start() < plan.target() ? plan.start() : plan.start() - plan.erased() + written;
      extra.prepend({plan.target(),plan.erased(),plan.target(),written});
      receipt = TextDiff::Change{plan.start(),plan.deleted(),seam,0};
    }
    origins.runs = std::move(draft.runs);
    active = probe.active;
    return receipt;
  }
  // Explicit edits (including a patch projected between the two views)
  // use only logical units. They never receive a native terminator.
  template<class Capture>
  std::optional<TextDiff::Change> record(SourceFormat::Origins &origins, int pos, int removed, int added,
                                        Capture capture) {
    // Capture and validate before advancing either ownership cursor.
    // An invalid notification must leave the next input's grant intact.
    const int before = origins.runs.covered();
    auto next=active;
    if (next && !restrictChange(next->extent, pos, removed, added)) return {};
    if (!EditKernel::spliceable(before,pos,removed,added,
                                std::numeric_limits<int>::max()-1)) return {};
    // The caller supplies only the actual, already narrowed input. The
    // returned receipt and the new immutable leaf cover the same units.
    if (next && next->split) {
      const auto &plan = *next->split;
      if (pos!=plan.firstCut() || removed!=plan.endCut()-pos) return {};
      const int kept = removed-plan.deleted()-plan.erased();
      if (kept<0 || kept>added) return {};
      auto value = capture(plan.target(),added-kept);
      if (value.size()!=added-kept) return {};
      // A joined Qt notification can span untouched punctuation or
      // objects. Commit both cuts on a private root, retaining their
      // intervening pieces, original positions and annotations.
      auto runs = origins.runs;
      runs.replace(plan.start(),plan.deleted(),QString());
      runs.replace(plan.target(),plan.erased(),std::move(value));
      origins.runs = std::move(runs);
      next->split.reset();
    } else {
      auto value = capture(pos, added);
      if (value.size() != added) return {};
      origins.runs.replace(pos, removed, std::move(value));
    }
    active=next;
    return TextDiff::Change{pos, removed, pos, added};
  }
  static_assert(!std::is_copy_constructible_v<Binding> &&
                !std::is_move_constructible_v<Binding> &&
                !std::is_default_constructible_v<Binding>,
                "Structural edits must hold the InputRange binding capability");
};
static_assert([] {
  for (int oldMarker : {0,1})
    for (int newMarker : {0,1}) {
      int take=6+oldMarker, put=4+newMarker;
      if (!InputRange::editableExtent(9,7,3,take,put) || take!=6 || put!=4) return false;
    }
  int take=0,put=std::numeric_limits<int>::max();
  return !InputRange::editableExtent(0,0,0,take,put) && !take && put==std::numeric_limits<int>::max();
}(), "Native terminal markers never enter source ranges");
static_assert([] {
  Grant selection{3, 5};
  int pos = 0, removed = 10, added = 8;
  if (!InputRange::restrictChange(selection, pos, removed, added) ||
      pos != 3 || removed != 2 || added != 0 || selection.last != 3)
    return false;
  removed = 0;
  added = 4;
  if (!InputRange::restrictChange(selection, pos, removed, added) || selection.last != 7)
    return false;
  pos = 8;
  return !InputRange::restrictChange(selection, pos, removed, added);
}(), "A view notification cannot expand a text operation to neighbouring characters");

// Resolve a style by an original source anchor only. The new ordinal is
// deliberately absent from the interface. Missing anchors have no owner.
namespace Ownership {
// Count the initial run for which the predicate holds. These two
// searches use different strictness at a boundary. See BoundarySearch.v.
template<class Test>
constexpr int partition(int size, Test accepted) {
  int first = 0, end = size;
  while (first < end) {
    const int mid = first + (end-first)/2;
    if (accepted(mid)) first = mid+1;
    else end = mid;
  }
  return first;
}
template<class Positions>
constexpr int owner(const Positions &positions, int original) {
  if (original < 0)
    return -1;
  const int first = partition(int(positions.size()), [&](int i) { return positions[i] < original; });
  return first < int(positions.size()) && positions[first] == original ? first : -1;
}

// Changes carry both old and new coordinates. A position inside an
// insertion has no original even when its text matches the deleted object.
template<class Changes>
constexpr int original(const Changes &changes, int pos, int width = 1) {
  if (pos < 0 || width <= 0 || width > (std::numeric_limits<int>::max)()-pos) return -1;
  const int lo = partition(int(changes.size()), [&](int i) { return changes[i].after <= pos; });
  // Equal text after an explicit replacement is still new input. Check
  // the entire interval before granting access to dependent metadata.
  if (lo < int(changes.size()) && changes[lo].after < pos+width) return -1;
  if (!lo)
    return pos;
  const auto &c = changes[lo - 1];
  const auto tail = std::int64_t(pos)-c.after-c.added;
  const auto at = std::int64_t(c.before)+c.removed+tail;
  return tail < 0 || at < 0 || at > (std::numeric_limits<int>::max)()-width ? -1 : int(at);
}

constexpr bool coversOutput(const TextDiff::Change &only, qsizetype size) {
  return only.after == 0 && only.added == size;
}

template<class Positions, class Values, class Changes, class Value>
constexpr Value inherit(const Positions &positions, const Values &values, const Changes &changes,
                        int pos, Value empty) {
  const int index = owner(positions, original(changes, pos));
  return index < 0 || positions.size() != values.size() ? empty : values[index];
}

static_assert([] {
  constexpr std::array<int, 4> positions{2, 7, 13, 19};
  constexpr std::array<int, 4> styles{31, 37, 41, 43};
  // Delete any contiguous set of owners and insert zero or more new ones.
  // Include replacements of equal width, whose ordinal and text may match.
  for (int start = 0; start <= 20; ++start)
    for (int end = start; end <= 20; ++end)
      for (int added = 0; added <= 2; ++added) {
        const std::array<TextDiff::Change, 1> edits{{{start, end - start, start, added}}};
        const int size = 20 - (end - start) + added;
        if (coversOutput(edits[0], size) != (start == 0 && end == 20))
          return false;
        for (int i = 0; i < added; ++i)
          if (original(edits, start + i) >= 0 || inherit(positions, styles, edits, start + i, 0) != 0)
            return false;
        for (int i = 0; i < 4; ++i) {
          const int old = positions[i];
          if (old >= start && old < end)
            continue;
          const int pos = old < start ? old : old - (end - start) + added;
          if (inherit(positions, styles, edits, pos, 0) != styles[i])
            return false;
        }
      }
  constexpr std::array<TextDiff::Change, 2> disjoint{{{1, 3, 1, 0}, {12, 0, 9, 2}}};
  return original(disjoint,4,5)==7 && original(disjoint,4,6)<0 &&
         inherit(positions, styles, disjoint, 4, 0) == 37 &&
         inherit(positions, styles, disjoint, 9, 0) == 0 &&
         inherit(positions, styles, disjoint, 12, 0) == 41 &&
         inherit(positions, std::array<int, 1>{99}, disjoint, 4, 0) == 0;
}(), "Deletion, insertion or replacement must never transfer another owner's style");
} // namespace Ownership

// The selector belongs to the original logical string. Both the native
// result and the undo receipt derive from this one immutable instruction.
// Only the notification's extent is consulted. It never supplies text.
class PlannedInput final {
  int size;
  TextDiff::Change delta;
  PlannedInput(int size, TextDiff::Change change) : size(size), delta(change) {}
public:
  static std::optional<PlannedInput> prepare(int size, int anchor, int focus, qsizetype units) {
    if (size < 0 || anchor < 0 || focus < 0 || units < 0) return {};
    const int first = int(EditKernel::lowerEdge(anchor,focus));
    const int last = int(EditKernel::upperEdge(anchor,focus));
    if (!EditKernel::spliceable(size,first,last-first,units,(std::numeric_limits<int>::max)()-1))
      return {};
    return PlannedInput(size,{first,last-first,first,int(units)});
  }
  TextDiff::Change change() const { return delta; }
  int before() const { return size; }
  bool acknowledges(int extent, int pos, int removed, int added) const {
    if (!InputRange::editableExtent(size,extent,pos,removed,added)) return false;
    Grant window{delta.before,delta.before+delta.removed};
    return InputRange::restrictChange(window,pos,removed,added) &&
           pos==delta.before && removed==delta.removed && added==delta.added;
  }
};
static_assert(!std::is_default_constructible_v<PlannedInput> &&
              !std::is_constructible_v<PlannedInput,int,TextDiff::Change>);

// The owner has no public mutation API, including assignment. A revision
// counter also rejects a stale edit after an undo back to identical text.
class Document final {
  friend class Edit;
  struct Snapshot {
    QString content, cache;
    SourceFormat::PieceText spelling;
    // Only mixed endings require a fresh offset basis on the first splice.
    QString endingBasis;
  } state;
  static_assert(std::is_nothrow_swappable_v<Snapshot>);
  // An edit carries a weak reference. Reusing a destroyed document's
  // address or wrapping the counter cannot revive an outstanding edit.
  struct Lifetime { quint64 revision = 0; };
  std::shared_ptr<Lifetime> lifetime = std::make_shared<Lifetime>();
public:
  // Authorizing a command and parsing its local view may be separated
  // by callbacks. This observation grants no write or restore access.
  class Observation final {
    const std::weak_ptr<const Lifetime> owner;
    const quint64 revision;
  public:
    explicit Observation(const Document &doc):owner(doc.lifetime),revision(doc.lifetime->revision) {}
    bool current() const {
      const auto live=owner.lock();
      return live && EditKernel::publishable(true,true,revision,live->revision);
    }
  };
  Document() = default;
  Document(const Document &) = delete;
  Document &operator=(const Document &) = delete;
  const QString &text() const { return state.content; }
  const SourceFormat::PieceText &pieces() const { return state.spelling; }
  const QString &rich() const { return state.cache; }
};
static_assert(!std::is_assignable_v<Document &, Document> &&
              std::is_same_v<decltype(std::declval<Document &>().text()), const QString &> &&
              std::is_same_v<decltype(std::declval<Document &>().rich()), const QString &>,
              "Only Edit can write the document");

/* 禁止扩大底层class: class Edit的权利，如果你遇到一个bug，应当和用户讨论并在高层的函数中修复 */
class Edit final : private SourceAccess::ReadOnly<QString> {
public:
  // The editor can request the three host operations but cannot write
  // grants, assemble arbitrary output, or reach the root swap.
  class Host final {
    friend class ::Editor;
    Host() {}
  };
  static_assert(!std::is_default_constructible_v<Host> && !std::is_aggregate_v<Host>);
private:
  // EditMethods.install, publish and commit cover the two revision checks.
  // The only live-state write. Everything that can allocate or invoke
  // application code must finish before the nonthrowing swap. View and
  // history readers keep stable references to the document's members.
  static void install(Document &document, Document::Snapshot next) {
    Q_ASSERT(next.content.size()==next.spelling.size());
    if (document.lifetime->revision==std::numeric_limits<quint64>::max())
      document.lifetime=std::make_shared<Document::Lifetime>();
    else
      ++document.lifetime->revision;
    std::swap(document.state,next);
  }
  // The external source is already authoritative. A diff describes how
  // to share storage, never permission to rewrite a footer or whitespace.
public:
  static void reload(Host, Document &document, const QString &text, const QString &rich,
                     const Version *saved, bool mixed) {
    auto next=document.state;
    if (saved && saved->text()==text && saved->rich()==rich) {
      next.spelling = saved->spelling;
      next.content = saved->text();
    } else if (next.content != text) {
      const auto changes = TextDiff::changes(next.content, text);
      if (!next.spelling.applyChanges(next.content, text, changes))
        next.spelling = SourceFormat::PieceText(text);
      next.content = SourceFormat::ownedText(text);
    }
    next.endingBasis = mixed ? next.content : QString();
    next.cache = SourceFormat::ownedText(rich);
    install(document,std::move(next));
  }
private:
  Document &target;
  const std::weak_ptr<const Document::Lifetime> lifetime;
  const quint64 revision;
  const QString endingBasis;
  QList<Grant> grants;
  QList<TextDiff::Change> rawRanges;
  int rawLength = -1;
  QList<TextDiff::Change> applied;
  qsizetype shift = 0;
  SourceFormat::PieceText spelling;
  QString reconcileOwners(QString result);
  RangeBuilder<> builder;
  bool valid = true, staged = false;
  qsizetype index = 0;

  explicit Edit(Document &document)
      : ReadOnly(document.text()), target(document), lifetime(document.lifetime),
        revision(document.lifetime->revision), endingBasis(document.state.endingBasis),
        spelling(document.pieces()), builder(read()) {}
  bool current(bool ready) const {
    const auto live=lifetime.lock();
    return live && EditKernel::publishable(valid,ready,revision,live->revision);
  }

public:
  struct Input {
    TextDiff::Change change;
    int first, last; // Original glyph positions, if present.
    Grant grant;
    std::shared_ptr<const SourceFormat::OriginRuns::Writeback> annotation;
    bool completeOwner = false;
  };
  // EditMethods.applyText and PlannedInput.one_owned_step.
  // Prepare privately. The callback can be rejected by the widget,
  // normalized, split, or reentered. Only a matching delivery may install
  // the pre-encoded draft. A missing notification leaves the root intact.
  template<class Encode, class Project>
  [[nodiscard]] static bool applyText(Host, Document &document, SourceFormat::Origins &base,
                                      const PlannedInput &plan, QString value, Encode encode, Project project) {
    const Edit issued(document);
    const auto delta = plan.change();
    if (plan.before()!=base.runs.covered() || value.size()!=delta.added) return false;
    auto next = base.runs;
    next.replace(delta.before,delta.removed,std::move(value));
    if (!encode(next) || !issued.current(true)) return false;
    project(std::move(next));
    return true;
  }
private:
  // Recovery may only narrow a known edge. When a neighbour has no
  // spelling, use the selected glyph on that side, or insert at the
  // remaining boundary. Never consume an unknown region between matches.
  static constexpr Grant recover(int left, int right, int first, int last,
                                 bool missingLeft, bool rebase) {
    if (rebase || missingLeft) {
      if (first >= 0) left = first-1;
      else if (missingLeft) return {right, right};
    }
    if (rebase || right < 0) right = last >= 0 ? last+1 : left+1;
    return {left+1, right};
  }
  // Bind both sides before exposing any interval to a serializer.
  // A hidden edit stays at its original raw position. Its left edge
  // bounds every preceding unbound input, even when a missing visible
  // neighbour mapped several gaps beyond it. Clipping only the last
  // endpoint could leave that gap starting after the annotation.
  static void bindRecovery(QStringView source, QList<Input> &inputs) {
    qsizetype ceiling = source.size();
    for (auto it = inputs.rbegin(); it != inputs.rend(); ++it) {
      if (it->annotation) {
        ceiling = it->grant.first;
      } else {
        it->grant.first = qBound(qsizetype(0), it->grant.first, ceiling);
        it->grant.last = qBound(qsizetype(0), it->grant.last, ceiling);
        // Reserve this owner before processing earlier glyph-only gaps.
        // The forward pass cannot return bytes already consumed on the left.
        if (it->completeOwner) ceiling=it->grant.first;
      }
    }
    qsizetype floor = 0;
    for (auto &input : inputs) {
      auto &g = input.grant;
      if (!input.annotation) {
        g.first = qMax(floor, g.first);
        while (!RangeBuilder<>::boundary(source, g.first)) ++g.first;
        g.last = qMax(g.first, g.last);
        while (!RangeBuilder<>::boundary(source, g.last)) --g.last;
      }
      floor = g.last;
    }
  }
  // Only the editor can issue grants. No exported text enters this method.
  Edit(Document &document, const SourceFormat::Origins &origins, int currentLength,
       const SourceFormat::CursorMap *map, QList<Input> *recovery = nullptr)
      : Edit(document) {
    const auto &source = read();
    const auto &before = origins.text;
    // Raw coordinates are valid on exactly their original string. In
    // particular, missing origin data is not an empty selection with
    // permission to replace a nonempty document. Rebased input uses
    // its own mapping below, never these direct coordinates.
    if (currentLength < 0 || (!map && !recovery && before != source)) {
      valid = false;
      return;
    }
    if (!map && !recovery) rawLength = currentLength;
    QList<TextDiff::Change> gaps;
    const bool rebase = recovery && !map && before != source;
    if (map || rebase)
      gaps = TextDiff::changes(before, map ? map->plain : source);
    auto gap = gaps.cbegin();
    int offset = 0;
    auto locate = [&](int pos) -> int {
      while (gap != gaps.cend() && gap->before + gap->removed <= pos) {
        offset = gap->after + gap->added - gap->before - gap->removed;
        ++gap;
      }
      if (gap != gaps.cend() && gap->before <= pos) {
        // A soft break and its visible space occupy the same input unit.
        // Recover the original anchor, without searching for matching text.
        if (recovery && map && gap->removed == gap->added &&
            before.at(pos).isSpace() && map->plain.at(pos+offset).isSpace())
          return map->sourceStart.value(pos+offset, -1);
        return -1;
      }
      return map ? map->sourceStart.value(pos + offset, -1) : pos + offset;
    };
    int x = 0, y = 0;
    auto authorize = [&](int end, int newEnd) {
      if (x == end && y == newEnd)
        return;
      if (rawLength >= 0) {
        grants.append({x,end});
        rawRanges.append({x,end-x,y,newEnd-y});
        return;
      }
      // Prefer a complete old owner over two inferred glyph columns.
      // The new text never supplies an endpoint in the physical source.
      if (map && !map->owners.isEmpty() && map->plain==before) {
        const auto owner=map->ownerAt(x,end);
        if (owner) {
          const Grant interval{owner->first,owner->second};
          if (recovery)
            recovery->append({{x,end-x,y,newEnd-y},-1,-1,interval,{},true});
          else
            grants.append(interval);
          return;
        }
      }
      // Both retained neighbours keep their complete spelling. This
      // narrows the grant even when an entity or escape spans many
      // source units. It cannot expand it (TokenEdges.narrower).
      int left = x ? locate(x - 1) : -1;
      if (map && left >= 0) left = map->token(left).last;
      // The last-resort writer has to handle invisible neighbours too
      // (e.g. a soft line break displayed as a space). In that case use
      // the *inside* edge of the original selection. Never walk outwards
      // across an unmapped character looking for a bigger grant.
      int first = recovery && x < before.size() ? locate(x) : -1;
      int last = recovery && end > x ? locate(end-1) : -1;
      int right = end < before.size() ? locate(end) : int(source.size());
      if (map && right >= 0) right = map->token(right).first;
      if (map && first >= 0) first = map->token(first).first;
      if (map && last >= 0) last = map->token(last).last;
      if (recovery) {
        // A rebased raw pane has no authority over extra source-only
        // prefixes or suffixes. Only its actual input is replaceable.
        static_assert(recover(3, 7, 5, 5, false, false).permits(4, 3) &&
                      !recover(3, 7, 5, 5, false, false).permits(4, 4) &&
                      !recover(-1, 7, -1, 5, true, false).permits(0, 7) &&
                      !recover(3, -1, 5, -1, false, false).permits(4, 1));
        const auto bounds = recover(left, right, first, last, x && left < 0, rebase);
        recovery->append({{x, end-x, y, newEnd-y}, first, last, bounds, {}});
        return;
      }
      // A leading/trailing frame has no visible character for locate().
      // The document edge still permits an insertion, never a deletion.
      if (map && x == end) {
        if (!x && right < 0)
          right = 0;
        if (x == before.size() && left < 0 && x)
          left = int(source.size()) - 1;
        // Typing into an empty final block can require a delimiter to
        // keep the preceding empty line. Protect the LF itself.
        if (x == before.size() && before.endsWith('\n') && source.endsWith('\n') &&
            left + 1 == source.size())
          grants.append({left, left});
      }
      if ((x && left < 0) || right < left + 1 || right > source.size()) {
        valid = false;
        return;
      }
      grants.append({left + 1, right});
    };
    for (auto it = origins.runs.begin(); it != nullptr; ++it) {
      const auto run = *it;
      if (!EditKernel::permits(x,before.size(),run.original,run.length) ||
          !EditKernel::permits(y,currentLength,run.start,run.length)) {
        valid = false;
        return;
      }
      authorize(run.original, run.start);
      // A format operation may change only hidden syntax. The live leaf
      // carries its exact source grant even if another gap needs analysis.
      if (recovery && map) {
        if (const auto note = it.annotation(); note && note->last <= source.size()) {
          recovery->append({{run.original, 0, run.start, 0}, -1, -1, {note->first, note->last}, note});
        }
      }
      x = run.original + run.length;
      y = run.start + run.length;
    }
    authorize(before.size(), currentLength);
    if (recovery) bindRecovery(source, *recovery);
    // An empty document still owns one insertion point. A block command
    // (e.g. creating a fence) can change structure without adding a glyph.
    // This grants no original character and never applies to hidden text.
    if (EditKernel::insertionPoint(map!=nullptr,recovery!=nullptr,source.isEmpty(),before.isEmpty(),!currentLength))
      grants.append({0,0});
  }

  // Neither a caller of Edit nor its friends can publish a raw string.
  // Only the completed source builder below can seal the output.
  class Completed final {
    friend class Edit;
    QString text;
    explicit Completed(QString value) : text(std::move(value)) {}
  };
  static_assert(!std::is_constructible_v<Completed, QString>);

public:
  // EditMethods.publish_gaps and Outside.from_retained.
  // Freeze all input intervals before asking for any replacement. Analysis
  // may inspect as much context as needed, but can only return the spelling
  // of one gap. Retained pieces always come from the original document.
  template<class Spell>
  [[nodiscard]] static bool publishGaps(Host, Document &document, const SourceFormat::Origins &origins,
                          int size, const SourceFormat::CursorMap *map, QString rich, Spell spell) {
    static_assert([] {
      constexpr auto emoji = RangeBuilder<>::middle(u"p\U0001f600s", u"p\U0001f601s");
      constexpr auto line = RangeBuilder<>::middle(u"p\r\ns", u"p\ns");
      return emoji.before == 1 && emoji.removed == 2 && emoji.added == 2 &&
             line.before == 1 && line.removed == 2 && line.added == 1;
    }(), "Trimming a granted interval must not split a scalar or a line break");
    QList<Input> inputs;
    Edit edit(document, origins, size, map, &inputs);
    edit.prepareSpelling();
    GapWriter writer(edit.read(), edit.spelling, edit.applied,edit.builder);
    for (const auto &input : std::as_const(inputs)) {
      if (!edit.current(true)) return false;
      const auto value = input.annotation ? input.annotation->source : spell(input);
      if (!writer.append(input.grant,value)) return false;
    }
    edit.staged = true;
    return std::move(edit).commit(std::move(rich));
  }

private:
  void prepareSpelling() {
    if (applied.isEmpty() && !endingBasis.isNull() &&
        endingBasis.constData() == read().constData() &&
        spelling.original().constData() != read().constData())
      spelling = SourceFormat::PieceText(read());
  }
  bool replace(qsizetype pos, qsizetype count, QStringView value, const Version *version = nullptr) {
    // An insertion point at a seam cannot own a following deletion.
    // Advance to its neighbour, without treating their union as a grant.
    while (index < grants.size() && (grants.at(index).last < pos ||
           (count > 0 && grants.at(index).last == pos)))
      ++index;
    if (!valid || index >= grants.size() || !grants.at(index).permits(pos, count) ||
        !builder.replace(pos, count, value, version))
      return valid = false;
    // Exactly the same validated replacement advances the persistent
    // spelling. No export, text diff or second set of grants participates.
    if (version) spelling = version->spelling;
    else {
      prepareSpelling();
      if (!spelling.replace(int(pos+shift), int(count), value.toString())) return valid = false;
    }
    applied.append({int(pos), int(count), int(pos + shift), int(value.size())});
    shift += value.size() - count;
    return true;
  }

public:
  static Edit begin(Document &document, const SourceFormat::Origins &origins,
                    int size, const SourceFormat::CursorMap *map) {
    return Edit(document, origins, size, map);
  }
  static void load(Document &document, QString body, QString rich) {
    SourceFormat::PieceText root(std::move(body));
    install(document,{root.original(),SourceFormat::ownedText(std::move(rich)),std::move(root),{}});
  }
  static Version version(const Document &document) {
    return Version(document.text(), document.rich(), document.pieces());
  }
  // Imports create a fresh document. They never grant access to a live one.
  static Version imported(const QString &initial) {
    Document fresh;
    load(fresh, initial, {});
    return version(fresh);
  }
  static std::optional<Version> serialized(const Document &document, const QString &text) {
    if (document.text() != text) {
      auto logical = text;
      logical.replace("\r\n", "\n").replace('\r', '\n');
      if (logical != document.text())
        return {};
    }
    return Version(text, document.rich());
  }

  [[nodiscard]] static bool restore(Document &document, const Version &version) {
    Edit edit(document);
    edit.grants.append({0, document.text().size()});
    return edit.stageProposal(version.text(), &version) && std::move(edit).commit(version.rich());
  }
  // A mapped selection may suggest disjoint changes. Each replacement
  // still has to pass the immutable grants built by the constructor.
  [[nodiscard]] bool stageMapped(Host, const QString &proposal, const QList<TextDiff::Change> &hints) {
    if (rawLength < 0 && hints.size() > 1) rawRanges = hints;
    return stageProposal(proposal, nullptr);
  }
  // An export proposes replacements. It never grants permission.
  [[nodiscard]] bool stage(const QString &proposal) { return stageProposal(proposal, nullptr); }
private:
  bool stageProposal(const QString &proposal, const Version *version) {
    if (staged || (rawLength >= 0 && proposal.size()!=rawLength))
      return valid = false;
    staged = true;
    if (!version && proposal == read())
      return valid;
    if (!valid || grants.isEmpty())
      return valid = false;
    if (rawRanges.size() > 1)
      return stageRanges(proposal,rawRanges);
    if (grants.size() == 1) {
      const auto [first, last] = grants.front();
      if (last > read().size())
        return valid = false;
      const auto tail = read().size() - last;
      const QStringView old(read()), next(proposal);
      if (next.size() < first + tail || old.first(first) != next.first(first) ||
          old.last(tail) != next.last(tail))
        return valid = false;
      return replace(first, last - first, next.sliced(first, next.size() - first - tail), version);
    }
    return stageRanges(proposal,TextDiff::changes(read(),proposal));
  }
  bool stageRanges(const QString &proposal, const QList<TextDiff::Change> &ranges) {
    return valid = TextDiff::visitChanges(read(),proposal,ranges,
        [this](const TextDiff::Change &c, QStringView value) {
          // Builder offsets always refer to the immutable old spelling.
          return replace(c.before,c.removed,value);
        });
  }
  [[nodiscard]] std::optional<QString> assemble() && {
    if (!valid || !staged)
      return {};
    auto result = std::move(builder).commit();
    // With every output position inside one replacement, original() is
    // negative for every possible footer anchor. No old owner survives.
    if (result && applied.size() == 1 && Ownership::coversOutput(applied.first(), result->size()))
      return result;
    // Only a recognized old footer can own positional records. Literal
    // comment prefixes in ordinary content cannot issue a repair.
    if (result && !applied.isEmpty() && SourceFormat::LegacyFooter::find(read()))
      return reconcileOwners(std::move(*result));
    return result;
  }
  [[nodiscard]] bool publish(Completed output, QString rich) && {
    Document::Snapshot next{std::move(output.text),SourceFormat::ownedText(std::move(rich)),
                            std::move(spelling),endingBasis};
    if (!current(true)) return false;
    install(target,std::move(next));
    return true;
  }
public:
  [[nodiscard]] bool commit(QString rich) && {
    valid = current(staged);
    auto result = std::move(*this).assemble();
    if (!result)
      return false;
    return std::move(*this).publish(Completed(std::move(*result)), std::move(rich));
  }
  Edit(const Edit &) = delete;
  Edit &operator=(const Edit &) = delete;
  using SourceAccess::ReadOnly<QString>::read;
};
static_assert(!std::is_invocable_v<decltype(&Edit::commit), Edit &&, QString, QString> &&
              !std::is_invocable_v<decltype(&Edit::commit), Edit &, QString> &&
              SourceAccess::isolatedReader<Edit, QString> &&
              !std::is_constructible_v<Edit, const QString &> &&
              !std::is_copy_constructible_v<Edit> && !SourceAccess::canCommit<Edit, QString>,
              "Callers cannot mint edits or publish an arbitrary replacement");
} // namespace SourceEdit
