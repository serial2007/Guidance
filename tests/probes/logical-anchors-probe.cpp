#include "document/logicalanchors.h"
#include "document/edit.h"
#include "document/sourceformat.h"
#include <QRandomGenerator>
#include <cstdio>
#include <cstdlib>
#include <string_view>

namespace logical_anchors_probe {
using namespace Logical;

static void check(bool ok, const char *reason) {
  if (!ok) {
    std::fprintf(stderr, "Logical anchors: %s\n", reason);
    std::abort();
  }
}

// Locate the first and last surviving selected units independently of
// anchor affinity. A replacement belongs between survivors, never outside.
static void checkEdit(int units, Endpoints p, Replacement change) {
  auto selected = AnchoredSelection::from(p);
  const auto old = p.ordered();
  const auto [first, end] = change.removed;
  const int shift = change.inserted - (end-first);
  int left = -1, right = -1;
  for (int i = old.first; i < old.end; ++i) {
    if (change.removed.contains(i)) continue;
    const int kept = i < first ? i : i+shift;
    if (left < 0) left = kept;
    right = kept+1;
  }
  if (left < 0)
    left = right = p.focus < first ? p.focus : p.focus > end ? p.focus+shift : first+change.inserted;
  check(selected.apply(change, units), "valid replacement rejected");
  const auto next = selected.endpoints();
  check(next.valid(units+shift) && next.ordered().first == left && next.ordered().end == right &&
        (left == right || (next.anchor < next.focus) == (p.anchor < p.focus)),
        "selection lost surviving units or reversed direction");
  if (left == right)
    check(selected.apply({{left, left}, 1}, units+shift) && selected.endpoints().ordered().empty(),
          "a collapsed range reopened after typing");
}

// A flat model labels every UTF-16 unit with its source coordinate, or -1
// for new text. Equal characters in different revisions must not gain an
// old coordinate by comparison, even when the entire visible text matches.
static void pieceVersions() {
  using SourceFormat::PieceText;
  const int limit = (std::numeric_limits<int>::max)();
  auto boundary = [](const QString &s, int at) {
    return at == 0 || at == s.size() ||
           (!(s.at(at-1).isHighSurrogate() && s.at(at).isLowSurrogate()) &&
            !(s.at(at-1) == '\r' && s.at(at) == '\n'));
  };
  const auto initial = QStringLiteral("same\r\nsame\n同😀\0x");
  QString borrowed = initial;
  auto *buffer = borrowed.data();
  PieceText tree(QString::fromRawData(buffer, borrowed.size()));
  const auto untouched = tree;
  buffer[0] = '!';
  check(tree.original() == initial, "borrowed basis was not retained");
  QString flat = initial;
  QList<int> labels;
  for (int i = 0; i < initial.size(); ++i) labels.append(i);
  auto verify = [&](const PieceText &version, const QString &text, const QList<int> &owners) {
    check(version.size() == text.size() && version.ranges().covered() == text.size() &&
          version.original() == initial, "version size or basis changed");
    QString output;
    QList<int> coordinates;
    version.visit([&](int at, int length) {
      check(at >= 0 && length > 0 && at + length <= initial.size(), "invalid original slice");
      output += QStringView(initial).sliced(at, length);
      for (int n = 0; n < length; ++n) coordinates.append(at+n);
    }, [&](QStringView value) {
      check(!value.isEmpty(), "empty authored slice");
      output += value;
      coordinates += QList<int>(value.size(), -1);
    });
    check(output == text && coordinates == owners, "spelling or original ownership changed");
    for (int i = 0; i < text.size(); ++i) {
      const auto range = version.ranges().containing(i);
      check((range.length ? range.original + i - range.start : -1) == owners.at(i),
            "point lookup disagrees with the flat model");
    }
    check(version.text(0, version.size()) == text, "slice across mixed piece boundaries");
  };
  auto edit = [&](int at, int count, QString input) {
    const auto before = tree;
    const auto oldText = flat;
    const auto oldOwners = labels;
    const bool fits = at >= 0 && count >= 0 && at <= flat.size() && count <= flat.size()-at;
    const bool valid = fits && boundary(flat, at) && boundary(flat, at+count) && input.isValidUtf16();
    auto *data = input.data();
    const QString expected(data, input.size());
    check(tree.replace(at, count, QString::fromRawData(data, input.size())) == valid,
          "accepted a broken range, or rejected a valid one");
    if (valid) {
      flat.replace(at, count, expected);
      labels.remove(at, count);
      labels.insert(at, expected.size(), -1);
    }
    if (!input.isEmpty()) data[0] = '!';
    verify(tree, flat, labels);
    verify(before, oldText, oldOwners);
  };
  edit(-1, 0, "x");
  edit(0, -1, "x");
  edit(limit, 0, "x");
  edit(1, limit, "x");
  edit(5, 0, "x");
  edit(4, 1, {});
  edit(12, 1, {});
  edit(13, 0, "x");
  edit(0, 4, "same");
  edit(0, 4, QStringLiteral("a😀b"));
  edit(2, 0, "x");
  edit(0, 0, QChar(0xd83d));
  edit(1, 1, QChar(0xdc00));
  edit(0, 0, "\rX\n");
  edit(1, 1, {});
  edit(1, 0, "x");
  check(!tree.text(1, 0) && !tree.text(0, 1) && !tree.text(-1, 0) &&
        !tree.text(0, -1) && !tree.text(1, limit) && !tree.text(limit, limit),
        "slice crossed an invalid boundary or overflowed");
  check(untouched.text(0, untouched.size()) == initial,
        "editing a copy changed its source");
  const QString malformed = QStringLiteral("s") + QChar(0xd83d) + 'x';
  PieceText original(malformed);
  check(original.text(0, original.size()) == malformed && original.replace(2, 1, "z") &&
        original.text(1, 1) == QString(QChar(0xd83d)), "invalid pre-existing unit silently rewritten");

  QRandomGenerator random(0x76102);
  const QStringList samples{{}, "a", "same", "\r", "\n", "\r\n", QStringLiteral("\0🖋️"),
                            QStringLiteral("あいう"), QChar(0xd83d), QChar(0xdc00)};
  for (int trial = 0; trial < 1600; ++trial) {
    const int at = random.bounded(tree.size()+1);
    const int count = random.bounded(qMin(6, tree.size()-at)+1);
    edit(at, count, samples.at(random.bounded(int(samples.size()))));
    const int first = random.bounded(tree.size()+1);
    const int length = random.bounded(tree.size()-first+1);
    const auto part = tree.text(first, length);
    check(boundary(flat, first) && boundary(flat, first+length) ?
          part == flat.mid(first, length) : !part, "random slice mismatch");
  }
  edit(0, tree.size(), {});
  edit(0, 0, "new");
}

// Populate alternating original and new pieces, then splice away most
// of the middle. A CRLF assembled from survivors can span two leaves.
static void fragmentedVersions() {
  using SourceFormat::PieceText;
  const auto basis = QStringLiteral("ab").repeated(4096);
  PieceText tree(basis);
  for (int i = 1; i < basis.size(); i += 2)
    check(tree.replace(i, 1, "b"), "equal replacement was refused");
  const auto saved = tree;
  int pos = 0;
  saved.visit([&](int original, int count) {
    check(!(pos % 2) && original == pos && count == 1, "wrong original across pages");
    ++pos;
  }, [&](QStringView value) {
    check(pos % 2 && value == u"b", "equal authored text acquired its old identity");
    ++pos;
  });
  check(pos == basis.size(), "fragmented walk missed a page");
  for (int at = 1; at < tree.size(); at += 79) {
    const int count = qMin(137, tree.size()-at);
    check(tree.text(at, count) == basis.mid(at, count), "slice across several pages");
  }
  check(tree.replace(96, 1, "\r") && tree.replace(8127, 1, "\n") &&
        tree.replace(97, 8030, {}), "remove complete interior pages");
  check(tree.text(95, 4) == "b\r\na" && !tree.replace(97, 0, "x") && !tree.text(97, 0) &&
        !tree.replace(96, 1, {}) && !tree.replace(97, 1, {}) && tree.text(95, 4) == "b\r\na",
        "split the CRLF formed at a deletion seam");
  check(tree.replace(96, 2, QStringLiteral("😀")) && !tree.text(96, 1) &&
        tree.text(96, 2) == QStringLiteral("😀") && !tree.replace(97, 0, "x"),
        "emoji was split across a compacted page");
  check(saved.text(0, saved.size()) == basis &&
        tree.text(0, tree.size()) == basis.left(96) + QStringLiteral("😀") + basis.mid(8128),
        "splice modified an old version or the untouched suffix");
}

static void borrowedVersions() {
  using SourceEdit::Edit;
  SourceEdit::Document doc;
  QChar body[]{u'A', u'x'}, cache[]{u'B', u'y'}, file[]{u'A', u'x'};
  Edit::load(doc, QString::fromRawData(body, 2), QString::fromRawData(cache, 2));
  const auto prior = Edit::version(doc);
  const auto saved = Edit::serialized(doc, QString::fromRawData(file, 2));
  const auto imported = Edit::imported(QString::fromRawData(body, 2));
  body[0] = cache[0] = file[0] = u'!';
  check(doc.text() == "Ax" && doc.rich() == "By" && doc.pieces().original() == doc.text() &&
        prior.text() == "Ax" && prior.rich() == "By" && saved && saved->text() == "Ax" &&
        saved->rich() == "By" && imported.text() == "Ax", "borrowed data mutated a published version");
  char bytes[] = "Ax";
  const auto borrowed = QByteArray::fromRawData(bytes, 2);
  const auto encoded = prior.encode(QStringConverter::Utf8, false, &borrowed);
  bytes[0] = '!';
  check(encoded && encoded->bytes() == "Ax", "unchanged output borrowed the input byte array");

  SourceFormat::Origins origins;
  origins.reset(doc.text(), doc.rich());
  origins.replace(1, 1, 1);
  auto edit = Edit::begin(doc, origins, 2, nullptr);
  QChar proposal[]{u'A', u'z'}, rich[]{u'C', u'D'};
  check(edit.stage(QString::fromRawData(proposal, 2)) &&
        std::move(edit).commit(QString::fromRawData(rich, 2)), "stage borrowed input");
  proposal[1] = rich[0] = u'!';
  check(doc.text() == "Az" && doc.rich() == "CD" && doc.pieces().text(0, 2) == doc.text() &&
        prior.text() == "Ax" && prior.rich() == "By", "borrowed commit escaped its lifetime");
}

int run(int, char **) {
  borrowedVersions();
  pieceVersions();
  fragmentedVersions();
  for (int n = 0; n <= 10; ++n)
    for (int first = 0; first <= n; ++first)
      for (int end = first; end <= n; ++end)
        for (int count = 0; count <= 4; ++count) {
          const Replacement change{{first, end}, count};
          for (int a = 0; a <= n; ++a)
            for (int b = 0; b <= n; ++b)
              checkEdit(n, {a, b}, change);
          for (bool reverse : {false, true}) {
            auto all = AnchoredSelection::wholeText(n, reverse);
            const int size = n-(end-first)+count;
            check(all.apply(change, n) && all.anchor.offset == (reverse ? size : 0) &&
                  all.focus.offset == (reverse ? 0 : size), "select all lost an edge");
          }
        }

  constexpr std::u16string_view text = u"A\U0001f331\nBC\nDE";
  static_assert(text.size() == 9);
  auto across = AnchoredSelection::from({8, 4});
  const VersionStamp stamp{42, 7};
  const AnchorSnapshot saved{stamp, across};
  check(across.apply({{7, 9}, 1}, int(text.size())) && across.apply({{1, 3}, 0}, 8) &&
        across.apply({{2, 2}, 3}, 6) && across.anchor.offset == 8 && across.focus.offset == 5,
        "multi-paragraph UTF-16 relocation");
  const auto original = saved.resolve(stamp, int(text.size()));
  check(original && original->anchor.offset == 8 && original->focus.offset == 4 &&
        !saved.resolve({43, 7}, 9) && !saved.resolve({42, 8}, 9) && !saved.resolve(stamp, 7) &&
        !AnchorSnapshot{{}, across}.resolve({}, 9), "stale async coordinates accepted");

  auto caret = AnchoredSelection::from({2, 2}, Affinity::Left);
  check(caret.apply({{2, 2}, 2}, 4) && caret.anchor.offset == 2 && caret.focus.offset == 2,
        "left-affine caret moved past insertion");
  const int limit = (std::numeric_limits<int>::max)();
  check(!Replacement{{0, 0}, 1}.valid(limit) && Replacement{{0, limit}, limit}.valid(limit),
        "replacement length overflow");
  auto invalid = AnchoredSelection::from({2, 7});
  check(!invalid.apply({{0, 1}, 2}, 6) && !invalid.apply({{4, 3}, 0}, 7) &&
        !invalid.apply({{-1, 2}, 1}, 7) && !invalid.apply({{3, 8}, 1}, 7) &&
        !invalid.apply({{2, 4}, -1}, 7) && invalid.anchor.offset == 2 && invalid.focus.offset == 7,
        "invalid replacement partially moved the selection");
  return 0;
}
} // namespace logical_anchors_probe
