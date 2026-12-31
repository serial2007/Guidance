#include "tests/formulaactivation.h"
#include <QtTest/QTest>
#include <iostream>

namespace history_probe {
static void check(bool ok, const char *name) {
  if (!ok) {
    std::cerr << "FAIL " << name << '\n';
    exit(1);
  }
}

static void sourceSplices() {
  QStringList reference;
  for (int i = 0; i < 20000; ++i)
    reference.append(QString::number(i) + QStringLiteral(" 行 🌱"));
  EditHistory::SourceLines lines;
  lines.reset(reference);
  QRandomGenerator random(92);
  for (int i = 0; i < 600; ++i) {
    int n = int(reference.size());
    int at = i%4 == 0 ? 0 : i%4 == 1 ? n-1 : random.bounded(n);
    int removed = qMin(n-at, 1+random.bounded(7));
    int added = i == 12 ? 2401 : 1+random.bounded(6);
    QStringList patch;
    for (int j = 0; j < added; ++j)
      patch.append(j%3 ? QString::number(i*10000+j) : QString());
    QTextDocument d;
    d.setPlainText(patch.join('\n'));
    lines.replace(at, removed, d.begin(), added);
    reference.remove(at, removed);
    for (int j = 0; j < added; ++j)
      reference.insert(at+j, patch.at(j));
    const int left = qMax(0, at-2);
    const int span = qMin(int(reference.size())-left, added+4);
    check(lines.size() == reference.size() && lines.text(left, span) == reference.mid(left, span).join('\n'),
          "source splice preserves neighbouring lines and separators");
  }
  check(lines.text(0, lines.size()) == reference.join('\n'), "untouched source suffix");
}

static void originSplices() {
  using Run = SourceFormat::Origins::Run;
  SourceFormat::Origins live;
  constexpr int length = 48000;
  live.text = QString(length, 'x');
  live.runs = {{0, 0, length}};
  const auto pristine = live;
  live.replace(3, 0, 17);
  check(!live.intact() && live.original(3) == -1 && live.original(20) == 3, "new text has no owner");
  live.replace(3, 17, 0);
  check(live.intact(), "rejoin only contiguous surviving source");
  QList<Run> reference{{0, 0, length}};
  auto verify = [](const SourceFormat::Origins &actual, const QList<Run> &expected) {
    int i = 0;
    for (auto r : actual.runs) {
      check(i < expected.size(), "unexpected original range");
      const auto e = expected.at(i++);
      check(r.start == e.start && r.original == e.original && r.length == e.length,
            "persistent ranges match linear oracle");
      check(actual.original(e.start) == e.original &&
            actual.original(e.start+e.length-1) == e.original+e.length-1, "range lookup");
    }
    check(i == expected.size(), "missing original range");
  };
  int n = length;
  QRandomGenerator random(407);
  QList<SourceFormat::Origins> snapshots;
  QList<QList<Run>> references;
  for (int i = 0; i < 2400; ++i) {
    const int pos = i%19 == 0 ? 0 : i%23 == 0 ? n : random.bounded(n+1);
    const int removed = qMin(n-pos, i%101 == 0 ? 455 : random.bounded(6));
    const int added = i%79 == 0 ? 2000 : random.bounded(10);
    if (i%97 == 0) {
      snapshots.append(live);
      references.append(reference);
    }
    live.replace(pos, removed, added);
    n += added-removed;
    QList<Run> next;
    auto append = [&](int start, int origin, int size) {
      if (size <= 0) return;
      if (!next.isEmpty() && next.last().start + next.last().length == start &&
          next.last().original + next.last().length == origin)
        next.last().length += size;
      else
        next.append({start, origin, size});
    };
    for (const auto &r : std::as_const(reference)) {
      const int end = r.start + r.length;
      append(r.start, r.original, qMin(end, pos) - r.start);
      const int right = qMax(pos + removed, r.start);
      append(right + added - removed, r.original + right - r.start, end - right);
    }
    reference = std::move(next);
    verify(live, reference);
    if (added) check(live.original(pos) == -1 && live.original(pos+added-1) == -1, "inserted gap");
  }
  for (int i = 0; i < snapshots.size(); ++i)
    verify(snapshots.at(i), references.at(i));
  live.runs = reference;
  verify(live, reference);
  live.replace(0, n, n);
  check(live.runs.isEmpty() && !live.intact() && pristine.intact(), "full replacement and shared snapshot");
}

// A flat oracle assigns each UTF-16 unit either its original offset, a known
// inserted character or a hole left by a length-only notification.
struct OriginDraft {
  enum { Written = -1, Unknown = -2 };
  SourceFormat::OriginRuns runs;
  int originalSize;
  QList<int> owner;
  QString plain;

  explicit OriginDraft(int length)
      : runs{{0, 0, length}}, originalSize(length), plain(length, 'a') {
    for (int i = 0; i < length; ++i) owner.append(i);
  }
  int size() const { return int(owner.size()); }
  void splice(int at, int removed, const QString &patch, bool known) {
    if (known) runs.replace(at, removed, patch);
    else runs.replace(at, removed, int(patch.size()));
    plain.replace(at, removed, patch);
    owner.remove(at, removed);
    owner.insert(at, patch.size(), known ? Written : Unknown);
  }
  void range(int first, int length) const {
    bool known = first + length <= size();
    for (int i = first; known && i < first + length; ++i)
      known = owner.at(i) == Written;
    const auto actual = runs.text(first, length);
    if (actual.has_value() != known || (known && *actual != plain.mid(first, length))) {
      std::cerr << "FAIL inserted text at " << first << " length " << length << " of " << size() << '\n';
      exit(1);
    }
  }
  void verify(bool exhaustive = false) const {
    int originals = 0;
    bool intact = size() >= originalSize;
    auto it = runs.begin();
    for (int i = 0; i < size();) {
      const int start = i, source = owner.at(i++);
      if (source < 0) {
        while (i < size() && owner.at(i) == source) ++i;
        range(start, i-start);
        check(!runs.containing(start).length && !runs.containing(i-1).length,
              "inserted or unknown units never own source formatting");
        if (start < originalSize) intact = false;
        continue;
      }
      while (i < size() && owner.at(i) == source+i-start) ++i;
      ++originals;
      intact = intact && start == source;
      check(it != runs.end(), "missing surviving source range");
      const auto r = *it;
      ++it;
      check(r.start == start && r.original == source && r.length == i-start,
            "only surviving original units are enumerated");
      for (int pos : {start, i-1}) {
        const auto found = runs.containing(pos);
        check(found.start == start && found.original == source && found.length == i-start,
              "original range lookup after mixed edits");
      }
      range(start, i-start);
    }
    check(runs.covered() == size() - owner.count(Unknown), "covered units exclude length-only holes");
    check(!(it != runs.end()) && runs.isEmpty() == !originals &&
          runs.intact(originalSize) == intact, "insertions do not count as original runs");
    check(!runs.containing(-1).length && !runs.containing(size()).length, "original range bounds");
    range(size(), 0);
    range(size(), 1);
    range(0, size()+1);
    if (exhaustive)
      for (int first = 0; first <= size(); ++first)
        for (int last = first; last <= size(); ++last)
          range(first, last-first);
  }
};

static void insertedOrigins() {
  const QStringList patches{QString(), QStringLiteral("a"), QStringLiteral("aa"), QStringLiteral("行🌱")};
  // Exhaust every pair of splices, including equal replacements, the empty
  // document, both endpoints and cuts inside a UTF-16 surrogate pair.
  auto edits = [&](const OriginDraft &base, auto visit) {
    for (int at = 0; at <= base.size(); ++at)
      for (int removed = 0; removed <= base.size()-at; ++removed)
        for (const auto &patch : patches)
          for (bool known : {false, true}) {
            auto next = base;
            next.splice(at, removed, patch, known);
            visit(next);
          }
    base.verify(true);
  };
  for (int n = 0; n <= 3; ++n)
    edits(OriginDraft(n), [&](const OriginDraft &one) {
      edits(one, [](const OriginDraft &two) { two.verify(true); });
    });

  OriginDraft draft(512);
  for (int i = 0; i < 512; ++i)
    draft.splice(256, 0, QString::number(i%7) + QStringLiteral("\r\n\0行🌱"), true);
  draft.verify();
  draft.splice(259, 21, QStringLiteral("gap"), false);
  draft.range(256, 40);
  draft.verify();
  draft.splice(259, 3, {}, false);
  draft.range(256, 40);
  draft.verify();

  QRandomGenerator random(701);
  QList<OriginDraft> history;
  for (int step = 0; step < 2400; ++step) {
    if (step%61 == 0) history.append(draft);
    const int n = draft.size();
    const int at = step%19 == 0 ? 0 : step%23 == 0 ? n : random.bounded(n+1);
    const int removed = qMin(n-at, step%127 == 0 ? 281 : random.bounded(5));
    const QString patch = step%109 == 0 ? QStringLiteral("aa\n🌱").repeated(47)
                                        : patches.at(random.bounded(int(patches.size())));
    draft.splice(at, removed, patch, step%4 != 0);
    draft.range(at, int(patch.size()));
    const int first = random.bounded(draft.size()+1);
    draft.range(first, random.bounded(draft.size()-first+1));
    if (step%61 == 0) draft.verify();
  }
  history.append(draft);
  // Undo through the saved roots, edit a branch, then revisit the old redo
  // chain. Both the original offsets and the inserted payloads must survive.
  for (int i = int(history.size())-1; i >= 0; --i) {
    draft = history.at(i);
    draft.verify();
    draft.splice(0, draft.size()/2, QStringLiteral("branch"), true);
    draft.verify();
    draft.runs.clear();
    check(draft.runs.isEmpty() && !draft.runs.text(0, 1), "clear discards inserted pieces");
  }
  for (const auto &snapshot : std::as_const(history)) snapshot.verify();
}

// The indexed predecessor/successor result must agree with enumerating
// all surviving source ranges. A caret inside an original run has no gap.
static void verifyGaps(const SourceFormat::OriginRuns &runs, int originalLength) {
  int x = 0, y = 0;
  auto gap = [&](int nextX, int nextY) {
    for (int at = y; at <= nextY; ++at) {
      const auto g = runs.gapAt(at, originalLength);
      check(g && g->before == x && g->removed == nextX-x && g->start == y &&
            g->length == nextY-y, "indexed gap disagrees with surviving originals");
    }
  };
  for (const auto r : runs) {
    gap(r.original, r.start);
    for (int i = 1; i < r.length; ++i)
      check(!runs.gapAt(r.start+i, originalLength), "authored gap inside surviving original");
    x = r.original + r.length;
    y = r.start + r.length;
  }
  gap(originalLength, runs.covered());
}

static void inputDescriptions() {
  using Runs = SourceFormat::OriginRuns;
  Runs runs{{0,0,8}};
  runs.replace(2, 2, "x");
  runs.replace(3, 0, "yz");
  const auto current = runs.gapAt(3, 8);
  check(current && current->before == 2 && current->removed == 2 &&
        current->start == 2 && current->length == 3, "adjacent input is not a single gap");
  QChar markup[]{u'*',u'x',u'y',u'z',u'*'};
  const Runs::Writeback source{2,2,3,4,8,QString::fromRawData(markup, 5)};
  check(runs.describe(*current, 8, source) && !runs.description(*current) &&
        !runs.describe(*current, 8, source), "publishing a description did not revoke the old gap");
  const auto g = runs.gapAt(3, 8).value();
  markup[1] = u'!';
  const auto saved = runs;
  auto unchanged = [](const Runs &input, Runs::Gap gap) {
    const auto *d = input.description(gap);
    return d && d->source == "*xyz*" && d->first == 4 && d->last == 8 &&
           input.text(gap.start, gap.length) == "xyz";
  };
  check(!runs.gapAt(-1, 8) && !runs.gapAt(8+2, 8) &&
        !runs.describe(g, 3, source) &&
        !runs.describe(g, 8, {2,2,3,7,6,"invalid"}) &&
        !runs.describe(g, 8, {2,2,3,4,8,QChar(0xd800)}) &&
        !runs.describe(g, 8, {2,1,3,4,8,"wrong owner"}) &&
        unchanged(runs, g) && runs.containing(0).length == 2, "invalid description mutated a version");
  runs.replace(0, 0, "abc");
  auto shifted = runs.gapAt(5, 8);
  check(shifted && shifted->start == 5 && unchanged(runs, *shifted) && !runs.description(g),
        "independent prefix edit changed input ownership");
  for (int cut : {1, 2}) {
    auto left = saved, right = saved;
    left.replace(g.start+cut, 3-cut, 0);
    right.replace(g.start, cut, 0);
    check(!left.description(left.gapAt(g.start, 8).value()) &&
          !right.description(right.gapAt(g.start, 8).value()) &&
          !left.description(g) && !right.description(g) && unchanged(saved, g),
          "a clipped piece inherited the whole spelling");
  }
  runs = saved;
  runs.replace(g.start+1, 1, "y");
  check(!runs.description(g) && !runs.describe(g, 8, source) &&
        !runs.description(runs.gapAt(g.start, 8).value()) && unchanged(saved, g),
        "equal replacement reused the old description");
  runs = saved;
  runs.replace(g.start+g.length, 0, "!");
  check(!runs.description(g) && !runs.describe(g, 8, source) &&
        !runs.description(runs.gapAt(g.start, 8).value()),
        "stale description covered new text");
  runs = saved;
  runs.replace(g.start, g.length, 0);
  verifyGaps(runs, 8);
  runs.replace(0, runs.covered(), QString());
  verifyGaps(runs, 8);

  Runs mixed{{0,0,400}};
  for (int i = 0; i < 1000; ++i) mixed.replace(200, 0, "a");
  verifyGaps(mixed, 400);
  QRandomGenerator random(1171);
  for (int i = 0; i < 240; ++i) {
    const int at = random.bounded(mixed.covered()+1);
    const int erased = qMin(mixed.covered()-at, random.bounded(8));
    mixed.replace(at, erased, QString(random.bounded(6), u'b'));
    if (i%23 == 0) verifyGaps(mixed, 400);
  }
  verifyGaps(mixed, 400);
}

static void piecePages() {
  using SourceFormat::PieceText;
  auto verify = [](const PieceText &tree, const QString &flat) {
    QString visited;
    tree.visit([&](int at, int count) { visited += QStringView(tree.original()).sliced(at, count); },
               [&](const QString &input) { visited += input; });
    check(visited == flat && tree.size() == flat.size() && tree.ranges().covered() == tree.size() &&
          tree.text(0, tree.size()) == flat, "piece traversal and lookup match flat text");
    for (int at = 0; at < tree.size(); at += 127) {
      const int count = qMin(271, tree.size()-at);
      check(tree.text(at, count) == flat.mid(at, count), "lookup crosses page boundaries");
    }
  };
  // Repeatedly split leaves and inner pages, then remove just the new
  // pieces. Across a page seam the original neighbours must rejoin too.
  constexpr int n = 4097;
  const QString original(n, 'a');
  PieceText live(original);
  QString flat = original;
  for (int i = 0; i < n; ++i) {
    const QString patch(1, QChar('A'+i%26));
    check(live.replace(2*i, 0, patch), "split a source run");
    flat.insert(2*i, patch);
    if (i < 33 || i%257 == 0) verify(live, flat);
  }
  const auto snapshot = live;
  const auto interleaved = flat;
  auto it = live.ranges().begin();
  for (int i = 0; i < n; ++i) {
    check(live.replace(i, 1, {}), "erase one inserted piece");
    check(it != nullptr && (*it).start == 2*i+1 && (*it).original == i && (*it).length == 1,
          "iterator retains the pre-merge version");
    ++it;
  }
  check(!(it != nullptr) && live.ranges().intact(n), "coalesced source after page merges");
  verify(live, original);
  live = snapshot;
  while (!flat.isEmpty()) {
    const int count = qMin(513, int(flat.size()));
    const int start = (int(flat.size())-count)/2;
    check(live.replace(start, count, {}), "remove whole pages across a seam");
    flat.remove(start, count);
    verify(live, flat);
  }
  QChar borrowed[] = {u'\r', u'\n', u'x'};
  check(live.replace(0, 0, QString::fromRawData(borrowed, 3)), "rebuild empty root");
  borrowed[2] = u'y';
  check(live.replace(3, 0, QStringLiteral("🌱")), "append after empty root rebuild");
  check(!live.replace(1, 0, {}) && !live.replace(3, 1, {}) && !live.text(0, 1) &&
        !live.text(4, 1) && !live.text(-1, 1) && !live.text(0, 6), "reject split CRLF, surrogate and invalid bounds");
  verify(live, QStringLiteral("\r\nx🌱"));
  verify(snapshot, interleaved);
}

static void deferredEdits() {
  for (int depth : {0, 2, 50}) {
    QTextEdit view;
    view.setPlainText(QStringLiteral("same 行 🌱\n").repeated(3000) + "end");
    auto *doc = view.document();
    const auto original = doc->toPlainText();
    UndoHistory history;
    history.bind(doc);
    history.setLimits(depth, depth);
    auto baseline = history.deferredBaseline();
    const auto *mirror = history.beforeEdit().get();
    for (int i = 0; i < 180; ++i) {
      const int row = i%2 ? 2900 : i%83;
      QTextCursor c(doc->findBlockByNumber(row));
      c.insertText(QString::number(i));
      if (i == 67 || i == 125)
        c.insertBlock();
      if (i == 100 || i == 151) {
        c.movePosition(QTextCursor::EndOfBlock);
        c.deleteChar();
      }
      check(history.beforeEdit().get() == mirror, "undo depth must not force a mirror clone");
      if (i%43 == 0)
        check(baseline()->toPlainText() == original, "intermediate immutable baseline");
    }
    check(history.beforeEdit()->toPlainText() == doc->toPlainText(), "sparse mirror after splices");
    check(baseline()->toPlainText() == original, "deferred baseline after undo eviction");
    const auto retained = history.beforeEdit();
    const auto text = retained->toPlainText();
    QTextCursor(doc).insertText("new");
    check(retained->toPlainText() == text && history.beforeEdit() != retained &&
          baseline()->toPlainText() == original, "external mirror reader remains immutable");
  }
}

static void closedListHistory() {
  Rendering::ViewportControl<QTextEdit> view;
  view.setPlainText("outside\nparagraph\ntail");
  auto *doc = view.document();
  auto *outside = QTextCursor(doc->begin()).createList(QTextListFormat::ListDisc);
  UndoHistory history;
  history.bind(doc);
  auto baseline = history.deferredBaseline();
  const auto *mirror = history.beforeEdit().get();
  const auto original = doc->toPlainText();
  auto edit = QTextCursor(doc->findBlockByNumber(1));
  edit.movePosition(QTextCursor::EndOfBlock);
  edit.beginEditBlock();
  edit.insertText(" leading");
  edit.insertBlock();
  auto numbered = QTextListFormat();
  numbered.setStyle(QTextListFormat::ListDecimal);
  numbered.setNumberSuffix(")");
  edit.createList(numbered);
  edit.insertText("one");
  edit.insertBlock();
  QTextCharFormat strong;
  strong.setFontWeight(QFont::Bold);
  edit.insertText("two", strong);
  edit.insertBlock(QTextBlockFormat(), QTextCharFormat());
  edit.createList(QTextListFormat::ListDisc);
  auto task = edit.blockFormat();
  task.setMarker(QTextBlockFormat::MarkerType::Unchecked);
  edit.setBlockFormat(task);
  edit.insertText("task");
  edit.insertBlock(QTextBlockFormat(), QTextCharFormat());
  edit.insertText("final");
  edit.endEditBlock();
  const auto changed = doc->toPlainText();
  auto verify = [&](const QTextDocument *d) {
    const auto one = d->findBlockByNumber(2), two = one.next(), task = two.next();
    check(d->toPlainText() == changed && one.textList() && one.textList() == two.textList() &&
          one.textList()->count() == 2 && one.textList()->format().numberSuffix() == ")" &&
          d->find("two").charFormat().fontWeight() == QFont::Bold, "restore numbering and styled text");
    check(task.textList() && task.textList() != one.textList() && task.textList() != d->begin().textList() &&
          task.blockFormat().marker() == QTextBlockFormat::MarkerType::Unchecked &&
          !one.previous().textList() && !task.next().textList(), "preserve independent list and prose boundaries");
    check(!EditHistory::closedRun(one, 1) && !EditHistory::closedRun(two, 2) &&
          EditHistory::closedRun(one, 3), "reject partial lists at either end");
  };
  for (int i = 0; i < 2; ++i) {
    verify(doc);
    verify(mirror);
    check(history.beforeEdit().get() == mirror, "keep local history in the original mirror");
    check(history.step(&view, false), "undo local list creation");
    check(doc->toPlainText() == original && history.beforeEdit()->toPlainText() == original &&
          doc->begin().textList() == outside && !doc->begin().next().textList(), "preserve untouched list");
    check(history.step(&view, true), "redo local list creation");
  }
  verify(doc);
  check(history.beforeEdit().get() == mirror && baseline()->toPlainText() == original,
        "deferred baseline survives list undo and redo");
}

// A cell owns its opening marker. Further paragraph separators in
// that cell own the initial character formats of their respective rows.
static void frameHistory() {
  Rendering::ViewportControl<QTextEdit> view;
  auto *doc=view.document();
  auto fill=[](QTextDocument *target, const QString &label, int tag) {
    QTextCursor c(target);
    c.insertText("same");
    for (int i=0;i<2;++i) {
      auto *table=c.insertTable(2,2);
      auto cell=table->cellAt(1,0);
      auto style=cell.format().toTableCellFormat();
      style.setTopPadding(8+i);
      cell.setFormat(style);
      auto at=cell.firstCursorPosition();
      at.insertText("same");
      QTextCharFormat initial;
      initial.setProperty(QTextFormat::UserProperty+333,tag);
      at.insertBlock(QTextBlockFormat(),initial);
      QTextImageFormat image;
      image.setName("same.png");
      image.setProperty(QTextFormat::ImageAltText,label);
      at.insertImage(image);
      image.setName("formula.png");
      image.setProperty(FormulaMeta::Source,label+QString::number(i));
      at.insertImage(image);
      c.movePosition(QTextCursor::End);
      c.insertText("same");
    }
  };
  auto verify=[](QTextDocument *target,const QString &label,int tag) {
    const auto grids=Markdown::tables(target);
    check(grids.size()==2,"frame count after replay");
    for (int i=0;i<grids.size();++i) {
      const auto cell=grids[i]->cellAt(1,0);
      check(cell.format().toTableCellFormat().topPadding()==8+i,"cell marker format changed");
      auto b=cell.lastCursorPosition().block();
      check(b.charFormat().intProperty(QTextFormat::UserProperty+333)==tag,"inner initial format lost");
      auto c=QTextCursor(b);
      c.movePosition(QTextCursor::NextCharacter);
      check(c.charFormat().isImageFormat() && c.charFormat().stringProperty(QTextFormat::ImageAltText)==label,
            "image identity lost");
      c.movePosition(QTextCursor::NextCharacter);
      check(c.charFormat().stringProperty(FormulaMeta::Source)==label+QString::number(i),
            "formula payload lost");
    }
  };
  fill(doc,"original",11);
  QTextDocument replacement;
  fill(&replacement,"updated",22);
  verify(doc,"original",11);
  UndoHistory history;
  history.bind(doc);
  QTextCursor c(doc);
  c.beginEditBlock();
  c.select(QTextCursor::Document);
  c.insertFragment(QTextDocumentFragment(&replacement));
  c.endEditBlock();
  verify(doc,"updated",22);
  for(int pass=0;pass<2;++pass){
    check(history.step(&view,false),"cross-frame undo");
    verify(doc,"original",11);
    check(history.step(&view,true),"cross-frame redo");
    verify(doc,"updated",22);
  }
  // Resume a one-row state whose range starts inside the second cell
  // paragraph. Use the same capture and inverse as the live undo stack.
  auto stack=history.snapshot();
  stack.past.clear();
  const int row=Markdown::tables(doc).first()->cellAt(1,0).lastCursorPosition().blockNumber();
  using State=decltype(stack.past)::value_type;
  QTextDocument prior;
  fill(&prior,"prior",33);
  stack.past.append(State::capture(&prior,row,0,0,1,1));
  history.resume(&view,std::move(stack),false);
  check(history.step(&view,false),"inner paragraph undo");
  check(doc->findBlockByNumber(row).charFormat().intProperty(QTextFormat::UserProperty+333)==33,
        "restoring a later cell paragraph must set its own initial format");
  check(history.step(&view,true),"inner paragraph redo");
  verify(doc,"updated",22);
  // Restoring a row owns only vertical padding. Preserve property
  // presence (an absent pad differs from zero) and the live cell object.
  using Target=std::decay_t<decltype(State{}.geometry->target)>;
  auto table=Markdown::tables(doc).last();
  auto a=table->cellAt(1,0);
  auto fmt=a.format().toTableCellFormat();
  fmt.setBackground(Qt::yellow);
  a.setFormat(fmt);
  auto before=a.format();
  const Target where{table->firstCursorPosition().blockNumber(),1,2,2};
  const auto shape=State::shape(where,table,0,0);
  fmt.clearProperty(QTextFormat::TableCellTopPadding);
  fmt.setBottomPadding(0);
  a.setFormat(fmt);
  const auto inverse=State::shape(where,table,0,0);
  shape.restore(doc);
  check(a.format()==before,"row restore changed unrelated property order");
  inverse.restore(doc);
  check(!a.format().hasProperty(QTextFormat::TableCellTopPadding) &&
        a.format().hasProperty(QTextFormat::TableCellBottomPadding),"redo collapsed missing padding to zero");
  fmt.setBackground(Qt::blue);
  a.setFormat(fmt);
  shape.restore(doc);
  check(a.format().background().color()==Qt::blue && a.format().objectIndex()==before.objectIndex() &&
        a.format().toTableCellFormat().topPadding()==9 &&
        !a.format().hasProperty(QTextFormat::TableCellBottomPadding),"row undo replaced a later cell property");
  verify(doc,"updated",22);
}

// Compare every history endpoint to an independent full observation.
// Qt's object indices belong to one allocator. Record membership and
// table boundaries explicitly, including groups with identical styles.
namespace mixed_history {
using Properties = QMap<int,QVariant>;
using Image = QList<QPair<QString,Properties>>;
static Properties properties(QTextFormat f) {
  auto p = f.properties();
  p.remove(QTextFormat::ObjectIndex);
  return p;
}
static Image observe(QTextDocument *doc) {
  Image output;
  for (auto *t : Markdown::tables(doc)) {
    output.append({QString("table %1 %2 %3 %4").arg(t->firstPosition()).arg(t->lastPosition())
                   .arg(t->rows()).arg(t->columns()), properties(t->format())});
    for (int r = 0; r < t->rows(); ++r) for (int c = 0; c < t->columns(); ++c) {
      const auto cell = t->cellAt(r,c);
      output.append({QString("cell %1 %2 %3 %4 %5 %6").arg(cell.row()).arg(cell.column())
                     .arg(cell.rowSpan()).arg(cell.columnSpan()).arg(cell.firstPosition())
                     .arg(cell.lastPosition()), properties(cell.format())});
    }
  }
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    output.append({QString("row %1 ").arg(b.blockNumber()) + b.text(), properties(b.blockFormat())});
    output.append({"initial", properties(QTextCursor(b).blockCharFormat())});
    if (auto *list = b.textList())
      output.append({QString("list %1 %2").arg(list->item(0).blockNumber()).arg(list->count()),
                     properties(list->format())});
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto run = it.fragment();
      const auto attrs = properties(run.charFormat());
      for (const auto unit : run.text()) output.append({QString(unit),attrs});
    }
  }
  return output;
}
static void exercise() {
  Rendering::ViewportControl<QTextEdit> view;
  auto *doc = view.document();
  const auto md = QStringLiteral(
    "# Heading\n\n> same **bold** [site](https://example.org)\n\n"
    "- [x] task $x+y$\n    - child\n- same\n\n"
    "| Title | Value |\n|:---|---:|\n| $a+b$ | ![alt](image.png) |\n\n"
    "~~~cpp\nint x;\n~~~\n\n---\n\n<ruby>木<rt>き</rt></ruby>\n\n"
    "$$x^2$$\n\n| other | same |\n|---|---|\n| $p$ | end |\n\nlast");
  Formula::readMarkdown(doc,md,[](const QString &tex,bool display,double) {
    QTextImageFormat img;
    img.setName("same.png");
    img.setProperty(FormulaMeta::Source,tex);
    img.setProperty(FormulaMeta::Display,display);
    return img;
  }, {}, Formula::ReadMode::Metadata);
  doc->setUndoRedoEnabled(true);
  auto tables = Markdown::tables(doc);
  check(tables.size()==2 && doc->find("木").charFormat().hasProperty(Ruby::Reading),
        "mixed history fixture");
  const auto left = tables.first()->cellAt(1,0).firstCursorPosition();
  const auto right = tables.last()->cellAt(1,0).firstCursorPosition();
  UndoHistory history;
  history.bind(doc);
  QList<Image> checkpoints{observe(doc)};
  auto commit = [&] {
    const auto now = observe(doc);
    check(now!=checkpoints.last() && history.snapshot().past.size()==checkpoints.size(),
          "one history command per operation");
    check(observe(history.beforeEdit().get())==now, "history mirror matches live document");
    checkpoints.append(now);
  };
  {
    auto scope = history.projection({{left.blockNumber()},{right.blockNumber()}},view.textCursor(),true);
    for (auto c : {right,left}) {
      c.movePosition(QTextCursor::NextCharacter,QTextCursor::KeepAnchor);
      auto f = c.charFormat();
      check(FormulaMeta::isFormula(f), "formula metadata is present");
      f.setProperty(FormulaMeta::Source, f.stringProperty(FormulaMeta::Source)+"+1");
      c.setCharFormat(f);
    }
  }
  commit();
  auto typed = doc->find("child");
  typed.clearSelection();
  for (QChar ch : QStringLiteral("abc")) typed.insertText(QString(ch));
  commit();
  auto selection = doc->find("same");
  selection.setPosition(doc->find("last").selectionStart(),QTextCursor::KeepAnchor);
  selection.insertFragment(QTextDocumentFragment::fromHtml("<p><b>changed</b></p><p>again</p>"));
  commit();
  auto stack = history.snapshot();
  SessionCache::Writer writer;
  stack.park(writer);
  check(writer.seal(), "seal mixed history cache");
  history.resume(&view,std::move(stack),false);
  for (int direction : {-1,1,-1,1}) {
    const int last = int(checkpoints.size())-1;
    for (int i = direction<0 ? last : 0; i != (direction<0 ? 0 : last); i+=direction) {
      check(history.step(&view,direction>0), "mixed transfer");
      check(observe(doc)==checkpoints.at(i+direction) &&
            observe(history.beforeEdit().get())==checkpoints.at(i+direction), "mixed endpoint mismatch");
    }
  }
}
} // namespace mixed_history

static void sparseListHistory() {
  using View = Rendering::ViewportControl<QTextEdit>;
  View view;
  view.setPlainText("start\nsame\ngap\nsame\nsame\nsame\ntail");
  auto *doc = view.document();
  auto at = [&](int n) { return doc->findBlockByNumber(n); };
  auto *parent = QTextCursor(at(3)).createList(QTextListFormat::ListDecimal);
  auto *child = QTextCursor(at(4)).createList(QTextListFormat::ListDecimal);
  parent->add(at(5));
  check(parent != child, "distinct nested owners");
  UndoHistory h;
  h.bind(doc);
  const auto original = doc->toPlainText();
  {
    auto session = h.projection({{1,1,2}, {3,3,1}},view.textCursor(),true);
    auto last = QTextCursor(at(3));
    last.setPosition(at(5).position()+4,QTextCursor::KeepAnchor);
    last.insertText("new");
    last.setBlockFormat(QTextBlockFormat());
    auto first = QTextCursor(at(1));
    first.createList(QTextListFormat::ListDisc);
    first.insertBlock();
    first.insertText("new");
  }
  const auto changed = doc->toPlainText();
  for (int pass=0;pass<3;++pass) {
    check(h.step(&view,false) && doc->toPlainText()==original && !at(1).textList() &&
          at(3).textList() && at(3).textList()==at(5).textList() && at(4).textList() &&
          at(3).textList()!=at(4).textList() && at(2).text()=="gap", "sparse list undo");
    check(h.step(&view,true) && doc->toPlainText()==changed && at(1).textList() &&
          at(1).textList()==at(2).textList() && !at(4).textList() && at(3).text()=="gap" &&
          h.beforeEdit()->toPlainText()==changed, "sparse list redo");
  }
  // A one-row replacement can change role in either direction. Neither
  // fragment may inherit its old or new list from the other fragment.
  view.setPlainText("one\ngap\ntwo");
  QTextCursor(at(2)).createList(QTextListFormat::ListDecimal);
  h.bind(doc);
  {
    auto session = h.projection({{0},{2}},view.textCursor(),true);
    at(2).textList()->remove(at(2));
    QTextCursor(at(0)).createList(QTextListFormat::ListDisc);
  }
  check(h.step(&view,false) && !at(0).textList() && at(2).textList(), "singleton membership undo");
  check(h.step(&view,true) && at(0).textList() && !at(2).textList(), "singleton membership redo");
  // A self-contained image in a borrowed list survives both directions.
  // Two equal replacement characters can carry different formats.
  view.setPlainText("outside\nleft\nkeep\nright");
  auto *owner=QTextCursor(at(0)).createList(QTextListFormat::ListDisc);
  for (int row=1;row<4;++row) owner->add(at(row));
  auto image=[&](int row,int width) {
    QTextImageFormat f;
    f.setName("same.png");
    f.setWidth(width);
    QTextCursor(at(row)).insertImage(f);
  };
  image(1,40);
  h.bind(doc);
  {
    auto session=h.projection({{1},{3}},view.textCursor(),true);
    image(3,80);
    QTextCursor(at(1)).deleteChar();
  }
  check(h.step(&view,false) && at(1).begin().fragment().charFormat().toImageFormat().width()==40 &&
        at(3).text()=="right" && owner->count()==4, "restore object into borrowed list");
  check(h.step(&view,true) && at(3).begin().fragment().charFormat().toImageFormat().width()==80 &&
        at(1).text()=="left" && owner->count()==4, "redo object in borrowed list");
  // A detached stack must not consume its head if only the second
  // fragment has since lost the partial list that it needs to borrow.
  view.setPlainText("first\ngap\nsecond\nthird");
  auto *shared = QTextCursor(at(2)).createList(QTextListFormat::ListDisc);
  shared->add(at(3));
  h.bind(doc);
  {
    auto session = h.projection({{0},{2}},view.textCursor(),true);
    QTextCursor(at(2)).insertText("x");
    QTextCursor(at(0)).insertText("x");
  }
  const auto stack=h.snapshot();
  const auto current=doc->toPlainText();
  view.setPlainText(current);
  h.bind(doc);
  h.resume(&view,stack,false);
  check(!h.step(&view,false) && h.canUndo() && !h.canRedo() &&
        doc->toPlainText()==current && h.beforeEdit()->toPlainText()==current, "atomic sibling rejection");
  h.bind(doc);
  auto cursor=QTextCursor(at(1));
  for (QChar c : QStringLiteral("abcdef")) cursor.insertText(QString(c));
  const auto typed=doc->toPlainText();
  check(h.snapshot().past.size()==1 && h.step(&view,false) && doc->toPlainText()==current,
        "coalesced typing recovers the first endpoint");
  check(h.step(&view,true) && doc->toPlainText()==typed && h.step(&view,false),
        "coalesced redo uses the last endpoint");
  QTextCursor(at(0)).insertText("branch");
  check(!h.canRedo(),"discard redo on branch");
}

static void listHistory() {
  Rendering::ViewportControl<QTextEdit> view;
  auto *doc = view.document();
  QTextCursor cursor(doc);
  cursor.insertText("opening");
  cursor.insertBlock();
  auto *group = cursor.createList(QTextListFormat::ListDecimal);
  cursor.insertText("first");
  cursor.insertBlock();
  cursor.insertText("xy");
  QTextCharFormat strong;
  strong.setFontWeight(QFont::Bold);
  cursor.insertText("紅葉", strong);
  cursor.insertBlock();
  cursor.insertText("third");
  const auto original = doc->toPlainText();
  const auto middle = group->item(1);
  const auto position = middle.position()+2;
  UndoHistory history;
  history.bind(doc);
  auto baseline = history.deferredBaseline();
  auto verify = [](const QTextDocument *d, int count, int styledItem) {
    auto *list = d->findBlockByNumber(1).textList();
    check(list && list->count() == count && list->format().style() == QTextListFormat::ListDecimal,
          "list identity and numbering");
    for (int i = 0; i < count; ++i)
      check(list->item(i).blockNumber() == i+1, "contiguous siblings");
    auto styled = d->find("紅葉");
    check(!styled.isNull() && styled.block() == list->item(styledItem) &&
          styled.charFormat().fontWeight() == QFont::Bold, "list run formatting");
  };
  cursor.setPosition(position);
  cursor.insertBlock();
  const auto split = doc->toPlainText();
  verify(doc, 4, 2);
  verify(history.beforeEdit().get(), 4, 2);
  check(baseline()->toPlainText() == original, "baseline before split");
  verify(baseline().get(), 3, 1);
  check(history.step(&view, false) && doc->toPlainText() == original, "undo split");
  verify(doc, 3, 1);
  check(history.step(&view, true) && doc->toPlainText() == split, "redo split");
  verify(doc, 4, 2);
  cursor.setPosition(position+1);
  cursor.deletePreviousChar();
  check(doc->toPlainText() == original, "join list items");
  verify(doc, 3, 1);
  check(history.step(&view, false) && doc->toPlainText() == split, "undo join");
  verify(doc, 4, 2);
  check(history.step(&view, true) && doc->toPlainText() == original, "redo join");
  verify(doc, 3, 1);
}
int run(int argc, char **argv) {
  QTemporaryDir root;
  qputenv("XDG_CONFIG_HOME", root.path().toUtf8());
  qputenv("XDG_DATA_HOME", root.path().toUtf8());
  QApplication app(argc, argv);
  sourceSplices();
  originSplices();
  insertedOrigins();
  inputDescriptions();
  piecePages();
  deferredEdits();
  closedListHistory();
  sparseListHistory();
  mixed_history::exercise();
  listHistory();
  frameHistory();
  preferences().setValue("undoLimit", 3);
  preferences().setValue("redoLimit", 2);
  preferences().setValue("zoom", 6);
  preferences().setValue("fontSize", 11);
  dataDirectory() = root.path();
  NotebookWindow window(root.path());
  check(window.start(), "startup");
  window.show();
  app.processEvents();
  auto *p = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  Editor *editor = nullptr;
  for (auto *widget : window.findChildren<QWidget *>())
    if ((editor = dynamic_cast<Editor *>(widget))) break;
  check(editor && p, "editor");
  auto key = [&](Qt::Key k) {
    QTest::keyClick(p, k, Qt::ControlModifier);
    app.processEvents();
  };
  // A display-only caret after a fence is not an authored paragraph.
  // Capture the roles of the neighbouring rows as well as the text:
  // duplicate empty rules or a second copy of a code row are observable.
  auto roles=[](QTextDocument *d) {
    QStringList result;
    for (auto b=d->begin();b.isValid();b=b.next()) {
      if (Markdown::code(b)) result << "C:"+b.text();
      else if (Markdown::horizontalRule(b)) result << "R";
      else if (QTextCursor(b).currentTable()) result << "T:"+b.text();
      else if (!b.text().isEmpty()) result << "P:"+b.text();
    }
    return result;
  };
  const auto marker=QString(3,QChar(96));
  for (const auto &tail:QStringList{"---","~~~cpp\nneighbor\n~~~","<!--hidden-->\n\n~~~cpp\nneighbor\n~~~",
                                    "|A|B|\n|---|---|\n|&#65;|**b**|",""}) {
    const auto raw="a\n\n\n"+tail;
    editor->loadFile(raw,{});
    p->history.setLimits(32,32);
    p->setFocus();
    p->setTextCursor(QTextCursor(p->document()->begin().next()));
    auto verify=[&] {
      const auto saved=editor->currentMarkdown();
      QTextDocument cold;
      cold.setLayoutEnabled(false);
      Markdown::read(&cold,saved);
      check(roles(p->document())==roles(&cold),"fence endpoint changed adjacent structure");
      check(tail.isEmpty() || saved.endsWith(tail),"fence replay rewrote a retained suffix");
      return saved;
    };
    for (int i=0;i<2;++i) {
      QTest::keyClicks(p,marker);
      QTest::keyClicks(p,i ? "Y" : "X");
      if (tail.isEmpty()) verify();
      if (tail.startsWith("<") || tail.startsWith("~")) key(Qt::Key_Return);
      else {
        QTest::keyClick(p,Qt::Key_Return);
        QTest::keyClicks(p,marker);
      }
      app.processEvents();
    }
    QTest::keyClicks(p,"P");
    const auto written=verify();
    int steps=0;
    while (steps<32 && editor->stepHistory(false)) {
      ++steps;
      app.processEvents();
      verify();
    }
    check(steps && editor->currentMarkdown()==raw,"undo lost the starting fence version");
    while (steps--) {
      check(editor->stepHistory(true),"missing inverse endpoint");
      app.processEvents();
      verify();
    }
    check(editor->currentMarkdown()==written,"redo lost the authored fence version");
  }
  editor->loadFile("a\n\n\n[lab]: link.md\n\n[Ab][lab]",{});
  p->setTextCursor(QTextCursor(p->document()->begin().next()));
  QTest::keyClicks(p,marker+"X");
  QTest::keyClick(p,Qt::Key_Return);
  QTest::keyClicks(p,marker+"m");
  QTest::keyClick(p,Qt::Key_Return);
  QTest::keyClicks(p,"z");
  app.processEvents();
  const auto split=editor->currentMarkdown();
  check(split.contains("[lab]: link.md"),"paragraph split removed the adjacent hidden definition");
  editor->loadFile(split,{});
  check(p->document()->find("Ab").charFormat().anchorHref()=="link.md",
        "split link lost its target");
  p->history.setLimits(3,2);
  editor->load("", "");
  auto append = [](auto *page, const QString &s) {
    auto c = page->textCursor();
    c.movePosition(QTextCursor::End);
    c.beginEditBlock();
    c.insertText(s);
    QTextCharFormat bold;
    bold.setFontWeight(QFont::Bold);
    c.insertText(s, bold);
    c.endEditBlock();
    page->setTextCursor(c);
  };
  for (const auto &s : {"a", "b", "c", "d", "e"})
    append(p, s);
  key(Qt::Key_Z);
  check(p->toPlainText()=="aabbccdd", "one atomic command");
  window.resize(920, 630);
  app.processEvents();
  p->reflowLayout();
  key(Qt::Key_Z);
  key(Qt::Key_Z);
  key(Qt::Key_Z);
  check(p->toPlainText()=="aabb" && !p->history.canUndo(), "bounded undo");
  key(Qt::Key_Y);
  key(Qt::Key_Y);
  key(Qt::Key_Y);
  check(p->toPlainText()=="aabbccdd" && !p->history.canRedo(), "bounded redo");
  key(Qt::Key_Z);
  append(p, "x");
  key(Qt::Key_Y);
  check(p->toPlainText()=="aabbccxx", "branch invalidates redo");
  auto deleteLines = [&](auto *view) {
    view->setPlainText("first\nsecond\nthird\nlast");
    auto selection = view->document()->find("second");
    selection.setPosition(view->document()->find("last").selectionStart(), QTextCursor::KeepAnchor);
    view->setTextCursor(selection);
    QTest::keyClick(view, Qt::Key_K, Qt::ControlModifier | Qt::ShiftModifier);
    check(view->toPlainText() == "first\nlast", "delete only touched lines");
    QTest::keyClick(view, Qt::Key_Z, Qt::ControlModifier);
    check(view->toPlainText() == "first\nsecond\nthird\nlast" && !view->textCursor().hasSelection(),
          "undo line deletion restores text without selecting it");
    view->moveCursor(QTextCursor::End);
    QTest::keyClick(view, Qt::Key_K, Qt::ControlModifier | Qt::ShiftModifier);
    check(view->toPlainText() == "first\nsecond\nthird", "delete last line");
  };
  deleteLines(p);
  editor->showSource(true);
  deleteLines(window.findChild<QMarkdownTextEdit *>());
  editor->showSource(false);
  editor->load("first\n\nsecond\n\nthird", "");
  key(Qt::Key_Z);
  check(!p->history.canUndo(), "no history across entries");
  const auto before = p->toPlainText();
  QTextCursor c(p->document()->findBlockByNumber(1));
  c.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
  p->setTextCursor(c);
  QTest::keyClick(p, Qt::Key_Up, Qt::AltModifier);
  check(p->toPlainText().startsWith("second"), "line moved");
  key(Qt::Key_Z);
  check(p->toPlainText()==before && !p->textCursor().hasSelection(),
        "undo line move without selection");
  key(Qt::Key_Y);
  check(p->toPlainText().startsWith("second") && !p->textCursor().hasSelection(),
        "redo line move without selection");
  editor->load("leftRIGHTend", "");
  auto typedSelection = p->document()->find("RIGHT");
  p->setTextCursor(typedSelection);
  QTest::keyClicks(p, "x");
  check(p->toPlainText() == "leftxend", "replace selection");
  key(Qt::Key_Z);
  check(p->toPlainText() == "leftRIGHTend" && !p->textCursor().hasSelection(),
        "undo replacement without selecting restored text");
  editor->load("head\n\none **bold**\ntwo\nthree\n\nend", "");
  const auto originalLines = Markdown::write(p->document(), true);
  auto span = p->document()->find("one");
  span.setPosition(p->document()->find("three").selectionEnd(), QTextCursor::KeepAnchor);
  p->setTextCursor(span);
  QApplication::clipboard()->setText("甲\n乙\n丙\n丁");
  key(Qt::Key_V);
  const auto pasted = p->toPlainText();
  check(pasted=="head\n甲\n乙\n丙\n丁\nend", "replace across paragraphs");
  QTest::keyClick(p, Qt::Key_Return);
  QTest::keyClick(p, Qt::Key_Return);
  app.processEvents();
  check(p->toPlainText()=="head\n甲\n乙\n丙\n丁\n\n\nend", "two empty paragraphs");
  key(Qt::Key_Z);
  key(Qt::Key_Z);
  check(p->toPlainText()==pasted, "undo consecutive splits");
  key(Qt::Key_Z);
  check(Markdown::write(p->document(), true)==originalLines &&
        p->document()->find("bold").charFormat().fontWeight()>=QFont::Bold,
        "undo range restores emphasis and hard breaks");
  key(Qt::Key_Y);
  key(Qt::Key_Y);
  check(p->toPlainText()=="head\n甲\n乙\n丙\n丁\n\nend", "redo paste and empty tail");
  QTest::keyClick(p, Qt::Key_Backspace);
  app.processEvents();
  check(p->toPlainText()==pasted, "merge empty paragraph");
  key(Qt::Key_Z);
  check(p->toPlainText()=="head\n甲\n乙\n丙\n丁\n\nend", "undo merge restores empty paragraph");
  editor->load("- item1\n- item2\n\n|col|b|\n|---|---|\n|a|$x^2$|\n", "");
  const auto initial = p->toPlainText();
  auto *table = Markdown::tables(p->document()).first();
  auto cell = table->cellAt(1,0);
  auto f = cell.format();
  f.setBackground(Qt::yellow);
  cell.setFormat(f);
  key(Qt::Key_Z);
  table = Markdown::tables(p->document()).first();
  check(table->cellAt(1,0).format().background().color()!=Qt::yellow &&
        p->document()->begin().textList() && p->toPlainText()==initial,
        "undo cell style keeps list and table");
  key(Qt::Key_Y);
  table = Markdown::tables(p->document()).first();
  check(table->cellAt(1,0).format().background().color()==Qt::yellow,
        "redo cell style");
  p->setTextCursor(table->cellAt(1,0).lastCursorPosition());
  QTest::keyClicks(p, "2");
  key(Qt::Key_Z);
  check(p->toPlainText()==initial && Markdown::tables(p->document()).first()->rows()==2,
        "undo local cell typing");
  editor->load("source", "");
  QToolButton *mode = nullptr;
  for (auto *b : window.findChildren<QToolButton *>())
    if (b->toolTip()=="源码" && b->isCheckable()) mode=b;
  check(mode, "mode");
  mode->click();
  app.processEvents();
  auto *source=editor->findChild<QMarkdownTextEdit *>();
  const auto original=source->toPlainText();
  for (const auto &s : {"a","b","c","d"})
    append(source,s);
  auto menuHistory = [&](const QString &name) {
    for (auto *action : window.findChildren<QAction *>())
      if (action->text() == name && action->isEnabled()) {
        action->trigger();
        return;
      }
    check(false, "enabled source history action");
  };
  const auto hiddenBody = p->toPlainText();
  check(window.findChild<QToolBar *>("standardToolbar")->isEnabled(),
        "source clipboard and undo toolbar enabled");
  menuHistory("撤销");
  check(source->toPlainText() == original + "aabbcc" && p->toPlainText() == hiddenBody,
        "menu undo targets source only");
  menuHistory("重做");
  check(source->toPlainText() == original + "aabbccdd", "source menu redo");
  for (int i=0;i<4;++i)
    QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier);
  check(source->toPlainText()==original+"aa","source undo limit");
  for (int i=0;i<3;++i)
    QTest::keyClick(source,Qt::Key_Y,Qt::ControlModifier);
  check(source->toPlainText()==original+"aabbcc","source redo limit");
  for (auto *action : window.findChildren<QAction *>())
    if (action->text()=="Markdown" && action->isCheckable()) {
      action->trigger();
      check(source->toPlainText()==original+"aabbcc","Markdown option retains source edits");
      action->trigger();
      break;
    }
  mode->click();app.processEvents();
  check(p->toPlainText().contains("aabbcc"), "source edits rendered");
  mode->click();app.processEvents();
  QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier);
  check(source->toPlainText()==original+"aabb","source undo after visiting body");
  QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier|Qt::ShiftModifier);
  check(source->toPlainText()==original+"aabbcc","source redo after visiting body");
  mode->click();app.processEvents();
  key(Qt::Key_Z);
  check(p->toPlainText()=="source", "undo source session in body");
  key(Qt::Key_Y);
  check(p->toPlainText().contains("aabbcc"), "redo source session in body");
  append(p,"z");
  mode->click();app.processEvents();mode->click();app.processEvents();
  key(Qt::Key_Z);
  check(!p->toPlainText().endsWith("zz"),"view switch keeps undo");
  editor->load("seed", "");
  for (int i=0;i<300;++i) append(p,"x");
  app.processEvents();
  key(Qt::Key_Z);
  check(p->toPlainText()=="seed"+QString(598,'x'),"history survives Qt stack cleanup");
  key(Qt::Key_Y);
  check(p->toPlainText()=="seed"+QString(600,'x'),"redo after cleanup");
  mode->click();app.processEvents();
  append(source,"old");
  editor->load("other entry","");
  QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier);
  check(source->toPlainText()=="other entry","source undo isolated after entry switch");
  source->selectAll();
  for(auto *a:window.findChildren<QAction*>())
    if(a->text()=="剪切"){a->trigger();break;}
  check(source->toPlainText().isEmpty()&&QApplication::clipboard()->text()=="other entry",
        "toolbar cut in source mode");
  QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier);
  mode->click();app.processEvents();
  check(p->toPlainText()=="other entry","new source rendered after cut and undo");
  Tree *tree = nullptr;
  Branch *branch = nullptr;
  for (auto *w : window.findChildren<QTreeWidget *>()) {
    if (auto *t = dynamic_cast<Tree *>(w)) tree = t;
    if (auto *b = dynamic_cast<Branch *>(w)) branch = b;
  }
  check(tree && branch, "entry widgets");
  auto *first = new Entry(tree->invisibleRootItem(), "First");
  auto *second = new Entry(tree->invisibleRootItem(), "Second");
  auto *child = new Entry(nullptr, "Child");
  branch->appendEntry(first, child);
  tree->setCurrentItem(first);
  append(p, "A");
  append(p, "B");
  key(Qt::Key_Z);
  branch->selectItem(child);
  check(!p->history.canUndo() && !p->history.canRedo(), "new child isolated");
  append(p, "C");
  tree->setCurrentItem(second);
  append(p, "D");
  tree->setCurrentItem(first);
  tree->setFocus();
  window.activateWindow();
  app.processEvents();
  check(p->toPlainText()=="AA" && p->history.canRedo(), "redo survives entry switch");
  QTest::keyClick(tree, Qt::Key_Y, Qt::ControlModifier);
  check(p->toPlainText()=="AABB", "redo while tree has focus");
  QTest::keyClick(tree, Qt::Key_Z, Qt::ControlModifier);
  check(p->toPlainText()=="AA", "undo while tree has focus");
  branch->selectItem(child);
  key(Qt::Key_Z);
  check(p->toPlainText().isEmpty(), "child history restored");
  check(p->history.canRedo(), "redo after clearing child");
  tree->itemClicked(first, 0);
  check(child->data(0, Body).toString().isEmpty(),"empty child saves zero characters");
  check(!branch->current() && p->toPlainText()=="AA", "click parent detaches child");
  branch->selectItem(child);
  check(p->history.canRedo(), "child redo restored");
  check(p->document()->isEmpty(), "empty child reopens empty");
  key(Qt::Key_Y);
  check(p->toPlainText()=="CC", "reselect same child after parent click");
  mode->click();
  const auto childBefore = source->toPlainText();
  append(source,"q");
  const auto childSource = source->toPlainText();
  tree->setCurrentItem(second);
  check(source->toPlainText().count("D")==2 && !source->toPlainText().contains("q"),
        "second entry in source");
  tree->setCurrentItem(first);
  branch->selectItem(child);
  QTest::keyClick(source,Qt::Key_Z,Qt::ControlModifier);
  check(source->toPlainText()==childBefore, "source history follows child");
  QTest::keyClick(source,Qt::Key_Y,Qt::ControlModifier);
  check(source->toPlainText()==childSource, "source redo follows child");
  mode->click();
  tree->setCurrentItem(second);
  key(Qt::Key_Z);
  check(p->toPlainText().isEmpty(), "body history survives switch in source");
  key(Qt::Key_Y);
  QDialog other;
  other.show();
  other.activateWindow();
  app.processEvents();
  other.close();
  window.activateWindow();
  p->setFocus();
  app.processEvents();
  key(Qt::Key_Z);
  check(p->toPlainText().isEmpty(), "undo after window deactivation");
  mode->click();
  append(source, "new");
  mode->click();
  check(!p->history.canRedo() && p->toPlainText().contains("newnew"),
        "source edit invalidates abandoned body redo");
  mode->click();
  QTest::keyClick(source, Qt::Key_Z, Qt::ControlModifier);
  mode->click();
  append(p, "fork");
  mode->click();
  QTest::keyClick(source, Qt::Key_Y, Qt::ControlModifier);
  check(source->toPlainText().contains("fork") && !source->toPlainText().contains("newnew"),
        "body edit invalidates abandoned source redo");
  mode->click();
  auto *objects = new Entry(tree->invisibleRootItem(), "Objects");
  objects->setData(0,Body,"|left|right|\n|---|---|\n|cell|$x$|\n");
  tree->setCurrentItem(objects);
  auto *grid = Markdown::tables(p->document()).first();
  p->setTextCursor(grid->cellAt(1,1).firstCursorPosition());
  passAndOpenFormula(p,Qt::Key_Right);
  auto *input = p->findChild<QPlainTextEdit *>("formulaSource");
  check(input->isVisible(), "edit formula in cell");
  input->setPlainText("x+1");
  objects->setText(0,"Renamed");
  tree->setCurrentItem(first);
  tree->setCurrentItem(objects);
  auto cellFormula = [&] {
    auto tables = Markdown::tables(p->document());
    check(tables.size()==1 && tables.first()->columns()==2 &&
          tables.first()->rows()==2 && p->toPlainText().contains("cell"), "table survives switch");
    auto cursor = tables.first()->cellAt(1,1).firstCursorPosition();
    cursor.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
    return cursor.charFormat().stringProperty(FormulaMeta::Source);
  };
  check(cellFormula()=="x+1","entry switch commits formula");
  key(Qt::Key_Z);
  check(cellFormula()=="x","undo after rename and switch");
  tree->setCurrentItem(second);
  tree->setCurrentItem(objects);
  key(Qt::Key_Y);
  check(cellFormula()=="x+1","redo formula after switch");

  // Simulate a renderer outage with an unwritable fallback asset directory.
  tree->setCurrentItem(first);
  branch->selectItem(child);
  p->moveCursor(QTextCursor::End);
  QTest::keyClicks(p, "$v");
  check(input->isVisible(), "new draft before renderer outage");
  // Native and windowed CTest processes share the Windows formula cache.
  const QString draft = "v+1234567" + QString::number(QCoreApplication::applicationPid());
  input->setPlainText(draft);
  const QString cacheKey = "I\n" + draft;
  Formula::rememberSvg(cacheKey, {});
  const auto blocked = Formula::cachePath("formula-m-" + Formula::formulaId(draft, false) + ".png");
  check(QDir().mkdir(blocked), "block fallback cache file");
  editor->flushContent();
  check(!input->isVisible() && !editor->hasPendingEdits(), "TeX committed without an image file");
  mode->click();
  check(mode->isChecked() && source->isVisible() && source->toPlainText().contains("$" + draft + "$"),
        "renderer outage preserves source mode and TeX");
  mode->click();
  editor->fileActions().save->trigger();
  app.processEvents();
  const auto file = child->data(0, EntryFile).toString();
  QByteArray bytes;
  check(!file.isEmpty() && MdStore::readBytes(root.filePath(file), bytes) &&
        bytes.contains(("$" + draft + "$").toUtf8()) && !bytes.contains("guidance-formula:") &&
        !bytes.contains(QString(QChar::ObjectReplacementCharacter).toUtf8()),
        "child file contains literal TeX and no display placeholder");
  tree->setCurrentItem(second);
  check(tree->currentItem()==second && child->data(0,Body).toString().contains(draft),
        "renderer outage permits navigation without losing the child");
  {
    // Read the saved bytes into a new document with no history or rich companion.
    Editor reopened;
    reopened.show();
    reopened.loadFile(QString::fromUtf8(bytes), {});
    auto *body = dynamic_cast<WritingPage *>(reopened.findChild<QTextEdit *>());
    check(body, "reopened formula page");
    auto end = QTextCursor(body->document());
    end.movePosition(QTextCursor::End);
    reopened.setEditingCursor(end);
    passAndOpenFormula(body, Qt::Key_Left);
    auto *again = body->findChild<QPlainTextEdit *>("formulaSource");
    check(again && again->isVisible() && again->toPlainText() == draft, "re-edit TeX from disk without renderer");
    const auto revised = draft + "+2";
    Formula::rememberSvg(Formula::renderKey(revised, false), {});
    again->setPlainText(revised);
    QTest::keyClick(again, Qt::Key_Return, Qt::ControlModifier);
    check(!again->isVisible() && reopened.currentMarkdown().contains("$" + revised + "$"),
          "reopened TeX remains editable during outage");
    Formula::formulaSvgCache().remove(Formula::renderKey(revised, false));
  }
  check(QDir().rmdir(blocked), "unblock fallback");
  Formula::formulaSvgCache().remove(cacheKey);
  auto removeCurrent = [&](QTreeWidget *view) {
    view->setFocus();
    for (auto *action : view->actions()) {
      if (action->text() != (view == tree ? "删除图鉴" : "删除词条"))
        continue;
      QTimer::singleShot(0, [view, tree] {
        auto *box = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
        check(box, "delete confirmation");
        if (view == tree)
          QTimer::singleShot(0, [] {
            auto *second = qobject_cast<QMessageBox *>(QApplication::activeModalWidget());
            check(second && second->windowTitle()=="再次确认删除", "owner also removes branch");
            second->button(QMessageBox::Yes)->click();
          });
        box->button(QMessageBox::Yes)->click();
      });
      action->trigger();
      app.processEvents();
      return;
    }
    check(false,"delete action");
  };
  tree->setCurrentItem(first);
  branch->selectItem(child);
  removeCurrent(branch);
  check(branch->entries(first).isEmpty() && !p->toPlainText().contains(draft),
        "deleted child detaches its history");
  auto *replacement = new Entry(nullptr, "Child");
  branch->appendEntry(first, replacement);
  branch->selectItem(replacement);
  check(p->document()->isEmpty() && !p->history.canUndo() && !p->history.canRedo(),
        "same name after deletion has fresh history");
  append(p, "replacement");
  tree->setCurrentItem(first);
  removeCurrent(tree);
  tree->setCurrentItem(objects);
  key(Qt::Key_Z);
  check(cellFormula()=="x","deleting owner cannot corrupt surviving undo");
  key(Qt::Key_Y);
  check(cellFormula()=="x+1","surviving redo remains isolated");
  std::cerr << "ok\n";
  return 0;
}
} // namespace history_probe
