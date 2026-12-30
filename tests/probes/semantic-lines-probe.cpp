#include "editor/semanticlines.h"
#include <random>
#include <set>
#include <QStringList>

namespace semantic_lines_probe {
using Logical::SemanticLines;
static void check(bool ok, const char *what) {
  if (!ok) qFatal("semantic-lines: %s", what);
}

static void checkIndex(const SemanticLines &index, const QString &text) {
  const auto rows = text.split(u'\n');
  check(index.rows() == rows.size() && index.length() == text.size() &&
        index.position(index.rows()) == text.size() && index.text(0,index.rows()) == text, "snapshot");
  std::set<quint64> ids;
  int pos = 0, blank = -1;
  for (int i = 0; i < rows.size(); ++i) {
    check(index.id(i) && ids.insert(index.id(i)).second, "unique line IDs");
    check(index.position(i) == pos && index.line(i) == rows[i], "line slice");
    check(index.previousBlank(i) == blank && index.blank(i) == rows[i].trimmed().isEmpty(), "prior blank");
    if (index.blank(i)) blank = i;
    for (int j = 0; j <= rows[i].size(); ++j)
      check(index.rowAt(pos+j) == i, "UTF-16 position, including LF");
    pos += int(rows[i].size())+1;
  }
  check(index.previousBlank(index.rows()) == blank, "last blank");
  blank = index.rows();
  for (int i = index.rows(); i >= 0; --i) {
    if (i < rows.size() && rows[i].trimmed().isEmpty()) blank = i;
    check(index.nextBlank(i) == blank, "next blank");
  }
  for (int i = 0; i < index.rows(); ++i) {
    const int end = qMin(index.rows(), i+3);
    check(index.text(i,end) == rows.mid(i,end-i).join(u'\n') && index.text(i,i).isEmpty(), "row interval");
  }
}

// Independent sequential oracle for the top-level Markdown delimiters.
static void checkFences(const SemanticLines &index) {
  using Role = SemanticLines::Role;
  SemanticLines::Fence expected;
  auto marker = [&](int row, bool closing) {
    auto s = index.line(row);
    int spaces = 0;
    while (spaces < s.size() && s[spaces] == u' ') ++spaces;
    if (spaces > 3 || spaces == s.size()) return SemanticLines::Fence{};
    s = s.mid(spaces);
    const auto head = s.front();
    if (head != u'`' && head != u'~') return SemanticLines::Fence{};
    int n = 0;
    while (n < s.size() && s[n] == head) ++n;
    if (n < 3) return SemanticLines::Fence{};
    for (const auto ch : s.mid(n))
      if (closing ? (ch != u' ' && ch != u'\t') : (head == u'`' && ch == head))
        return SemanticLines::Fence{};
    return SemanticLines::Fence{row,head,n};
  };
  const auto all = index.fenceWindow(0, index.rows());
  check(all.rows.size() == index.rows() && all.visited == index.rows(), "complete fence window");
  for (int i = 0; i <= index.rows(); ++i) {
    const auto state = index.entryState(i);
    check(state.opener == expected.opener && state.width == expected.width && state.marker == expected.marker,
          "composed fence state");
    if (i % 5 == 0 || i == index.rows()) {
      const int end = qMin(i+5, index.rows());
      const auto part = index.fenceWindow(i, end);
      const auto next = index.entryState(end);
      check(part.entry.opener == expected.opener && part.entry.marker == expected.marker &&
            part.entry.width == expected.width && part.rows.size() == end-i && part.visited == end-i,
            "partial window entry or extent");
      check(part.exit.opener == next.opener && part.exit.width == next.width && part.exit.marker == next.marker,
            "window exit disagrees with the next entry");
      for (int n = i; n < end; ++n) {
        const auto &a = part.rows.at(n-i), &b = all.rows.at(n);
        check(a.role == b.role && a.opener == b.opener && a.id == b.id && a.owner == b.owner,
              "split window disagrees with uninterrupted scan");
      }
    }
    if (i == index.rows()) break;
    auto verify = [&](Role role, int opener) {
      const auto &r = all.rows.at(i);
      check(r.role == role && r.opener == opener && r.id == index.id(i) &&
            r.owner == (opener < 0 ? 0 : index.id(opener)), "row role and stable fence owner");
    };
    if (!expected.active()) {
      expected = marker(i,false);
      verify(expected.active() ? Role::Open : Role::Prose, expected.opener);
      if (!expected.active()) continue;
      int j = i+1;
      for (; j < index.rows(); ++j) {
        auto end = marker(j,true);
        if (end.marker == expected.marker && end.width >= expected.width) break;
      }
      check(index.nextClose(i+1, expected) == j, "matching fence width and delimiter");
    } else {
      const auto here = marker(i,true);
      const bool close = here.marker == expected.marker && here.width >= expected.width;
      verify(close ? Role::Close : Role::Code, expected.opener);
      if (close) expected = {};
    }
  }
}

static void checkDistantWindows() {
  using Role = SemanticLines::Role;
  SemanticLines lines;
  const QString wide(137, u'`');
  const QString opening = wide + "cpp\n", closing = wide + "\n";
  const QString body = QStringLiteral("重复行 🌱\n").repeated(50000);
  const QString original = "前言\n" + opening + body + closing + "尾";
  lines.reset(original);
  const auto tail = lines.id(lines.rows()-1), middle = lines.id(25000);
  const auto firstOwner = lines.id(1);
  auto checkRange = [&](bool closed) {
    const int limit = lines.rows()-int(closed);
    for (int row : {1, 25000, limit-1}) {
      const auto range = lines.fenceAt(row);
      check(range.first == 1 && range.end == limit && range.closed == closed &&
            range.owner == firstOwner && range.contains(row) && !range.contains(0) &&
            !range.contains(limit) && range.closer(row) == (closed && row == limit-1),
            "opening, payload and last row disagree on the fence range");
    }
    for (int row : {-1, 0, limit, lines.rows()})
      check(lines.fenceAt(row).first == -1 && !lines.fenceAt(row).owner,
            "prose or out-of-range row acquired a fence");
  };
  auto verify = [&](const QString &snapshot, int owner) {
    SemanticLines rebuilt;
    rebuilt.reset(snapshot);
    const int end = lines.rows();
    check(end == rebuilt.rows() && lines.id(end-1) == tail && lines.line(end-1) == u"尾",
          "distant row lost its identity");
    const auto window = lines.fenceWindow(end-3, end);
    const auto reference = rebuilt.fenceWindow(end-3, end);
    check(window.rows.size() == 3 && window.visited == 3 && window.prefixNodes < 512 &&
          window.entry.opener == reference.entry.opener && window.entry.width == reference.entry.width,
          "jump to the last three rows revisited the payload");
    for (int i = 0; i < 3; ++i) {
      const auto &r = window.rows.at(i), &other = reference.rows.at(i);
      check(r.role == other.role && r.opener == other.opener && r.id == lines.id(end-3+i) &&
            r.owner == (r.opener < 0 ? 0 : lines.id(r.opener)), "edited window differs from rebuild");
    }
    const auto &last = window.rows.last();
    check(last.opener == owner && last.id == tail && last.role == (owner < 0 ? Role::Prose : Role::Code),
          "opener or closer edit left stale tail content");
  };
  verify(original, -1);
  checkRange(true);
  const int close = lines.position(lines.rows()-2);
  check(lines.replace(close, closing.size(), {}), "delete distant closer");
  verify(QString(original).remove(close, closing.size()), 1);
  checkRange(false);
  check(lines.replace(close, 0, closing) && lines.id(1) == firstOwner, "restore distant closer");
  verify(original, -1);
  checkRange(true);
  const int start = lines.position(1);
  check(lines.replace(start, opening.size(), {}) && lines.id(24999) == middle, "delete opener");
  verify(QString(original).remove(start, opening.size()), lines.rows()-2);
  check(lines.replace(start, 0, opening) && lines.id(25000) == middle, "restore opener");
  verify(original, -1);
  check(lines.text(0, lines.rows()) == original, "restored original spelling");
  const auto empty = lines.fenceWindow(25000, 25000);
  check(empty.rows.isEmpty() && !empty.visited && empty.entry.opener == 1 &&
        empty.entry.width == wide.size() && empty.entry.marker == u'`', "empty interior window lost context");
  for (const auto &bad : {lines.fenceWindow(-1, 0), lines.fenceWindow(2, 1),
                         lines.fenceWindow(0, lines.rows()+1)})
    check(bad.rows.isEmpty() && !bad.visited && !bad.entry.active(), "invalid window was clamped");
  lines.reset("prefix ``` inline ```\n~~~cpp\n```\n~~~~\nafter ~~~ inline\nnext");
  for (int row : {0, 4, 5})
    check(!lines.fenceAt(row).owner, "inline delimiter changed another line");
  for (int row : {1, 2, 3}) {
    const auto range = lines.fenceAt(row);
    check(range.first == 1 && range.end == 4 && range.closed && range.owner == lines.id(1),
          "mixed markers or a wider closer changed the owner");
  }

  // Prefix cost must follow the tree depth even for many completed wide
  // fences. A fixed-size suffix alone cannot detect a scan of prior owners.
  const QString group = "text ``` inline\n```js\n~~~\n```\n~~~~\n~~~\n~~~~\n`````a\n````\n`````\n"
                        + opening + "payload\n" + closing;
  for (int copies : {8, 128, 2048}) {
    lines.reset(group.repeated(copies) + "尾");
    const int end = lines.rows();
    auto part = lines.fenceWindow(end-3, end);
    int levels = 1;
    for (int n = end; n > 1; n /= 2) ++levels;
    check(part.rows.size() == 3 && part.visited == 3 && part.prefixNodes <= 32*levels &&
          part.entry.opener == end-4 && part.entry.width == wide.size() &&
          part.rows[0].role == Role::Code && part.rows[1].role == Role::Close &&
          part.rows[0].owner == lines.id(end-4) && part.rows[1].owner == lines.id(end-4) &&
          part.rows[2].role == Role::Prose && !part.rows[2].owner, "dense mixed fence prefix cost");
  }

  // Vary every cutoff of the wide-fence summary in both directions.
  // A shorter bare marker, even one of the other kind, remains payload.
  QStringList mixed;
  for (int n = 0; n < 240; ++n) {
    const int width = 5 + (n * 73) % 151;
    const QChar mark = n % 2 ? u'~' : u'`';
    mixed << (QString(width, mark) + "lang") << QString(width-1, mark)
          << QString(width+2, n % 2 ? u'`' : u'~') << QString(width+n%3, mark);
  }
  lines.reset(mixed.join(u'\n'));
  checkFences(lines);
  const auto last = lines.id(lines.rows()-1);
  const int at = lines.position(4*83+3);
  const auto delimiter = mixed.at(4*83+3);
  check(lines.replace(at, delimiter.size(), "x"), "remove wide mixed closer");
  checkFences(lines);
  check(lines.replace(at, 1, delimiter) && lines.id(lines.rows()-1) == last,
        "undo wide mixed closer edit");
  checkFences(lines);

  // No intermediate query may prime the prefix. Exercise both payload-only
  // changes and actual changes to closing eligibility, including first-hit
  // widths that vary independently of the marker kind.
  for (const int count : {128, 8192}) {
    QString src;
    for (int i=0; i<count; ++i) {
      const QString delimiter(3+(7*i)%41, i%2 ? QChar(96) : QChar(126));
      src += delimiter+"cpp\n"+delimiter+"\n";
    }
    lines.reset(src+"end");
    const auto tail = lines.id(2*count);
    int height = 1;
    for (int n = lines.rows(); n>1; n/=2) ++height;
    for (const QString &language : {QStringLiteral("language"), QString(), QStringLiteral("cpp")}) {
      for (int i=0; i<count; ++i) {
        const int row = i*2, width = lines.line(row+1).size();
        check(lines.replace(lines.position(row)+width, lines.line(row).size()-width, language),
              "change fence field");
      }
      const auto suffix = lines.fenceWindow(2*count-1,2*count+1);
      check(suffix.prefixNodes <= 2*height+1 && suffix.entry.opener == 2*count-2 &&
            suffix.rows.front().role == Role::Close && suffix.rows.front().owner == lines.id(2*count-2) &&
            suffix.rows.back().role == Role::Prose && suffix.rows.back().id == tail &&
            !suffix.exit.active(), "cold exit disagrees with updated opener or revisits the prefix");
    }
  }

  // Flip every role by touching only the first line. A cold prefix must
  // not replay a whole run of openers after an odd/even change. Include
  // a width outside the common three- and four-character delimiters.
  for (const auto mark : {QChar(96), QChar(u'~')}) {
    const auto bar = QString(23, mark);
    lines.reset("head\n" + (bar + "\n").repeated(8192) + "tail");
    const int tailRow = lines.rows()-1;
    const auto id = lines.id(tailRow);
    for (int n=0; n<12; ++n) {
      const bool active = !(n%2);
      check(lines.replace(0,lines.line(0).size(),active ? bar : QStringLiteral("head")),
            "change opening parity");
      const auto tail = lines.fenceWindow(tailRow,tailRow+1);
      check(tail.entry.active()==active && tail.rows.front().id==id &&
            tail.entry.opener==(active ? tailRow-1 : -1) && tail.prefixNodes<=32*15,
            "cold prefix replayed an unchanged run or reused a stale owner");
    }
  }
}

int run(int, char **) {
  checkDistantWindows();
  SemanticLines index;
  checkIndex(index, {});
  for (const auto &s : QStringList{"\n", "\n\n", "a\n\nb", "\n  \n\t\n　\nlast\n", "𠮷野家\n\n同名\n同名"}) {
    index.reset(s);
    checkIndex(index,s);
  }
  QString owned = QStringLiteral("第一\n重复\n重复\n尾").toUpper();
  owned.detach();
  index.reset(owned);
  check(index.line(2).data() == owned.constData()+index.position(2), "share the owning snapshot");
  const auto first = index.id(0), second = index.id(1), third = index.id(2), last = index.id(3);
  owned[0] = u'变';
  check(index.line(0) == u"第一", "caller mutation detaches");
  check(index.replace(1,7,"一\n重复\n重复") && index.id(0) == first && index.id(1) == second &&
        index.id(2) == third && index.id(3) == last, "multiline no-op preserves IDs");
  check(index.replace(index.position(1),0,"重复\n") && index.id(2) == second && index.id(3) == third &&
        index.id(0) == first && index.id(4) == last && index.id(1) != second, "insert before duplicates");
  check(index.replace(index.position(1),3,{}) && index.id(1) == second && index.id(2) == third,
        "remove one duplicate");
  check(index.replace(2,0,"\n新") && index.id(0) == first && index.id(2) == second, "split at end");
  check(index.replace(2,2,{}) && index.id(0) == first && index.id(1) == second, "erase preceding LF");
  check(index.replace(2,4,"\n") && index.id(0) == first && index.id(1) == third && index.id(2) == last,
        "both boundary rows survive");
  checkIndex(index,"第一\n重复\n尾");
  QChar data[] = {u'A',u'\n',u'B'};
  index.reset(QString::fromRawData(data,3));
  data[0] = u'X';
  checkIndex(index,"A\nB");
  index.reset("𠮷a");
  const auto old = index.id(0);
  check(!index.replace(-1,1,{}) && !index.replace(1,0,"x") && !index.replace(0,1,{}) &&
        !index.replace(0,4,{}) && !index.replace(0,0,"\r") && index.id(0) == old,
        "invalid ranges leave the draft unchanged");
  checkIndex(index,"𠮷a");

  const QStringList tokens{"", "abc", "\t", "中文", " ", "  ", "```", "````", "`````cpp", "~~~",
      "~~~~swift", "  ~~~~~\t", "    ```", "\t~~~", "```bad`", " ``````  ", "~~~ x", "~~~``"};
  std::mt19937 rng(903);
  QString doc = tokens.join(u'\n');
  index.reset(doc);
  checkFences(index);
  for (int i = 0; i < 64; ++i) {
    QStringList sample;
    for (int n = 0; n < 96; ++n) sample.append(tokens.at(rng()%tokens.size()));
    index.reset(sample.join(u'\n'));
    checkFences(index);
  }
  index.reset(doc);
  for (int i = 0; i < 1600; ++i) {
    const int pos = int(rng()%(doc.size()+1));
    const int removed = qMin(int(doc.size())-pos, int(rng()%12));
    const QString inserted = tokens.at(rng()%tokens.size()) + (rng()%2 ? "\n" : "");
    check(index.replace(pos,removed,inserted), "random splice");
    doc.replace(pos,removed,inserted);
    checkIndex(index,doc);
    checkFences(index);
  }
  const auto body = QStringLiteral("x\n").repeated(50000);
  index.reset("````cpp\n" + body + "```\n~~~\n````\nend");
  const auto tail = index.id(50004);
  auto middle = index.entryState(25000);
  check(middle.active() && middle.opener == 0 && middle.width == 4 &&
        index.nextClose(25000,middle) == 50003 && !index.entryState(50004).active(), "jump to distant closer");
  check(index.replace(0,1,{}) && index.nextClose(1,index.entryState(1)) == 50001 &&
        index.entryState(50004).marker == u'~' && index.id(50004) == tail, "new opener changes distant context only");
  return 0;
}
} // namespace semantic_lines_probe
