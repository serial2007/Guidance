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
  for (int i = 0; i <= index.rows(); ++i) {
    const auto state = index.entryState(i);
    check(state.opener == expected.opener && state.width == expected.width && state.marker == expected.marker,
          "composed fence state");
    if (i == index.rows()) break;
    if (!expected.active()) {
      expected = marker(i,false);
      if (!expected.active()) continue;
      int j = i+1;
      for (; j < index.rows(); ++j) {
        auto end = marker(j,true);
        if (end.marker == expected.marker && end.width >= expected.width) break;
      }
      check(index.nextClose(i+1, expected) == j, "matching fence width and delimiter");
    } else {
      const auto here = marker(i,true);
      if (here.marker == expected.marker && here.width >= expected.width) expected = {};
    }
  }
}

int run(int, char **) {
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
