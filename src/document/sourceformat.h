#pragma once
#include <QStringList>
#include <memory>
#include <optional>

namespace SourceFormat {
// The cursor map and its inverse must agree on the width of an entity.
inline constexpr int entityLimit = 34;
QString cursorEntity(QStringView name, bool inlineCell);
struct CursorMap {
  QString plain;
  QList<int> sourceStart;
};

// Immutable AVL subtrees are shared by the live draft, undo and redo.
// A shift belongs to an edge. Moving a suffix never rewrites its runs.
class OriginRuns {
public:
  struct Run { int start, original, length; };
private:
  // A run in the source tree refers to original UTF-16 units. A run
  // in the authored tree refers to a slice of one immutable input buffer.
  // Both roots move together with a history checkpoint. New spelling never
  // confers ownership of pre-existing style, even for identical text.
  struct Piece : Run { QString buffer; };
  struct Node;
  struct Tree {
    std::shared_ptr<const Node> node;
    int shift = 0;
    int height() const;
    Tree left() const;
    Tree right() const;
    Piece run() const;
  };
  Tree root, authored;
  static Tree make(Tree left, Piece run, Tree right);
  static Tree balanced(Tree left, Piece run, Tree right);
  static Tree join(Tree left, Piece run, Tree right);
  static Tree build(const Run *runs, qsizetype size);
  static Tree prefix(Tree t, int end);
  static Tree suffix(Tree t, int start);
  static Piece edge(Tree t, bool last);
  static Tree splice(Tree root, int pos, int removed, int added, QString buffer = {});
  static bool read(Tree tree, int &at, int end, QString &out);
public:
  OriginRuns() = default;
  OriginRuns(std::initializer_list<Run> values) : root(build(values.begin(), values.size())) {}
  OriginRuns(const QList<Run> &values) : root(build(values.constData(), values.size())) {}
  bool isEmpty() const { return !root.node; }
  void clear() { root = {}; authored = {}; }
  void replace(int pos, int removed, int added);
  void replace(int pos, int removed, QString inserted);
  std::optional<QString> text(int first, int length) const;
  int covered() const;
  Run containing(int pos) const;
  bool intact(int length) const;

  // Only serialization and explicit whole-selection operations enumerate.
  class Iterator {
    QVector<Tree> path;
    void descend(Tree t);
  public:
    explicit Iterator(Tree tree) { descend(tree); }
    Run operator*() const { return path.constLast().run(); }
    Iterator &operator++() { descend(path.takeLast().right()); return *this; }
    bool operator!=(std::nullptr_t) const { return !path.isEmpty(); }
  };
  Iterator begin() const { return Iterator(root); }
  std::nullptr_t end() const { return nullptr; }
};

// 【完备性约束】文档版本只有两种片段：初始原文和已写入的不可变内容。
// 不接受“只知道新增长度”的通知。旧版与新版共享未改的子树；删除后也
// 必须保留初始原文坐标，不能通过内容相等猜测重复行的归属。
class PieceText final {
  QString basis;
  OriginRuns pieces;
  int length = 0;
  bool boundary(int at) const;
public:
  explicit PieceText(QString text = {});
  int size() const { return length; }
  const QString &original() const { return basis; }
  const OriginRuns &ranges() const { return pieces; }
  [[nodiscard]] bool replace(int at, int removed, QString value);
  // The two half-open ranges are in different versions. Original slices
  // advance both cursors, new pieces only advance the current cursor.
  template<class Keep, class Write> void visit(Keep keep, Write write) const {
    int current = 0;
    auto gap = [&](int next) {
      if (next == current) return;
      auto value = pieces.text(current, next-current);
      Q_ASSERT(value && value->size() == next-current);
      write(value.value());
    };
    for (const auto run : pieces) {
      gap(run.start);
      keep(run.original, run.length);
      current = run.start+run.length;
    }
    gap(length);
  }
};

// Only surviving source ranges own cached formatting. Inserted text, even
// another copy of the same line, never acquires an old range by equality.
struct Origins {
  using Run = OriginRuns::Run;
  QString text, rich;
  OriginRuns runs;
  void reset(const QString &source, const QString &html);
  void replace(int pos, int removed, int added);
  void reformat(const QString &before, const QString &after);
  int original(int pos) const;
  bool intact() const;
};

bool proseLine(QStringView s);
// Coordinates in the original Markdown, before inserting parser markers.
struct TableRows { int first, rows, columns; };
QList<TableRows> tableRows(const QString &text);
QList<QPair<int, int>> tableCells(const QString &line);
// Markdown padding is horizontal ASCII whitespace. Other spaces, in
// particular NBSP and U+3000, are authored content even in an empty cell.
inline void trimCellPadding(QStringView line, int &left, int &right) {
  auto padding = [](QChar c) { return c == u' ' || c == u'\t'; };
  while (left < right && padding(line.at(left))) ++left;
  while (right > left && padding(line.at(right-1))) --right;
}
inline bool trailingEmptyCell(QStringView line) {
  const auto text = line.trimmed();
  return !text.startsWith(u'|') && text.endsWith(u'|') && !text.endsWith(u"\\|");
}
QList<int> tableStarts(const QString &text);
QString withoutProperty(const QString &css, const QString &property);
QString anchorId(const QString &tag);
// Punctuation at both ends keeps adjacent Markdown emphasis delimiters valid.
inline QString tabToken(const QString &marker) { return ":" + marker + "tab:"; }
bool balancedStyles(const QString &text);
QString splitStyles(const QString &text, const QString &marker = {}, QStringList *extra = nullptr,
                    QStringList *anchors = nullptr, const QString &tab = {},
                    QStringList *paragraphs = nullptr);
// Empty marker = unspecified, L/C/R = explicit Markdown alignment.
struct TableLayout {
  QString alignment;
  int blankLines;
};
using Columns = QList<TableLayout>;
QString format(const QString &text, bool formulas = false,
               const Columns &alignments = {}, int first = 0, int last = -1);
QString prepareTables(const QString &text, const QString &marker, const QString &lineBreak = {});
}
