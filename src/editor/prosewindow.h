#pragma once
#include <QPointer>
#include <QTextDocument>
#include <QTextEdit>
#include <type_traits>

namespace Rendering {
class Viewpoint;
// 【禁止全文读取】检查器只能得到本窗口的正文快照，不能拿 Qt 文档、
// QTextBlock 或游标继续访问邻段。身份仅用于在 GUI 线程拒绝过期结果。
// 工作线程只接收 text() 和 UTF-16 偏移，绝不解引用 Qt 控件。
class ProseWindow final {
  friend class Viewpoint;
  QPointer<const QTextEdit> owner;
  QPointer<const QTextDocument> document;
  int revision, first, after, start, end;
  QString content;
  ProseWindow(QPointer<const QTextEdit> view, int from, int to, int at, int limit, QString text)
      : owner(view), document(view->document()), revision(document->revision()),
        first(from), after(to), start(at), end(limit), content(std::move(text)) {}
public:
  static constexpr int context = 12, maxBlocks = 256;
  bool current() const {
    return owner && document && owner->document() == document && document->revision() == revision;
  }
  bool sameDocument(const ProseWindow &other) const {
    return owner && owner == other.owner && document && document == other.document;
  }
  bool same(const ProseWindow &other) const {
    return sameDocument(other) && revision == other.revision && first == other.first && after == other.after;
  }
  int begin() const { return start; }
  int limit() const { return end; }
  int blocks() const { return after - first; }
  const QString &text() const { return content; }
};

// Coordinates of changed prose only. A large paste never copies its middle
// for grammar checking. Unchanged diagnostics can follow the edit immediately.
class ProseChange final {
  friend class Viewpoint;
  ProseChange(int from, int to, int shift) : start(from), oldEnd(to), delta(shift) {}
public:
  const int start, oldEnd, delta;
};
static_assert(!std::is_default_constructible_v<ProseWindow> &&
              !std::is_aggregate_v<ProseWindow> && !std::is_aggregate_v<ProseChange> &&
              !std::is_constructible_v<ProseChange, int, int, int>,
              "Only Viewpoint can authorize a prose snapshot or a diagnostic edit");
} // namespace Rendering
