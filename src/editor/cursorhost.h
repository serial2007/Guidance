#pragma once
#include <QTextEdit>
#include <QPlainTextEdit>
#include <QScrollBar>
#include <type_traits>

namespace Rendering {
class Viewpoint;
// 【禁止绕过 Viewpoint】QTextEdit / QPlainTextEdit 的光标、命中、选择和
// 滚动接口大多不是虚函数。直接调用会先按未装入的行滚动，之后才发出
// cursorPositionChanged，已来不及阻止闪回文首。这里有意遮蔽这些公开
// 方法：所有正文、源码、公式宿主都必须显式实现视口操作。不要把编辑器
// 降为 Qt 基类指针，不要给不带 Viewpoint 的控件补一个默认回退。
class CursorHost {
public:
  virtual const Viewpoint &viewpoint() const = 0;
  virtual void setTextCursor(const QTextCursor &) = 0;
  virtual void ensureCursorVisible() = 0;
  virtual void insertPlainText(const QString &) = 0;
  virtual void selectAll() = 0;
  virtual QTextCursor cursorForPosition(const QPoint &) const = 0;
  virtual QRect cursorRect(const QTextCursor &) const = 0;
  virtual QRect cursorRect() const = 0;
protected:
  ~CursorHost() = default;
};

template<class Base> class ViewpointEdit : public Base, public CursorHost {
  static_assert(std::is_base_of_v<QTextEdit, Base> || std::is_base_of_v<QPlainTextEdit, Base>);
public:
  using Base::Base;
  // 禁止直接操纵正文与源码滚动条。Qt 从 const 宿主也会返回可写指针，
  // 调用方存到 auto、引用或局部变量后再写会绕过视口锚点和已发布的帧。
  // 保留读数与信号订阅，所有写入由 Viewpoint 依据逻辑目标完成。
  const QScrollBar *verticalScrollBar() const { return Base::verticalScrollBar(); }
  const QScrollBar *horizontalScrollBar() const { return Base::horizontalScrollBar(); }
  // Hide Qt's nonvirtual setter even when accessed via BodyEdit. The
  // current frame, zoom anchor and horizontal origin belong to one document.
  virtual void setDocument(QTextDocument *) = 0;
  void setVerticalScrollBar(QScrollBar *) = delete;
  void setHorizontalScrollBar(QScrollBar *) = delete;
  void setTextCursor(const QTextCursor &) override = 0;
  void ensureCursorVisible() override = 0;
  void insertPlainText(const QString &) override = 0;
  void selectAll() override = 0;
  QTextCursor cursorForPosition(const QPoint &) const override = 0;
  QRect cursorRect(const QTextCursor &) const override = 0;
  QRect cursorRect() const override = 0;

  // 只移动逻辑端点。不能让 Qt 基类在计算目标的同时自行修改滚动条。
  void moveCursor(QTextCursor::MoveOperation op, QTextCursor::MoveMode mode = QTextCursor::MoveAnchor) {
    const auto before = this->textCursor();
    auto target = before;
    // 已在文首或文尾时，movePosition 可返回 false，但 MoveAnchor
    // 仍会取消原选区。只按返回值判断会让下一次输入错误地替换选区。
    const bool moved = target.movePosition(op, mode);
    if (moved || target.position() != before.position() || target.anchor() != before.anchor()) {
      setTextCursor(target);
      ensureCursorVisible();
    }
  }
  // 查找、锚点和居中必须走 Viewpoint::locate，避免滚动两次。
  void centerCursor() = delete;
  void scrollToAnchor(const QString &) = delete;
  template<class... Args> bool find(Args &&...) = delete;
};
using BodyEdit = ViewpointEdit<QTextEdit>;
static_assert(std::is_same_v<decltype(std::declval<BodyEdit &>().verticalScrollBar()), const QScrollBar *> &&
              std::is_same_v<decltype(std::declval<ViewpointEdit<QPlainTextEdit> &>().horizontalScrollBar()), const QScrollBar *>,
              "Only Viewpoint can move document tracks");
static_assert(std::is_abstract_v<BodyEdit> && std::is_abstract_v<ViewpointEdit<QPlainTextEdit>> &&
              !std::is_convertible_v<QTextEdit *, CursorHost *> &&
              !std::is_convertible_v<QPlainTextEdit *, CursorHost *>,
              "Document controls must supply Viewpoint routing, never a native Qt fallback");
inline void placeCursor(CursorHost *host, const QTextCursor &cursor) { host->setTextCursor(cursor); }
inline void revealCursor(CursorHost *host) { host->ensureCursorVisible(); }
inline void insertText(CursorHost *host, const QString &text) { host->insertPlainText(text); }
} // namespace Rendering
