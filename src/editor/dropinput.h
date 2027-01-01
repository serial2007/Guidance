#pragma once
#include "document/edit.h"
#include "editor/clipboardinput.h"
#include "editor/droppayload.h"
#include <QDropEvent>
#include <QTextDocumentFragment>

// The source can be deleted by the drag owner after a successful
// MoveAction. Never acknowledge a cancelled or redirected paste.
namespace ClipboardInput {
class Drop final {
public:
  // The two splice sites lie in the original document. Plan::resolve
  // expresses the insertion in the document after selection removal.
  static std::optional<InputMethod::Plan> movePlan(int size,int first,int past,int target) {
    if (!DropKernel::outside(first,past,target) || target>size) return {};
    const int offset=target-(target<first ? first : past);
    return InputMethod::Plan::resolve(size,first,past,offset,0,past-first,0);
  }

  static bool move(QTextCursor source, QTextCursor &destination, SourceEdit::InputRange &range) {
    const auto doc=source.document();
    if (!doc || destination.document()!=doc || !source.hasSelection() || destination.hasSelection())
      return false;
    const int size=doc->characterCount()-1;
    const int first=source.selectionStart(), past=source.selectionEnd(), target=destination.position();
    const auto plan=movePlan(size,first,past,target);
    if (!plan) return false;
    const QTextDocumentFragment value(source);
    if (value.isEmpty()) return false;
    const auto before=DropPayload::capture(source);
    if (!before.valid) return false;
    const auto grant=range.bindCommit(*plan,!source.hasComplexSelection());
    destination.beginEditBlock();
    destination.insertFragment(value);
    const bool received=DropKernel::inserted(size,doc->characterCount()-1,target,destination.position());
    bool complete=false;
    if (received) {
      auto placed=destination;
      placed.setPosition(target,QTextCursor::KeepAnchor);
      // The insertion may have shifted the source. A different formula
      // or image can have exactly the same raw replacement character.
      complete=DropKernel::follows(first,past,target,destination.position(),
                                   source.selectionStart(),source.selectionEnd()) &&
               before.matches(source) && before.matches(placed);
      if (complete) source.removeSelectedText();
      else placed.removeSelectedText();
    }
    destination.endEditBlock();
    return complete;
  }

  template<class Host, class Accept, class Paste, class History>
  static void deliver(Host *view,QDropEvent *event,SourceEdit::InputRange &range,
                      Accept accept,Paste paste,History remember) {
    event->ignore();
    if (view->isReadOnly() || !event->mimeData()) return;
    QPointer<Host> alive(view);
    const Target<Host> original(view);
    const auto selection=view->textCursor();
    auto target=view->cursorForPosition(event->position().toPoint());
    if (target.isNull() || target.document()!=selection.document() || target.hasSelection()) return;
    const bool local=event->source()==view || event->source()==view->viewport();
    const bool moving=local && event->dropAction()==Qt::MoveAction;
    if (!accept(target) || !original.current()) return;
    if (moving) {
      const int a=selection.anchor(), b=selection.position();
      if (!move(selection,target,range) || !alive || target.document()!=view->document()) return;
      remember(a,b);
      view->setTextCursor(target);
      event->accept();
      return;
    }
    const auto document=QPointer<QTextDocument>(target.document());
    const int count=document->characterCount();
    const int position=target.position();
    view->setTextCursor(target);
    if (!alive || !document || document!=view->document() || view->isReadOnly() ||
        view->textCursor().position()!=position || view->textCursor().hasSelection()) return;
    Delivery receipt;
    paste(&receipt);
    if (!alive || !document) return;
    if (DropKernel::acknowledge(true,document==view->document(),receipt.issued,
                                document->characterCount()>count)) {
      event->accept();
    } else if (document==view->document() && !receipt.issued &&
               view->textCursor().position()==position && !view->textCursor().hasSelection()) {
      view->setTextCursor(selection);
    }
  }
};
} // namespace ClipboardInput
