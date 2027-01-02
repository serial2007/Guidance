#pragma once
#include "document/inputmethod.h"
#include "document/typingkernel.h"
#include <QInputMethodEvent>
#include <QScopedValueRollback>
#include <QTextCursor>
#include <QTextDocument>
#include <QTextBlock>
#include <QTextLayout>
#include <utility>

namespace EditorInput {
// Qt eagerly removes a selection on the first preedit. Hold it here,
// outside the text model, until commit or cancellation. Only the drawn
// caret moves. See InputStream.preedit_invariant.
class Composition final {
  QTextCursor held;
  bool previewDelivery=false;
  QObject observer;
  QMetaObject::Connection mutation;
  void capture(const QTextCursor &cursor) {
    held=cursor;
    mutation=QObject::connect(held.document(),&QTextDocument::contentsChange,&observer,
        [this](int,int removed,int added) {
          // Qt can dirty an entire layout row with an equal-sized
          // contentsChange while it is only showing preedit text.
          if (TypingKernel::expireComposition(removed,added,previewDelivery)) clear();
        });
  }
public:
  [[nodiscard]] QScopedValueRollback<bool> preview(bool active) {
    return QScopedValueRollback<bool>(previewDelivery,active);
  }
  enum class Step { Pass, Start, Commit, Cancel };
  bool active(const QTextCursor &cursor) const {
    return !held.isNull() && !cursor.isNull() &&
        TypingKernel::activeSelection(held.hasSelection(), held.document()==cursor.document(),
                                      !cursor.hasSelection(), cursor.position()==held.selectionStart());
  }
  QTextCursor logical(const QTextCursor &cursor) const {
    return active(cursor) ? held : cursor;
  }
  // A layout can discard its preedit area before commit or cancel.
  // Only logical movement or a content mutation revokes the selection.
  template<class Host> void watch(Host *host) {
    auto moved=[this,host] {
      if (!held.isNull() && !active(host->textCursor())) clear();
    };
    QObject::connect(host,&Host::cursorPositionChanged,&observer,moved);
    QObject::connect(host,&Host::selectionChanged,&observer,moved);
  }
  void clear() {
    QObject::disconnect(mutation);
    mutation={};
    held={};
  }
  Step advance(QTextCursor &cursor, bool writing, bool preview) {
    if (!active(cursor)) clear();
    if (TypingKernel::restoreSelection(!held.isNull(),writing,preview)) {
      cursor=held;
      clear();
      return writing ? Step::Commit : Step::Cancel;
    }
    if (TypingKernel::suspendSelection(cursor.hasSelection(),writing,preview)) {
      capture(cursor);
      cursor.setPosition(cursor.selectionStart());
      return Step::Start;
    }
    return Step::Pass;
  }
};

// Resolve the actual selection before touching the document, history,
// preedit or any automatic delimiter. The input may refer to a position
// other than the caret even when replacementLength() is zero.
inline std::optional<InputMethod::Plan> inputPlan(const QTextCursor &cursor,
                                                 const QInputMethodEvent &event) {
  if (cursor.isNull()) return {};
  const auto *doc = cursor.document();
  const int size = doc->characterCount()-1;
  const auto plan = InputMethod::Plan::resolve(size,cursor.anchor(),cursor.position(),
      event.replacementStart(),event.replacementLength(),
      event.commitString().size(),event.preeditString().size());
  if (!plan) return {};
  const auto boundary = [doc,size](int i) {
    if (!i || i==size) return true;
    return !doc->characterAt(i-1).isHighSurrogate() || !doc->characterAt(i).isLowSurrogate();
  };
  const int a = plan->start(), z = a+plan->deleted();
  if (!boundary(a) || (z!=a && !boundary(z))) return {};
  // Map the two cuts back to the old string for the scalar check. At
  // the join, both old edges have already been checked.
  const auto intact = [&](int cut) {
    return cut==a || boundary(cut<a ? cut : cut+plan->deleted());
  };
  if (!intact(plan->target()) || !intact(plan->target()+plan->erased())) return {};
  return plan;
}
} // namespace EditorInput
